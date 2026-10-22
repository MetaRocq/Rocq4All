open All_Forall
open Ast0
open BasicAst
open Bool
open Byte
open Classes0
open Datatypes
open GIdx
open IL
open ILMachine
open ILRed
open Kernames
open LazyIndex
open List0
open ListDef
open MRList
open MROption
open MRString
open Nat0
open PrimFloat
open PrimInt63
open PrimString
open ReflectEq
open TemplateBasicAst
open TemplateRed
open Universes0
open Bytestring

module T = Ast0

module E = Env

module B = TemplateBasicAst

(** val lz_lookup :
    E.global_declarations -> kername -> E.global_decl option **)

let lz_lookup =
  Obj.magic tred_lookup

(** val lz_inductive :
    E.global_declarations -> inductive ->
    (E.mutual_inductive_body * E.one_inductive_body) option **)

let lz_inductive =
  Obj.magic tred_inductive

(** val lz_constructor :
    E.global_declarations -> inductive -> int ->
    (E.mutual_inductive_body * E.constructor_body) option **)

let lz_constructor _UU03a3_ ind k =
  match lz_inductive _UU03a3_ ind with
  | Some p ->
    let (md, id) = p in
    option_map (fun cd -> (md, cd)) (nth_error (E.ind_ctors id) k)
  | None -> None

(** val lz_fields_context :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> T.term list -> aname list -> E.context option **)

let lz_fields_context ind inst md cd params names =
  tred_branch_context ind (Obj.magic md) (Obj.magic cd) inst
    (Obj.magic params) names

type latom =
| AHyp of int
| ASort of Sort.t
| AConst of kername * Instance.t
| AInd of inductive * Instance.t
| ACofix of (aname * int) list * int
| AHole

(** val eqb_relevance : relevance -> relevance -> bool **)

let eqb_relevance r r' =
  match r with
  | Relevant -> (match r' with
                 | Relevant -> true
                 | Irrelevant -> false)
  | Irrelevant -> (match r' with
                   | Relevant -> false
                   | Irrelevant -> true)

(** val eqb_name : name -> name -> bool **)

let eqb_name n n' =
  match n with
  | Rocq_nAnon -> (match n' with
                   | Rocq_nAnon -> true
                   | Rocq_nNamed _ -> false)
  | Rocq_nNamed i ->
    (match n' with
     | Rocq_nAnon -> false
     | Rocq_nNamed i' -> IdentOT.reflect_eq_string i i')

(** val eqb_aname : aname -> aname -> bool **)

let eqb_aname a a' =
  (&&) (eqb_name a.binder_name a'.binder_name)
    (eqb_relevance a.binder_relevance a'.binder_relevance)

(** val eqb_meta : (aname * int) list -> (aname * int) list -> bool **)

let rec eqb_meta m m' =
  match m with
  | [] -> (match m' with
           | [] -> true
           | _ :: _ -> false)
  | p :: m0 ->
    let (na, r) = p in
    (match m' with
     | [] -> false
     | p0 :: m'0 ->
       let (na', r') = p0 in
       (&&)
         ((&&) (eqb_aname na na') ((fun (n : int) (m : int) -> n = m) r r'))
         (eqb_meta m0 m'0))

(** val eqb_dirpath : ident list -> ident list -> bool **)

let rec eqb_dirpath d d' =
  match d with
  | [] -> (match d' with
           | [] -> true
           | _ :: _ -> false)
  | x :: d0 ->
    (match d' with
     | [] -> false
     | y :: d'0 -> (&&) (String.eqb x y) (eqb_dirpath d0 d'0))

(** val eqb_modpath : modpath -> modpath -> bool **)

let rec eqb_modpath mp mp' =
  match mp with
  | MPfile dp ->
    (match mp' with
     | MPfile dp' -> eqb_dirpath dp dp'
     | _ -> false)
  | MPbound (dp, id, k) ->
    (match mp' with
     | MPbound (dp', id', k') ->
       (&&)
         ((&&) (String.eqb id id') ((fun (n : int) (m : int) -> n = m) k k'))
         (eqb_dirpath dp dp')
     | _ -> false)
  | MPdot (mp0, id) ->
    (match mp' with
     | MPdot (mp'0, id') -> (&&) (String.eqb id id') (eqb_modpath mp0 mp'0)
     | _ -> false)

(** val eqb_kn : kername -> kername -> bool **)

let eqb_kn kn kn' =
  (&&) (String.eqb (snd kn) (snd kn')) (eqb_modpath (fst kn) (fst kn'))

(** val eqb_ind : inductive -> inductive -> bool **)

let eqb_ind i i' =
  (&&) ((fun (n : int) (m : int) -> n = m) i.inductive_ind i'.inductive_ind)
    (eqb_kn i.inductive_mind i'.inductive_mind)

(** val eqb_latom : latom -> latom -> bool **)

let eqb_latom a b =
  match a with
  | AHyp j ->
    (match b with
     | AHyp j' -> (fun (n : int) (m : int) -> n = m) j j'
     | _ -> false)
  | ASort s ->
    (match b with
     | ASort s' -> Sort.reflect_eq_sort Universe.reflect_eq s s'
     | _ -> false)
  | AConst (c, u) ->
    (match b with
     | AConst (c', u') ->
       (&&) (eqb_kn c c') (reflect_list Universe.reflect_eq u u')
     | _ -> false)
  | AInd (i, u) ->
    (match b with
     | AInd (i', u') ->
       (&&) (eqb_ind i i') (reflect_list Universe.reflect_eq u u')
     | _ -> false)
  | ACofix (m, i) ->
    (match b with
     | ACofix (m', i') ->
       (&&) ((fun (n : int) (m : int) -> n = m) i i') (eqb_meta m m')
     | _ -> false)
  | AHole -> (match b with
              | AHole -> true
              | _ -> false)

(** val akey : latom -> kername **)

let akey = function
| AHyp j ->
  ((MPfile ((String.String (Rocq_x23, (String.String (Rocq_x68,
    (String.String (Rocq_x79, (String.String (Rocq_x70,
    String.EmptyString)))))))) :: [])), (string_of_nat j))
| AConst (c, _) -> c
| AInd (i, _) -> i.inductive_mind
| ACofix (_, i) ->
  ((MPfile ((String.String (Rocq_x23, (String.String (Rocq_x63,
    (String.String (Rocq_x6f, (String.String (Rocq_x66, (String.String
    (Rocq_x69, (String.String (Rocq_x78,
    String.EmptyString)))))))))))) :: [])), (string_of_nat i))
| _ -> ((MPfile []), String.EmptyString)

type leaf =
| Latom of latom
| Lctor of inductive * int * Instance.t
| Lind of inductive * bool
| Linst of Instance.t * int option
| Lproj of projection
| Lbad

(** val lz_param_rels : int -> int -> T.term list **)

let lz_param_rels n m =
  rev (map (fun k -> T.Rocq_tRel ((+) m k)) (seq 0 n))

(** val ninv : T.term T.predicate -> int option **)

let ninv p =
  option_map length (T.pinvert p)

(** val case_indices : T.term T.predicate -> T.term list **)

let case_indices p =
  match T.pinvert p with
  | Some l -> l
  | None -> []

(** val case_view :
    E.global_declarations -> case_info -> T.term T.predicate -> T.term
    T.branch list -> (aname * T.term option) list list option **)

let case_view _UU03a3_ ci p brs =
  match lz_inductive _UU03a3_ ci.ci_ind with
  | Some p0 ->
    let (md, id) = p0 in
    (match E.ind_relevance id with
     | Relevant ->
       let pars =
         lz_param_rels (length (T.pparams p)) (length (case_indices p))
       in
       let rec go k = function
       | [] -> Some []
       | br :: brs' ->
         (match nth_error (E.ind_ctors id) k with
          | Some cd ->
            (match lz_fields_context ci.ci_ind (T.puinst p) md cd pars
                     (T.bcontext br) with
             | Some fields ->
               (match go (Stdlib.Int.succ k) brs' with
                | Some rest ->
                  Some
                    ((map (fun d -> ((B.decl_name (Obj.magic d)),
                       (B.decl_body (Obj.magic d)))) fields) :: rest)
                | None -> None)
             | None -> None)
          | None -> None)
       in go 0 brs
     | Irrelevant -> None)
  | None -> None

(** val is_frozen : 'a1 option -> bool **)

let is_frozen = function
| Some _ -> false
| None -> true

(** val cofix_meta : T.term B.mfixpoint -> (aname * int) list **)

let cofix_meta mfix =
  map (fun df -> ((B.dname df), (B.rarg df))) mfix

(** val ctx_leaves :
    (int -> T.term -> leaf list) -> int -> (aname * T.term option) list ->
    leaf list **)

let rec ctx_leaves f np = function
| [] -> []
| p :: ctx' ->
  let (_, o) = p in
  (match o with
   | Some b -> app (f ((+) (length ctx') np) b) (ctx_leaves f np ctx')
   | None -> ctx_leaves f np ctx')

(** val leaves_at :
    int -> E.global_declarations -> int -> T.term -> leaf list **)

let rec leaves_at lvl _UU03a3_ =
  let rec lv d = function
  | T.Rocq_tRel k ->
    if (fun (n : int) (m : int) -> n < m) k d
    then []
    else (Latom (AHyp (sub k d))) :: []
  | T.Rocq_tSort s -> (Latom (ASort s)) :: []
  | T.Rocq_tCast (t1, _, _) -> lv d t1
  | T.Rocq_tProd (_, a, b) -> app (lv d a) (lv (Stdlib.Int.succ d) b)
  | T.Rocq_tLambda (_, a, b) -> app (lv d a) (lv (Stdlib.Int.succ d) b)
  | T.Rocq_tLetIn (_, b, a, t1) ->
    app (lv d b) (app (lv d a) (lv (Stdlib.Int.succ d) t1))
  | T.Rocq_tApp (f, args) -> app (lv d f) (concat (map (lv d) args))
  | T.Rocq_tConst (c, u) -> (Latom (AConst (c, u))) :: []
  | T.Rocq_tInd (i, u) -> (Latom (AInd (i, u))) :: []
  | T.Rocq_tConstruct (i, k, u) ->
    (Lctor (i, k, u)) :: ((Lind (i, false)) :: [])
  | T.Rocq_tCase (ci, p, c, brs) ->
    let cv = case_view _UU03a3_ ci p brs in
    (Lind (ci.ci_ind, (is_frozen cv))) :: ((Linst ((T.puinst p),
    (ninv p))) :: (app (concat (map (lv d) (T.pparams p)))
                    (app
                      (match T.pinvert p with
                       | Some l -> concat (map (lv d) l)
                       | None -> [])
                      (app (lv ((+) (length (T.pcontext p)) d) (T.preturn p))
                        (app (lv d c)
                          (app
                            (concat
                              (map (fun br ->
                                lv ((+) (length (T.bcontext br)) d)
                                  (T.bbody br))
                                brs))
                            (match cv with
                             | Some ctxs ->
                               ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
                                  (fun _ -> Lbad :: [])
                                  (fun l ->
                                  concat
                                    (map
                                      (ctx_leaves (leaves_at l _UU03a3_)
                                        ((+) (length (T.pparams p))
                                          (length (case_indices p))))
                                      ctxs))
                                  lvl)
                             | None -> [])))))))
  | T.Rocq_tProj (p, c) ->
    (Lproj p) :: ((Lind (p.proj_ind, false)) :: (lv d c))
  | T.Rocq_tFix (mfix, _) ->
    concat
      (map (fun df ->
        app (lv d (B.dtype (Obj.magic df)))
          (lv ((+) (length mfix) d) (B.dbody (Obj.magic df))))
        mfix)
  | T.Rocq_tCoFix (mfix, i) ->
    (Latom (ACofix ((cofix_meta (Obj.magic mfix)), i))) :: ((Latom
      AHole) :: (app
                  (map (fun j -> Latom (ACofix
                    ((cofix_meta (Obj.magic mfix)), j)))
                    (seq 0 (length mfix)))
                  (concat
                    (map (fun df ->
                      app (lv d (B.dtype (Obj.magic df)))
                        (lv ((+) (length mfix) d) (B.dbody (Obj.magic df))))
                      mfix))))
  | _ -> Lbad :: []
  in lv

(** val ctx_leaves_acc :
    (int -> T.term -> leaf list -> leaf list) -> int -> (aname * T.term
    option) list -> leaf list -> leaf list **)

let rec ctx_leaves_acc f np ctx acc =
  match ctx with
  | [] -> acc
  | p :: ctx' ->
    let (_, o) = p in
    (match o with
     | Some b -> f ((+) (length ctx') np) b (ctx_leaves_acc f np ctx' acc)
     | None -> ctx_leaves_acc f np ctx' acc)

(** val leaves_acc :
    int -> E.global_declarations -> int -> T.term -> leaf list -> leaf list **)

let rec leaves_acc lvl _UU03a3_ =
  let rec lv d t0 acc =
    match t0 with
    | T.Rocq_tRel k ->
      if (fun (n : int) (m : int) -> n < m) k d
      then acc
      else (Latom (AHyp (sub k d))) :: acc
    | T.Rocq_tSort s -> (Latom (ASort s)) :: acc
    | T.Rocq_tCast (t1, _, _) -> lv d t1 acc
    | T.Rocq_tProd (_, a, b) -> lv d a (lv (Stdlib.Int.succ d) b acc)
    | T.Rocq_tLambda (_, a, b) -> lv d a (lv (Stdlib.Int.succ d) b acc)
    | T.Rocq_tLetIn (_, b, a, t1) ->
      lv d b (lv d a (lv (Stdlib.Int.succ d) t1 acc))
    | T.Rocq_tApp (f, args) ->
      lv d f
        (let rec go = function
         | [] -> acc
         | a :: l' -> lv d a (go l')
         in go args)
    | T.Rocq_tConst (c, u) -> (Latom (AConst (c, u))) :: acc
    | T.Rocq_tInd (i, u) -> (Latom (AInd (i, u))) :: acc
    | T.Rocq_tConstruct (i, k, u) ->
      (Lctor (i, k, u)) :: ((Lind (i, false)) :: acc)
    | T.Rocq_tCase (ci, p, c, brs) ->
      let cv = case_view _UU03a3_ ci p brs in
      let tail =
        match cv with
        | Some ctxs ->
          ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
             (fun _ -> Lbad :: acc)
             (fun l ->
             fold_right (fun ctx acc0 ->
               ctx_leaves_acc (leaves_acc l _UU03a3_)
                 ((+) (length (T.pparams p)) (length (case_indices p))) ctx
                 acc0)
               acc ctxs)
             lvl)
        | None -> acc
      in
      let tail0 =
        let rec gob = function
        | [] -> tail
        | br :: bs' ->
          lv ((+) (length (T.bcontext br)) d) (T.bbody br) (gob bs')
        in gob brs
      in
      let tail1 =
        lv ((+) (length (T.pcontext p)) d) (T.preturn p) (lv d c tail0)
      in
      let tail2 =
        match T.pinvert p with
        | Some l ->
          let rec go = function
          | [] -> tail1
          | a :: l' -> lv d a (go l')
          in go l
        | None -> tail1
      in
      (Lind (ci.ci_ind, (is_frozen cv))) :: ((Linst ((T.puinst p),
      (ninv p))) :: (let rec go = function
                     | [] -> tail2
                     | a :: l' -> lv d a (go l')
                     in go (T.pparams p)))
    | T.Rocq_tProj (p, c) ->
      (Lproj p) :: ((Lind (p.proj_ind, false)) :: (lv d c acc))
    | T.Rocq_tFix (mfix, _) ->
      let n = length mfix in
      let rec go = function
      | [] -> acc
      | df :: l' ->
        lv d (B.dtype (Obj.magic df))
          (lv ((+) n d) (B.dbody (Obj.magic df)) (go l'))
      in go mfix
    | T.Rocq_tCoFix (mfix, i) ->
      let n = length mfix in
      (Latom (ACofix ((cofix_meta (Obj.magic mfix)), i))) :: ((Latom
      AHole) :: (app
                  (map (fun j -> Latom (ACofix
                    ((cofix_meta (Obj.magic mfix)), j))) (seq 0 n))
                  (let rec go = function
                   | [] -> acc
                   | df :: l' ->
                     lv d (B.dtype (Obj.magic df))
                       (lv ((+) n d) (B.dbody (Obj.magic df)) (go l'))
                   in go mfix)))
    | _ -> Lbad :: acc
  in lv

(** val dummy_ind : inductive **)

let dummy_ind =
  { inductive_mind = ((MPfile []), String.EmptyString); inductive_ind = 0 }

(** val dummy_proj : projection **)

let dummy_proj =
  { proj_ind = dummy_ind; proj_npars = 0; proj_arg = 0 }

type tables = { tb_atom : (latom -> gidx);
                tb_ctor : (inductive -> int -> Instance.t -> gidx);
                tb_ind : (inductive -> bool -> gidx);
                tb_inst : (Instance.t -> int option -> gidx);
                tb_proj : (projection -> gidx); tb_atom_of : (gidx -> latom);
                tb_ctor_of : (gidx -> (inductive * int) * Instance.t);
                tb_ind_of : (gidx -> inductive * bool);
                tb_inst_of : (gidx -> Instance.t * int option);
                tb_proj_of : (gidx -> projection) }

(** val ckey : ((inductive * int) * Instance.t) -> kername **)

let ckey = function
| (p, _) -> let (i, _) = p in i.inductive_mind

(** val eq_ctor :
    ((inductive * int) * Instance.t) -> ((inductive * int) * Instance.t) ->
    bool **)

let eq_ctor x y =
  let (p, u) = x in
  let (i, k) = p in
  let (p0, u') = y in
  let (i', k') = p0 in
  (&&) ((&&) ((fun (n : int) (m : int) -> n = m) k k') (eqb_ind i i'))
    (reflect_list Universe.reflect_eq u u')

(** val ikey : (inductive * bool) -> kername **)

let ikey x =
  (fst x).inductive_mind

(** val eq_ind : (inductive * bool) -> (inductive * bool) -> bool **)

let eq_ind x y =
  (&&) (Bool.eqb (snd x) (snd y)) (eqb_ind (fst x) (fst y))

(** val ukey : (Instance.t * int option) -> kername **)

let ukey _ =
  ((MPfile []), String.EmptyString)

(** val eq_onat : int option -> int option -> bool **)

let eq_onat o o' =
  match o with
  | Some n ->
    (match o' with
     | Some n' -> (fun (n : int) (m : int) -> n = m) n n'
     | None -> false)
  | None -> (match o' with
             | Some _ -> false
             | None -> true)

(** val eq_inst :
    (Instance.t * int option) -> (Instance.t * int option) -> bool **)

let eq_inst x y =
  (&&) (reflect_list Universe.reflect_eq (fst x) (fst y))
    (eq_onat (snd x) (snd y))

(** val pkey : projection -> kername **)

let pkey p =
  p.proj_ind.inductive_mind

(** val eq_proj : projection -> projection -> bool **)

let eq_proj p q =
  (&&)
    ((&&) ((fun (n : int) (m : int) -> n = m) p.proj_arg q.proj_arg)
      ((fun (n : int) (m : int) -> n = m) p.proj_npars q.proj_npars))
    (eqb_ind p.proj_ind q.proj_ind)

type lstate = { st_ctors : (((inductive * int) * Instance.t)
                           list * ((inductive * int) * Instance.t) aset);
                st_inds : ((inductive * bool) list * (inductive * bool) aset);
                st_insts : ((Instance.t * int option)
                           list * (Instance.t * int option) aset);
                st_projs : (projection list * projection aset); st_bad : 
                bool }

(** val st_empty : lstate **)

let st_empty =
  { st_ctors = ([], aset_empty); st_inds = ([], aset_empty); st_insts = ([],
    aset_empty); st_projs = ([], aset_empty); st_bad = false }

(** val st_leaf : lstate -> leaf -> lstate **)

let st_leaf s = function
| Latom _ -> s
| Lctor (i, k, u) ->
  { st_ctors = (ladd ckey eq_ctor ((i, k), u) s.st_ctors); st_inds =
    s.st_inds; st_insts = s.st_insts; st_projs = s.st_projs; st_bad =
    s.st_bad }
| Lind (i, b) ->
  { st_ctors = s.st_ctors; st_inds = (ladd ikey eq_ind (i, b) s.st_inds);
    st_insts = s.st_insts; st_projs = s.st_projs; st_bad = s.st_bad }
| Linst (u, o) ->
  { st_ctors = s.st_ctors; st_inds = s.st_inds; st_insts =
    (ladd ukey eq_inst (u, o) s.st_insts); st_projs = s.st_projs; st_bad =
    s.st_bad }
| Lproj p ->
  { st_ctors = s.st_ctors; st_inds = s.st_inds; st_insts = s.st_insts;
    st_projs = (ladd pkey eq_proj p s.st_projs); st_bad = s.st_bad }
| Lbad ->
  { st_ctors = s.st_ctors; st_inds = s.st_inds; st_insts = s.st_insts;
    st_projs = s.st_projs; st_bad = true }

(** val memo_hit : ('a1 -> 'a1 -> bool) -> 'a1 option -> 'a1 -> bool **)

let memo_hit eqa m x =
  match m with
  | Some y -> eqa y x
  | None -> false

(** val st_leaves :
    ((inductive * int) * Instance.t) option -> (inductive * bool) option ->
    leaf list -> lstate -> lstate **)

let rec st_leaves mc mi ls s =
  match ls with
  | [] -> s
  | l :: ls' ->
    (match l with
     | Lctor (i, k, u) ->
       if memo_hit eq_ctor mc ((i, k), u)
       then st_leaves mc mi ls' s
       else st_leaves (Some ((i, k), u)) mi ls' (st_leaf s (Lctor (i, k, u)))
     | Lind (i, b) ->
       if memo_hit eq_ind mi (i, b)
       then st_leaves mc mi ls' s
       else st_leaves mc (Some (i, b)) ls' (st_leaf s (Lind (i, b)))
     | _ -> st_leaves mc mi ls' (st_leaf s l))

(** val st_fold : leaf list -> lstate -> lstate **)

let st_fold ls s =
  st_leaves None None ls s

(** val leaf_atoms : leaf list -> latom list **)

let leaf_atoms ls =
  flat_map (fun l -> match l with
                     | Latom a -> a :: []
                     | _ -> []) ls

type lists = { l_atoms : latom list;
               l_ctors : ((inductive * int) * Instance.t) list;
               l_inds : (inductive * bool) list;
               l_insts : (Instance.t * int option) list;
               l_projs : projection list }

type lindex = { ix_atoms : latom index;
                ix_ctors : ((inductive * int) * Instance.t) index;
                ix_inds : (inductive * bool) index;
                ix_insts : (Instance.t * int option) index;
                ix_projs : projection index }

(** val lindex_of : lists -> lindex **)

let lindex_of ls =
  { ix_atoms = (idx_of akey ls.l_atoms); ix_ctors = (idx_of ckey ls.l_ctors);
    ix_inds = (idx_of ikey ls.l_inds); ix_insts = (idx_of ukey ls.l_insts);
    ix_projs = (idx_of pkey ls.l_projs) }

(** val ix_has :
    ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> bool **)

let ix_has key eqa m x =
  match idx_find key eqa m x with
  | Some _ -> true
  | None -> false

(** val find_or :
    ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> gidx ->
    gidx **)

let find_or key eqa m x d =
  match idx_find key eqa m x with
  | Some i -> i
  | None -> d

(** val get_or : 'a1 arr -> gidx -> 'a1 -> 'a1 **)

let get_or a n d =
  match arr_get a n with
  | Some x -> x
  | None -> d

(** val lazy_tables : lists -> tables **)

let lazy_tables ls =
  let n = gidx_of_nat (length ls.l_atoms) in
  let ia = idx_of akey ls.l_atoms in
  let aa = arr_of ls.l_atoms in
  let ic = idx_of ckey ls.l_ctors in
  let ac = arr_of ls.l_ctors in
  let ii = idx_of ikey ls.l_inds in
  let ai = arr_of ls.l_inds in
  let iu = idx_of ukey ls.l_insts in
  let au = arr_of ls.l_insts in
  let ip = idx_of pkey ls.l_projs in
  let ap = arr_of ls.l_projs in
  { tb_atom = (fun a -> find_or akey eqb_latom ia a n); tb_ctor =
  (fun i k u -> find_or ckey eq_ctor ic ((i, k), u) gidx_first); tb_ind =
  (fun i b -> find_or ikey eq_ind ii (i, b) gidx_first); tb_inst =
  (fun u o -> find_or ukey eq_inst iu (u, o) gidx_first); tb_proj = (fun p ->
  find_or pkey eq_proj ip p gidx_first); tb_atom_of = (fun g ->
  get_or aa g AHole); tb_ctor_of = (fun r ->
  get_or ac r ((dummy_ind, 0), [])); tb_ind_of = (fun k ->
  get_or ai k (dummy_ind, false)); tb_inst_of = (fun k ->
  get_or au k ([], None)); tb_proj_of = (fun q -> get_or ap q dummy_proj) }

(** val lazy_readings : lists -> tables -> readings **)

let lazy_readings ls tb =
  let ci =
    arr_of
      (map (fun x ->
        let (y, _) = x in let (i, k) = y in ((tb.tb_ind i false), k))
        ls.l_ctors)
  in
  let pi =
    arr_of
      (map (fun p -> (((tb.tb_ind p.proj_ind false), p.proj_npars),
        p.proj_arg)) ls.l_projs)
  in
  { cr_ind = (fun r -> fst (get_or ci r (gidx_first, 0))); cr_c = (fun r ->
  snd (get_or ci r (gidx_first, 0))); pr_ind = (fun q ->
  fst (fst (get_or pi q ((gidx_first, 0), 0)))); pr_npars = (fun q ->
  snd (fst (get_or pi q ((gidx_first, 0), 0)))); pr_arg = (fun q ->
  snd (get_or pi q ((gidx_first, 0), 0))) }

(** val ctor_shape :
    E.global_declarations -> ((inductive * int) * Instance.t) -> int * int **)

let ctor_shape _UU03a3_ = function
| (p, _) ->
  let (i, k) = p in
  (match lz_constructor _UU03a3_ i k with
   | Some p0 -> let (md, cd) = p0 in ((E.ind_npars md), (E.cstr_arity cd))
   | None -> (0, 0))

(** val lazy_mreadings :
    E.global_declarations -> lists -> readings -> mreadings **)

let lazy_mreadings _UU03a3_ ls rd =
  let mi = arr_of (map (ctor_shape _UU03a3_) ls.l_ctors) in
  { mr_rd = rd; mr_shape = (fun r -> get_or mi r (0, 0)) }

type policy = T.term -> bool

(** val lazy_policy : policy **)

let lazy_policy = function
| T.Rocq_tRel _ -> false
| T.Rocq_tSort _ -> false
| T.Rocq_tProd (_, _, _) -> false
| T.Rocq_tLambda (_, _, _) -> false
| T.Rocq_tConst (_, _) -> false
| T.Rocq_tInd (_, _) -> false
| T.Rocq_tConstruct (_, _, _) -> false
| _ -> true

(** val strict_policy : policy **)

let strict_policy _ =
  false

(** val delay : policy -> T.term -> il -> il **)

let delay _UU03c0_ a p =
  if _UU03c0_ a then Ithunk p else p

(** val cinfo_of :
    tables -> case_info -> T.term T.predicate -> bool -> cinfo **)

let cinfo_of tb ci p frozen =
  { ci_ind_i = (tb.tb_ind ci.ci_ind frozen); ci_npar_i = ci.ci_npar;
    ci_rel_i = ci.ci_relevance; ci_inst_i =
    (tb.tb_inst (T.puinst p) (ninv p)); ci_pnames = (T.pcontext p) }

(** val ctx_trans :
    (int -> T.term -> il) -> int -> (aname * T.term option) list ->
    (aname * il option) list **)

let rec ctx_trans f np = function
| [] -> []
| p :: ctx' ->
  let (na, b) = p in
  (na, (option_map (f ((+) (length ctx') np)) b)) :: (ctx_trans f np ctx')

(** val hole_lams : int -> aname -> il -> il -> il **)

let rec hole_lams k na hole0 b =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> b)
    (fun k0 -> Ilam (na, hole0, (hole_lams k0 na hole0 b)))
    k

(** val trans_at :
    E.global_declarations -> tables -> int -> policy -> int -> T.term -> il **)

let rec trans_at _UU03a3_ tb lvl _UU03c0_ =
  let rec tr d = function
  | T.Rocq_tRel k ->
    if (fun (n : int) (m : int) -> n < m) k d
    then Irel k
    else Iatom (tb.tb_atom (AHyp (sub k d)))
  | T.Rocq_tSort s -> Iatom (tb.tb_atom (ASort s))
  | T.Rocq_tCast (t1, _, _) -> tr d t1
  | T.Rocq_tProd (na, a, b) ->
    Iprod (na, (tr d a), (tr (Stdlib.Int.succ d) b))
  | T.Rocq_tLambda (na, a, b) ->
    Ilam (na, (tr d a), (tr (Stdlib.Int.succ d) b))
  | T.Rocq_tLetIn (na, b, a, t1) ->
    Ilet (na, (delay _UU03c0_ b (tr d b)), (tr d a),
      (tr (Stdlib.Int.succ d) t1))
  | T.Rocq_tApp (f, args) ->
    mkIApps (tr d f) (map (fun a -> delay _UU03c0_ a (tr d a)) args)
  | T.Rocq_tConst (c, u) -> Iatom (tb.tb_atom (AConst (c, u)))
  | T.Rocq_tInd (i, u) -> Iatom (tb.tb_atom (AInd (i, u)))
  | T.Rocq_tConstruct (i, k, u) -> Ictor (tb.tb_ctor i k u)
  | T.Rocq_tCase (ci, p, c, brs) ->
    let cv = case_view _UU03a3_ ci p brs in
    let bodies =
      map (fun br -> tr ((+) (length (T.bcontext br)) d) (T.bbody br)) brs
    in
    let ctxs =
      match cv with
      | Some ctxs ->
        ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
           (fun _ ->
           map (fun br -> map (fun na -> (na, None)) (T.bcontext br)) brs)
           (fun l ->
           map
             (ctx_trans (trans_at _UU03a3_ tb l strict_policy)
               ((+) (length (T.pparams p)) (length (case_indices p))))
             ctxs)
           lvl)
      | None -> map (fun br -> map (fun na -> (na, None)) (T.bcontext br)) brs
    in
    Icase ((cinfo_of tb ci p (is_frozen cv)),
    (app (map (tr d) (T.pparams p))
      (match T.pinvert p with
       | Some l -> map (tr d) l
       | None -> [])),
    (tr ((+) (length (T.pcontext p)) d) (T.preturn p)), (tr d c),
    (combine ctxs bodies))
  | T.Rocq_tProj (p, c) -> Iproj ((tb.tb_proj p), (tr d c))
  | T.Rocq_tFix (mfix, i) ->
    Ifix
      ((map (fun df -> ((((B.dname (Obj.magic df)),
         (tr d (B.dtype (Obj.magic df)))), (B.rarg (Obj.magic df))),
         (tr ((+) (length mfix) d) (B.dbody (Obj.magic df))))) mfix),
      i)
  | T.Rocq_tCoFix (mfix, i) ->
    mkIApps (Iatom (tb.tb_atom (ACofix ((cofix_meta (Obj.magic mfix)), i))))
      (concat
        (map (fun df ->
          (delay _UU03c0_ (B.dtype (Obj.magic df))
            (tr d (B.dtype (Obj.magic df)))) :: ((hole_lams (length mfix)
                                                   (B.dname (Obj.magic df))
                                                   (Iatom (tb.tb_atom AHole))
                                                   (tr ((+) (length mfix) d)
                                                     (B.dbody (Obj.magic df)))) :: []))
          mfix))
  | _ -> Iatom gidx_first
  in tr

(** val atom_body :
    E.global_declarations -> E.context -> latom -> T.term option **)

let atom_body _UU03a3_ _UU0393_ = function
| AHyp j ->
  (match nth_error _UU0393_ j with
   | Some d ->
     option_map (T.lift (Stdlib.Int.succ j) 0) (B.decl_body (Obj.magic d))
   | None -> None)
| AConst (c, u) ->
  (match lz_lookup _UU03a3_ c with
   | Some g ->
     (match g with
      | E.ConstantDecl cb ->
        option_map (Obj.magic subst_instance T.subst_instance_constr u)
          (E.cst_body cb)
      | E.InductiveDecl _ -> None)
   | None -> None)
| _ -> None

(** val ctx_dterms : int -> E.context -> (int * T.term) list **)

let rec ctx_dterms np = function
| [] -> []
| d :: ctx' ->
  app
    (match B.decl_body (Obj.magic d) with
     | Some b -> (((+) (length ctx') np), b) :: []
     | None -> [])
    ((((+) (length ctx') np),
    (B.decl_type (Obj.magic d))) :: (ctx_dterms np ctx'))

(** val ind_dterms :
    E.mutual_inductive_body -> E.one_inductive_body -> (int * T.term) list **)

let ind_dterms md id =
  let nb = length (E.ind_bodies md) in
  let np = length (E.ind_params md) in
  (0,
  (Obj.magic E.ind_type id)) :: (app (ctx_dterms 0 (E.ind_params md))
                                  (app (ctx_dterms np (E.ind_indices id))
                                    (app
                                      (concat
                                        (map (fun cd -> (nb,
                                          (Obj.magic E.cstr_type cd)) :: 
                                          (app
                                            (ctx_dterms ((+) nb np)
                                              (E.cstr_args cd))
                                            (map (fun t0 ->
                                              (((+) ((+) nb np)
                                                 (length (E.cstr_args cd))),
                                              (Obj.magic t0)))
                                              (E.cstr_indices cd))))
                                          (E.ind_ctors id)))
                                      (map (fun pd -> ((Stdlib.Int.succ
                                        (E.ind_npars md)),
                                        (Obj.magic E.proj_type pd)))
                                        (E.ind_projs id)))))

(** val sib_atoms :
    E.mutual_inductive_body -> inductive -> Instance.t -> latom list **)

let sib_atoms md i u =
  map (fun k -> AInd ({ inductive_mind = i.inductive_mind; inductive_ind =
    k }, u)) (seq 0 (length (E.ind_bodies md)))

(** val ind_marks :
    E.mutual_inductive_body -> inductive -> Instance.t ->
    E.one_inductive_body -> leaf list **)

let ind_marks md i u id =
  (Lind (i, false)) :: ((Lind (i, true)) :: ((Linst (u, None)) :: ((Linst (u,
    (Some
    (length (E.ind_indices id))))) :: (app
                                        (concat
                                          (mapi (fun k _ -> (Lctor (i, k,
                                            u)) :: ((Lind (i, false)) :: []))
                                            (E.ind_ctors id)))
                                        (concat
                                          (mapi (fun k _ -> (Lproj
                                            { proj_ind = i; proj_npars =
                                            (E.ind_npars md); proj_arg =
                                            k }) :: ((Lind (i,
                                            false)) :: [])) (E.ind_projs id)))))))

(** val atom_dterms :
    E.global_declarations -> latom -> (int * T.term) list **)

let atom_dterms _UU03a3_ = function
| AConst (c, u) ->
  (match lz_lookup _UU03a3_ c with
   | Some g ->
     (match g with
      | E.ConstantDecl cb ->
        (0,
          (subst_instance T.subst_instance_constr u (Obj.magic E.cst_type cb))) :: []
      | E.InductiveDecl _ -> [])
   | None -> [])
| AInd (i, u) ->
  (match lz_inductive _UU03a3_ i with
   | Some p ->
     let (md, id) = p in
     map (fun x -> ((fst x),
       (subst_instance T.subst_instance_constr u (snd x)))) (ind_dterms md id)
   | None -> [])
| _ -> []

(** val atom_marks : E.global_declarations -> latom -> leaf list **)

let atom_marks _UU03a3_ = function
| AInd (i, u) ->
  (match lz_inductive _UU03a3_ i with
   | Some p -> let (md, id) = p in ind_marks md i u id
   | None -> [])
| _ -> []

(** val type_leaf : leaf -> bool **)

let type_leaf = function
| Latom a -> (match a with
              | AHyp _ -> false
              | _ -> true)
| Lbad -> false
| _ -> true

(** val atom_type_leaves :
    (int -> T.term -> leaf list) -> E.global_declarations -> latom -> leaf
    list **)

let atom_type_leaves f _UU03a3_ a =
  filter type_leaf
    (app (atom_marks _UU03a3_ a)
      (concat (map (fun x -> f (fst x) (snd x)) (atom_dterms _UU03a3_ a))))

(** val leaf_inds : leaf list -> latom list **)

let rec leaf_inds = function
| [] -> []
| l :: ls' ->
  (match l with
   | Lctor (i, _, u) -> (AInd (i, u)) :: (leaf_inds ls')
   | Lind (i, _) ->
     (match ls' with
      | [] -> leaf_inds ls'
      | l0 :: ls'0 ->
        (match l0 with
         | Linst (u, _) -> (AInd (i, u)) :: (leaf_inds ls'0)
         | _ -> leaf_inds ls'))
   | Lproj p -> (AInd (p.proj_ind, [])) :: (leaf_inds ls')
   | _ -> leaf_inds ls')

(** val leaf_kids : leaf list -> latom list **)

let leaf_kids ls =
  app (leaf_atoms ls) (leaf_inds ls)

(** val same_mind : kername -> latom -> bool **)

let same_mind m = function
| AInd (i, _) -> Kername.reflect_kername i.inductive_mind m
| _ -> false

(** val atom_kids :
    E.global_declarations -> latom -> leaf list -> latom list **)

let atom_kids _UU03a3_ a ls =
  match a with
  | AInd (i, u) ->
    (match lz_inductive _UU03a3_ i with
     | Some p ->
       let (md, _) = p in
       app (sib_atoms md i u)
         (filter (fun c -> negb (same_mind i.inductive_mind c))
           (leaf_kids ls))
     | None -> leaf_kids ls)
  | _ -> leaf_kids ls

type cstate = { cs_seen : latom aset; cs_out : (latom * T.term option) list;
                cs_stack : ((latom * T.term option) option * latom list) list;
                cs_st : lstate }

(** val cs_done : cstate -> bool **)

let cs_done s =
  match s.cs_stack with
  | [] -> true
  | _ :: _ -> false

(** val atom_leaves :
    E.global_declarations -> int -> latom -> T.term option -> leaf list **)

let atom_leaves _UU03a3_ lvl c b =
  let tl =
    atom_type_leaves (fun d t0 -> leaves_acc lvl _UU03a3_ d t0 []) _UU03a3_ c
  in
  (match b with
   | Some v -> leaves_acc lvl _UU03a3_ 0 v tl
   | None -> tl)

(** val closure_step :
    E.global_declarations -> E.context -> int -> cstate -> cstate **)

let closure_step _UU03a3_ _UU0393_ lvl s =
  match s.cs_stack with
  | [] -> s
  | p :: rest ->
    let (fr, l) = p in
    (match l with
     | [] ->
       { cs_seen = s.cs_seen; cs_out =
         (match fr with
          | Some ab -> ab :: s.cs_out
          | None -> s.cs_out);
         cs_stack = rest; cs_st = s.cs_st }
     | c :: cs ->
       if aset_mem akey eqb_latom c s.cs_seen
       then { cs_seen = s.cs_seen; cs_out = s.cs_out; cs_stack = ((fr,
              cs) :: rest); cs_st = s.cs_st }
       else let b = atom_body _UU03a3_ _UU0393_ c in
            let ls = atom_leaves _UU03a3_ lvl c b in
            { cs_seen = (aset_add akey c s.cs_seen); cs_out = s.cs_out;
            cs_stack = (((Some (c, b)), (atom_kids _UU03a3_ c ls)) :: ((fr,
            cs) :: rest)); cs_st = (st_fold ls s.cs_st) })

(** val iter_until : ('a1 -> bool) -> ('a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

let rec iter_until done0 f p s =
  (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
    (fun q ->
    let s0 = f s in
    if done0 s0
    then s0
    else let s' = iter_until done0 f q s0 in
         if done0 s' then s' else iter_until done0 f q s')
    (fun q ->
    let s' = iter_until done0 f q s in
    if done0 s' then s' else iter_until done0 f q s')
    (fun _ -> f s)
    p

(** val closure_bound : int **)

let closure_bound =
  (fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1)))))))))))))))))))))))))))))

(** val closure_iter : ('a1 -> bool) -> ('a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

let rec closure_iter done0 f n s =
  let s' = iter_until done0 f closure_bound s in
  if done0 s'
  then s'
  else ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> s')
          (fun n' -> closure_iter done0 f n' s')
          n)

(** val closure :
    int -> E.global_declarations -> E.context -> int -> T.term -> cstate **)

let closure n _UU03a3_ _UU0393_ lvl t0 =
  let ls = leaves_acc lvl _UU03a3_ 0 t0 [] in
  let s0 = { cs_seen = aset_empty; cs_out = []; cs_stack = ((None,
    (leaf_kids ls)) :: []); cs_st = (st_fold ls st_empty) }
  in
  if cs_done s0
  then s0
  else closure_iter cs_done (closure_step _UU03a3_ _UU0393_ lvl) n s0

type lazy_prog = { lp_goal : T.term; lp_lists : lists; lp_tb : tables;
                   lp_rd : readings; lp_mr : mreadings; lp_ng : int;
                   lp_F : flags; lp_body : (gidx -> T.term option);
                   lp_gcode : (gidx -> il); lp_glob : (gidx -> il);
                   lp_code : il; lp_ok : bool; lp_ix : lindex; lp_ngi : 
                   gidx }

(** val lazy_flags : (gidx -> T.term option) -> flags **)

let lazy_flags body =
  { f_beta = true; f_zeta = true; f_iota = true; f_fix = true; f_delta =
    (fun g -> match body g with
              | Some _ -> true
              | None -> false);
    f_proj = (fun _ -> true) }

(** val lazy_checks : bool -> bool -> gidx -> il -> il option list -> bool **)

let lazy_checks bad done0 ng code gcodes =
  (&&) ((&&) ((&&) (negb bad) done0) (iscoped ng 0 code))
    (let rec go g = function
     | [] -> true
     | o :: l' ->
       (match o with
        | Some c ->
          (&&)
            ((&&) (iscoped ng 0 c)
              (forallb (fun g' -> gidx_ltb g' g) (atoms_of c)))
            (go (gidx_succ g) l')
        | None -> go (gidx_succ g) l')
     in go gidx_first gcodes)

(** val front_level : E.global_declarations -> int **)

let front_level _UU03a3_ =
  Stdlib.Int.succ (length _UU03a3_)

(** val mk_lazy_prog :
    int -> E.global_declarations -> E.context -> policy -> T.term -> lazy_prog **)

let mk_lazy_prog n _UU03a3_ _UU0393_ _UU03c0_ t0 =
  let lvl = front_level _UU03a3_ in
  let c = closure n _UU03a3_ _UU0393_ lvl t0 in
  let ab = rev c.cs_out in
  let s = c.cs_st in
  let ls = { l_atoms = (map fst ab); l_ctors = (fst s.st_ctors); l_inds =
    (fst s.st_inds); l_insts = (fst s.st_insts); l_projs = (fst s.st_projs) }
  in
  let tb = lazy_tables ls in
  let rd = lazy_readings ls tb in
  let ng = length ab in
  let bodies = arr_of (map snd ab) in
  let body = fun g -> get_or bodies g None in
  let gcl =
    map (fun x -> option_map (trans_at _UU03a3_ tb lvl _UU03c0_ 0) (snd x)) ab
  in
  let gcodes =
    arr_of (map (fun o -> match o with
                          | Some c0 -> c0
                          | None -> Irel 0) gcl)
  in
  let gcode = fun g -> get_or gcodes g (Irel 0) in
  let code = trans_at _UU03a3_ tb lvl _UU03c0_ 0 t0 in
  let ngi = gidx_of_nat ng in
  { lp_goal = t0; lp_lists = ls; lp_tb = tb; lp_rd = rd; lp_mr =
  (lazy_mreadings _UU03a3_ ls rd); lp_ng = ng; lp_F = (lazy_flags body);
  lp_body = body; lp_gcode = gcode; lp_glob = (fun g -> strip (gcode g));
  lp_code = code; lp_ok = (lazy_checks s.st_bad (cs_done c) ngi code gcl);
  lp_ix = (lindex_of ls); lp_ngi = ngi }

(** val lazy_front :
    int -> E.global_declarations -> E.context -> T.term -> lazy_prog option **)

let lazy_front n _UU03a3_ _UU0393_ t0 =
  let p = mk_lazy_prog n _UU03a3_ _UU0393_ lazy_policy t0 in
  if p.lp_ok then Some p else None
