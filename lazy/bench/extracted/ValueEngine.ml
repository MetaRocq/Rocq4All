open All_Forall
open Ast0
open BasicAst
open Bool
open Classes0
open Datatypes
open Decimal
open IL
open ILLazyMachine
open ILMachine
open ILRed
open Kernames
open LazyFront
open LazyIndex
open LazyReadback
open List0
open ListDef
open MRList
open MROption
open Nat0
open Number
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module E = Env

module B = TemplateBasicAst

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
      let cv = case_view (Obj.magic _UU03a3_) ci (Obj.magic p) (Obj.magic brs)
      in
      let tail =
        match cv with
        | Some ctxs ->
          ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
             (fun _ -> Lbad :: acc)
             (fun l ->
             fold_right (fun ctx acc0 ->
               ctx_leaves_acc (leaves_acc l _UU03a3_)
                 ((+) (length (T.pparams p))
                   (length (case_indices (Obj.magic p))))
                 (Obj.magic ctx) acc0)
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
      (ninv (Obj.magic p)))) :: (let rec go = function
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
      AHole) :: (let rec go = function
                 | [] -> acc
                 | df :: l' ->
                   lv d (B.dtype (Obj.magic df))
                     (lv ((+) n d) (B.dbody (Obj.magic df)) (go l'))
                 in go mfix))
    | _ -> Lbad :: acc
  in lv

(** val ctx_depth : int **)

let ctx_depth =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val decl_terms : E.context -> T.term list **)

let decl_terms ctx =
  flat_map (fun d ->
    match B.decl_body (Obj.magic d) with
    | Some b -> b :: ((B.decl_type (Obj.magic d)) :: [])
    | None -> (B.decl_type (Obj.magic d)) :: []) ctx

(** val ind_type_terms :
    E.mutual_inductive_body -> inductive -> Instance.t ->
    E.one_inductive_body -> T.term list **)

let ind_type_terms md i u id =
  app
    (mapi (fun k _ -> T.Rocq_tInd ({ inductive_mind = i.inductive_mind;
      inductive_ind = k }, u)) (E.ind_bodies md))
    ((subst_instance T.subst_instance_constr u (Obj.magic E.ind_type id)) :: 
    (app
      (decl_terms
        (Obj.magic B.map_context (subst_instance T.subst_instance_constr u)
          (E.ind_params md)))
      (app
        (decl_terms
          (Obj.magic B.map_context (subst_instance T.subst_instance_constr u)
            (E.ind_indices id)))
        (app
          (concat
            (mapi (fun k cd -> (T.Rocq_tConstruct (i, k,
              u)) :: ((subst_instance T.subst_instance_constr u
                        (Obj.magic E.cstr_type cd)) :: (app
                                                         (decl_terms
                                                           (Obj.magic
                                                             B.map_context
                                                             (subst_instance
                                                               T.subst_instance_constr
                                                               u)
                                                             (E.cstr_args cd)))
                                                         (map
                                                           (Obj.magic
                                                             subst_instance
                                                             T.subst_instance_constr
                                                             u)
                                                           (E.cstr_indices cd)))))
              (E.ind_ctors id)))
          (map (fun pd ->
            subst_instance T.subst_instance_constr u
              (Obj.magic E.proj_type pd))
            (E.ind_projs id))))))

(** val atom_type_terms : E.global_declarations -> latom -> T.term list **)

let atom_type_terms _UU03a3_ = function
| AConst (c, u) ->
  (match lz_lookup (Obj.magic _UU03a3_) c with
   | Some g ->
     (match g with
      | LazyFront.E.ConstantDecl cb ->
        (subst_instance T.subst_instance_constr u (Obj.magic E.cst_type cb)) :: []
      | LazyFront.E.InductiveDecl _ -> [])
   | None -> [])
| AInd (i, u) ->
  (match lz_lookup (Obj.magic _UU03a3_) i.inductive_mind with
   | Some g ->
     (match g with
      | LazyFront.E.ConstantDecl _ -> []
      | LazyFront.E.InductiveDecl md ->
        (match nth_error (E.ind_bodies (Obj.magic md)) i.inductive_ind with
         | Some id -> ind_type_terms (Obj.magic md) i u id
         | None -> []))
   | None -> [])
| _ -> []

(** val extra_inds : leaf list -> latom list **)

let rec extra_inds = function
| [] -> []
| l :: ls' ->
  (match l with
   | Lctor (i, _, u) -> (AInd (i, u)) :: (extra_inds ls')
   | Lind (i, _) ->
     (match ls' with
      | [] -> extra_inds ls'
      | l0 :: ls'0 ->
        (match l0 with
         | Linst (u, _) -> (AInd (i, u)) :: (extra_inds ls'0)
         | _ -> extra_inds ls'))
   | Lproj p -> (AInd (p.proj_ind, [])) :: (extra_inds ls')
   | _ -> extra_inds ls')

(** val child_atoms : leaf list -> latom list **)

let child_atoms ls =
  app (leaf_atoms ls) (extra_inds ls)

(** val atom_children :
    E.global_declarations -> E.context -> int -> latom -> T.term
    option * leaf list **)

let atom_children _UU03a3_ _UU0393_ lvl c =
  let b = atom_body (Obj.magic _UU03a3_) _UU0393_ c in
  let ls0 =
    fold_right (fun t0 acc -> leaves_acc lvl _UU03a3_ ctx_depth t0 acc) []
      (atom_type_terms _UU03a3_ c)
  in
  let ls =
    match b with
    | Some v -> leaves_acc lvl _UU03a3_ 0 (Obj.magic v) ls0
    | None -> ls0
  in
  ((Obj.magic b), ls)

(** val vclosure_step :
    E.global_declarations -> E.context -> int -> cstate -> cstate **)

let vclosure_step _UU03a3_ _UU0393_ lvl s =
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
       else let (b, ls) = atom_children _UU03a3_ _UU0393_ lvl c in
            { cs_seen = (aset_add akey c s.cs_seen); cs_out = s.cs_out;
            cs_stack = (((Some (c, (Obj.magic b))),
            (child_atoms ls)) :: ((fr, cs) :: rest)); cs_st =
            (fold_left st_leaf ls s.cs_st) })

(** val vclosure :
    int -> E.global_declarations -> E.context -> int -> T.term list -> cstate **)

let vclosure p _UU03a3_ _UU0393_ lvl goals =
  let ls =
    fold_right (fun t0 acc -> leaves_acc lvl _UU03a3_ 0 t0 acc) [] goals
  in
  let s0 = { cs_seen = EnvMap.EnvMap.empty; cs_out = []; cs_stack = ((None,
    (child_atoms ls)) :: []); cs_st = (fold_left st_leaf ls st_empty) }
  in
  if cs_done s0
  then s0
  else iter_until cs_done (vclosure_step _UU03a3_ _UU0393_ lvl) p s0

type vprog = { vp__UU03a3_ : E.global_declarations; vp_lvl : int;
               vp_tb : tables; vp_mr : mreadings; vp_ng : int; vp_nhyp : 
               int; vp_body : (int -> T.term option); vp_gcode : (int -> il);
               vp_eager : bool; vp_F : flags; vp_G : gtab; vp_slots : 
               gtab; vp_atype : tvalue option Thunk.Thunk.thunk arr;
               vp_ctype : tvalue option Thunk.Thunk.thunk arr;
               vp_aind : (E.mutual_inductive_body * E.one_inductive_body)
                         option Thunk.Thunk.thunk arr;
               vp_cdecl : (E.mutual_inductive_body * E.constructor_body)
                          option Thunk.Thunk.thunk arr;
               vp_Fon : flags; vp_Gon : gtab }

(** val nodelta : flags -> flags **)

let nodelta f =
  { f_beta = f.f_beta; f_zeta = f.f_zeta; f_iota = f.f_iota; f_fix = f.f_fix;
    f_delta = (fun _ -> false); f_proj = f.f_proj }

(** val has_body : vprog -> int -> bool **)

let has_body p g =
  match p.vp_body g with
  | Some _ -> true
  | None -> false

(** val mk_slots :
    flags -> mreadings -> int -> gtab -> (int -> il) -> (int -> T.term
    option) -> int -> gtab **)

let mk_slots f mr fuel g gcode body ng =
  fold_left (fun s g0 ->
    match body g0 with
    | Some _ ->
      gset s g0 (Tthunk ((((Some g0), (gcode g0)), []),
        ((fun f -> lazy (f ())) (fun _ -> whnf f mr fuel g (gcode g0) []))))
    | None -> s) (seq 0 ng) PLeaf

(** val vchecks : bool -> bool -> int -> il list -> il option list -> bool **)

let vchecks bad done0 ng codes gcodes =
  (&&) ((&&) ((&&) (negb bad) done0) (forallb (iscoped ng 0) codes))
    (let rec go g = function
     | [] -> true
     | o :: l' ->
       (match o with
        | Some c ->
          (&&)
            ((&&) (iscoped ng 0 c)
              (forallb (fun g' -> (fun (n : int) (m : int) -> n < m) g' g)
                (atoms_of c)))
            (go (Stdlib.Int.succ g) l')
        | None -> go (Stdlib.Int.succ g) l')
     in go 0 gcodes)

(** val leaf_in : vprog -> leaf -> bool **)

let leaf_in p l =
  let tb = p.vp_tb in
  (match l with
   | Latom a ->
     (match a with
      | AHyp _ -> false
      | _ -> (fun (n : int) (m : int) -> n < m) (tb.tb_atom a) p.vp_ng)
   | Lctor (i, k, u) -> eq_ctor (tb.tb_ctor_of (tb.tb_ctor i k u)) ((i, k), u)
   | Lind (i, b) -> eq_ind (tb.tb_ind_of (tb.tb_ind i b)) (i, b)
   | Linst (u, o) -> eq_inst (tb.tb_inst_of (tb.tb_inst u o)) (u, o)
   | Lproj p0 -> eq_proj (tb.tb_proj_of (tb.tb_proj p0)) p0
   | Lbad -> false)

(** val vinject : vprog -> int -> tvalue list -> T.term -> tvalue option **)

let vinject p n env t0 =
  let d = length env in
  if forallb (leaf_in p) (leaves_acc p.vp_lvl p.vp__UU03a3_ d t0 [])
  then Some
         (mkthunk p.vp_F p.vp_mr n p.vp_G
           (trans_at (Obj.magic p.vp__UU03a3_) p.vp_tb p.vp_lvl lazy_policy d
             (Obj.magic t0))
           env)
  else None

(** val level_value : vprog -> int -> tvalue **)

let level_value p l =
  if (fun (n : int) (m : int) -> n < m) l p.vp_nhyp
  then let g =
         p.vp_tb.tb_atom (AHyp (sub (sub p.vp_nhyp (Stdlib.Int.succ 0)) l))
       in
       if (fun (n : int) (m : int) -> n < m) g p.vp_ng
       then (match gget p.vp_G g with
             | Some v -> v
             | None -> Tbot)
       else Tbot
  else Taccu ((TAid ((+) p.vp_ng (sub l p.vp_nhyp))), [])

(** val vinject_at :
    vprog -> int -> int -> tvalue list -> T.term -> tvalue option **)

let vinject_at p n d env t0 =
  vinject p n
    (app env
      (map (fun j -> level_value p (sub (sub d (Stdlib.Int.succ 0)) j))
        (seq 0 d)))
    t0

(** val vinductive_subst :
    inductive -> Instance.t -> E.mutual_inductive_body -> T.term list **)

let vinductive_subst ind inst md =
  rev
    (mapi (fun k _ -> T.Rocq_tInd ({ inductive_mind = ind.inductive_mind;
      inductive_ind = k }, inst)) (E.ind_bodies md))

(** val vconstructor_type :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> T.term **)

let vconstructor_type ind inst md cd =
  T.subst (vinductive_subst ind inst md) 0
    (subst_instance T.subst_instance_constr inst (Obj.magic E.cstr_type cd))

(** val atom_type : vprog -> int -> latom -> tvalue option **)

let atom_type p n a =
  let _UU03a3_ = p.vp__UU03a3_ in
  (match a with
   | ASort s -> vinject p n [] (T.Rocq_tSort (Sort.super s))
   | AConst (c, u) ->
     (match lz_lookup (Obj.magic _UU03a3_) c with
      | Some g ->
        (match g with
         | LazyFront.E.ConstantDecl cb ->
           vinject p n []
             (subst_instance T.subst_instance_constr u
               (Obj.magic E.cst_type cb))
         | LazyFront.E.InductiveDecl _ -> None)
      | None -> None)
   | AInd (i, u) ->
     (match lz_inductive (Obj.magic _UU03a3_) i with
      | Some p0 ->
        let (_, id) = p0 in
        vinject p n []
          (subst_instance T.subst_instance_constr u (Obj.magic E.ind_type id))
      | None -> None)
   | _ -> None)

(** val ctor_type :
    vprog -> int -> ((inductive * int) * Instance.t) -> tvalue option **)

let ctor_type p n = function
| (p0, u) ->
  let (i, k) = p0 in
  (match lz_constructor (Obj.magic p.vp__UU03a3_) i k with
   | Some p1 ->
     let (md, cd) = p1 in
     vinject p n [] (vconstructor_type i u (Obj.magic md) (Obj.magic cd))
   | None -> None)

(** val vload :
    bool -> int -> E.global_declarations -> E.context -> T.term list ->
    (vprog * tvalue list) option **)

let vload eager n _UU03a3_ _UU0393_ goals =
  let lvl = front_level (Obj.magic _UU03a3_) in
  let c = vclosure (front_bound n) _UU03a3_ _UU0393_ lvl goals in
  let ab = rev c.cs_out in
  let s = c.cs_st in
  let ls = { l_atoms = (map fst ab); l_ctors = (fst s.st_ctors); l_inds =
    (fst s.st_inds); l_insts = (fst s.st_insts); l_projs = (fst s.st_projs) }
  in
  let tb = lazy_tables ls in
  let rd = lazy_readings ls tb in
  let mr = lazy_mreadings (Obj.magic _UU03a3_) ls rd in
  let ng = length ab in
  let bodies = arr_of (map snd ab) in
  let body = fun g -> get_or bodies g None in
  let gcl =
    map (fun x ->
      option_map (trans_at (Obj.magic _UU03a3_) tb lvl lazy_policy 0) (snd x))
      ab
  in
  let gcodes =
    arr_of (map (fun o -> match o with
                          | Some c0 -> c0
                          | None -> Irel 0) gcl)
  in
  let gcode = fun g -> get_or gcodes g (Irel 0) in
  let codes = map (Obj.magic trans_at _UU03a3_ tb lvl lazy_policy 0) goals in
  if vchecks s.st_bad (cs_done c) ng codes gcl
  then let fd = lazy_flags body in
       let f = if eager then fd else nodelta fd in
       let g = tlink f mr gcode ng n in
       let slots =
         if eager then PLeaf else mk_slots f mr n g gcode (Obj.magic body) ng
       in
       let gon = if eager then g else tlink fd mr gcode ng n in
       let p0 = { vp__UU03a3_ = _UU03a3_; vp_lvl = lvl; vp_tb = tb; vp_mr =
         mr; vp_ng = ng; vp_nhyp = (length _UU0393_); vp_body =
         (Obj.magic body); vp_gcode = gcode; vp_eager = eager; vp_F = f;
         vp_G = g; vp_slots = slots; vp_atype = (arr_of []); vp_ctype =
         (arr_of []); vp_aind = (arr_of []); vp_cdecl = (arr_of []); vp_Fon =
         fd; vp_Gon = gon }
       in
       let atype =
         arr_of
           (map (fun a -> (fun f -> lazy (f ())) (fun _ -> atom_type p0 n a))
             ls.l_atoms)
       in
       let ctype =
         arr_of
           (map (fun x -> (fun f -> lazy (f ())) (fun _ -> ctor_type p0 n x))
             ls.l_ctors)
       in
       let aind =
         arr_of
           (map (fun a ->
             (fun f -> lazy (f ())) (fun _ ->
               match a with
               | AHyp _ -> None
               | ASort _ -> None
               | AConst (_, _) -> None
               | AInd (i, _) -> lz_inductive (Obj.magic _UU03a3_) i
               | _ -> None))
             ls.l_atoms)
       in
       let cdecl =
         arr_of
           (map (fun x ->
             (fun f -> lazy (f ())) (fun _ ->
               let (y, _) = x in
               let (i, k) = y in lz_constructor (Obj.magic _UU03a3_) i k))
             ls.l_ctors)
       in
       let p = { vp__UU03a3_ = _UU03a3_; vp_lvl = lvl; vp_tb = tb; vp_mr =
         mr; vp_ng = ng; vp_nhyp = (length _UU0393_); vp_body =
         (Obj.magic body); vp_gcode = gcode; vp_eager = eager; vp_F = f;
         vp_G = g; vp_slots = slots; vp_atype = atype; vp_ctype = ctype;
         vp_aind = (Obj.magic aind); vp_cdecl = (Obj.magic cdecl); vp_Fon =
         fd; vp_Gon = gon }
       in
       Some (p, (map (fun c0 -> mkthunk f mr n g c0 []) codes))
  else None

(** val vfresh : vprog -> int -> tvalue **)

let vfresh p d =
  Taccu ((TAid ((+) p.vp_ng (sub d p.vp_nhyp))), [])

(** val vapply : vprog -> int -> tvalue -> tvalue list -> tvalue **)

let vapply p n v args =
  apply p.vp_F p.vp_mr n p.vp_G v args

(** val veval : vprog -> int -> il -> tvalue list -> tvalue **)

let veval p n t0 env =
  eval p.vp_F p.vp_mr n p.vp_G t0 env []

(** val vthunk : vprog -> int -> il -> tvalue list -> tvalue **)

let vthunk p n t0 env =
  mkthunk p.vp_F p.vp_mr n p.vp_G t0 env

(** val fix_rel : (((aname * il) * int) * il) list -> int -> bool **)

let fix_rel mfix i =
  match nth_error mfix i with
  | Some d -> fd_rel_ok d
  | None -> false

(** val vunfold1 : int -> vprog -> tvalue -> tvalue option **)

let rec vunfold1 n p v =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun m ->
    let f = p.vp_F in
    let mr = p.vp_mr in
    let g = p.vp_G in
    (match v with
     | Tthunk (_, th) -> vunfold1 m p (Lazy.force th)
     | Taccu (t0, args) ->
       (match t0 with
        | TAid g0 ->
          (match gget p.vp_slots g0 with
           | Some s -> Some (force_val (apply f mr m g s args))
           | None -> None)
        | TAfix (r, t1) ->
          (match t1 with
           | Tpap (t2, pre, b) ->
             (match t2 with
              | Tfix (mfix, rho, i) ->
                if b
                then if fix_rel mfix i
                     then (match vunfold1 m p r with
                           | Some r' ->
                             Some
                               (force_val
                                 (apply f mr m g (Tfix (mfix, rho, i))
                                   (app pre (r' :: args))))
                           | None -> None)
                     else None
                else None
              | _ -> None)
           | _ -> None)
        | TAproj (p0, sc) ->
          (match vunfold1 m p sc with
           | Some sc' ->
             Some
               (force_val
                 (eval f mr m g (Iproj (p0, (Irel 0))) (sc' :: []) args))
           | None -> None)
        | TAswitch (ci, pars, pr, sc, brs, env) ->
          (match vunfold1 m p sc with
           | Some sc' ->
             Some
               (force_val
                 (eval f mr m g (Icase (ci, pars, pr, (Irel (length env)),
                   brs)) (app env (sc' :: [])) args))
           | None -> None)
        | _ -> None)
     | _ -> None))
    n

(** val vunfold_on : int -> vprog -> tvalue -> tvalue option **)

let rec vunfold_on n p v =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun m ->
    let f = p.vp_Fon in
    let mr = p.vp_mr in
    let g = p.vp_Gon in
    (match v with
     | Tthunk (_, th) -> vunfold_on m p (Lazy.force th)
     | Taccu (t0, args) ->
       (match t0 with
        | TAid g0 ->
          if has_body p g0
          then (match gget g g0 with
                | Some s -> Some (force_val (apply f mr m g s args))
                | None -> None)
          else None
        | TAfix (r, t1) ->
          (match t1 with
           | Tpap (t2, pre, b) ->
             (match t2 with
              | Tfix (mfix, rho, i) ->
                if b
                then if fix_rel mfix i
                     then (match vunfold_on m p r with
                           | Some r' ->
                             Some
                               (force_val
                                 (apply f mr m g (Tfix (mfix, rho, i))
                                   (app pre (r' :: args))))
                           | None -> None)
                     else None
                else None
              | _ -> None)
           | _ -> None)
        | TAproj (p0, sc) ->
          (match vunfold_on m p sc with
           | Some sc' ->
             Some
               (force_val
                 (eval f mr m g (Iproj (p0, (Irel 0))) (sc' :: []) args))
           | None -> None)
        | TAswitch (ci, pars, pr, sc, brs, env) ->
          (match vunfold_on m p sc with
           | Some sc' ->
             Some
               (force_val
                 (eval f mr m g (Icase (ci, pars, pr, (Irel (length env)),
                   brs)) (app env (sc' :: [])) args))
           | None -> None)
        | _ -> None)
     | _ -> None))
    n

(** val vunfold_all : int -> vprog -> tvalue -> tvalue option **)

let rec vunfold_all n p w =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun m ->
    match vunfold_on m p w with
    | Some w' -> if is_bot w' then None else vunfold_all m p w'
    | None -> Some w)
    n

(** val vloop_cont :
    (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
    tvalue **)

let rec vloop_cont step n p w =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> w)
    (fun m ->
    if is_bot w
    then w
    else (match step m p w with
          | Some w' -> vloop_cont step m p w'
          | None -> w))
    n

(** val vloop_with :
    (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
    tvalue option **)

let vloop_with step n p v =
  match step n p v with
  | Some w -> Some (vloop_cont step n p w)
  | None -> None

(** val vunfold_off_loop : int -> vprog -> tvalue -> tvalue option **)

let vunfold_off_loop =
  vloop_with vunfold1

(** val vunfold_on_loop : int -> vprog -> tvalue -> tvalue option **)

let vunfold_on_loop =
  vloop_with vunfold_on

type zfr =
| ZSw of cinfo * il list * il * ((aname * il option) list * il) list
   * tvalue list * tvalue list
| ZProj of int * tvalue list
| ZFix of (((aname * il) * int) * il) list * tvalue list * int * tvalue list
   * tvalue list

(** val zrerun : int -> vprog -> zfr -> tvalue -> tvalue **)

let zrerun m p f h =
  let f0 = p.vp_F in
  let mr = p.vp_mr in
  let g = p.vp_G in
  (match f with
   | ZSw (ci, pars, pr, brs, env, args) ->
     force_val
       (eval f0 mr m g (Icase (ci, pars, pr, (Irel (length env)), brs))
         (app env (h :: [])) args)
   | ZProj (p0, args) ->
     force_val (eval f0 mr m g (Iproj (p0, (Irel 0))) (h :: []) args)
   | ZFix (mfix, rho, i, pre, args) ->
     force_val (apply f0 mr m g (Tfix (mfix, rho, i)) (app pre (h :: args))))

(** val vzloop :
    int -> vprog -> ((zfr * tvalue) * bool) list -> tvalue -> bool -> bool ->
    tvalue option **)

let rec vzloop n p z w ch st =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun m ->
    let w0 = force_val w in
    if is_bot w0
    then Some w0
    else (match w0 with
          | Taccu (t0, args) ->
            (match t0 with
             | TAid g ->
               (match gget p.vp_slots g with
                | Some s ->
                  vzloop m p z (apply p.vp_F p.vp_mr m p.vp_G s args) true
                    true
                | None -> vzpop m p z w0 ch st)
             | TAfix (r, t1) ->
               (match t1 with
                | Tpap (t2, pre, b) ->
                  (match t2 with
                   | Tfix (mfix, rho, i) ->
                     if b
                     then if fix_rel mfix i
                          then vzloop m p ((((ZFix (mfix, rho, i, pre,
                                 args)), w0), ch) :: z) r false st
                          else vzpop m p z w0 ch st
                     else vzpop m p z w0 ch st
                   | _ -> vzpop m p z w0 ch st)
                | _ -> vzpop m p z w0 ch st)
             | TAproj (p0, sc) ->
               vzloop m p ((((ZProj (p0, args)), w0), ch) :: z) sc false st
             | TAswitch (ci, pars, pr, sc, brs, env) ->
               vzloop m p ((((ZSw (ci, pars, pr, brs, env, args)), w0),
                 ch) :: z) sc false st
             | _ -> vzpop m p z w0 ch st)
          | _ -> vzpop m p z w0 ch st))
    n

(** val vzpop :
    int -> vprog -> ((zfr * tvalue) * bool) list -> tvalue -> bool -> bool ->
    tvalue option **)

and vzpop n p z w ch st =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun m ->
    match z with
    | [] -> if st then Some w else None
    | p0 :: z' ->
      let (p1, fr) = p0 in
      let (f, orig) = p1 in
      if ch
      then vzloop m p z' (zrerun m p f w) true st
      else vzpop m p z' orig fr st)
    n

(** val vunfold_offz : int -> vprog -> tvalue -> tvalue option **)

let vunfold_offz n p v =
  if p.vp_eager then None else vzloop n p [] v false false

(** val vwhnf : bool -> int -> vprog -> tvalue -> tvalue option **)

let vwhnf delta n p v =
  let w = force_val v in
  if is_bot w
  then None
  else if (&&) delta (negb p.vp_eager) then vunfold_all n p w else Some w

type vhd =
| VSort of Sort.t * int
| VProd of aname * tvalue * tvalue
| VLam of tvalue
| VInd of inductive * Instance.t * int
| VCtor of int
| VLevel of int * int
| VConst of kername * Instance.t * int
| VFix of (((aname * il) * int) * il) list * tvalue list * int
| VCoFix of (aname * int) list * int * int
| VCase of cinfo * il list * il * tvalue
   * ((aname * il option) list * il) list * tvalue list
| VProjCoFix of int * tvalue
| VOther

type vfr =
| VFApp of tvalue list
| VFCase of cinfo * il list * il * ((aname * il option) list * il) list
   * tvalue list
| VFProj of int
| VFFix of tvalue

(** val cons_app : tvalue list -> vfr list -> vfr list **)

let cons_app args k =
  match args with
  | [] -> k
  | _ :: _ -> (VFApp args) :: k

(** val atom_head : vprog -> int -> vhd **)

let atom_head p g =
  if (fun (n : int) (m : int) -> n <= m) p.vp_ng g
  then VLevel (((+) p.vp_nhyp (sub g p.vp_ng)), g)
  else (match p.vp_tb.tb_atom_of g with
        | AHyp j ->
          if (fun (n : int) (m : int) -> n < m) j p.vp_nhyp
          then VLevel ((sub (sub p.vp_nhyp (Stdlib.Int.succ 0)) j), g)
          else VOther
        | ASort s -> VSort (s, g)
        | AConst (c, u) -> VConst (c, u, g)
        | AInd (i, u) -> VInd (i, u, g)
        | ACofix (meta, i) -> VCoFix (meta, i, g)
        | AHole -> VOther)

(** val is_cofix_value : vprog -> tvalue -> bool **)

let is_cofix_value p v =
  match force_val v with
  | Taccu (t0, _) ->
    (match t0 with
     | TAid g ->
       (&&) ((fun (n : int) (m : int) -> n < m) g p.vp_ng)
         (match p.vp_tb.tb_atom_of g with
          | ACofix (_, _) -> true
          | _ -> false)
     | _ -> false)
  | _ -> false

(** val case_frozen : vprog -> cinfo -> bool **)

let case_frozen p ci =
  snd (p.vp_tb.tb_ind_of ci.ci_ind_i)

(** val vspine : int -> vprog -> tvalue -> vfr list -> vhd * vfr list **)

let rec vspine k p v acc =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> (VOther, acc))
    (fun k0 ->
    match v with
    | Tclos (i, _) ->
      (match i with
       | Ilam (_, _, _) -> ((VLam v), acc)
       | _ -> (VOther, acc))
    | Tpap (t0, args, b) ->
      (match t0 with
       | Tclos (_, _) -> if b then (VOther, acc) else ((VLam v), acc)
       | Tfix (mfix, rho, i) ->
         if b
         then (VOther, acc)
         else ((VFix (mfix, rho, i)), (cons_app args acc))
       | _ -> (VOther, acc))
    | Tfix (mfix, rho, i) -> ((VFix (mfix, rho, i)), acc)
    | Tthunk (_, th) -> vspine k0 p (Lazy.force th) acc
    | Tblock (r, np, bt, prho, fs) ->
      ((VCtor r),
        (cons_app
          (app (mkthunks p.vp_F p.vp_mr k0 p.vp_G (tblock_pars np bt) prho)
            fs)
          acc))
    | Tprod (na, a, b) -> ((VProd (na, a, b)), acc)
    | Taccu (t0, args) ->
      (match t0 with
       | TAid g -> ((atom_head p g), (cons_app args acc))
       | TActor r -> ((VCtor r), (cons_app args acc))
       | TAfix (r, fp) ->
         (match fp with
          | Tpap (t1, pre, b) ->
            (match t1 with
             | Tfix (mfix, rho, i) ->
               if b
               then if fix_rel mfix i
                    then vspine k0 p r ((VFFix fp) :: (cons_app args acc))
                    else ((VFix (mfix, rho, i)),
                           (cons_app (app pre (r :: args)) acc))
               else (VOther, acc)
             | _ -> (VOther, acc))
          | _ -> (VOther, acc))
       | TAproj (p0, sc) ->
         if is_cofix_value p sc
         then ((VProjCoFix (p0, sc)), (cons_app args acc))
         else vspine k0 p sc ((VFProj p0) :: (cons_app args acc))
       | TAswitch (ci, pars, pr, sc, brs, env) ->
         if case_frozen p ci
         then ((VCase (ci, pars, pr, sc, brs, env)), (cons_app args acc))
         else vspine k0 p sc ((VFCase (ci, pars, pr, brs,
                env)) :: (cons_app args acc))
       | _ -> (VOther, acc))
    | Tbot -> (VOther, acc))
    k

(** val view_depth : int **)

let view_depth =
  of_num_uint (UIntDecimal (D1 (D0 (D0 (D0 (D0 (D0 (D0 Nil))))))))

(** val vview : vprog -> tvalue -> vhd * vfr list **)

let vview p v =
  vspine view_depth p v []

(** val head_value : vhd -> tvalue **)

let head_value = function
| VSort (_, g) -> Taccu ((TAid g), [])
| VProd (na, a, b) -> Tprod (na, a, b)
| VLam fn -> fn
| VInd (_, _, g) -> Taccu ((TAid g), [])
| VCtor r -> Taccu ((TActor r), [])
| VLevel (_, g) -> Taccu ((TAid g), [])
| VConst (_, _, g) -> Taccu ((TAid g), [])
| VFix (mfix, rho, i) -> Tfix (mfix, rho, i)
| VCoFix (_, _, g) -> Taccu ((TAid g), [])
| VCase (ci, pars, pr, sc, brs, env) ->
  Taccu ((TAswitch (ci, pars, pr, sc, brs, env)), [])
| VProjCoFix (p, sc) -> Taccu ((TAproj (p, sc)), [])
| VOther -> Tbot

(** val vapp : tvalue -> tvalue list -> tvalue **)

let vapp h args = match args with
| [] -> h
| _ :: _ ->
  (match h with
   | Taccu (a, old) -> Taccu (a, (app old args))
   | _ -> Tpap (h, args, false))

(** val vplug : int -> vprog -> vfr list -> tvalue -> tvalue **)

let rec vplug n p k h =
  let f = p.vp_F in
  let mr = p.vp_mr in
  let g = p.vp_G in
  (match k with
   | [] -> force_val h
   | v :: k0 ->
     (match v with
      | VFApp args -> vplug n p k0 (apply f mr n g h args)
      | VFCase (ci, pars, pr, brs, env) ->
        vplug n p k0
          (eval f mr n g (Icase (ci, pars, pr, (Irel (length env)), brs))
            (app env (h :: [])) [])
      | VFProj p0 ->
        vplug n p k0 (eval f mr n g (Iproj (p0, (Irel 0))) (h :: []) [])
      | VFFix fp ->
        (match fp with
         | Tpap (fn, pre, b) ->
           if b
           then vplug n p k0 (apply f mr n g fn (app pre (h :: [])))
           else Tbot
         | _ -> Tbot)))

(** val eqb_rel : aname -> aname -> bool **)

let eqb_rel a b =
  eqb_relevance a.binder_relevance b.binder_relevance

(** val il_eqb : il -> il -> bool **)

let rec il_eqb t0 u =
  match t0 with
  | Irel i ->
    (match u with
     | Irel j -> (fun (n : int) (m : int) -> n = m) i j
     | _ -> false)
  | Iatom g ->
    (match u with
     | Iatom h -> (fun (n : int) (m : int) -> n = m) g h
     | _ -> false)
  | Iprod (na, a, b) ->
    (match u with
     | Iprod (nb, a', b') ->
       (&&) ((&&) (eqb_rel na nb) (il_eqb a a')) (il_eqb b b')
     | _ -> false)
  | Ilam (na, a, b) ->
    (match u with
     | Ilam (nb, a', b') ->
       (&&) ((&&) (eqb_rel na nb) (il_eqb a a')) (il_eqb b b')
     | _ -> false)
  | Ilet (na, d, a, b) ->
    (match u with
     | Ilet (nb, d', a', b') ->
       (&&) ((&&) ((&&) (eqb_rel na nb) (il_eqb d d')) (il_eqb a a'))
         (il_eqb b b')
     | _ -> false)
  | Iapp (f, a) ->
    (match u with
     | Iapp (g, b) -> (&&) (il_eqb f g) (il_eqb a b)
     | _ -> false)
  | Ictor r ->
    (match u with
     | Ictor s -> (fun (n : int) (m : int) -> n = m) r s
     | _ -> false)
  | Icase (ci, pars, pr, c, brs) ->
    (match u with
     | Icase (cj, pars', pr', c', brs') ->
       (&&)
         ((&&)
           ((&&)
             ((&&)
               ((&&)
                 ((&&)
                   ((fun (n : int) (m : int) -> n = m) ci.ci_ind_i
                     cj.ci_ind_i)
                   ((fun (n : int) (m : int) -> n = m) ci.ci_npar_i
                     cj.ci_npar_i))
                 ((fun (n : int) (m : int) -> n = m) ci.ci_inst_i
                   cj.ci_inst_i))
               (let rec go l l' =
                  match l with
                  | [] -> (match l' with
                           | [] -> true
                           | _ :: _ -> false)
                  | x :: l0 ->
                    (match l' with
                     | [] -> false
                     | y :: l'0 -> (&&) (il_eqb x y) (go l0 l'0))
                in go pars pars'))
             (il_eqb pr pr'))
           (il_eqb c c'))
         (let rec gob l l' =
            match l with
            | [] -> (match l' with
                     | [] -> true
                     | _ :: _ -> false)
            | p :: l0 ->
              let (cx, b) = p in
              (match l' with
               | [] -> false
               | p0 :: l'0 ->
                 let (cy, b') = p0 in
                 (&&)
                   ((&&)
                     ((fun (n : int) (m : int) -> n = m) (length cx)
                       (length cy))
                     (il_eqb b b'))
                   (gob l0 l'0))
          in gob brs brs')
     | _ -> false)
  | Iproj (p, c) ->
    (match u with
     | Iproj (q, c') ->
       (&&) ((fun (n : int) (m : int) -> n = m) p q) (il_eqb c c')
     | _ -> false)
  | Ifix (mfix, i) ->
    (match u with
     | Ifix (mfix', j) ->
       (&&) ((fun (n : int) (m : int) -> n = m) i j)
         (let rec go l l' =
            match l with
            | [] -> (match l' with
                     | [] -> true
                     | _ :: _ -> false)
            | p :: l0 ->
              let (p0, b) = p in
              let (p1, ra) = p0 in
              let (na, ty) = p1 in
              (match l' with
               | [] -> false
               | p2 :: l'0 ->
                 let (p3, b') = p2 in
                 let (p4, rb) = p3 in
                 let (nb, ty') = p4 in
                 (&&)
                   ((&&)
                     ((&&)
                       ((&&) (eqb_rel na nb)
                         ((fun (n : int) (m : int) -> n = m) ra rb))
                       (il_eqb ty ty'))
                     (il_eqb b b'))
                   (go l0 l'0))
          in go mfix mfix')
     | _ -> false)
  | Ithunk p -> (match u with
                 | Ithunk q -> il_eqb p q
                 | _ -> false)
  | Iforce p -> (match u with
                 | Iforce q -> il_eqb p q
                 | _ -> false)

(** val fix_code_eqb :
    (((aname * il) * int) * il) list -> (((aname * il) * int) * il) list ->
    bool **)

let fix_code_eqb m m' =
  il_eqb (Ifix (m, 0)) (Ifix (m', 0))

(** val list_il_eqb : il list -> il list -> bool **)

let list_il_eqb l l' =
  forallb2 il_eqb l l'

(** val env_agree :
    (tvalue -> tvalue -> bool) -> il -> tvalue list -> tvalue list -> bool **)

let env_agree eqv c e e' =
  forallb (fun i ->
    match nth_error e i with
    | Some a -> (match nth_error e' i with
                 | Some b -> eqv a b
                 | None -> false)
    | None -> (match nth_error e' i with
               | Some _ -> false
               | None -> true))
    (fvs 0 c)

(** val vfast_eq : int -> tvalue -> tvalue -> bool **)

let rec vfast_eq k v w =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> false)
    (fun k0 ->
    let vs =
      let rec vs l l' =
        match l with
        | [] -> (match l' with
                 | [] -> true
                 | _ :: _ -> false)
        | x :: l0 ->
          (match l' with
           | [] -> false
           | y :: l'0 -> (&&) (vfast_eq k0 x y) (vs l0 l'0))
      in vs
    in
    (match v with
     | Tclos (t0, e) ->
       (match w with
        | Tclos (t', e') ->
          (&&) (il_eqb t0 t') (env_agree (vfast_eq k0) t0 e e')
        | _ -> false)
     | Tpap (f, a, b) ->
       (match w with
        | Tpap (f', a', b') ->
          (&&) ((&&) (Bool.eqb b b') (vfast_eq k0 f f')) (vs a a')
        | _ -> false)
     | Tfix (m, e, i) ->
       (match w with
        | Tfix (m', e', j) ->
          (&&)
            ((&&) ((fun (n : int) (m : int) -> n = m) i j)
              (fix_code_eqb m m'))
            (env_agree (vfast_eq k0) (Ifix (m, 0)) e e')
        | _ -> false)
     | Tthunk (p, _) ->
       let (p0, e) = p in
       let (o, c) = p0 in
       (match o with
        | Some g ->
          (match w with
           | Tthunk (p1, _) ->
             let (p2, _) = p1 in
             let (o0, _) = p2 in
             (match o0 with
              | Some h -> (fun (n : int) (m : int) -> n = m) g h
              | None -> false)
           | _ -> false)
        | None ->
          (match w with
           | Tthunk (p1, _) ->
             let (p2, e') = p1 in
             let (o0, c') = p2 in
             (match o0 with
              | Some _ -> false
              | None -> (&&) (il_eqb c c') (env_agree (vfast_eq k0) c e e'))
           | _ -> false))
     | Tblock (r, np, bt, pe, fs) ->
       (match w with
        | Tblock (r', np', bt', pe', fs') ->
          (&&)
            ((&&)
              ((&&)
                ((&&) ((fun (n : int) (m : int) -> n = m) r r')
                  ((fun (n : int) (m : int) -> n = m) np np'))
                (list_il_eqb (tblock_pars np bt) (tblock_pars np' bt')))
              (env_agree (vfast_eq k0) (mkIApps (Irel 0) (tblock_pars np bt))
                pe pe'))
            (vs fs fs')
        | _ -> false)
     | Tprod (na, a, b) ->
       (match w with
        | Tprod (nb, a', b') ->
          (&&) ((&&) (eqb_rel na nb) (vfast_eq k0 a a')) (vfast_eq k0 b b')
        | _ -> false)
     | Taccu (a, l) ->
       (match w with
        | Taccu (a', l') ->
          (&&)
            (match a with
             | TAid g ->
               (match a' with
                | TAid h -> (fun (n : int) (m : int) -> n = m) g h
                | _ -> false)
             | TActor r ->
               (match a' with
                | TActor s -> (fun (n : int) (m : int) -> n = m) r s
                | _ -> false)
             | TAfix (r, fp) ->
               (match a' with
                | TAfix (r', fp') ->
                  (&&) (vfast_eq k0 r r') (vfast_eq k0 fp fp')
                | _ -> false)
             | TAproj (p, sc) ->
               (match a' with
                | TAproj (q, sc') ->
                  (&&) ((fun (n : int) (m : int) -> n = m) p q)
                    (vfast_eq k0 sc sc')
                | _ -> false)
             | TAswitch (ci, pars, pr, sc, brs, env) ->
               (match a' with
                | TAswitch (ci', pars', pr', sc', brs', env') ->
                  let c = Icase (ci, pars, pr, (Irel 0), brs) in
                  (&&)
                    ((&&)
                      (il_eqb c (Icase (ci', pars', pr', (Irel 0), brs')))
                      (vfast_eq k0 sc sc'))
                    (env_agree (vfast_eq k0) c env env')
                | _ -> false)
             | _ -> false)
            (vs l l')
        | _ -> false)
     | Tbot -> false))
    k

type prog = vprog

type value = tvalue

(** val il_levels :
    int -> int -> int -> (int -> int option) -> int -> il -> il **)

let rec il_levels ng nhyp d hyp k t0 =
  let lv = il_levels ng nhyp d hyp in
  (match t0 with
   | Iatom g ->
     if (fun (n : int) (m : int) -> n <= m) ng g
     then Irel (sub (sub ((+) k d) (Stdlib.Int.succ 0)) ((+) nhyp (sub g ng)))
     else (match hyp g with
           | Some j -> Irel ((+) ((+) k j) (sub d nhyp))
           | None -> t0)
   | Iprod (na, a, b) -> Iprod (na, (lv k a), (lv (Stdlib.Int.succ k) b))
   | Ilam (na, a, b) -> Ilam (na, (lv k a), (lv (Stdlib.Int.succ k) b))
   | Ilet (na, d0, a, b) ->
     Ilet (na, (lv k d0), (lv k a), (lv (Stdlib.Int.succ k) b))
   | Iapp (f, a) -> Iapp ((lv k f), (lv k a))
   | Icase (ci, pars, pr, c, brs) ->
     Icase (ci, (map (lv k) pars), (lv ((+) (length ci.ci_pnames) k) pr),
       (lv k c),
       (map (fun br -> ((fst br), (lv ((+) (length (fst br)) k) (snd br))))
         brs))
   | Iproj (p, c) -> Iproj (p, (lv k c))
   | Ifix (mfix, i) ->
     Ifix
       ((map (fun d0 ->
          let (y, b) = d0 in
          let (y0, ra) = y in
          let (na, ty) = y0 in
          (((na, (lv k ty)), ra), (lv ((+) (length mfix) k) b))) mfix),
       i)
   | Ithunk p -> Ithunk (lv k p)
   | Iforce p -> Iforce (lv k p)
   | _ -> t0)

(** val vdecode : prog -> int -> value -> T.term option **)

let vdecode p d v =
  if is_bot v
  then None
  else let hyp = fun g ->
         match p.vp_tb.tb_atom_of g with
         | AHyp j -> Some j
         | _ -> None
       in
       option_map (fun u ->
         Obj.magic il_to_tterm p.vp_tb 0
           (il_levels p.vp_ng p.vp_nhyp d hyp 0 u))
         (trbw v)
