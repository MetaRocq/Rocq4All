open BasicAst
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open List0
open ListDef
open Nat0
open Universes0
open ValueEngine
open ValueSpec

(** val anon : aname **)

let anon =
  { binder_name = Rocq_nAnon; binder_relevance = Relevant }

(** val nlams : int -> il -> il **)

let rec nlams k b =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> b)
    (fun k0 -> Ilam (anon, (Irel 0), (nlams k0 b)))
    k

(** val vclos : vprog -> int -> il -> tvalue list -> tvalue **)

let vclos p k b env =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> vthunk p view_depth b env)
    (fun _ -> Tclos ((nlams k b), env))
    k

(** val spec_case :
    vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list
    -> tvalue list -> (((((case_info * Instance.t) * tvalue list) * tvalue
    list option) * aname list) * tvalue) * (aname list * tvalue) list **)

let spec_case p ci pars pr brs env =
  let tb = p.vp_tb in
  let (u, o) = tb.tb_inst_of ci.ci_inst_i in
  let vs = map (fun c -> vthunk p view_depth c env) pars in
  let (params, inv) =
    match o with
    | Some m ->
      let k = sub (length vs) m in ((firstn k vs), (Some (skipn k vs)))
    | None -> (vs, None)
  in
  (((((({ ci_ind = (fst (tb.tb_ind_of ci.ci_ind_i)); ci_npar = ci.ci_npar_i;
  ci_relevance = ci.ci_rel_i }, u), params), inv), ci.ci_pnames),
  (vclos p (length ci.ci_pnames) pr env)),
  (map (fun br -> ((map fst (fst br)),
    (vclos p (length (fst br)) (snd br) env))) brs))

(** val spec_head : vprog -> vhd -> tvalue vhead **)

let spec_head p = function
| VSort (s, _) -> HSort s
| VProd (na, a, b) -> HProd (na, a, b)
| VLam fn ->
  (match fn with
   | Tclos (i, rho) ->
     (match i with
      | Ilam (na, a, _) -> HLambda (na, (vthunk p view_depth a rho), fn)
      | _ -> HLambda (anon, Tbot, fn))
   | _ -> HLambda (anon, Tbot, fn))
| VInd (i, u, _) -> HInd (i, u)
| VCtor r ->
  let (p0, u) = p.vp_tb.tb_ctor_of r in
  let (i, k) = p0 in HConstruct (i, k, u)
| VLevel (l, _) -> HLevel l
| VConst (c, u, _) -> HConst (c, u)
| VFix (mfix, rho, i) ->
  HFix
    ((map (fun d -> ((((fd_name d), (vthunk p view_depth (fd_type d) rho)),
       (fd_rarg d)), (vclos p (length mfix) (fd_body d) rho))) mfix),
    i)
| VCoFix (_, i, _) -> HCoFix ([], i)
| VCase (ci, pars, pr, sc, brs, env) ->
  let (p0, brs') = spec_case p ci pars pr brs env in
  let (p1, pred) = p0 in
  let (p2, pn) = p1 in
  let (p3, inv) = p2 in
  let (p4, params) = p3 in
  let (ci', u) = p4 in HCase (ci', u, params, inv, pn, pred, sc, brs')
| _ -> HCoFix ([], 0)

(** val spec_frame : vprog -> vfr -> tvalue vframe **)

let spec_frame p = function
| VFApp args -> FApp args
| VFCase (ci, pars, pr, brs, env) ->
  let (p0, brs') = spec_case p ci pars pr brs env in
  let (p1, pred) = p0 in
  let (p2, pn) = p1 in
  let (p3, inv) = p2 in
  let (p4, params) = p3 in
  let (ci', u) = p4 in FCase (ci', u, params, inv, pn, pred, brs')
| VFProj p0 -> FProj (p.vp_tb.tb_proj_of p0)
| VFFix fp -> FFix fp

(** val view : vprog -> tvalue -> tvalue vhead * tvalue vframe list **)

let view p v =
  let (h, k) = vview p v in
  (match h with
   | VProjCoFix (p0, sc) ->
     let (h', k') = vview p sc in
     ((spec_head p h'),
     (app (map (spec_frame p) k') ((FProj
       (p.vp_tb.tb_proj_of p0)) :: (map (spec_frame p) k))))
   | _ -> ((spec_head p h), (map (spec_frame p) k)))

(** val head : vprog -> tvalue -> tvalue **)

let head p v =
  head_value (fst (vview p v))

(** val vcofix_unfold : int -> vprog -> int -> tvalue -> tvalue option **)

let vcofix_unfold n p p0 sc =
  match force_val sc with
  | Taccu (t0, cargs) ->
    (match t0 with
     | TAid g ->
       if (fun (n : int) (m : int) -> n < m) g p.vp_ng
       then (match p.vp_tb.tb_atom_of g with
             | ACofix (meta, i) ->
               let m = length meta in
               let blk =
                 firstn (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) m) cargs
               in
               let rest =
                 skipn (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) m) cargs
               in
               (match nth_error cargs
                        ((+) (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) i)
                          (Stdlib.Int.succ 0)) with
                | Some body ->
                  let comps =
                    map (fun k ->
                      let g' = p.vp_tb.tb_atom (ACofix (meta, k)) in
                      if (fun (n : int) (m : int) -> n < m) g' p.vp_ng
                      then Some (Taccu ((TAid g'), blk))
                      else None) (seq 0 m)
                  in
                  if forallb (fun o ->
                       match o with
                       | Some _ -> true
                       | None -> false) comps
                  then let comps0 =
                         flat_map (fun o ->
                           match o with
                           | Some v -> v :: []
                           | None -> []) comps
                       in
                       let unfolded = vapply p n (vapply p n body comps0) rest
                       in
                       Some
                       (veval p n (Iproj (p0, (Irel 0))) (unfolded :: []))
                  else None
                | None -> None)
             | _ -> None)
       else None
     | _ -> None)
  | _ -> None

(** val cofix_step : int -> vprog -> tvalue -> tvalue option option **)

let cofix_step n p v =
  let (v0, k) = vview p v in
  (match v0 with
   | VProjCoFix (p0, sc) ->
     (match vcofix_unfold n p p0 sc with
      | Some h ->
        let w = vplug n p k h in if is_bot w then None else Some (Some w)
      | None -> Some None)
   | _ -> Some None)

(** val unfold1_with :
    (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
    tvalue option option **)

let unfold1_with step n p v =
  let w = force_val v in
  if is_bot w
  then None
  else (match step n p w with
        | Some w' -> if is_bot w' then None else Some (Some w')
        | None -> cofix_step n p w)

(** val splug :
    int -> vprog -> tvalue vframe list -> tvalue -> tvalue option **)

let rec splug n p k h =
  match k with
  | [] -> let w = force_val h in if is_bot w then None else Some w
  | v :: k0 ->
    (match v with
     | FApp args -> splug n p k0 (vapply p n h args)
     | FCase (_, _, _, _, _, _, _) -> None
     | FProj p0 ->
       splug n p k0
         (veval p n (Iproj ((p.vp_tb.tb_proj p0), (Irel 0))) (h :: []))
     | FFix fixapp ->
       (match fixapp with
        | Tpap (fn, pre, b) ->
          if b then splug n p k0 (vapply p n fn (app pre (h :: []))) else None
        | _ -> None))

module type VALUE_OPS =
 sig
  type prog

  type value

  val load :
    int -> E.global_declarations -> E.context -> T.term list -> (prog * value
    list) option

  val inject : prog -> int -> value list -> T.term -> value option

  val fresh : prog -> int -> value

  val whnf : int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option option

  val view : prog -> value -> value vhead * value vframe list

  val head : prog -> value -> value

  val plug : int -> prog -> value vframe list -> value -> value option

  val fast : prog -> value -> value -> bool

  val decode : prog -> int -> value -> T.term option
 end

module LazyValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (prog * value list) option **)

  let load n _UU03a3_ _UU0393_ goals =
    vload false n _UU03a3_ _UU0393_ goals

  (** val inject : prog -> int -> value list -> T.term -> value option **)

  let inject p d env t0 =
    vinject_at p view_depth d env t0

  (** val fresh : prog -> int -> value **)

  let fresh =
    vfresh

  (** val whnf : int -> prog -> value -> value option **)

  let whnf n p v =
    vwhnf false n p v

  (** val apply : int -> prog -> value -> value list -> value option **)

  let apply n p v args =
    let w = vapply p n v args in if is_bot w then None else Some w

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    unfold1_with vunfold1

  (** val view : prog -> value -> value vhead * value vframe list **)

  let view =
    view

  (** val head : prog -> value -> value **)

  let head =
    head

  (** val plug : int -> prog -> value vframe list -> value -> value option **)

  let plug =
    splug

  (** val fast : prog -> value -> value -> bool **)

  let fast _ v w =
    vfast_eq view_depth v w

  (** val decode : prog -> int -> value -> T.term option **)

  let decode =
    vdecode
 end

module EagerValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (prog * value list) option **)

  let load n _UU03a3_ _UU0393_ goals =
    vload true n _UU03a3_ _UU0393_ goals

  (** val inject :
      LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
      LazyValueOps.value option **)

  let inject =
    LazyValueOps.inject

  (** val fresh : LazyValueOps.prog -> int -> LazyValueOps.value **)

  let fresh =
    LazyValueOps.fresh

  (** val whnf :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option **)

  let whnf =
    LazyValueOps.whnf

  (** val apply :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      list -> LazyValueOps.value option **)

  let apply =
    LazyValueOps.apply

  (** val unfold1 :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option option **)

  let unfold1 =
    LazyValueOps.unfold1

  (** val view :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      vhead * LazyValueOps.value vframe list **)

  let view =
    LazyValueOps.view

  (** val head :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value **)

  let head =
    LazyValueOps.head

  (** val plug :
      int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
      LazyValueOps.value -> LazyValueOps.value option **)

  let plug =
    LazyValueOps.plug

  (** val fast :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool **)

  let fast =
    LazyValueOps.fast

  (** val decode :
      LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option **)

  let decode =
    LazyValueOps.decode
 end

module LazyOnValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (LazyValueOps.prog * LazyValueOps.value list) option **)

  let load =
    LazyValueOps.load

  (** val inject :
      LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
      LazyValueOps.value option **)

  let inject =
    LazyValueOps.inject

  (** val fresh : LazyValueOps.prog -> int -> LazyValueOps.value **)

  let fresh =
    LazyValueOps.fresh

  (** val whnf :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option **)

  let whnf =
    LazyValueOps.whnf

  (** val apply :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      list -> LazyValueOps.value option **)

  let apply =
    LazyValueOps.apply

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    unfold1_with vunfold_on

  (** val view :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      vhead * LazyValueOps.value vframe list **)

  let view =
    LazyValueOps.view

  (** val head :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value **)

  let head =
    LazyValueOps.head

  (** val plug :
      int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
      LazyValueOps.value -> LazyValueOps.value option **)

  let plug =
    LazyValueOps.plug

  (** val fast :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool **)

  let fast =
    LazyValueOps.fast

  (** val decode :
      LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option **)

  let decode =
    LazyValueOps.decode
 end

module LazyOffLoopValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (LazyValueOps.prog * LazyValueOps.value list) option **)

  let load =
    LazyValueOps.load

  (** val inject :
      LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
      LazyValueOps.value option **)

  let inject =
    LazyValueOps.inject

  (** val fresh : LazyValueOps.prog -> int -> LazyValueOps.value **)

  let fresh =
    LazyValueOps.fresh

  (** val whnf :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option **)

  let whnf =
    LazyValueOps.whnf

  (** val apply :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      list -> LazyValueOps.value option **)

  let apply =
    LazyValueOps.apply

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    unfold1_with vunfold_off_loop

  (** val view :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      vhead * LazyValueOps.value vframe list **)

  let view =
    LazyValueOps.view

  (** val head :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value **)

  let head =
    LazyValueOps.head

  (** val plug :
      int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
      LazyValueOps.value -> LazyValueOps.value option **)

  let plug =
    LazyValueOps.plug

  (** val fast :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool **)

  let fast =
    LazyValueOps.fast

  (** val decode :
      LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option **)

  let decode =
    LazyValueOps.decode
 end

module LazyOffZValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (LazyValueOps.prog * LazyValueOps.value list) option **)

  let load =
    LazyValueOps.load

  (** val inject :
      LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
      LazyValueOps.value option **)

  let inject =
    LazyValueOps.inject

  (** val fresh : LazyValueOps.prog -> int -> LazyValueOps.value **)

  let fresh =
    LazyValueOps.fresh

  (** val whnf :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option **)

  let whnf =
    LazyValueOps.whnf

  (** val apply :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      list -> LazyValueOps.value option **)

  let apply =
    LazyValueOps.apply

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    unfold1_with vunfold_offz

  (** val view :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      vhead * LazyValueOps.value vframe list **)

  let view =
    LazyValueOps.view

  (** val head :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value **)

  let head =
    LazyValueOps.head

  (** val plug :
      int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
      LazyValueOps.value -> LazyValueOps.value option **)

  let plug =
    LazyValueOps.plug

  (** val fast :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool **)

  let fast =
    LazyValueOps.fast

  (** val decode :
      LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option **)

  let decode =
    LazyValueOps.decode
 end

module LazyOnLoopValueOps =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (LazyValueOps.prog * LazyValueOps.value list) option **)

  let load =
    LazyValueOps.load

  (** val inject :
      LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
      LazyValueOps.value option **)

  let inject =
    LazyValueOps.inject

  (** val fresh : LazyValueOps.prog -> int -> LazyValueOps.value **)

  let fresh =
    LazyValueOps.fresh

  (** val whnf :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      option **)

  let whnf =
    LazyValueOps.whnf

  (** val apply :
      int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      list -> LazyValueOps.value option **)

  let apply =
    LazyValueOps.apply

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    unfold1_with vunfold_on_loop

  (** val view :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
      vhead * LazyValueOps.value vframe list **)

  let view =
    LazyValueOps.view

  (** val head :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value **)

  let head =
    LazyValueOps.head

  (** val plug :
      int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
      LazyValueOps.value -> LazyValueOps.value option **)

  let plug =
    LazyValueOps.plug

  (** val fast :
      LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool **)

  let fast =
    LazyValueOps.fast

  (** val decode :
      LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option **)

  let decode =
    LazyValueOps.decode
 end
