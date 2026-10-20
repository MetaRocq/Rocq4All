open BasicAst
open Datatypes
open IL
open ILLazyMachine
open LazyFront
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
    -> tvalue list -> ((((case_info * Instance.t) * tvalue list) * tvalue
    list option) * tvalue) * (aname list * tvalue) list **)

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
  ((((({ ci_ind = (fst (tb.tb_ind_of ci.ci_ind_i)); ci_npar = ci.ci_npar_i;
  ci_relevance = ci.ci_rel_i }, u), params), inv),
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
  let (p2, inv) = p1 in
  let (p3, params) = p2 in
  let (ci', u) = p3 in HCase (ci', u, params, inv, pred, sc, brs')
| VProjCoFix (p0, sc) -> HProjCoFix ((p.vp_tb.tb_proj_of p0), sc)
| VOther -> HCoFix ([], 0)

(** val spec_frame : vprog -> vfr -> tvalue vframe **)

let spec_frame p = function
| VFApp args -> FApp args
| VFCase (ci, pars, pr, brs, env) ->
  let (p0, brs') = spec_case p ci pars pr brs env in
  let (p1, pred) = p0 in
  let (p2, inv) = p1 in
  let (p3, params) = p2 in
  let (ci', u) = p3 in FCase (ci', u, params, inv, pred, brs')
| VFProj p0 -> FProj (p.vp_tb.tb_proj_of p0)
| VFFix fp -> FFix fp

(** val view : prog -> value -> value vhead * value vframe list **)

let view p v =
  let (h, k) = vview p v in ((spec_head p h), (map (spec_frame p) k))

(** val load_eager :
    int -> E.global_declarations -> E.context -> T.term list -> (prog * value
    list) option **)

let load_eager n _UU03a3_ _UU0393_ goals =
  vload true n _UU03a3_ _UU0393_ goals
