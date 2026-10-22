open BasicAst
open Datatypes
open IL
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback
open List0
open ListDef
open Nat0
open Universes0
open ValueInstance
open ValueSpec

(** val vanon : aname **)

let vanon =
  { binder_name = Rocq_nAnon; binder_relevance = Relevant }

(** val lams : int -> il -> il **)

let rec lams k b =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> b)
    (fun k0 -> Ilam (vanon, (Ictor 0), (lams k0 b)))
    k

(** val vsusp : vprog -> il -> tvalue list -> tvalue **)

let vsusp p c env =
  Tthunk (((None, c), env),
    ((fun f -> lazy (f ())) (fun _ ->
      whnf p.vp_P.lp_F p.vp_P.lp_mr p.vp_fuel (vlink p.vp_fuel p.vp_P) c env)))

(** val vclos : vprog -> int -> il -> tvalue list -> tvalue **)

let vclos p k c env =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> vsusp p c env)
    (fun _ -> Tclos ((lams k (Iforce c)), env))
    k

(** val cons_app : tvalue list -> tvalue vframe list -> tvalue vframe list **)

let cons_app args k =
  match args with
  | [] -> k
  | _ :: _ -> (FApp args) :: k

(** val cofix_split :
    (aname * int) list -> tvalue list -> (((aname * tvalue) * int) * tvalue)
    list * tvalue list **)

let rec cofix_split meta args =
  match meta with
  | [] -> ([], args)
  | p :: meta' ->
    let (na, ra) = p in
    (match args with
     | [] -> ([], args)
     | ty :: l ->
       (match l with
        | [] -> ([], args)
        | body :: args' ->
          let (ds, rest) = cofix_split meta' args' in
          (((((na, ty), ra), body) :: ds), rest)))

(** val vdummy : tvalue vhead **)

let vdummy =
  HSort Sort.type0

(** val cofix_body : vprog -> int -> tvalue -> tvalue **)

let cofix_body p k b =
  match trbw b with
  | Some u -> vclos p k (drop_lams k u) []
  | None -> Tbot

(** val cofix_bodies :
    vprog -> int -> (((aname * tvalue) * int) * tvalue) list ->
    (((aname * tvalue) * int) * tvalue) list **)

let cofix_bodies p k ds =
  map (fun pat -> let (y, b) = pat in (y, (cofix_body p k b))) ds

(** val atom_view :
    vprog -> int -> tvalue list -> tvalue vframe list -> tvalue
    vhead * tvalue vframe list **)

let atom_view p g args acc =
  if (fun (n : int) (m : int) -> n <= m) p.vp_P.lp_ng g
  then ((HLevel ((+) (length p.vp_ctx) (sub g p.vp_P.lp_ng))),
         (cons_app args acc))
  else (match p.vp_P.lp_tb.tb_atom_of g with
        | AHyp j ->
          ((HLevel (sub (sub (length p.vp_ctx) (Stdlib.Int.succ 0)) j)),
            (cons_app args acc))
        | ASort s -> ((HSort s), (cons_app args acc))
        | AConst (c, u) -> ((HConst (c, u)), (cons_app args acc))
        | AInd (i, u) -> ((HInd (i, u)), (cons_app args acc))
        | ACofix (meta, i) ->
          let (ds, rest) = cofix_split meta args in
          ((HCoFix ((cofix_bodies p (length meta) ds), i)),
          (cons_app rest acc))
        | AHole -> (vdummy, acc))

(** val fix_vals :
    vprog -> (((aname * il) * int) * il) list -> tvalue list ->
    (((aname * tvalue) * int) * tvalue) list **)

let fix_vals p mfix rho =
  map (fun pat ->
    let (y, b) = pat in
    let (y0, ra) = y in
    let (na, ty) = y0 in
    (((na, (vsusp p ty rho)), ra), (vclos p (length mfix) b rho))) mfix

(** val case_info_of : vprog -> cinfo -> case_info **)

let case_info_of p ci =
  { ci_ind = (fst (p.vp_P.lp_tb.tb_ind_of ci.ci_ind_i)); ci_npar =
    ci.ci_npar_i; ci_relevance = ci.ci_rel_i }

(** val split_pars :
    int option -> tvalue list -> tvalue list * tvalue list option **)

let split_pars o vals =
  match o with
  | Some m ->
    let n = sub (length vals) m in ((firstn n vals), (Some (skipn n vals)))
  | None -> (vals, None)

(** val case_pred :
    vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list
    -> tvalue list -> tvalue **)

let case_pred p ci pars pr brs rho =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> vsusp p pr rho)
    (fun k -> Tclos ((Ilam (vanon, (Icase (ci, pars, pr, (Ictor 0), brs)),
    (lams k pr))), rho))
    (length ci.ci_pnames)

(** val case_frame :
    vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list
    -> tvalue list -> tvalue vframe **)

let case_frame p ci pars pr brs rho =
  let (u, o) = p.vp_P.lp_tb.tb_inst_of ci.ci_inst_i in
  let (pv, pinv) = split_pars o (map (fun p0 -> vsusp p p0 rho) pars) in
  FCase ((case_info_of p ci), u, pv, pinv, ci.ci_pnames,
  (case_pred p ci pars pr brs rho),
  (map (fun br -> ((map fst (fst br)),
    (vclos p (length (fst br)) (snd br) rho))) brs))

(** val case_head :
    vprog -> cinfo -> il list -> il -> tvalue -> ((aname * il option)
    list * il) list -> tvalue list -> tvalue vhead **)

let case_head p ci pars pr sc brs rho =
  match case_frame p ci pars pr brs rho with
  | FCase (ci', u, pv, pinv, pn, pred, bv) ->
    HCase (ci', u, pv, pinv, pn, pred, sc, bv)
  | _ -> vdummy

(** val frozen : vprog -> cinfo -> bool **)

let frozen p ci =
  snd (p.vp_P.lp_tb.tb_ind_of ci.ci_ind_i)

(** val pap_dom : vprog -> tvalue -> tvalue **)

let pap_dom p v =
  match trbw v with
  | Some i -> (match i with
               | Ilam (_, a, _) -> vsusp p a []
               | _ -> Tbot)
  | None -> Tbot

(** val vspine :
    vprog -> tvalue -> tvalue vframe list -> tvalue vhead * tvalue vframe list **)

let rec vspine p v acc =
  match v with
  | Tclos (t, rho) ->
    (match t with
     | Ilam (na, a, _) -> ((HLambda (na, (vsusp p a rho), v)), acc)
     | _ -> (vdummy, acc))
  | Tpap (f, args, skip) ->
    (match f with
     | Tclos (t, _) ->
       if skip
       then (vdummy, acc)
       else (match drop_lams (length args) t with
             | Ilam (na, _, _) -> ((HLambda (na, (pap_dom p v), v)), acc)
             | _ -> (vdummy, acc))
     | Tfix (mfix, rho, i) ->
       if skip
       then (match nth_error mfix i with
             | Some d ->
               (match drop_lams (length args) (fd_body d) with
                | Ilam (na, _, _) -> ((HLambda (na, (pap_dom p v), v)), acc)
                | _ -> (vdummy, acc))
             | None -> (vdummy, acc))
       else ((HFix ((fix_vals p mfix rho), i)), (cons_app args acc))
     | _ -> (vdummy, acc))
  | Tfix (mfix, rho, i) -> ((HFix ((fix_vals p mfix rho), i)), acc)
  | Tblock (r, np, bt, prho, fs) ->
    let (p0, u) = p.vp_P.lp_tb.tb_ctor_of r in
    let (i, k) = p0 in
    ((HConstruct (i, k, u)),
    (cons_app (app (map (fun p1 -> vsusp p p1 prho) (tblock_pars np bt)) fs)
      acc))
  | Tprod (na, vA, vB) -> ((HProd (na, vA, vB)), acc)
  | Taccu (a, args) ->
    (match a with
     | TAid g -> atom_view p g args acc
     | TActor r ->
       let (p0, u) = p.vp_P.lp_tb.tb_ctor_of r in
       let (i, k) = p0 in ((HConstruct (i, k, u)), (cons_app args acc))
     | TAclos w -> vspine p w (cons_app args acc)
     | TAlet (_, _, _, _, _) -> (vdummy, acc)
     | TAfix (r, fp) ->
       (match fp with
        | Tpap (t, pre, b) ->
          (match t with
           | Tfix (mfix, rho, i) ->
             if b
             then if fix_rel_ok mfix i
                  then vspine p r ((FFix (Tpap ((Tfix (mfix, rho, i)), pre,
                         false))) :: (cons_app args acc))
                  else ((HFix ((fix_vals p mfix rho), i)),
                         (cons_app (app pre (r :: args)) acc))
             else vspine p r ((FFix fp) :: (cons_app args acc))
           | _ -> vspine p r ((FFix fp) :: (cons_app args acc)))
        | _ -> vspine p r ((FFix fp) :: (cons_app args acc)))
     | TAproj (p0, w) ->
       vspine p w ((FProj
         (p.vp_P.lp_tb.tb_proj_of p0)) :: (cons_app args acc))
     | TAswitch (ci, pars, pr, w, brs, rho) ->
       if frozen p ci
       then ((case_head p ci pars pr w brs rho), (cons_app args acc))
       else vspine p w
              ((case_frame p ci pars pr brs rho) :: (cons_app args acc))
     | TAapp w -> vspine p w (cons_app args acc))
  | _ -> (vdummy, acc)

(** val vview : vprog -> tvalue -> tvalue vhead * tvalue vframe list **)

let vview p v =
  vspine p v []
