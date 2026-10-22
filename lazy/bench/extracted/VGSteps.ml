open BasicAst
open Datatypes
open IL
open ILDecode
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback
open ListDef
open Nat0
open VGInstance
open VGView
open ValueSpec

(** val case_code :
    tvalue -> ((((cinfo * il list) * il) * ((aname * il option) list * il)
    list) * tvalue list) option **)

let case_code = function
| Tclos (i, rho) ->
  (match i with
   | Ilam (_, i0, _) ->
     (match i0 with
      | Icase (ci, pars, pr, _, brs) -> Some ((((ci, pars), pr), brs), rho)
      | _ -> None)
   | _ -> None)
| _ -> None

(** val plug_frame : int -> vprog -> tvalue vframe -> tvalue -> tvalue **)

let plug_frame n p fr h =
  match fr with
  | FApp args -> apply (vF p) p.vp_P.lp_mr n (vlink (vF p) n p.vp_P) h args
  | FCase (_, _, _, _, _, pred, _) ->
    (match case_code pred with
     | Some p0 ->
       let (p1, rho) = p0 in
       let (p2, brs) = p1 in
       let (p3, pr) = p2 in
       let (ci, pars) = p3 in
       (match trbws rho with
        | Some es ->
          whnf (vF p) p.vp_P.lp_mr n (vlink (vF p) n p.vp_P)
            (dsubst es 0 (Icase (ci, pars, pr, (Irel (length rho)), brs)))
            (h :: [])
        | None -> Tbot)
     | None -> Tbot)
  | FProj p0 ->
    whnf (vF p) p.vp_P.lp_mr n (vlink (vF p) n p.vp_P) (Iproj
      ((p.vp_P.lp_tb.tb_proj p0), (Irel 0))) (h :: [])
  | FFix fp ->
    apply (vF p) p.vp_P.lp_mr n (vlink (vF p) n p.vp_P) fp (h :: [])

(** val vplug :
    int -> vprog -> tvalue vframe list -> tvalue -> tvalue option **)

let rec vplug n p k h =
  match k with
  | [] -> Some h
  | fr :: k0 ->
    let w = plug_frame n p fr h in if is_bot w then None else vplug n p k0 w

(** val vhead_val : vprog -> tvalue -> tvalue **)

let rec vhead_val p v = match v with
| Tpap (t, _, b) ->
  (match t with
   | Tfix (mfix, rho, i) -> if b then v else Tfix (mfix, rho, i)
   | _ -> v)
| Taccu (a, args) ->
  (match a with
   | TAid g ->
     if (fun (n : int) (m : int) -> n <= m) p.vp_P.lp_ng g
     then Taccu ((TAid g), [])
     else (match p.vp_P.lp_tb.tb_atom_of g with
           | ACofix (meta, _) ->
             let (_, rest) = cofix_split meta args in
             Taccu ((TAid g), (firstn (sub (length args) (length rest)) args))
           | _ -> Taccu ((TAid g), []))
   | TActor r -> Taccu ((TActor r), [])
   | TAclos w -> vhead_val p w
   | TAlet (_, _, _, _, _) -> v
   | TAfix (r, fp) ->
     (match fp with
      | Tpap (t, _, b) ->
        (match t with
         | Tfix (mfix, rho, i) ->
           if b
           then if fix_rel_ok mfix i
                then vhead_val p r
                else Tfix (mfix, rho, i)
           else vhead_val p r
         | _ -> vhead_val p r)
      | _ -> vhead_val p r)
   | TAproj (_, w) -> vhead_val p w
   | TAswitch (ci, pars, pr, w, brs, rho) ->
     if frozen p ci
     then Taccu ((TAswitch (ci, pars, pr, w, brs, rho)), [])
     else vhead_val p w
   | TAapp w -> vhead_val p w)
| _ -> v
