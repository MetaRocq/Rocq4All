open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open VGWhnf
open ValueUnfold

(** val vunfold1 : int -> vprog -> tvalue -> tvalue option option **)

let vunfold1 n p v =
  match unf p.vp_P.lp_F (vF p) p.vp_P.lp_mr p.vp_P.lp_gcode n
          (vlink (vF p) n p.vp_P) v with
  | Some w ->
    if is_bot w
    then None
    else (match vwhnfc n p w with
          | Some w' ->
            (match trbw w' with
             | Some _ -> Some (Some w')
             | None -> None)
          | None -> None)
  | None -> Some None
