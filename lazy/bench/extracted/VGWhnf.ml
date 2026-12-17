open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open ValueCofix
open ValueWhnf

(** val vthunkc : vprog -> il -> tvalue **)

let vthunkc =
  vsthunk

(** val vstep_rb : vprog -> tvalue -> tvalue option option **)

let vstep_rb p w =
  match trbw w with
  | Some x ->
    (match credex p.vp_P.lp_tb p.vp_P.lp_ngi x with
     | Some x' ->
       let w' = force_val (vthunkc p x') in
       if is_bot w' then None else Some (Some w')
     | None -> Some None)
  | None -> Some None

(** val vstep : vprog -> tvalue -> tvalue option option **)

let vstep p w =
  if vcofix_possible p.vp_P.lp_tb p.vp_P.lp_ngi w
  then vstep_rb p w
  else Some None

(** val vloop : int -> vprog -> tvalue -> tvalue option **)

let rec vloop k p w =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun k0 ->
    match vstep p w with
    | Some o -> (match o with
                 | Some w' -> vloop k0 p w'
                 | None -> Some w)
    | None -> None)
    k

(** val vwhnfc : int -> vprog -> tvalue -> tvalue option **)

let vwhnfc n p v =
  match vwhnf' n p v with
  | Some w -> vloop (Stdlib.Int.succ n) p w
  | None -> None
