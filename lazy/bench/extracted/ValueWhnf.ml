open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open ValueCofix
open ValueInstance

(** val vthunkc : vprog -> il -> tvalue **)

let vthunkc p c =
  vthunk p.vp_fuel p.vp_P c

(** val vstep : vprog -> tvalue -> tvalue option option **)

let vstep p w =
  match trbw w with
  | Some x ->
    (match credex p.vp_P.lp_tb p.vp_P.lp_ng x with
     | Some x' ->
       let w' = force_val (vthunkc p x') in
       if is_bot w' then None else Some (Some w')
     | None -> Some None)
  | None -> Some None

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

(** val vunfold1c : int -> vprog -> tvalue -> tvalue option option **)

let vunfold1c _ _ _ =
  Some None
