open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open VGWhnf
open ValueUnfold

(** val vunf : int -> vprog -> tvalue -> tvalue option **)

let vunf n p v =
  unf p.vp_P.lp_F p.vp_P.lp_F p.vp_P.lp_mr p.vp_Gon n p.vp_Gon v

(** val vul : int -> int -> vprog -> tvalue -> tvalue option **)

let rec vul k n p v =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun k0 ->
    match vunf n p v with
    | Some w -> if is_bot w then None else vul k0 n p w
    | None ->
      (match vwhnfc n p v with
       | Some w' ->
         (match vunf n p w' with
          | Some w2 -> if is_bot w2 then None else vul k0 n p w2
          | None -> (match trbw w' with
                     | Some _ -> Some w'
                     | None -> None))
       | None -> None))
    k

(** val vunfold1 : int -> vprog -> tvalue -> tvalue option option **)

let vunfold1 n p v =
  match vunf n p v with
  | Some w ->
    if is_bot w
    then None
    else (match vul n n p w with
          | Some w' -> Some (Some w')
          | None -> None)
  | None -> Some None
