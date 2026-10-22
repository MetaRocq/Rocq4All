open ILLazyMachine
open LazyFront
open VGInstance

(** val vapply : int -> vprog -> tvalue -> tvalue list -> tvalue option **)

let vapply n p v vs =
  let w = apply (vF p) p.vp_P.lp_mr n (vlink (vF p) n p.vp_P) v vs in
  if is_bot w then None else Some w

(** val vfast : vprog -> tvalue -> tvalue -> bool **)

let vfast _ _ _ =
  false
