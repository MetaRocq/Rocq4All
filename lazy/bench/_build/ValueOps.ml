open ILLazyMachine
open LazyFront
open ValueInstance

(** val vapply : int -> vprog -> tvalue -> tvalue list -> tvalue option **)

let vapply n p v vs =
  let w = apply p.vp_P.lp_F p.vp_P.lp_mr n (vlink n p.vp_P) v vs in
  if is_bot w then None else Some w

(** val vfast : vprog -> tvalue -> tvalue -> bool **)

let vfast _ _ _ =
  false
