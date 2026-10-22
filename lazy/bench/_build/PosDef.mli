open Datatypes

module Pos :
 sig
  val add_carry : int -> int -> int

  val pred_double : int -> int

  type mask =
  | IsNul
  | IsPos of int
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : int -> mask

  val sub_mask : int -> int -> mask

  val sub_mask_carry : int -> int -> mask

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1

  val to_nat : int -> int
 end
