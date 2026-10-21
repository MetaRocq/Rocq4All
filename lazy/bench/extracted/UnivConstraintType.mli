open Classes0
open Datatypes

module ConstraintType :
 sig
  type t_ =
  | Le
  | Eq

  val t__rec : 'a1 -> 'a1 -> t_ -> 'a1

  val t__eqdec : t_ -> t_ -> t_ dec_eq

  val t__EqDec : t_ rocq_EqDec

  type t = t_

  val compare : t -> t -> comparison
 end
