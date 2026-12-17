open Classes0
open Datatypes

module ConstraintType =
 struct
  type t_ =
  | Le
  | Eq

  (** val t__rec : 'a1 -> 'a1 -> t_ -> 'a1 **)

  let t__rec le eq = function
  | Le -> le
  | Eq -> eq

  (** val t__eqdec : t_ -> t_ -> t_ dec_eq **)

  let t__eqdec x y =
    match x with
    | Le -> (match y with
             | Le -> true
             | Eq -> false)
    | Eq -> (match y with
             | Le -> false
             | Eq -> true)

  (** val t__EqDec : t_ rocq_EqDec **)

  let t__EqDec =
    t__eqdec

  type t = t_

  (** val compare : t -> t -> comparison **)

  let compare x y =
    match x with
    | Le -> (match y with
             | Le -> Datatypes.Eq
             | Eq -> Lt)
    | Eq -> (match y with
             | Le -> Gt
             | Eq -> Datatypes.Eq)
 end
