open Datatypes
open OrderedType0
open Orders

module Backport_OT =
 functor (O:OrderedType) ->
 struct
  type t = O.t

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    O.eq_dec

  (** val compare : O.t -> O.t -> O.t rocq_Compare **)

  let compare x y =
    let c = rocq_CompSpec2Type x y (O.compare x y) in
    (match c with
     | CompEqT -> EQ
     | CompLtT -> LT
     | CompGtT -> GT)
 end
