open Datatypes
open OrderedType0
open Orders

module Backport_OT :
 functor (O:OrderedType) ->
 sig
  type t = O.t

  val eq_dec : t -> t -> bool

  val compare : O.t -> O.t -> O.t rocq_Compare
 end
