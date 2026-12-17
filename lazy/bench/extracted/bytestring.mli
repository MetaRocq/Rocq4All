open Byte
open Classes0
open Datatypes
open ReflectEq

module String :
 sig
  type t =
  | EmptyString
  | String of byte * t

  val append : t -> t -> t

  val eqb : t -> t -> bool

  val compare : t -> t -> comparison

  val concat : t -> t list -> t
 end

module StringOT :
 sig
  type t = String.t

  val compare : String.t -> String.t -> comparison

  val reflect_eq_string : t rocq_ReflectEq

  val eq_dec : t -> t -> bool
 end
