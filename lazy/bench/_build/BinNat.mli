open Datatypes
open PosDef

module N :
 sig
  val sub : int -> int -> int

  val compare : int -> int -> comparison

  val to_nat : int -> int
 end
