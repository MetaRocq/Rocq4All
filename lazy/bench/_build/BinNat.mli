open Datatypes
open PosDef

module N :
 sig
  val compare : int -> int -> comparison

  val to_nat : int -> int
 end
