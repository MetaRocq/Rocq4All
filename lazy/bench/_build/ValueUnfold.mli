open Datatypes
open IL
open ILLazyMachine
open ILMachine
open ILRed

val bget : gtab -> int -> tvalue

val unf :
  flags -> flags -> mreadings -> gtab -> int -> gtab -> tvalue -> tvalue
  option
