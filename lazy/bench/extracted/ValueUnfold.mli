open Datatypes
open GIdx
open IL
open ILLazyMachine
open ILMachine
open ILRed

val bget : gtab -> gidx -> tvalue

val unf :
  flags -> flags -> mreadings -> gtab -> int -> gtab -> tvalue -> tvalue
  option
