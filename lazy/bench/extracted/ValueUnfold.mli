open Datatypes
open IL
open ILLazyMachine
open ILMachine
open ILRed

val unf :
  flags -> flags -> mreadings -> (int -> il) -> int -> gtab -> tvalue ->
  tvalue option
