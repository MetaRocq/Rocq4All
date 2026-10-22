open Ast0
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback

val nodelta : flags -> flags

val vdecode : (int -> tables) -> int -> tvalue -> term option

val vwhnf : bool -> int -> tvalue -> tvalue option
