open ILLazyMachine
open LazyFront
open ValueInstance

val vapply : int -> vprog -> tvalue -> tvalue list -> tvalue option

val vfast : vprog -> tvalue -> tvalue -> bool
