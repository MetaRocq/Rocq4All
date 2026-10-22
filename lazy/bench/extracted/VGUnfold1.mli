open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open VGWhnf
open ValueUnfold

val vunf : int -> vprog -> tvalue -> tvalue option

val vul : int -> int -> vprog -> tvalue -> tvalue option

val vunfold1 : int -> vprog -> tvalue -> tvalue option option
