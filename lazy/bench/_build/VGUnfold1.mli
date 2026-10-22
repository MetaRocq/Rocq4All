open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open VGWhnf
open ValueUnfold

val vunfold1 : int -> vprog -> tvalue -> tvalue option option
