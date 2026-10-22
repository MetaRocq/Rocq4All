open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open ValueCofix
open ValueInstance

val vthunkc : vprog -> il -> tvalue

val vstep : vprog -> tvalue -> tvalue option option

val vloop : int -> vprog -> tvalue -> tvalue option

val vwhnfc : int -> vprog -> tvalue -> tvalue option

val vunfold1c : int -> vprog -> tvalue -> tvalue option option
