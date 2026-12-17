open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open VGInstance
open ValueCofix
open ValueWhnf

val vthunkc : vprog -> il -> tvalue

val vstep_rb : vprog -> tvalue -> tvalue option option

val vstep : vprog -> tvalue -> tvalue option option

val vloop : int -> vprog -> tvalue -> tvalue option

val vwhnfc : int -> vprog -> tvalue -> tvalue option
