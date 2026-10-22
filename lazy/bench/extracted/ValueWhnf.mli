open BasicAst
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open List0
open ValueCofix
open ValueInstance

val vatom_cofix : tables -> int -> int -> bool

val vhead_cofix : tables -> int -> tvalue -> bool

val vrarg_at : (((aname * il) * int) * il) list -> int -> int -> bool

val vcofix_possible : tables -> int -> tvalue -> bool

val vthunkc : vprog -> il -> tvalue

val vstep_rb : vprog -> tvalue -> tvalue option option

val vstep : vprog -> tvalue -> tvalue option option

val vloop : int -> vprog -> tvalue -> tvalue option

val vwhnfc : int -> vprog -> tvalue -> tvalue option

val vunfold1c : int -> vprog -> tvalue -> tvalue option option
