open BasicAst
open Datatypes
open GIdx
open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open List0
open ValueCofix
open ValueInstance

val vatom_cofix : tables -> gidx -> gidx -> bool

val vhead_cofix : tables -> gidx -> tvalue -> bool

val vrarg_at : (((aname * il) * int) * il) list -> int -> int -> bool

val vcofix_possible : tables -> gidx -> tvalue -> bool

val vthunkc : vprog -> il -> tvalue

val vstep_rb : vprog -> tvalue -> tvalue option option

val vstep : vprog -> tvalue -> tvalue option option

val vloop : int -> vprog -> tvalue -> tvalue option

val vwhnfc : int -> vprog -> tvalue -> tvalue option

val vunfold1c : int -> vprog -> tvalue -> tvalue option option
