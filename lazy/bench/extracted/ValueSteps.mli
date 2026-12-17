open BasicAst
open Datatypes
open GIdx
open IL
open ILDecode
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback
open ListDef
open Nat0
open ValueInstance
open ValueSpec
open ValueView

val case_code :
  tvalue -> ((((cinfo * il list) * il) * ((aname * il option) list * il)
  list) * tvalue list) option

val plug_frame : int -> vprog -> tvalue vframe -> tvalue -> tvalue

val vplug : int -> vprog -> tvalue vframe list -> tvalue -> tvalue option

val vhead_val : vprog -> tvalue -> tvalue
