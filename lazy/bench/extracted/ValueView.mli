open BasicAst
open Datatypes
open GIdx
open IL
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback
open List0
open ListDef
open Nat0
open Universes0
open ValueInstance
open ValueSpec

val vanon : aname

val lams : int -> il -> il

val vsusp : vprog -> il -> tvalue list -> tvalue

val vclos : vprog -> int -> il -> tvalue list -> tvalue

val cons_app : tvalue list -> tvalue vframe list -> tvalue vframe list

val cofix_split :
  (aname * int) list -> tvalue list -> (((aname * tvalue) * int) * tvalue)
  list * tvalue list

val vdummy : tvalue vhead

val cofix_body : vprog -> int -> tvalue -> tvalue

val cofix_bodies :
  vprog -> int -> (((aname * tvalue) * int) * tvalue) list ->
  (((aname * tvalue) * int) * tvalue) list

val atom_view :
  vprog -> gidx -> tvalue list -> tvalue vframe list -> tvalue vhead * tvalue
  vframe list

val fix_vals :
  vprog -> (((aname * il) * int) * il) list -> tvalue list ->
  (((aname * tvalue) * int) * tvalue) list

val case_info_of : vprog -> cinfo -> case_info

val split_pars : int option -> tvalue list -> tvalue list * tvalue list option

val case_pred :
  vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list ->
  tvalue list -> tvalue

val case_frame :
  vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list ->
  tvalue list -> tvalue vframe

val case_head :
  vprog -> cinfo -> il list -> il -> tvalue -> ((aname * il option)
  list * il) list -> tvalue list -> tvalue vhead

val frozen : vprog -> cinfo -> bool

val pap_dom : vprog -> tvalue -> tvalue

val vspine :
  vprog -> tvalue -> tvalue vframe list -> tvalue vhead * tvalue vframe list

val vview : vprog -> tvalue -> tvalue vhead * tvalue vframe list
