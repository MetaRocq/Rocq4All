open BasicAst
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open ListDef
open Nat0
open Universes0
open ValueEngine
open ValueSpec

val anon : aname

val nlams : int -> il -> il

val vclos : vprog -> int -> il -> tvalue list -> tvalue

val spec_case :
  vprog -> cinfo -> il list -> il -> ((aname * il option) list * il) list ->
  tvalue list -> ((((case_info * Instance.t) * tvalue list) * tvalue list
  option) * tvalue) * (aname list * tvalue) list

val spec_head : vprog -> vhd -> tvalue vhead

val spec_frame : vprog -> vfr -> tvalue vframe

val view : prog -> value -> value vhead * value vframe list

val load_eager :
  int -> E.global_declarations -> E.context -> T.term list -> (prog * value
  list) option
