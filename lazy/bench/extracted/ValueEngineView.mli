open BasicAst
open Datatypes
open GIdx
open IL
open ILLazyMachine
open LazyFront
open List0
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
  tvalue list -> (((((case_info * Instance.t) * tvalue list) * tvalue list
  option) * aname list) * tvalue) * (aname list * tvalue) list

val spec_head : vprog -> vhd -> tvalue vhead

val spec_frame : vprog -> vfr -> tvalue vframe

val view : vprog -> tvalue -> tvalue vhead * tvalue vframe list

val head : vprog -> tvalue -> tvalue

val vcofix_unfold : int -> vprog -> gidx -> tvalue -> tvalue option

val cofix_step : int -> vprog -> tvalue -> tvalue option option

val unfold1_with :
  (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
  tvalue option option

val splug : int -> vprog -> tvalue vframe list -> tvalue -> tvalue option

module type VALUE_OPS =
 sig
  type prog

  type value

  val load :
    int -> E.global_declarations -> E.context -> T.term list -> (prog * value
    list) option

  val inject : prog -> int -> value list -> T.term -> value option

  val fresh : prog -> int -> value

  val whnf : int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option option

  val view : prog -> value -> value vhead * value vframe list

  val head : prog -> value -> value

  val plug : int -> prog -> value vframe list -> value -> value option

  val fast : prog -> value -> value -> bool

  val decode : prog -> int -> value -> T.term option
 end

module LazyValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list -> (prog * value
    list) option

  val inject : prog -> int -> value list -> T.term -> value option

  val fresh : prog -> int -> value

  val whnf : int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option option

  val view : prog -> value -> value vhead * value vframe list

  val head : prog -> value -> value

  val plug : int -> prog -> value vframe list -> value -> value option

  val fast : prog -> value -> value -> bool

  val decode : prog -> int -> value -> T.term option
 end

module EagerValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list -> (prog * value
    list) option

  val inject :
    LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
    LazyValueOps.value option

  val fresh : LazyValueOps.prog -> int -> LazyValueOps.value

  val whnf :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option

  val apply :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value list
    -> LazyValueOps.value option

  val unfold1 :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option option

  val view :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    vhead * LazyValueOps.value vframe list

  val head : LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value

  val plug :
    int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
    LazyValueOps.value -> LazyValueOps.value option

  val fast :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool

  val decode : LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option
 end

module LazyOnValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (LazyValueOps.prog * LazyValueOps.value list) option

  val inject :
    LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
    LazyValueOps.value option

  val fresh : LazyValueOps.prog -> int -> LazyValueOps.value

  val whnf :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option

  val apply :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value list
    -> LazyValueOps.value option

  val unfold1 : int -> prog -> value -> value option option

  val view :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    vhead * LazyValueOps.value vframe list

  val head : LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value

  val plug :
    int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
    LazyValueOps.value -> LazyValueOps.value option

  val fast :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool

  val decode : LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option
 end

module LazyOffLoopValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (LazyValueOps.prog * LazyValueOps.value list) option

  val inject :
    LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
    LazyValueOps.value option

  val fresh : LazyValueOps.prog -> int -> LazyValueOps.value

  val whnf :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option

  val apply :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value list
    -> LazyValueOps.value option

  val unfold1 : int -> prog -> value -> value option option

  val view :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    vhead * LazyValueOps.value vframe list

  val head : LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value

  val plug :
    int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
    LazyValueOps.value -> LazyValueOps.value option

  val fast :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool

  val decode : LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option
 end

module LazyOffZValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (LazyValueOps.prog * LazyValueOps.value list) option

  val inject :
    LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
    LazyValueOps.value option

  val fresh : LazyValueOps.prog -> int -> LazyValueOps.value

  val whnf :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option

  val apply :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value list
    -> LazyValueOps.value option

  val unfold1 : int -> prog -> value -> value option option

  val view :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    vhead * LazyValueOps.value vframe list

  val head : LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value

  val plug :
    int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
    LazyValueOps.value -> LazyValueOps.value option

  val fast :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool

  val decode : LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option
 end

module LazyOnLoopValueOps :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (LazyValueOps.prog * LazyValueOps.value list) option

  val inject :
    LazyValueOps.prog -> int -> LazyValueOps.value list -> T.term ->
    LazyValueOps.value option

  val fresh : LazyValueOps.prog -> int -> LazyValueOps.value

  val whnf :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    option

  val apply :
    int -> LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value list
    -> LazyValueOps.value option

  val unfold1 : int -> prog -> value -> value option option

  val view :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value
    vhead * LazyValueOps.value vframe list

  val head : LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value

  val plug :
    int -> LazyValueOps.prog -> LazyValueOps.value vframe list ->
    LazyValueOps.value -> LazyValueOps.value option

  val fast :
    LazyValueOps.prog -> LazyValueOps.value -> LazyValueOps.value -> bool

  val decode : LazyValueOps.prog -> int -> LazyValueOps.value -> T.term option
 end
