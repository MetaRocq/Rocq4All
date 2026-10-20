open Ast0
open BasicAst
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open Nat0
open Reflect
open TemplateBasicAst
open TemplateConversion
open Universes0
open ValueEngine
open ValueEngineView
open ValueSpec
open Monad_utils

module type VALUE_OPS =
 sig
  type prog

  type value

  val load :
    int -> Env.global_declarations -> Env.context -> term list ->
    (prog * value list) option

  val inject : prog -> int -> value list -> term -> value option

  val fresh : prog -> int -> value

  val whnf : bool -> int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option

  val view : prog -> value -> value vhead * value vframe list
 end

module Block :
 functor (L:VALUE_OPS) ->
 sig
  val vflex : L.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type : L.value list -> int -> L.value option

  val vprojs :
    L.prog -> int -> inductive -> int -> int -> L.value -> L.value list option

  val vsplit_args : L.value vframe list -> L.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> bool -> L.value -> L.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> Sort.t -> L.value -> L.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value list -> Env.context -> L.value list -> L.value list -> bool
    option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> (L.value vhead * L.value vframe list) -> (L.value vhead * L.value
    vframe list) -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> (L.value vhead * L.value vframe list) -> (L.value vhead * L.value
    vframe list) -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> (L.value vhead * L.value vframe list) -> (L.value vhead * L.value
    vframe list) -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> L.value vframe list -> L.value vframe list ->
    bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> L.value list -> L.value list ->
    (L.value * L.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module LazyOps :
 sig
  type prog = ValueEngine.prog

  type value = ValueEngine.value

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (ValueEngine.prog * ValueEngine.value list) option

  val inject :
    ValueEngine.prog -> int -> ValueEngine.value list -> T.term ->
    ValueEngine.value option

  val fresh : ValueEngine.prog -> int -> ValueEngine.value

  val whnf :
    bool -> int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
    option

  val apply :
    int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value list ->
    ValueEngine.value option

  val unfold1 :
    int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value option

  val view :
    ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
    vhead * ValueEngine.value vframe list
 end

module EagerOps :
 sig
  type prog = ValueEngine.prog

  type value = ValueEngine.value

  val load :
    int -> E.global_declarations -> E.context -> T.term list ->
    (ValueEngine.prog * ValueEngine.value list) option

  val inject :
    ValueEngine.prog -> int -> ValueEngine.value list -> T.term ->
    ValueEngine.value option

  val fresh : ValueEngine.prog -> int -> ValueEngine.value

  val whnf :
    bool -> int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
    option

  val apply :
    int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value list ->
    ValueEngine.value option

  val unfold1 :
    int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value option

  val view :
    ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
    vhead * ValueEngine.value vframe list
 end

module BL :
 sig
  val vflex : LazyOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type : LazyOps.value list -> int -> LazyOps.value option

  val vprojs :
    LazyOps.prog -> int -> inductive -> int -> int -> LazyOps.value ->
    LazyOps.value list option

  val vsplit_args : LazyOps.value vframe list -> LazyOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> bool -> LazyOps.value -> LazyOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> Sort.t -> LazyOps.value ->
    LazyOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> LazyOps.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value list -> Env.context -> LazyOps.value
    list -> LazyOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> LazyOps.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> LazyOps.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> (LazyOps.value vhead * LazyOps.value vframe list)
    -> (LazyOps.value vhead * LazyOps.value vframe list) -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> (LazyOps.value vhead * LazyOps.value vframe list)
    -> (LazyOps.value vhead * LazyOps.value vframe list) -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> (LazyOps.value vhead * LazyOps.value vframe list)
    -> (LazyOps.value vhead * LazyOps.value vframe list) -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> LazyOps.value -> LazyOps.value
    vframe list -> LazyOps.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOps.prog -> int ->
    LazyOps.value list -> LazyOps.value -> LazyOps.value -> LazyOps.value
    list -> LazyOps.value list -> (LazyOps.value * LazyOps.value) option
    option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module BE :
 sig
  val vflex : EagerOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type : EagerOps.value list -> int -> EagerOps.value option

  val vprojs :
    EagerOps.prog -> int -> inductive -> int -> int -> EagerOps.value ->
    EagerOps.value list option

  val vsplit_args : EagerOps.value vframe list -> EagerOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> bool -> EagerOps.value -> EagerOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> Sort.t -> EagerOps.value ->
    EagerOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> EagerOps.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value list -> Env.context ->
    EagerOps.value list -> EagerOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> EagerOps.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> EagerOps.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> (EagerOps.value vhead * EagerOps.value vframe
    list) -> (EagerOps.value vhead * EagerOps.value vframe list) -> bool
    option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> (EagerOps.value vhead * EagerOps.value vframe
    list) -> (EagerOps.value vhead * EagerOps.value vframe list) -> bool
    option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> (EagerOps.value vhead * EagerOps.value vframe
    list) -> (EagerOps.value vhead * EagerOps.value vframe list) -> bool
    option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> EagerOps.value -> EagerOps.value
    vframe list -> EagerOps.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerOps.prog -> int ->
    EagerOps.value list -> EagerOps.value -> EagerOps.value -> EagerOps.value
    list -> EagerOps.value list -> (EagerOps.value * EagerOps.value) option
    option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

val v4_kernel_oracle : (kername, int) sum -> (kername, int) sum -> bool
