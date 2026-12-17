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

module Block :
 functor (L:ValueEngineView.VALUE_OPS) ->
 sig
  val vflex : L.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type : L.value list -> int -> L.value option

  val vprojs :
    L.prog -> int -> inductive -> int -> int -> L.value -> L.value list option

  val vnorm : L.value vframe list -> L.value vframe list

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
    -> L.value -> L.value -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> L.value -> L.value -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value list
    -> (((aname * L.value) * int) * L.value) list ->
    (((aname * L.value) * int) * L.value) list -> bool option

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

module VL :
 sig
  val vflex : LazyValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type : LazyValueOps.value list -> int -> LazyValueOps.value option

  val vprojs :
    LazyValueOps.prog -> int -> inductive -> int -> int -> LazyValueOps.value
    -> LazyValueOps.value list option

  val vnorm : LazyValueOps.value vframe list -> LazyValueOps.value vframe list

  val vsplit_args :
    LazyValueOps.value vframe list -> LazyValueOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> bool -> LazyValueOps.value ->
    LazyValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> Sort.t ->
    LazyValueOps.value -> LazyValueOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value list -> Env.context ->
    LazyValueOps.value list -> LazyValueOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list ->
    (((aname * LazyValueOps.value) * int) * LazyValueOps.value) list ->
    (((aname * LazyValueOps.value) * int) * LazyValueOps.value) list -> bool
    option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    LazyValueOps.value vframe list -> LazyValueOps.value vframe list -> bool
    option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyValueOps.prog -> int ->
    LazyValueOps.value list -> LazyValueOps.value -> LazyValueOps.value ->
    LazyValueOps.value list -> LazyValueOps.value list ->
    (LazyValueOps.value * LazyValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module VE :
 sig
  val vflex : EagerValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    EagerValueOps.value list -> int -> EagerValueOps.value option

  val vprojs :
    EagerValueOps.prog -> int -> inductive -> int -> int ->
    EagerValueOps.value -> EagerValueOps.value list option

  val vnorm :
    EagerValueOps.value vframe list -> EagerValueOps.value vframe list

  val vsplit_args :
    EagerValueOps.value vframe list -> EagerValueOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> bool -> EagerValueOps.value ->
    EagerValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> Sort.t ->
    EagerValueOps.value -> EagerValueOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value list -> Env.context ->
    EagerValueOps.value list -> EagerValueOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list ->
    (((aname * EagerValueOps.value) * int) * EagerValueOps.value) list ->
    (((aname * EagerValueOps.value) * int) * EagerValueOps.value) list ->
    bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    EagerValueOps.value vframe list -> EagerValueOps.value vframe list ->
    bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOps.prog -> int ->
    EagerValueOps.value list -> EagerValueOps.value -> EagerValueOps.value ->
    EagerValueOps.value list -> EagerValueOps.value list ->
    (EagerValueOps.value * EagerValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module VO :
 sig
  val vflex : LazyOnValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    LazyOnValueOps.value list -> int -> LazyOnValueOps.value option

  val vprojs :
    LazyOnValueOps.prog -> int -> inductive -> int -> int ->
    LazyOnValueOps.value -> LazyOnValueOps.value list option

  val vnorm :
    LazyOnValueOps.value vframe list -> LazyOnValueOps.value vframe list

  val vsplit_args :
    LazyOnValueOps.value vframe list -> LazyOnValueOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> bool -> LazyOnValueOps.value ->
    LazyOnValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> Sort.t ->
    LazyOnValueOps.value -> LazyOnValueOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value list -> Env.context ->
    LazyOnValueOps.value list -> LazyOnValueOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list ->
    (((aname * LazyOnValueOps.value) * int) * LazyOnValueOps.value) list ->
    (((aname * LazyOnValueOps.value) * int) * LazyOnValueOps.value) list ->
    bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> LazyOnValueOps.value vframe list -> LazyOnValueOps.value vframe list
    -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnValueOps.prog -> int ->
    LazyOnValueOps.value list -> LazyOnValueOps.value -> LazyOnValueOps.value
    -> LazyOnValueOps.value list -> LazyOnValueOps.value list ->
    (LazyOnValueOps.value * LazyOnValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module VOL :
 sig
  val vflex : LazyOffLoopValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    LazyOffLoopValueOps.value list -> int -> LazyOffLoopValueOps.value option

  val vprojs :
    LazyOffLoopValueOps.prog -> int -> inductive -> int -> int ->
    LazyOffLoopValueOps.value -> LazyOffLoopValueOps.value list option

  val vnorm :
    LazyOffLoopValueOps.value vframe list -> LazyOffLoopValueOps.value vframe
    list

  val vsplit_args :
    LazyOffLoopValueOps.value vframe list -> LazyOffLoopValueOps.value list
    option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> bool ->
    LazyOffLoopValueOps.value -> LazyOffLoopValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    Sort.t -> LazyOffLoopValueOps.value -> LazyOffLoopValueOps.value -> bool
    option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value list
    -> Env.context -> LazyOffLoopValueOps.value list ->
    LazyOffLoopValueOps.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list ->
    (((aname * LazyOffLoopValueOps.value) * int) * LazyOffLoopValueOps.value)
    list ->
    (((aname * LazyOffLoopValueOps.value) * int) * LazyOffLoopValueOps.value)
    list -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> LazyOffLoopValueOps.value vframe list ->
    LazyOffLoopValueOps.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffLoopValueOps.prog ->
    int -> LazyOffLoopValueOps.value list -> LazyOffLoopValueOps.value ->
    LazyOffLoopValueOps.value -> LazyOffLoopValueOps.value list ->
    LazyOffLoopValueOps.value list ->
    (LazyOffLoopValueOps.value * LazyOffLoopValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module VOZ :
 sig
  val vflex : LazyOffZValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    LazyOffZValueOps.value list -> int -> LazyOffZValueOps.value option

  val vprojs :
    LazyOffZValueOps.prog -> int -> inductive -> int -> int ->
    LazyOffZValueOps.value -> LazyOffZValueOps.value list option

  val vnorm :
    LazyOffZValueOps.value vframe list -> LazyOffZValueOps.value vframe list

  val vsplit_args :
    LazyOffZValueOps.value vframe list -> LazyOffZValueOps.value list option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> bool -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value -> Sort.t ->
    LazyOffZValueOps.value -> LazyOffZValueOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value list ->
    Env.context -> LazyOffZValueOps.value list -> LazyOffZValueOps.value list
    -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list ->
    (((aname * LazyOffZValueOps.value) * int) * LazyOffZValueOps.value) list
    -> (((aname * LazyOffZValueOps.value) * int) * LazyOffZValueOps.value)
    list -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> LazyOffZValueOps.value vframe list ->
    LazyOffZValueOps.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOffZValueOps.prog -> int
    -> LazyOffZValueOps.value list -> LazyOffZValueOps.value ->
    LazyOffZValueOps.value -> LazyOffZValueOps.value list ->
    LazyOffZValueOps.value list ->
    (LazyOffZValueOps.value * LazyOffZValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

module VNL :
 sig
  val vflex : LazyOnLoopValueOps.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    LazyOnLoopValueOps.value list -> int -> LazyOnLoopValueOps.value option

  val vprojs :
    LazyOnLoopValueOps.prog -> int -> inductive -> int -> int ->
    LazyOnLoopValueOps.value -> LazyOnLoopValueOps.value list option

  val vnorm :
    LazyOnLoopValueOps.value vframe list -> LazyOnLoopValueOps.value vframe
    list

  val vsplit_args :
    LazyOnLoopValueOps.value vframe list -> LazyOnLoopValueOps.value list
    option

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> bool -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value -> Sort.t ->
    LazyOnLoopValueOps.value -> LazyOnLoopValueOps.value -> bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value list ->
    Env.context -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value
    list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val vfinal :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list ->
    (((aname * LazyOnLoopValueOps.value) * int) * LazyOnLoopValueOps.value)
    list ->
    (((aname * LazyOnLoopValueOps.value) * int) * LazyOnLoopValueOps.value)
    list -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> LazyOnLoopValueOps.value vframe list ->
    LazyOnLoopValueOps.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> LazyOnLoopValueOps.prog -> int
    -> LazyOnLoopValueOps.value list -> LazyOnLoopValueOps.value ->
    LazyOnLoopValueOps.value -> LazyOnLoopValueOps.value list ->
    LazyOnLoopValueOps.value list ->
    (LazyOnLoopValueOps.value * LazyOnLoopValueOps.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end

val v4_kernel_oracle : (kername, int) sum -> (kername, int) sum -> bool
