open Ast0
open AstUtils
open BenchFamilies
open BenchProblems
open BenchRows
open BenchV4Block
open Byte
open Datatypes
open ILLazyMachine
open LazyEngine
open List0
open TemplateBasicAst
open TemplateConversion
open TemplateConversionEngine
open Universes0
open ValueDriver
open ValueDriverEager
open ValueDriverLazy
open ValueEager
open ValueElaboration
open ValueEngine
open ValueEngineView
open ValueLazy
open Bytestring

val universes : template_universe_comparison

val lazy_engine :
  int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
  BenchProblems.T.term -> BenchProblems.T.term option

val old_engine :
  int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
  BenchProblems.T.term -> BenchProblems.T.term option

val run_old : problem -> int -> bool option

val run_engine :
  (int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
  BenchProblems.T.term -> BenchProblems.T.term option) -> problem -> int ->
  bool option

val run_value : bool -> problem -> int -> bool option

val run_v4 : int -> problem -> int -> bool option

val v4_load_p : int -> problem -> int -> (vprog * tvalue list) option

val v4_run_p : int -> problem -> int -> (vprog * tvalue list) -> bool option

val run_vb : int -> problem -> int -> bool option

val vb_goals : problem -> BenchProblems.T.term list

val vb_load_lazy :
  problem -> int -> (LazyValueOperations.prog * LazyValueOperations.value
  list) option

val vb_run_lazy :
  problem -> int -> (LazyValueOperations.prog * LazyValueOperations.value
  list) -> bool option

val vb_load_eager :
  problem -> int -> (EagerValueOperations.prog * EagerValueOperations.value
  list) option

val vb_run_eager :
  problem -> int -> (EagerValueOperations.prog * EagerValueOperations.value
  list) -> bool option

val value_pre : problem -> int -> bool option

val value_load_p : bool -> problem -> int -> (vprog * tvalue list) option

val value_run_p : problem -> int -> (vprog * tvalue list) -> bool option

val whnf_shape : BenchProblems.E.context -> BenchProblems.T.term -> bool

val skip_engine :
  (int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
  BenchProblems.T.term -> BenchProblems.T.term option) -> int ->
  BenchProblems.E.global_declarations -> BenchProblems.E.context ->
  BenchProblems.T.term -> BenchProblems.T.term option

val var_pair : problem

val fuel_exhausted : problem

val all_rows : (String.t * problem) list
