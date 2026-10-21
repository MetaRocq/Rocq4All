open Ast0
open AstUtils
open BasicAst
open Datatypes
open Kernames
open List0
open ListDef
open TemplateConversion
open TemplateConversionLevel
open Universes0

val template_head_readyb : T.term -> bool

type engine_frame =
| Rocq_ef_app of T.term list
| Rocq_ef_fix of T.term * T.term list * T.term list
| Rocq_ef_case of case_info * T.term T.predicate * T.term T.branch list
| Rocq_ef_proj of projection

val engine_fill : engine_frame -> T.term -> T.term

val engine_plug : engine_frame list -> T.term -> T.term

val engine_focus :
  E.global_declarations -> T.term -> (T.term * engine_frame list) option

val engine_driver_step :
  E.global_declarations -> (E.context -> T.term -> Sort.t -> T.term -> T.term
  -> bool option) -> E.context -> T.term -> T.term option option

val engine_whnf_step :
  (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
  E.global_declarations -> int -> (E.context -> T.term -> T.term option) ->
  (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option) ->
  E.context -> T.term -> T.term option

val engine_compare_worker :
  (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
  E.global_declarations -> template_universe_comparison -> int -> E.context
  -> T.term -> Sort.t -> T.term -> T.term -> bool option

val engine_compare :
  (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
  E.global_declarations -> template_universe_comparison -> int -> E.context
  -> T.term -> Universe.t Sort.t_ -> T.term -> T.term -> bool option
