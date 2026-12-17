open BasicAst
open Datatypes
open Kernames
open List0
open Reflect
open TemplateConversion
open Universes0

val template_sort_step :
  (E.context -> T.term -> T.term option) -> (E.context -> T.term -> T.term
  option) -> E.context -> T.term -> Sort.t option

val template_compare_neutral_level :
  E.global_declarations -> template_universe_comparison -> int -> (E.context
  -> T.term -> T.term option) -> (E.context -> T.term -> T.term option) ->
  (E.context -> T.term -> Sort.t option) -> (E.context -> T.term -> Sort.t ->
  T.term -> T.term -> bool option) -> (E.context -> T.term -> T.term -> bool
  option) -> E.context -> T.term -> T.term -> bool option
