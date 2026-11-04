(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity PartialFixpointGraph.
From Partial Require Import Util Partial PFix.

(** This relation records the head reductions chosen by raw uniform-parameter
    matching in [nested_raw_abstraction].
    Relating them to PCUIC reduction is a separate typed reflection obligation. *)
Inductive nested_uniform_reduction declarations : Ast.term -> Ast.term -> Type :=
| nur_refl t : nested_uniform_reduction declarations t t
| nur_step t next result : direct_positivity_reduct declarations t = Some next ->
    nested_uniform_reduction declarations next result ->
    nested_uniform_reduction declarations t result.
