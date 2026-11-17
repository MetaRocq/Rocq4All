(* Distributed under the terms of the MIT license. *)
(** * Injectivity of the universe lift: the statement
    (TO_REVIEW note 189.1)

    [UpInjectivity Σ] says that the lift [tUp s s'] is injective up to
    conversion: two types of one sort [s] whose lifts to [s'] convert at
    [s'] convert at [s].  It is a statement, not an axiom: the results
    that need it take it as an explicit hypothesis, like the other open
    assumptions ([DeepNormalizationIn], [DeepTypeCtorInjStatement],
    [DeclarativeNeutralInjectivity], [DeclarativeComparisonInjectivity]).

    This file depends on the typing and conversion judgments only, so
    that the statement can be imported anywhere.  The equivalent chain
    form (a conversion chain between two types of one sort collapses to a
    conversion at that sort) is [chain_conv_same_sort] in
    [PCUICUpInjectivity]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.

Definition UpInjectivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ A B s s',
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) ->
    wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    convSpec0 typing Σ Γ (tUp s s' A) (tUp s s' B) (tSort s') ->
    convSpec0 typing Σ Γ A B (tSort s).
