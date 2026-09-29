(* Distributed under the terms of the MIT license. *)
(** Completeness of the deep comparison: the converse of
    [deep_normal_comparison_sound]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The two inputs completeness is conditional on, taken here so that they
    stand in the type of everything proved below.

    Normalization is needed at [cumul_Trans] alone: the rule carries only
    [is_closed_context] beside its two conversions, so the term in the middle
    occurs only as a term, and the induction hypothesis for the left half
    asks for a normal form of it that nothing else supplies.

    Property 1 is needed wherever two forms could differ at the head.  The
    eta side conditions on [dn_normal_neutral] already forbid a neutral at a
    product or at a record type, so the term level is largely covered; what
    is not is the TYPE level, where a sort has to be told from a product and
    from an inductive, and that is exactly type-constructor agreement. *)
Context (hNorm : DeepNormalizationIn Σ).
Context (hInj : Property1 Σ).

(** The goal.  Both normalizations are HYPOTHESES, so nothing here asserts
    that normal forms exist; what it asserts is that the comparison the
    algorithm runs cannot answer no to a conversion.  With
    [deep_normal_comparison_sound] this makes [normal_form_eqb] decide
    conversion on terms that normalize. *)
Definition DeepNormalComparisonComplete : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    cumulSpec0 typing Σ Γ Conv t u A ->
    normal_form_eqb Σ n m = true.

(** * Two facts the induction rests on, to be PROVED here and not assumed *)

(** A weak-head step is deterministic.  Every reduction rule of the
    conversion contracts a redex, and the normalization of that redex begins
    by contracting it too, so the two meet as soon as the two contractions
    agree.

    The rules overlap only apparently.  A congruence step asks its subterm to
    step, and none of the values a contraction rule matches on does; the two
    case contractions are told apart by the relevance of the declared
    inductive, which [dn_iota] fixes to [Relevant] and [irrelevant_case_data]
    to [Irrelevant], so identifying the two declarations needs [wf]. *)
Definition WeakHeadStepUnique : Type :=
  forall Γ t u v,
    normal_derivation Σ (nj_step Γ t u) ->
    normal_derivation Σ (nj_step Γ t v) ->
    u = v.

(** A term has at most one deep normal form, up to the comparison.  Needed at
    [cumul_Refl], where the two derivations normalize the same term, and at
    every congruence, where a component's two normalizations are not the ones
    the induction picked.  The choices in a normalization are the reduction
    it begins with, which the previous statement pins down, and the sort and
    type form it is read at, which unicity of typing pins down. *)
Definition DeepNormalUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

End Complete.
