(* Distributed under the terms of the MIT license. *)
(** * Properties of the operations of one level of a direct conversion block

    The clauses of [TemplateConversionPositiveSoundness.template_positive_sound_at]
    and [TemplateConversionCompleteness.template_complete_at], stated for
    ARBITRARY operations instead of the block's [template_whnf …  fuel] etc.
    The proofs of one level from the level below
    ([TemplateConversionLevel*.v]) are stated with them, so that they apply
    to every block whose operations at budget [S n] are the block steps of
    its operations at budget [n] ([TemplateConversion.v]'s block, and the
    engine-driven block of [TemplateConversionEngine.v]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionVerdicts TemplateConversionAgreements.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionVerdictsFuel TemplateConversionAgreementsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  TemplateConversionAgreements.TemplateConversionHeadAgreement
  TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement.
Local Open Scope type_scope.

Section LevelSpec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext).

Definition level_heads (head : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.

Definition level_strong_heads (head : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Definition level_head_ready (head : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.

Definition level_readers (infer : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.

Definition level_sorts (sort_of : Ast.Env.context -> Ast.term -> option sort) : Prop :=
 forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.

Definition level_terms (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool) : Prop :=
 forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Definition level_types (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool) : Prop :=
 forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.

Definition level_neutrals (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool) : Prop :=
 forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Definition level_shortcuts (fuel : nat) : Prop :=
 forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Definition level_complete (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool) : Prop :=
 forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Definition level_head_complete (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool) : Prop :=
 forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
End LevelSpec.

(** The two equations of a block's comparison at one budget that do not
    depend on [Σ]: it reads its sort only to decide proof irrelevance, and
    the comparison of types at the fixed representative sort is the
    comparison at any sort ([TemplateConversion.template_compare_relevance_only],
    [template_compare_types_at_sort]; [TemplateConversionEngine]'s
    [engine_compare_relevance_only], [engine_compare_types_at_sort]). *)
Definition level_compare_regular
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool) : Prop :=
 (forall Γ A s r t u, Sort.is_sprop s = Sort.is_sprop r -> compare Γ A s t u = compare Γ A r t u) /\
 (forall Γ s A B, template_compare_types compare Γ A B = compare Γ (Ast.tSort s) (Sort.super s) A B).

Lemma template_compare_regular declarations universes n :
 level_compare_regular (template_compare_with n (template_compare_worker declarations universes n)).
Proof.
 split.
 - intros. now apply template_compare_relevance_only.
 - intros. apply template_compare_types_at_sort.
Qed.
