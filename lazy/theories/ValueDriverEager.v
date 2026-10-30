(* Distributed under the terms of the MIT license. *)
(** * WP-INT / FINAL: the value-level driver instantiated with the eager engine

    [ValueDriverComplete] applied to [ValueEager.EagerValueM] (the module
    ascribed as [EagerValueM_check : VALUE_ENGINE]); [VDE] is its verdict
    part [ValueDriverVerdict EagerValueM] (one functor application, the
    alias [VDE := VDC.V]).  No concrete theorem below has an [L.*]
    parameter left; their assumptions are those of the term-level
    [TemplateConversionCompleteness.template_direct_verdict] (see
    [lazy/gates/WP-INT.md] and [lazy/gates/FINAL.md]).

    - [VDE.template_direct_acceptance_sound_value],
      [VDE.template_direct_verdict_value] (V4: soundness, the verdict with
      the [rejections] premise);
    - [VDC.template_direct_rejection_sound_value],
      [VDC.template_direct_certified_agreement_value],
      [VDC.template_direct_fuel_consistent_value] (V5: completeness);
    - [template_direct_verdict_eager]: the verdict without [rejections];
    - [BE], [value_compare_block_eager], [template_direct_verdict_block_eager]:
      the extraction instance of the block (WP-V7). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateFixpointCompleteness.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionFoundations PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionFoundationsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import ValueSpec ValueEager ValueDriverVerdict ValueDriverComplete ValueDriverBlock.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module VDC := ValueDriverComplete EagerValueM.
Module VDE := VDC.V.

(** WP-V7: the extraction instance.  [BE] is the block alone
    ([ValueDriverBlock] over [VALUE_OPS]) applied to the operations alone
    ([EagerValueOperations], which [EagerValueM] includes: a functor argument is
    extracted whole); [VDE.D] is the same block text included in the proved
    functor.  Everything extracted names [BE], never [VDE]: an
    application of a functor over [VALUE_ENGINE] would extract the clauses
    (see [ValueSpec.v], v6.13-split). *)
(** WP-U7f3b (§2.6 D2): the entry block's guard is the [vtypes] of the block over
    the fast test ([VGuard1]). *)
Module G1BE := VGuard1 EagerValueOperations.
Module BE := ValueDriverBlock EagerValueOperations G1BE.

Lemma value_compare_block_eager : BE.value_compare = VDE.D.value_compare.
Proof. reflexivity. Qed.

Section Eager.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

(** The statement of [TemplateConversionCompleteness.template_direct_verdict]
    for the eager value engine: V4's verdict with its [rejections] premise
    discharged by V5's rejection soundness. *)
Theorem template_direct_verdict_eager oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : VDE.D.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 exact (VDE.template_direct_verdict_value wfΣ hInj hNorm translated oracle fuel
   (VDC.template_direct_rejection_sound_value wfΣ hInj hNorm hComparison translated
      oracle fuel sorted left right) sorted left right computed).
Qed.

(** The same verdict, about the extraction instance [BE]. *)
Theorem template_direct_verdict_block_eager oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : BE.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 rewrite value_compare_block_eager in computed.
 exact (template_direct_verdict_eager oracle fuel sorted left right computed).
Qed.
End Eager.
