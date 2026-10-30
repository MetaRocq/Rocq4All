(* Distributed under the terms of the MIT license. *)
(** * FINAL: the value-level driver instantiated with the lazy engine

    [ValueDriverComplete] applied to [ValueLazy.LazyValueM] (the module
    ascribed as [LazyValueM_check : VALUE_ENGINE]); [VDL] is its verdict
    part [ValueDriverVerdict LazyValueM] (one functor application, the
    alias [VDL := VDCL.V]).  No concrete theorem below has an [L.*]
    parameter left; their assumptions are those of the term-level
    [TemplateConversionCompleteness.template_direct_verdict] (see
    [lazy/gates/FINAL.md]).

    - [VDL.template_direct_acceptance_sound_value],
      [VDL.template_direct_verdict_value] (V4: soundness, the verdict with
      the [rejections] premise);
    - [VDCL.template_direct_rejection_sound_value],
      [VDCL.template_direct_certified_agreement_value],
      [VDCL.template_direct_fuel_consistent_value] (V5: completeness);
    - [template_direct_verdict_lazy]: the verdict without [rejections];
    - [BL], [value_compare_block_lazy], [template_direct_verdict_block_lazy]:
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
From MetaRocq.Lazy Require Import ValueSpec ValueLazy ValueDriverVerdict ValueDriverComplete ValueDriverBlock.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module VDCL := ValueDriverComplete LazyValueM.
Module VDL := VDCL.V.

(** WP-V7: the extraction instance.  [BL] is the block alone
    ([ValueDriverBlock] over [VALUE_OPS]) applied to the operations alone
    ([LazyValueOperations], which [LazyValueM] includes: a functor argument is
    extracted whole); [VDL.D] is the same block text included in the proved
    functor.  Everything extracted names [BL], never [VDL]: an
    application of a functor over [VALUE_ENGINE] would extract the clauses
    (see [ValueSpec.v], v6.13-split). *)
(** WP-U7f3b (§2.6 D2): the entry block's guard is the [vtypes] of the block over
    the fast test ([VGuard1]). *)
Module G1BL := VGuard1 LazyValueOperations.
Module BL := ValueDriverBlock LazyValueOperations G1BL.

Lemma value_compare_block_lazy : BL.value_compare = VDL.D.value_compare.
Proof. reflexivity. Qed.

Section Lazy.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

(** The statement of [TemplateConversionCompleteness.template_direct_verdict]
    for the lazy value engine: V4's verdict with its [rejections] premise
    discharged by V5's rejection soundness. *)
Theorem template_direct_verdict_lazy oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : VDL.D.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 exact (VDL.template_direct_verdict_value wfΣ hInj hNorm translated oracle fuel
   (VDCL.template_direct_rejection_sound_value wfΣ hInj hNorm hComparison translated
      oracle fuel sorted left right) sorted left right computed).
Qed.

(** The same verdict, about the extraction instance [BL]. *)
Theorem template_direct_verdict_block_lazy oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : BL.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 rewrite value_compare_block_lazy in computed.
 exact (template_direct_verdict_lazy oracle fuel sorted left right computed).
Qed.
End Lazy.
