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
    - [template_direct_verdict_lazy]: the verdict without [rejections]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateFixpointCompleteness.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionFoundations PCUICSafeConversionComplete.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSyntactic PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import ValueSpec ValueLazy ValueDriverVerdict ValueDriverComplete.

Module VDCL := ValueDriverComplete LazyValueM.
Module VDL := VDCL.V.

Section Lazy.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** The statement of [TemplateConversionCompleteness.template_direct_verdict]
    for the lazy value engine: V4's verdict with its [rejections] premise
    discharged by V5's rejection soundness. *)
Theorem template_direct_verdict_lazy oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : VDL.D.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 exact (VDL.template_direct_verdict_value wfΣ hInj hNorm hComparison guards compatible translated oracle fuel
   (VDCL.template_direct_rejection_sound_value wfΣ hInj hNorm hComparison guards compatible translated
      oracle fuel sorted left right) sorted left right computed).
Qed.
End Lazy.
