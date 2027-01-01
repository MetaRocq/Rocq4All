(** Completeness half of [TemplateGuardSpecification]: the Template guard
    uses the direct checker's completeness contract, including its conversion
    and cumulative-elaboration operations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStaged TemplateDirectInductive TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateRecursiveWellformed TemplateGuardSpecification.
Set Default Goal Selector "!".

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc : TemplateGuardChecker} {tgco : TemplateGuardCorrespondence} {tgob : TemplateGuardObligations}
  (Σ : global_env_ext) ds (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (wfΣ : wf Σ).

(** A typed guarded block is accepted by the Template checker. *)
Lemma template_guard_complete (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) :
  direct_recursive_guard_complete (Σ := Σ)
    (staged_term_guard_view Σ.1.(universes) Σ.2 ds)
    (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix wfΓ types bodies same guarded.
  change (template_guard_view Σ ds (map template_erased_definition mfix) =
    map template_erased_definition mfix) in same.
  change (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
    (trans_local Γ) (map template_erased_definition mfix) &&
    (if is_cofix then direct_wf_cofixpoint ds (template_guard_view Σ ds (map template_erased_definition mfix))
     else direct_wf_fixpoint ds (template_guard_view Σ ds (map template_erased_definition mfix))) = true).
  rewrite same.
  apply Bool.andb_true_iff. destruct is_cofix; destruct guarded as [guarded wellformed]; split.
  - exact (template_guard_acceptance_complete Σ ds true Γ mfix wfΣ translated
      hInj hNorm hComparison wfΓ types bodies same wellformed guarded).
  - exact (direct_wf_cofixpoint_complete wfΣ translated types wellformed).
  - exact (template_guard_acceptance_complete Σ ds false Γ mfix wfΣ translated
      hInj hNorm hComparison wfΓ types bodies same wellformed guarded).
  - exact (direct_wf_fixpoint_complete wfΣ translated types wellformed).
Qed.

End Consequences.
