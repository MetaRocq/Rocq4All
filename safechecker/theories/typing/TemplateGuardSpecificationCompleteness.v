(** Completeness half of [TemplateGuardSpecification] (TO_REVIEW note 53):
    it states the Template guard against the completeness contract of the
    direct checker, which waits on the cumulativity comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStaged TemplateDirectInductive TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateRecursiveWellformed TemplateGuardSpecification TemplateFenv.
Set Default Goal Selector "!".

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
  (Σ : global_env_ext) se (built : fenv_built se.(se_env))
  (translated : staged_declarations_translation Σ.1.(declarations) (se_list se))
  (wfΣ : wf Σ).

Lemma template_guard_complete :
  direct_recursive_guard_complete (Σ := Σ)
    (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) se).
Proof.
  intros is_cofix Γ mfix wfΓ types bodies guarded.
  unfold template_recursive_guard.
  rewrite (direct_wf_cofixpoint_with_agree _ (se_list se) _ (fun kn => se_completed_lookup_spec se kn built)).
  rewrite (direct_wf_fixpoint_with_agree _ (se_list se) _ (fun kn => se_completed_lookup_spec se kn built)).
  apply Bool.andb_true_iff. destruct is_cofix; destruct guarded as [guarded wellformed]; split.
  - exact (proj2 (template_guard_coincides Σ (se_list se) true Γ mfix translated) guarded).
  - exact (direct_wf_cofixpoint_complete wfΣ translated types wellformed).
  - exact (proj2 (template_guard_coincides Σ (se_list se) false Γ mfix translated) guarded).
  - exact (direct_wf_fixpoint_complete wfΣ translated types wellformed).
Qed.

End Consequences.
