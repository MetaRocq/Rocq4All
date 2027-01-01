(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICPositivityDefault PCUICUniformPositivity PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness
  TemplateGuardSpecification TemplateGuardSoundness TemplateNestedUniformPositivity.

(** Changing the positivity criterion only changes the well-formedness
    premise of recursive guard reconstruction. *)
Local Lemma template_guard_soundness_transfer
    {cf : checker_flags} {gc : GuardChecker}
    {source target : PositivityCriterion}
    {source_stable : PositivityStable (pc := source)}
    {target_stable : PositivityStable (pc := target)}
    {tgc : TemplateGuardChecker}
    (transfer : forall Σ, @wf target cf gc Σ -> @wf source cf gc Σ)
    (soundness : @TemplateGuardSoundness cf gc source source_stable tgc) :
  @TemplateGuardSoundness cf gc target target_stable tgc.
Proof.
  destruct soundness as [sound]. constructor.
  intros Σ ds well translated injectivity normalization comparison.
  exact (sound Σ ds (transfer Σ well) translated injectivity normalization comparison).
Qed.
Lemma staged_reconstruction_guard_of_soundness {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {tgc : TemplateGuardChecker} {soundness : TemplateGuardSoundness} :
  staged_terms_soundness_for template_recursive_guard.
Proof. exact template_guard_reconstruction_sound. Qed.

Lemma uniform_template_guard_soundness {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {tgc : TemplateGuardChecker}
    {pst : PositivityStable (pc := pcuic_positivity_criterion)}
    (soundness : @TemplateGuardSoundness cf gc pcuic_positivity_criterion pst tgc) :
  @TemplateGuardSoundness cf gc (uniform_comparison_positivity_criterion (convSpec0 typing))
    uniform_comparison_positivity_stable tgc.
Proof.
  exact (template_guard_soundness_transfer (fun Σ => wf_uniform_production Σ) soundness).
Qed.
