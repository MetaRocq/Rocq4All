(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICPrimitiveFree PCUICPositivityDefault PCUICEnvUniverses PCUICComparisonPositivity PCUICUniformPositivity PCUICCumulativitySpec PCUICBodyWeakeningEnv PCUICBodyWeakeningWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectInductiveCorrectness TemplateGuardSpecification
  TemplateDirectConversionModel TemplateDirectReconstruction TemplateNestedPositivitySoundness
  TemplateGuardSoundness TemplateDirectTermSoundness TemplateNestedKernel TemplateNestedInductive
  TemplateNestedUniformPositivity TemplateStaged TemplateDirectDeclarationCheck TemplateDirectArityCheck
  TemplateSealedKernel TemplateLNSealedKernel TemplateKernelReconstructionResources
  TemplateLNDeclarationSoundness TemplateLNHeadTrace
  TemplatePositivitySpecification TemplateInductiveCheck.
From Partial Require Import Util Partial.
From MetaRocq.Template Require Ast.
Import ListNotations.
Local Open Scope type_scope.

Section DirectInductiveSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} guard (kernel : direct_kernel_assumptions)
    (staged : staged_terms_soundness_for guard)
    positivity (psound : template_positivity_sound positivity).

Local Lemma direct_nested_inductive_reconstruction_soundness :
  kernel_inductive_worker_soundness (check_inductive_with_flags cf guard positivity).
Proof.
  intros Σ decls wfΣ translated hretroW kn raw checked fresh own _ execution.
  refine (nested_inductive_with_arities_sound_using guard kernel staged positivity psound Σ decls
    wfΣ translated kn raw checked own (direct_prepared_arities_worker_with_cumulativity use_cumulativity)
    _ execution).
  intros signature arities. split; [exact fresh|].
  destruct kernel as [injectivity normalization comparison].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guarded := completed_reconstruction_guard_for guard staged
    Σ decls wfΣ translated hInj hNorm hComparison).
  pose proof (terms := completed_direct_terms_soundness wfΣ hInj hHeads hNorm hComparison
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ decls translated guarded).
  unfold direct_prepared_arities_worker_with_cumulativity in arities.
  rewrite direct_arities_with_prepared_universes, own in arities.
  destruct (direct_arities_correct_with_terms wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) terms kn raw own)
    as [result [computed accepted]].
  rewrite (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated
    _ _ translated) in arities.
  pose proof (direct_hasdef_unique _ _ _ computed arities) as same_result.
  now subst result.
Qed.
End DirectInductiveSoundness.

Local Lemma kernel_declaration_reconstruction_soundness
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) guard (staged : staged_terms_soundness_for guard)
    check_ind (inductive_sound : kernel_inductive_worker_soundness check_ind)
    univs retro (hunivs : on_global_univs univs) :
  kernel_declaration_soundness (direct_completed_guard guard) check_ind univs retro.
Proof.
  exact (kernel_declaration_soundness_from_workers (direct_completed_guard guard) check_ind
    univs retro hunivs inductive_sound
    (direct_kernel_constant_reconstruction_correct guard kernel staged check_ind univs retro hunivs)).
Qed.

Theorem run_template_nested_kernel_environment_with_flags_reconstruction_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker}
    cf raw (certificate : reconstruction_kernel_environment_certificate_with_flags cf) checked :
  run_template_nested_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    Box (trans_global_env Σ = Some checked) ∥.
Proof.
  intros computed. destruct certificate as [gcc guard_sound assumptions].
  pose proof (uniform_kernel_assumptions (gcc := gcc) assumptions) as kernel.
  pose (staged := @staged_reconstruction_guard_of_soundness cf gc _ _ tgc
    (uniform_template_guard_soundness guard_sound)).
  pose (inductive_sound := direct_nested_inductive_reconstruction_soundness
    template_recursive_guard kernel staged template_uniform_positivity_check template_uniform_positivity_sound).
  destruct (nested_kernel_environment_sound_using template_recursive_guard
    template_uniform_positivity_check raw checked
    (fun univs => kernel_declaration_reconstruction_soundness kernel template_recursive_guard
      staged _ inductive_sound _ _ univs) computed)
    as [[Σ [[wellformed translated] _]]].
  apply sq. exists Σ. now split.
Qed.

Theorem run_template_sealed_kernel_environment_with_flags_reconstruction_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker}
    (gbs : forall cf, @GuardBodyStable cf gc)
    cf raw (certificate : reconstruction_kernel_environment_certificate_with_flags cf) checked :
  run_template_sealed_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ full,
    (@wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
      Box (trans_global_env Σ = Some checked)) *
    strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
  intros computed. destruct certificate as [gcc guard_sound assumptions].
  pose proof (uniform_kernel_assumptions (gcc := gcc) assumptions) as kernel.
  pose (staged := @staged_reconstruction_guard_of_soundness cf gc _ _ tgc
    (uniform_template_guard_soundness guard_sound)).
  pose (inductive_sound := direct_nested_inductive_reconstruction_soundness
    template_recursive_guard kernel staged template_uniform_positivity_check template_uniform_positivity_sound).
  destruct (nested_sealed_environment_sound_using (gbs := gbs cf) template_recursive_guard
    template_uniform_positivity_check raw checked
    (fun univs => kernel_declaration_reconstruction_soundness kernel template_recursive_guard
      staged _ inductive_sound _ _ univs) computed)
    as [[Σ [full [[[wellformed translated] _] rel]]]].
  apply sq. exists Σ, full. split; [now split|exact rel].
Qed.
Theorem run_template_ln_sealed_kernel_environment_with_flags_reconstruction_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker}
    (gbs : forall cf, @GuardBodyStable cf gc)
    cf raw (certificate : reconstruction_kernel_environment_certificate_with_flags cf) checked :
  run_template_ln_sealed_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ full,
    (@wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
      Box (trans_global_env Σ = Some checked)) *
    strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
  intros computed. destruct certificate as [gcc guard_sound assumptions].
  pose proof (uniform_kernel_assumptions (gcc := gcc) assumptions) as kernel.
  pose (uniform_sound := uniform_template_guard_soundness guard_sound).
  pose (staged := @staged_reconstruction_guard_of_soundness cf gc _ _ tgc uniform_sound).
  pose (declaration_sound := ln_cast_declarations_soundness_of_reconstruction
    template_recursive_guard kernel staged).
  assert (inductive_sound : kernel_inductive_worker_soundness (gc := gc)
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (ln_nested_inductive_with_flags cf template_recursive_guard template_uniform_positivity_check)).
  { intros Σ decls wfΣ translated retro kn rawm result fresh own _ execution.
    exact (ln_nested_inductive_sound_using template_recursive_guard kernel staged declaration_sound
      template_uniform_positivity_check template_uniform_positivity_sound Σ
      (hretroW := retro) decls wfΣ translated kn rawm result own fresh execution). }
  destruct (ln_nested_sealed_environment_sound_using (gbs := gbs cf) template_recursive_guard
    declaration_sound template_uniform_positivity_check raw checked
    (fun univs => kernel_declaration_reconstruction_soundness kernel template_recursive_guard
      staged _ inductive_sound _ _ univs) computed)
    as [[Σ [full [[[wellformed translated] _] rel]]]].
  apply sq. exists Σ, full. split; [now split|exact rel].
Qed.
