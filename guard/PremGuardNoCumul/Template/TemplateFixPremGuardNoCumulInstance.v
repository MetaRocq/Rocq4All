(* Distributed under the terms of the MIT license. *)

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.PCUIC.Typing Require Import PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateGuardSoundness
  TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment
  TemplateNestedKernel TemplateSealedKernel TemplateLNSealedKernel
  TemplateLNEnvironment TemplateKernelReconstruction.
From MetaRocq.PCUIC.PremGuardNoCumul Require
  PCUICFixPremGuardNoCumul PCUICFixPremGuardNoCumulCorrect.
From MetaRocq.SafeChecker.PremGuardNoCumul Require
  TemplateFixPremGuardNoCumul TemplateFixPremGuardNoCumulCorrect.

Module P := PCUICFixPremGuardNoCumul.
Module T := TemplateFixPremGuardNoCumul.
Module PC := PCUICFixPremGuardNoCumulCorrect.

#[export] Existing Instances PC.prem_guard_checker_correct PC.prem_guard_body_stable.

(** Re-annotation supplies the reconstructed block checked by the PCUIC guard. *)
Lemma prem_guard_soundness {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    (assumptions : @direct_kernel_assumptions cf P.prem_guard_checker pc pst)
    (disabled : use_cumulativity = false) :
  @TemplateGuardSoundness cf P.prem_guard_checker pc pst T.prem_guard_checker.
Proof.
  constructor.
  intros Σ declarations well translated _ _ _.
  exact (TemplateFixPremGuardNoCumulCorrect.reconstruction_guard_sound
    Σ declarations well translated assumptions disabled).
Qed.

Definition prem_guard_flags (sprop : bool) : checker_flags :=
  if sprop then sprop_noncumulative_checker_flags else prop_noncumulative_checker_flags.

Lemma prem_guard_noncumulative sprop :
  @use_cumulativity (prem_guard_flags sprop) = false.
Proof. now destruct sprop. Qed.

Section Instance.
Context (sprop : bool).

Local Abbreviation flags := (prem_guard_flags sprop).
Local Existing Instances P.prem_guard_checker T.prem_guard_checker.

Definition prem_guard_certificate
    (assumptions : @direct_kernel_assumptions flags P.prem_guard_checker
      (@pcuic_positivity_criterion flags P.prem_guard_checker)
      (@comparison_positivity_stable flags P.prem_guard_checker PC.prem_guard_checker_correct)) :
  @reconstruction_kernel_environment_certificate_with_flags
    P.prem_guard_checker T.prem_guard_checker flags :=
  certify_reconstruction_kernel_environment_with_flags flags
    (gcc := PC.prem_guard_checker_correct)
    (soundness := prem_guard_soundness assumptions (prem_guard_noncumulative sprop))
    assumptions.

Definition run_direct := run_template_kernel_environment_with_flags flags.
Definition run_nested := run_template_nested_kernel_environment_with_flags flags.
Definition run_sealed := run_template_sealed_kernel_environment_with_flags flags.
Definition run_ln := TemplateLNEnvironment.check_environment_complete_with_flags
  flags template_recursive_guard.
Definition run_ln_sealed := run_template_ln_sealed_kernel_environment_with_flags flags.

Context (assumptions : @direct_kernel_assumptions flags P.prem_guard_checker
  (@pcuic_positivity_criterion flags P.prem_guard_checker)
      (@comparison_positivity_stable flags P.prem_guard_checker PC.prem_guard_checker_correct)).

Local Abbreviation certificate := (prem_guard_certificate assumptions).

Definition run_direct_defined raw :=
  direct_kernel_environment_domain_with_flags_reconstruction flags raw certificate.
Definition run_direct_sound raw checked :=
  run_template_kernel_environment_with_flags_reconstruction_sound flags raw certificate checked.

Definition check_direct raw :=
  check_template_kernel_environment_with_flags_reconstruction flags raw certificate.
Definition check_direct_sound raw checked :=
  check_template_kernel_environment_with_flags_reconstruction_sound flags raw certificate checked.

Definition run_nested_sound raw checked :=
  run_template_nested_kernel_environment_with_flags_reconstruction_sound flags raw certificate checked.
Definition run_sealed_sound raw checked :=
  run_template_sealed_kernel_environment_with_flags_reconstruction_sound
    (@PC.prem_guard_body_stable) flags raw certificate checked.
Definition run_ln_sound raw checked :=
  @TemplateLNEnvironment.check_environment_complete_reconstruction_correct
    P.prem_guard_checker T.prem_guard_checker flags raw certificate checked.
Definition run_ln_sealed_sound raw checked :=
  run_template_ln_sealed_kernel_environment_with_flags_reconstruction_sound
    (@PC.prem_guard_body_stable) flags raw certificate checked.

End Instance.
