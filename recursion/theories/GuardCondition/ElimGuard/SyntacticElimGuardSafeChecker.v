(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPrimitiveFree.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateDirectKernelCore TemplateNestedKernelEnvironment
  TemplateNestedKernelExecution TemplateDeclarationUniformityEnvironment.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import
  PCUICFixElimGuardCorrect TemplateFixElimGuardSafeChecker.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require
  PCUICFixElimGuard TemplateFixElimGuard.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivityCorrect TemplateSyntacticPositivitySafeChecker.
From Partial Require Import Util Partial.

Local Existing Instance PCUICFixElimGuard.elim_guard_checker.
Local Existing Instance elim_guard_checker_correct.
Local Existing Instance TemplateFixElimGuard.elim_guard_checker.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Local Open Scope type_scope.

(** The executable uses the Template checks. The theorems below relate their
    verdict to PCUIC with the corresponding positivity and guard. *)
Definition run_syntactic_elim_guard_checker sprop raw :=
  run_template_kernel_environment_with sprop template_recursive_guard
    template_syntactic_positivity_check raw.

Section Correctness.
Context {cf : checker_flags} (assumptions : direct_kernel_assumptions).

Theorem run_syntactic_elim_guard_checker_sound raw checked :
  run_syntactic_elim_guard_checker use_sprop raw ↦ Some checked ->
  ∥ ∑ Σ, (wf Σ * (trans_global_env Σ = Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
  exact (run_template_kernel_environment_with_sound _ (elim_guard_resources assumptions)
    _ template_syntactic_positivity_sound raw checked).
Qed.

Theorem run_syntactic_elim_guard_checker_complete Σ raw :
  wf Σ ->
  trans_global_env Σ = Some raw ->
  retroknowledge_wellformed_env Σ ->
  nested_env_condition syntactic_positivity_condition Σ ->
  defined (nested_kernel_environment use_sprop template_recursive_guard
    template_syntactic_positivity_check raw) ->
  validate_declaration_uniformity raw ↦ Some raw ->
  run_syntactic_elim_guard_checker use_sprop raw ↦ Some raw.
Proof.
  exact (run_template_kernel_environment_with_complete _ (elim_guard_resources assumptions)
    (elim_guard_resources_complete assumptions)
    _ _ template_syntactic_positivity_complete Σ raw).
Qed.
End Correctness.
