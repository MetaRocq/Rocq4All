(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import TemplateStagedEnvironment
  TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectInductiveCompleteness TemplateDirectKernelCore.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivityCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require
  PCUICFixElimGuard TemplateFixElimGuard TemplateFixElimGuardCorrect.

Local Existing Instance PCUICFixElimGuard.elim_guard_checker.
Local Existing Instance TemplateFixElimGuard.elim_guard_checker.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Section Environment.
Context {cf : checker_flags}
  {gcc : @GuardCheckerCorrect cf PCUICFixElimGuard.elim_guard_checker}.

#[local] Instance elim_guard_template_correspondence : TemplateGuardCorrespondence.
Proof.
  constructor.
  - intros Σ ds [] Γ mfix wfΣ translated hInj hNorm hComparison
      local types bodies wellformed accepted.
    + discriminate accepted.
    + exact (TemplateFixElimGuardCorrect.template_elim_guard_sound Σ ds
        wfΣ translated hInj hNorm hComparison Γ mfix local types bodies wellformed accepted).
  - intros Σ ds [] Γ mfix wfΣ translated hInj hNorm hComparison
      local types bodies wellformed guarded.
    + exact (False_rect _ guarded).
    + exact (TemplateFixElimGuardCorrect.template_elim_guard_complete Σ ds
        wfΣ translated hInj hNorm hComparison Γ mfix local types bodies wellformed guarded).
Qed.

#[local] Instance elim_guard_template_obligations : TemplateGuardObligations.
Proof. exact (template_guard_obligations_none (fun _ _ => eq_refl)). Qed.

Lemma elim_guard_resources (assumptions : direct_kernel_assumptions) :
  direct_inductive_resources template_recursive_guard.
Proof. exact (template_guard_resources assumptions). Qed.

Lemma elim_guard_resources_complete (assumptions : direct_kernel_assumptions) :
  direct_inductive_guard_complete template_recursive_guard.
Proof. exact (template_guard_resources_complete assumptions). Qed.
End Environment.
