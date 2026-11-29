(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.Recursion.GuardCondition.AlwaysRejectGuard Require Import AlwaysRejectGuard.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators EmptyPositivityPElimToPCUIC
  EmptyPositivityPCUICToPElim EmptyPositivityPElimToPCUICCorrect
  EmptyPositivityPCUICToPElimCorrect.
From MetaRocq.Recursion.Specification Require Import RecursionSpecification.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim.

Definition template_always_reject_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ _ _ _ _ => false |}.

(** Singleton, constructor-free inductives and no recursive definitions. *)
Definition empty_positivity_reject_guard {cf : checker_flags} :
    @RecursionSpecification cf empty_positivity_criterion always_reject_guard.
Proof.
  refine {|
    positivity_pcuic_stable := empty_positivity_stable;
    guard_pcuic_correct := always_reject_guard_correct;
    template_guard_checker := template_always_reject_guard;
    template_positivity := template_empty_positivity_checker;
    positivity_template_coincides := empty_positivity_coincides;
    pelim_positivity := pelim_empty_positivity_criterion;
    positivity_pelim_stable := pelim_empty_positivity_stable;
    pelim_induction_hypotheses := empty_positivity_induction_hypotheses;
    translate_pelim_eliminator := translate_empty_eliminator;
    translate_pcuic_environment := translate_environment translate_case
      reject_recursive_block reject_recursive_block admit_inductive (fun mib => mib);
    translate_pcuic_term := fun _ =>
      translate_term translate_case reject_recursive_block reject_recursive_block
  |}.
  - constructor; constructor; intros; split; (discriminate || contradiction).
  - apply template_guard_obligations_none. reflexivity.
  - exact empty_positivity_pelim_to_pcuic_specification.
  - exact empty_positivity_pcuic_to_pelim_correct.
Defined.
