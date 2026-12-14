(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers TemplatePositivityCoincideSpecification.
From MetaRocq.Recursion.Specification Require Import EliminatorSpecification
  ModelGuardSpecification.

Module RecursionSpecification (Z : IZFU) (C : ChoiceOp Z).
Module Model := ModelGuardSpecification.GuardModelSpecification Z C.

(** Full contracts for a chosen PCUIC positivity checker and guard.
    Later fields use the implementations and certificates stored earlier;
    both model certificates share the same inductive interpretation. *)
Record RecursionSpecification {cf : checker_flags}
    (pc : pcuic_positivity_checker) (gc : GuardChecker) : Type := {

  (** Template Positivity *)
  template_positivity : template_positivity_checker;
  positivity_template_coincides : @template_positivity_coincides cf gc pc template_positivity;

  (* Template Guard *)
  template_guard : TemplateGuardChecker;
  (** Required by the following correspondence contract. *)
  positivity_pcuic_stable : @PositivityStable (constructor_positivity_criterion_of_bool pc);
  guard_template_coincides :
    @TemplateGuardCoincide cf gc (constructor_positivity_criterion_of_bool pc)
      positivity_pcuic_stable template_guard;

  (** The full PCUIC guard preservation contract. *)
  guard_pcuic_correct : @GuardCheckerCorrect cf gc;

  (** Generated eliminators, their guard acceptance, and their full syntactic
      correctness contract, including Template agreement and computation. *)
  generate_eliminator_type : pcuic_eliminator_generator;
  generate_eliminator_body : pcuic_eliminator_generator;
  generate_template_eliminator_body : template_eliminator_generator;
  guard_accepts_eliminators : @GuardAcceptsEliminators cf gc pc generate_eliminator_body;
  eliminators_correct :
    @EliminatorSpecification cf gc pc generate_eliminator_type
      generate_eliminator_body generate_template_eliminator_body
      guard_accepts_eliminators;

  (** A common set-model interpretation for the same positivity/guard pair. *)
  model_operations : Model.InductiveModelOperations;
  positivity_model :
    @Model.Positivity.PositivityModelSpecification cf gc
      (constructor_positivity_criterion_of_bool pc) model_operations positivity_pcuic_stable;
  guard_model :
    @Model.GuardModelSpecification cf gc (constructor_positivity_criterion_of_bool pc)
      model_operations
}.

End RecursionSpecification.
