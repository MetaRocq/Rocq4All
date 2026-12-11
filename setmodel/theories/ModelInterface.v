(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetTheory ModelSemanticConsistency.

Module Type EmptyModelSignature. End EmptyModelSignature.

(** Keep the exact generic core certified by an implementation: reapplying
    its functor would create fresh copies of its semantic record types. *)
Module Type ModelCore (Z : IZFU) (C : ChoiceOp Z) :=
  EmptyModelSignature <+ ModelSemanticConsistency.ModelSemanticConsistency Z C.

(** Inputs to the model's theorem suite. Each implementation supplies its
    operations and proofs of the public positivity and guard contracts. *)
Module Type ModelImplementation (Z : IZFU) (C : ChoiceOp Z).
  Declare Module Core : ModelCore Z C.

  Parameter guard : GuardChecker.
  Parameter positivity : forall cf : checker_flags, PositivityCriterion.
  Parameter operations : Core.M.InductiveModelOperations.

  (** PCUIC stability and semantic correctness for every checker configuration. *)
  Parameter stable : forall cf, @PositivityStable (positivity cf).
  Parameter guard_correct : forall cf,
    @Core.M.Guard.GuardModelSpecification cf guard (positivity cf) operations.
  Parameter positivity_correct : forall cf,
    @Core.M.Positivity.PositivityModelSpecification cf guard (positivity cf) operations (stable cf).
End ModelImplementation.

(** Common theorem interface, specialised once to a certified implementation.
    The remaining premises (environment, universes and supported axioms) are
    exactly those of the corresponding generic theorems in [Core]. *)
Module Instantiate (Z : IZFU) (C : ChoiceOp Z) (I : ModelImplementation Z C).
Module Core := I.Core.
Definition operations := I.operations.
Definition guard_correct := I.guard_correct.
Definition positivity_correct := I.positivity_correct.

(** No closed proof inhabits [forall P : s, P] for a propositional sort [s]. *)
Definition consistency_gen {cf : checker_flags} :=
  @Core.consistency_gen cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Consistency for the strict propositional sort [SProp]. *)
Definition sprop_consistency {cf : checker_flags} :=
  @Core.sprop_consistency cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Consistency for the propositional sort [Prop]. *)
Definition prop_consistency {cf : checker_flags} :=
  @Core.prop_consistency cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** An inductive type without constructors has no closed inhabitant. *)
Definition empty_inductive_gen {cf : checker_flags} :=
  @Core.empty_inductive_gen cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** No well-formed environment declares a closed proof of every proposition. *)
Definition wf_env_no_forall_P_P_gen {cf : checker_flags} :=
  @Core.wf_env_no_forall_P_P_gen cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** No well-formed environment declares an inhabitant of a constructor-free inductive. *)
Definition wf_env_no_empty_constant_gen {cf : checker_flags} :=
  @Core.wf_env_no_empty_constant_gen cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Consistency when the environment has no axiomatic constants. *)
Definition consistency_axiom_free {cf : checker_flags} :=
  @Core.consistency_axiom_free cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Constructor-free inductives remain empty in axiom-free environments. *)
Definition empty_inductive_axiom_free {cf : checker_flags} :=
  @Core.empty_inductive_axiom_free cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Consistency with the explicitly supported axiom extensions. *)
Definition consistency_safe_axioms {cf : checker_flags} :=
  @Core.consistency_safe_axioms cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Constructor-free inductives remain empty with supported axioms. *)
Definition empty_inductive_safe_axioms {cf : checker_flags} :=
  @Core.empty_inductive_safe_axioms cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Supported axioms do not permit a declared proof of every proposition. *)
Definition wf_env_no_forall_P_P_safe_axioms {cf : checker_flags} :=
  @Core.wf_env_no_forall_P_P_safe_axioms cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

(** Supported axioms do not permit a declared inhabitant of an empty inductive. *)
Definition wf_env_no_empty_constant_safe_axioms {cf : checker_flags} :=
  @Core.wf_env_no_empty_constant_safe_axioms cf I.guard (I.positivity cf) (I.stable cf)
    operations (guard_correct cf) (positivity_correct cf).

End Instantiate.
