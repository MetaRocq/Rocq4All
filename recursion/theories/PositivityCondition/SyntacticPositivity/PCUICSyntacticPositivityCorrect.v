(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Recursion.Specification Require Import RecursionHelpers.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity.
From Stdlib Require Import ssreflect.
Import PCUICEnvironment.

(** Adapt the syntactic constructor check to PCUIC's positivity interface. *)
Definition syntactic_positivity_checker : pcuic_positivity_checker :=
  fun _ kn mib i T => positive_constructor kn #|mib.(ind_bodies)| i T.

Definition syntactic_positivity_criterion : PositivityCriterion :=
  constructor_positivity_criterion_of_bool syntactic_positivity_checker.

(** Acceptance is independent of the environment. *)
Lemma syntactic_positivity_stable : @PositivityStable syntactic_positivity_criterion.
Proof.
  constructor.
  intros Σ Σ' φ kn mib agreement accepted. exact accepted.
Qed.
