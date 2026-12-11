(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Import ModelGuardSpecification
  ModelPositivitySpecification.
From MetaRocq.SetModel Require Import SetTheory.

(** Reject every fixpoint and cofixpoint; no typing obligations are generated. *)
#[export] Instance always_reject_guard : GuardChecker := {
  guard := fun _ _ _ _ => False;
  guard_obligations := fun _ _ => []
}.

#[export] Instance always_reject_guard_correct {cf : checker_flags} :
    @GuardCheckerCorrect cf always_reject_guard.
Proof.
  constructor.
  - constructor; intros; contradiction.
  - constructor; intros; contradiction.
  - constructor; intros; reflexivity.
Qed.

Module AlwaysRejectGuardModel (Z : IZFU) (C : ChoiceOp Z).
Module Import S := ModelGuardSpecification.GuardModelSpecification Z C.

(** Rejection validates the semantic guard contract for every certified
    positivity interpretation: its solution premise cannot be satisfied. *)
#[export] Instance always_reject_guard_model {cf : checker_flags}
    (pc : PositivityCriterion) (operations : InductiveModelOperations) :
    GuardModelSpecification always_reject_guard pc operations.
Proof.
  refine {| guard_model_cofix := fun _ _ _ rejected => rejected;
            guard_model_solution := _ |}.
  intros pst Σ g Γ mfix wellformed coherent instances environment [context_typed [rejected _]].
  contradiction.
Defined.

End AlwaysRejectGuardModel.
