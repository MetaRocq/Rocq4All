(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuardSpecification.

(** Reject every fixpoint and cofixpoint and generate no obligations. *)
Definition always_reject_guard : GuardChecker :=
  {| guard := fun _ _ _ _ => False;
     guard_obligations := fun _ _ => nil |}.

(** All acceptance laws are vacuous and the obligation list is constant. *)
Lemma always_reject_guard_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf always_reject_guard.
Proof.
  constructor.
  - constructor; intros; contradiction.
  - constructor; intros; contradiction.
  - constructor; try unfold GuardObligationsLookup; intros; reflexivity.
Qed.
