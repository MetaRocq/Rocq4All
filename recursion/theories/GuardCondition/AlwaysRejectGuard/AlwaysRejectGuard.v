(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.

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
