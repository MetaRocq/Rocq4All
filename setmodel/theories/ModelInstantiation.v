(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.SetModel Require Import SetTheory ModelInterface.
From MetaRocq.Recursion.GuardCondition.AlwaysRejectGuard Require Import AlwaysRejectGuard.
From MetaRocq.Recursion.PositivityCondition.AlwaysRejectPositivity Require Import
  PCUICAlwaysRejectPositivityModel.

From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivitySemanticsCorrect.

(** Terminal assembly: certified implementations expose the same theorems. *)

Module AlwaysRejectModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation := AlwaysRejectPositivityModel Z C.
  Include Instantiate Z C Implementation.
End AlwaysRejectModel.

Module SyntacticStructuralModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation := PCUICSyntacticPositivitySemanticsCorrect Z C.
  Include Instantiate Z C Implementation.
End SyntacticStructuralModel.

(** Interpret syntactically positive inductives with all fixpoints and
    cofixpoints rejected. *)
Module SyntacticAlwaysRejectModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation.
    Module Syntactic := PCUICSyntacticPositivitySemanticsCorrect Z C.
    Module Core := Syntactic.Core.
    Definition guard := always_reject_guard.
    Definition positivity := Syntactic.positivity.
    Definition stable := Syntactic.stable.
    Definition operations := Syntactic.operations.

    Local Lemma rejecting_solutions (cf : checker_flags) :
      @Syntactic.Backend.SyntacticGuardSolutions cf guard (positivity cf).
    Proof.
      constructor.
      - intros Σ Γ mfix rejected. exact rejected.
      - intros stable Σ g Γ mfix environment [_ [rejected _]]. contradiction.
    Qed.

    Definition positivity_correct (cf : checker_flags) :=
      @Syntactic.model_positivity_semantics_with_guard cf guard (rejecting_solutions cf).

    Lemma guard_correct (cf : checker_flags) :
      @Core.M.Guard.GuardModelSpecification cf guard (positivity cf) operations.
    Proof.
      constructor.
      - intros Σ Γ mfix rejected. exact rejected.
      - intros stable Σ g Γ mfix formed coherent instances inductives [_ [rejected _]].
        contradiction.
    Qed.
  End Implementation.

  Include Instantiate Z C Implementation.
End SyntacticAlwaysRejectModel.
