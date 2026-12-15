(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.SetModel Require Import SetTheory ModelInterface.
From MetaRocq.Recursion.GuardCondition.AlwaysRejectGuard Require Import AlwaysRejectGuard.
From MetaRocq.Recursion.PositivityCondition.AlwaysRejectPositivity Require Import
  PCUICAlwaysRejectPositivityModel.

From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivitySemanticsCorrect.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.Recursion.GuardCondition.StructuralGuard Require Import PCUICStructuralGuardModel.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import
  PCUICFixElimGuard PCUICFixElimGuardSemanticsCorrect.

(** Terminal assembly: certified implementations expose the same theorems. *)

Module AlwaysRejectModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation := AlwaysRejectPositivityModel Z C.
  Include Instantiate Z C Implementation.
End AlwaysRejectModel.

(** Each guard proof packages the same semantic laws in its own application
    of the specification functor. Rebuild the records at this boundary so
    that positivity and the consistency theorems use the same [Core]. *)
Module SyntacticStructuralModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation.
    Module Syntactic := PCUICSyntacticPositivitySemanticsCorrect Z C.
    Module Core := Syntactic.Core.
    Module Semantic := PCUICStructuralGuardSemanticModel Z C.
    Definition guard := structural_guard_checker.
    Definition positivity := Syntactic.positivity.
    Definition stable := Syntactic.stable.
    Definition operations := Syntactic.operations.

    Lemma guard_correct (cf : checker_flags) :
      @Core.M.Guard.GuardModelSpecification cf guard (positivity cf) operations.
    Proof.
      pose proof (@Semantic.structural_semantic_guard_model cf (positivity cf) operations
          Syntactic.RecursionProof.rec_ih_spine_implies_rec_ih) as certified.
      destruct certified as [reject_cofix solution].
      constructor; [exact reject_cofix|].
      intros stable_positivity Σ g Γ mfix formed coherent environment premises.
      refine (solution stable_positivity Σ g Γ mfix formed coherent _ premises).
      destruct environment as [laws induction].
      constructor; [destruct laws; constructor; assumption|exact induction].
    Defined.

    Definition positivity_correct (cf : checker_flags) :=
      @Syntactic.model_positivity_semantics_with_guard cf guard (guard_correct cf).
  End Implementation.

  Include Instantiate Z C Implementation.
End SyntacticStructuralModel.

Module SyntacticAlwaysRejectModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation.
    Module Syntactic := PCUICSyntacticPositivitySemanticsCorrect Z C.
    Module Core := Syntactic.Core.
    Module Semantic := AlwaysRejectGuardModel Z C.
    Definition guard := always_reject_guard.
    Definition positivity := Syntactic.positivity.
    Definition stable := Syntactic.stable.
    Definition operations := Syntactic.operations.

    Lemma guard_correct (cf : checker_flags) :
      @Core.M.Guard.GuardModelSpecification cf guard (positivity cf) operations.
    Proof.
      pose proof (@Semantic.always_reject_guard_model cf (positivity cf) operations) as certified.
      destruct certified as [reject_cofix solution].
      constructor; [exact reject_cofix|].
      intros stable_positivity Σ g Γ mfix formed coherent environment premises.
      refine (solution stable_positivity Σ g Γ mfix formed coherent _ premises).
      destruct environment as [laws induction].
      constructor; [destruct laws; constructor; assumption|exact induction].
    Defined.

    Definition positivity_correct (cf : checker_flags) :=
      @Syntactic.model_positivity_semantics_with_guard cf guard (guard_correct cf).
  End Implementation.

  Include Instantiate Z C Implementation.
End SyntacticAlwaysRejectModel.

Module SyntacticElimGuardModel (Z : IZFU) (C : ChoiceOp Z).
  Module Implementation.
    Module Syntactic := PCUICSyntacticPositivitySemanticsCorrect Z C.
    Module Core := Syntactic.Core.
    Module Semantic := ElimGuardSemanticModel Z C.
    Definition guard := elim_guard_checker.
    Definition positivity := Syntactic.positivity.
    Definition stable := Syntactic.stable.
    Definition operations := Syntactic.operations.

    Lemma guard_correct (cf : checker_flags) :
      @Core.M.Guard.GuardModelSpecification cf guard (positivity cf) operations.
    Proof.
      pose proof (@Semantic.elim_guard_semantic_model cf (positivity cf)) as certified.
      destruct certified as [reject_cofix solution].
      constructor; [exact reject_cofix|].
      intros stable_positivity Σ g Γ mfix formed coherent environment premises.
      refine (solution stable_positivity Σ g Γ mfix formed coherent _ premises).
      destruct environment as [laws induction].
      constructor; [destruct laws; constructor; assumption|exact induction].
    Defined.

    Definition positivity_correct (cf : checker_flags) :=
      @Syntactic.model_positivity_semantics_with_guard cf guard (guard_correct cf).
  End Implementation.

  Include Instantiate Z C Implementation.
End SyntacticElimGuardModel.
