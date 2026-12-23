(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetTheory GuardPositivity ModelLeanGuard.

(** The Nested policies below prove uniqueness from [guard_environment]
    alone. Discharge the plain-field condition once, so the public
    corollaries allow nested constructor arguments. *)
Module NestedProductionCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include GuardPositivity.GuardPositivityF Z C.

Section WholeEnvironment.
Context {cf : checker_flags} {gc : GuardChecker}
  (solves : @GuardSolves cf gc postel_positivity_criterion false).

Definition whole_env_model Σ hr hw ha hok :=
  @production_env_model cf gc false solves Σ hr hw ha hok ltac:(discriminate).
Definition whole_typing_model Σ hr hw ha hok :=
  @production_typing_model cf gc false solves Σ hr hw ha hok ltac:(discriminate).
Definition whole_consistency Σ na s t hr hw ha hok :=
  @production_consistency cf gc false solves Σ na s t hr hw ha hok ltac:(discriminate).
Definition whole_empty_inductive Σ ind u args t md id hr hw ha hok :=
  @production_empty_inductive cf gc false solves Σ ind u args t md id hr hw ha hok ltac:(discriminate).
End WholeEnvironment.
End NestedProductionCore.

(** The PCUIC guard synchronized with the Nested Template decision.
    The obligation generator selects structural or checked Replay evidence.
    No correctness law for changing the syntactic environment is needed. *)
Module NestedProduction (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedProductionCore Z C.
Module R := ModelLeanGuardF Z C D.

Definition nested_guard_solves {cf : checker_flags} {pc : PositivityCriterion} (spines : bool) :
    @D.GuardSolves cf R.pcuic_lean_guard pc spines :=
  @R.lean_semantic_guard_sound_with_induction cf pc spines.

Definition nested_env_model_production {cf : checker_flags} :=
  @D.whole_env_model cf R.pcuic_lean_guard (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition nested_typing_model_production {cf : checker_flags} :=
  @D.whole_typing_model cf R.pcuic_lean_guard (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition nested_consistency_production {cf : checker_flags} :=
  @D.whole_consistency cf R.pcuic_lean_guard (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition nested_empty_inductive_production {cf : checker_flags} :=
  @D.whole_empty_inductive cf R.pcuic_lean_guard (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
End NestedProduction.
