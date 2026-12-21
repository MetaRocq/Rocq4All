(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICAlwaysRejectGuard.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.SetModel Require Import SetTheory SetModelInstanceSpecification ModelLeanGuard ReplaySelection.
From MetaRocq.SetModel Require Import ModelNoInductives SyntacticPositivityInst.
From MetaRocq.SetModel.Inductive.Instance Require Import PCUICFixElimGuardSemanticsCorrect.

From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require GuardInst PositivityInst.

(** * Set-model instances

    Apply [soundness_of_semantic_instance], [model_of_semantic_instance],
    [consistency_of_semantic_instance], or [empty_inductive_of_semantic_instance]
    to any instance below. For example, [consistency_of_semantic_instance syntactic_elim]
    gives consistency for syntactic positivity and ElimGuard. *)

Module Instances (Z : IZFU) (C : ChoiceOp Z).
Module Import Core := SemanticInstances Z C.
Module Shape := SyntacticPositivityInst.SyntacticPositivityInst.
Module Guard := ElimGuardSemanticModel Z C Core.

(** Production positivity and structural recursion on the shared fragment. *)
Definition production {cf : checker_flags} :
    ModelInstance cf (@pcuic_positivity_criterion cf structural_guard_checker)
      structural_guard_checker :=
  {|
    positivity_stable :=
      @comparison_positivity_stable cf structural_guard_checker
        (@structural_guard_checker_correct cf);
    guard_correct := @structural_guard_checker_correct cf;
    positivity_shape :=
      @comparison_model_positivity_shape cf structural_guard_checker _
        (@PositivityInst.pcuic_positivity_shape cf structural_guard_checker);
    instance_guard_sound :=
      @shape_semantic_guard_sound cf structural_guard_checker _
        GuardInst.structural_guard_shape true
  |}.

Module Replay := ModelLeanGuardF Z C Core.

(** The semantic proof is uniform in the hints. Packaging a particular
    selection policy also requires its syntactic preservation laws. *)
Definition replay {cf : checker_flags} {pc : PositivityCriterion}
    (find : Replay.hints) (correct : @GuardCheckerCorrect cf (Replay.replay_guard find))
    (stable : @PositivityStable pc)
    (shape : @ModelPositivityShape cf (Replay.replay_guard find) pc) :
    ModelInstance cf pc (Replay.replay_guard find) :=
  {| positivity_stable := stable;
     guard_correct := correct;
     positivity_shape := shape;
     instance_guard_sound := Replay.replay_semantic_guard_sound find |}.

Module Selection := ReplaySelectionF Z C Core.

(** Closed replay with production positivity. *)
Definition closed_replay {cf : checker_flags} :
    ModelInstance cf (@pcuic_positivity_criterion cf Selection.closed_replay)
      Selection.closed_replay :=
  let correct := Selection.closed_correct cf in
  {| positivity_stable := @comparison_positivity_stable cf Selection.closed_replay correct;
     guard_correct := correct;
     positivity_shape :=
       @comparison_model_positivity_shape cf Selection.closed_replay _
         (@PositivityInst.pcuic_positivity_shape cf Selection.closed_replay);
     instance_guard_sound := Selection.closed_replay_semantic_sound |}.

(** Preserve structural blocks, and use closed replay when the structural
    check fails. The decision also selects the obligations used by typing. *)
Definition fallback {cf : checker_flags} :
    ModelInstance cf (@pcuic_positivity_criterion cf Selection.fallback)
      Selection.fallback :=
  let correct := Selection.fallback_correct cf in
  {| positivity_stable := @comparison_positivity_stable cf Selection.fallback correct;
     guard_correct := correct;
     positivity_shape :=
       @comparison_model_positivity_shape cf Selection.fallback _
         (@PositivityInst.pcuic_positivity_shape cf Selection.fallback);
     instance_guard_sound := Selection.fallback_semantic_sound |}.

(** Arity-only declarations have no constructor telescope to certify. *)
Local Lemma no_positivity_shape {cf : checker_flags} {gc : GuardChecker} :
  @ModelPositivityShape cf gc no_positivity.
Proof.
  constructor. intros Σ kn md i body j cd _ _ _ formed body_at ctor_at _.
  destruct (on_inductive_positive formed) as [staged|[]].
  pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
  cbn [arities_decl ind_bodies] in empty.
  rewrite nth_error_map, body_at in empty. injection empty as empty.
  assert (body.(ind_ctors) = []) as no_ctors by (rewrite <- empty; reflexivity).
  rewrite no_ctors in ctor_at. destruct j; discriminate.
Qed.

Local Lemma semantic_types_typing {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (g : genv) Γ mfix :
  All (on_def_type (lift_typing1
    (fun Δ t T => (typing Σ Δ t T × Pty Σ g Δ t T)%type)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix.
Proof.
  intros types. eapply All_impl; [exact types|].
  intros d typed. exact (lift_typing_impl typed (fun t T h => h.1)).
Qed.

(** Even a guard that accepts a block cannot make it typable without a
    structural inductive declaration. *)
Local Lemma no_positivity_guard_soundness {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} :
  semantic_guard_sound cf gc no_positivity.
Proof.
  constructor.
  - intros Σ g wfΣ _ _ Γ mfix [_ [_ [types [_ [formed _]]]]]. exfalso.
    exact (no_positivity_fix Σ wfΣ Γ mfix
      (semantic_types_typing Σ g Γ mfix types) formed).
  - intros Σ g wfΣ Γ mfix [_ [_ [types [_ formed]]]].
    exact (no_positivity_cofix Σ wfΣ Γ mfix
      (semantic_types_typing Σ g Γ mfix types) formed).
Qed.

(** Arity-only declarations paired with a guard correct at the selected checker flags. *)
Definition no_inductives {cf : checker_flags} (gc : GuardChecker)
    (correct : @GuardCheckerCorrect cf gc) :
    ModelInstance cf no_positivity gc :=
  {|
    positivity_stable := no_positivity_stable;
    guard_correct := correct;
    positivity_shape := @no_positivity_shape cf gc;
    instance_guard_sound := @no_positivity_guard_soundness cf gc correct
  |}.

(** Rejection rules out every recursive block. *)
Local Lemma reject_sound cf :
  semantic_guard_sound cf always_reject_guard syntactic_positivity_criterion.
Proof.
  constructor.
  - intros Σ g wfΣ _ _ Γ mfix [_ [rejected _]]. contradiction.
  - intros Σ g wfΣ Γ mfix [_ [rejected _]]. contradiction.
Qed.

(** Syntactic positivity with all fixpoints rejected. *)
Definition syntactic_reject {cf : checker_flags} :
    ModelInstance cf syntactic_positivity_criterion always_reject_guard :=
  {|
    positivity_stable := syntactic_positivity_stable;
    guard_correct := always_reject_guard_correct;
    positivity_shape := Shape.syntactic_model_positivity_shape;
    instance_guard_sound := reject_sound cf
  |}.

(** Dependent eliminators need induction through functional recursive fields. *)
Definition syntactic_elim {cf : checker_flags} :
    ModelInstance cf syntactic_positivity_criterion elim_guard_checker :=
  {|
    positivity_stable := syntactic_positivity_stable;
    guard_correct := elim_guard_checker_correct;
    positivity_shape := Shape.syntactic_model_positivity_shape;
    instance_guard_sound := Guard.elim_guard_semantic_model
  |}.

End Instances.
