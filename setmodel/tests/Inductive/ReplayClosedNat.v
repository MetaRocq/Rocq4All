(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ReplayObligations ModelLeanGuard ConsistencySpec LeanReplayDirect.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.

(** * A closed instance of the replay consistency theorem

    A concrete global environment with [nat], proved well formed (with
    [Qed]) at the production positivity criterion and under the replay
    guard. [LeanReplayDirect.replay_consistency_production] then yields
    consistency with no hypothesis left. *)
Module NatEnv.
Definition g_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition g_sort := Sort.type0.
Definition nat_kn : kername := (MPfile ["ReplayClosedNat"], "nat").
Definition nat_ind := mkInd nat_kn 0.
Definition g_inst : Instance.t := [].
Definition natT := tInd nat_ind g_inst [].
Definition zero := tConstruct nat_ind 0 g_inst [].
Definition succ t := tConstruct nat_ind 1 g_inst [t].
Definition ctorO : constructor_body :=
  {| cstr_name := "O"; cstr_args := []; cstr_indices := []; cstr_type := natT; cstr_arity := 0 |}.
Definition ctorS : constructor_body :=
  {| cstr_name := "S"; cstr_args := [vass g_name g_sort natT]; cstr_indices := [];
     cstr_type := tProd g_name g_sort g_sort natT natT; cstr_arity := 1 |}.
Definition nat_body : one_inductive_body :=
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [ctorO; ctorS];
     ind_projs := []; ind_relevance := Relevant |}.
Definition nat_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [nat_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition env0 := add_global_decl empty_global_env (nat_kn, InductiveDecl nat_block).
Definition Σ0 : global_env_ext := (env0, Monomorphic_ctx).

Section Wf.
Context {gc : GuardChecker}.
Local Abbreviation prefix := (empty_ext empty_global_env).

Local Lemma ctorO_wf : on_constructor (lift_typing typing) prefix nat_kn nat_block 0 nat_body [] ctorO [].
Proof.
  constructor; try reflexivity.
  - split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 2); [constructor|vm_compute; reflexivity].
    + constructor. split; [exact I|reflexivity].
  - constructor.
Qed.

Local Lemma ctorS_wf : on_constructor (lift_typing typing) prefix nat_kn nat_block 0 nat_body [] ctorS [g_sort].
Proof.
  constructor; try reflexivity.
  - split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 3); [constructor|vm_compute; reflexivity].
    + constructor. split; [exact I|reflexivity].
  - cbn. refine (tt, (_, _)); [|constructor; reflexivity].
    split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 2); [constructor|vm_compute; reflexivity].
    + constructor. split; reflexivity.
  - constructor.
Qed.

Local Lemma block_wf : on_inductive (lift_typing typing) prefix nat_kn nat_block.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[];[g_sort]] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super g_sort). split.
      * apply type_Sort; [constructor|apply wf_sort_type0].
      * constructor. split; reflexivity.
    + constructor; [exact ctorO_wf|].
      constructor; [exact ctorS_wf|constructor].
    + exact tt.
    + split; [constructor; left; reflexivity|].
      constructor. constructor; [constructor|].
      constructor; [|constructor]. constructor; [|constructor].
      right. apply leq_sort_refl.
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor].
    constructor; [apply cpc_outer_conclusion; constructor|].
    constructor; [|constructor].
    eapply cpc_outer_product; [change natT with (tInd nat_ind (abstract_ind_instance nat_block) []); eapply cpa_recursive with (body := nat_body)|apply cpc_outer_conclusion; constructor].
    all: try reflexivity; try constructor.
    all: reflexivity.
  - repeat constructor.
Qed.
Local Lemma empty_universes : on_global_univs ContextSet.empty.
Proof.
 repeat split.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - intros x member. unfold global_levels in member. cbn in member.
   apply LevelSet.singleton_spec in member. subst x. reflexivity.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
Local Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
 repeat split.
 - intros x member. exfalso. now apply LevelSet.empty_spec in member.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. apply UnivConstraintSet.union_spec in member.
   destruct member as[member|member];exfalso;now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma env0_wf : wf env0.
Proof.
  split; [exact (box empty_universes)|].
  constructor; [constructor|]. constructor; [constructor|exact empty_udecl|exact block_wf].
Qed.
Lemma env0_wf_ext : wf_ext Σ0.
Proof. split; [exact env0_wf|exact (box empty_udecl)]. Qed.
End Wf.
End NatEnv.

(** The closed instance of [replay_consistency_production]: every premise
    is discharged for the concrete environment [NatEnv.Σ0] under the replay
    guard with the production hint selection. *)
Module ClosedNat (Import Z : IZFU) (Import C : ChoiceOp Z).
Module LR := LeanReplayDirect.LeanReplayDirect Z C.
Module R := LR.R.
Import NatEnv.

Definition find : R.hints := R.bounded_stages R.completed_stage.

Lemma env0_axiom_free : axiom_free env0.
Proof. repeat constructor. Qed.

Lemma env0_wf_replay :
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags (R.replay_guard find))
    sprop_checker_flags (R.replay_guard find) Σ0.
Proof. exact (@env0_wf_ext (R.replay_guard find)). Qed.

Theorem nat_env_consistent : forall na s t, Sort.is_propositional s = true ->
  @typing sprop_checker_flags (R.replay_guard find) Σ0 []
    t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros na s t hs ht.
  refine (LR.replay_consistency_production find Σ0 na s t eq_refl env0_wf_replay
           env0_axiom_free _ hs ht).
  (* [direct_okb] of the production instance, by computation. *)
  vm_compute. reflexivity.
Qed.
End ClosedNat.
