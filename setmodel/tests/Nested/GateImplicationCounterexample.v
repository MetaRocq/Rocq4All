(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec NestedMutualSyntaxTests NestedMvpCompileTests
  NestedMvpInfer ModelNestedEnv ModelNestedEnvTests NestedDirectConsistency GateImplication.

(** * The old gate does not imply the direct gate (run 309)

    [mvp_env_okb] (closed-mode nested disjunct [mvp_nested_okb]) accepts
    the nesting of [Tree] through the infinitely branching container
    [WTree A := wnode : (nat -> WTree A) -> WTree A], whereas the direct
    gate [direct_okb] rejects it: the registration [cs_ofA (valtC φ)]
    does not register [WTree] (its recursive field is under a product), so
    [nested_okcb] fails on [Tree].  The environment is axiom free and has
    an empty retroknowledge; its well-formedness is not proved here (the
    repository has no executable sound whole-environment checker), but the
    same definitions are accepted by the Rocq kernel ([Native] below). *)

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

#[local] Set Warnings "-register-all".
Module Native.
  Inductive WTree (A : Type) : Type := wnode : (nat -> WTree A) -> WTree A.
  Inductive Tree : Type := node : WTree Tree -> Tree.
End Native.

Module GateImplicationCounterexample (Import Z : IZFU) (Import C : ChoiceOp Z).
Module T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.

Definition wtree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := T.wtree_env;
     retroknowledge := Retroknowledge.empty |}.

Example wtree_Σ_old_gate : T.E.mvp_env_okb wtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example wtree_Σ_direct_gate : D.direct_okb wtree_Σ = false.
Proof. vm_compute. reflexivity. Qed.

(** The failing conjunct is the shape check, not the registration check. *)
Example wtree_Σ_cont :
  D.cont_okbA (D.valtC wtree_Σ.(universes).2) (Some wtree_Σ.(universes).2)
    wtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example wtree_Σ_shape : D.nested_env_okcb wtree_Σ.(universes).2 wtree_Σ.(declarations) = false.
Proof. vm_compute. reflexivity. Qed.

Example wtree_Σ_axiom_free : axiom_free wtree_Σ.
Proof. repeat constructor. Qed.

Example wtree_Σ_retro : wtree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

(** The universe-polymorphic variant is rejected the same way. *)
Definition uwtree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := T.uwtree_env;
     retroknowledge := Retroknowledge.empty |}.

Example uwtree_Σ_old_gate : T.E.mvp_env_okb uwtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example uwtree_Σ_direct_gate : D.direct_okb uwtree_Σ = false.
Proof. vm_compute. reflexivity. Qed.

(** The hypothesis [nested_gap_ok] of [mvp_env_okb_direct_okb_restricted]
    fails exactly on this environment: it cannot be dropped. *)
Module G := GateImplication.GateImplication Z C.

Example wtree_Σ_gap : ~ G.nested_gap_ok wtree_Σ.(universes).2 wtree_Σ.(declarations).
Proof.
  assert (e : G.direct_blockb wtree_Σ.(universes).2 nmc_wt_env nm_source nmc_wtree_block = false)
    by (vm_compute; reflexivity).
  assert (hp : G.E.plain_blockb nm_source nmc_wtree_block = false) by (vm_compute; reflexivity).
  assert (hn : G.E.mvp_nested_okb nmc_wt_env nm_source nmc_wtree_block = true)
    by (vm_compute; reflexivity).
  revert e. generalize (wtree_Σ.(universes).2). intros φ e.
  unfold wtree_Σ, T.wtree_env. cbn [declarations G.nested_gap_ok]. intros [h _].
  specialize (h hp). rewrite hn in h. rewrite (h eq_refl) in e. discriminate.
Qed.

End GateImplicationCounterexample.
