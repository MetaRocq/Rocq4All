(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec NestedMutualSyntaxTests NestedMvpCompileTests
  NestedMvpInfer ModelNestedEnv ModelNestedEnvTests NestedDirectConsistency GateImplication.

(** * The old gate and the direct gate on W-style containers (runs 309, 310)

    [mvp_env_okb] (closed-mode nested disjunct [mvp_nested_okb]) accepts
    the nesting of [Tree] through the infinitely branching container
    [WTree A := wnode : (nat -> WTree A) -> WTree A].  Run 309 found that
    the direct gate [direct_okb] rejected it: the registration
    [cs_ofA (valtC φ)] did not register [WTree] (its recursive field is
    under a product), so [nested_okcb] failed on [Tree].  Run 310 extends
    the registration with the W-style field view [pviewF] (one product
    layer with a closed, block-free, small domain over a recursive
    occurrence), and the direct gate now accepts both environments.  The
    environment is axiom free and has an empty retroknowledge; its
    well-formedness is not proved here (the repository has no executable
    sound whole-environment checker), but the same definitions are accepted
    by the Rocq kernel ([Native] below). *)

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

Example wtree_Σ_direct_gate : D.direct_okb wtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

(** Both conjuncts: the registration check and the shape check. *)
Example wtree_Σ_cont :
  D.cont_okbA (D.valtC wtree_Σ.(universes).2) (Some wtree_Σ.(universes).2)
    wtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example wtree_Σ_shape : D.nested_env_okcb wtree_Σ.(universes).2 wtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example wtree_Σ_axiom_free : axiom_free wtree_Σ.
Proof. repeat constructor. Qed.

Example wtree_Σ_retro : wtree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

(** Run 310: [env_model] through [direct_model]; the only hypothesis left
    is the well-formedness [wf_ext] of the environment, which the
    repository cannot check executably. *)
Lemma wtree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (wtree_Σ, univs) ->
  D.env_model wtree_Σ.
Proof.
  intros h. exact (D.direct_model (wtree_Σ, univs) wtree_Σ_retro h wtree_Σ_axiom_free wtree_Σ_direct_gate).
Qed.

(** The universe-polymorphic variant is accepted as well. *)
Definition uwtree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := T.uwtree_env;
     retroknowledge := Retroknowledge.empty |}.

Example uwtree_Σ_old_gate : T.E.mvp_env_okb uwtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example uwtree_Σ_direct_gate : D.direct_okb uwtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

(** The hypothesis [nested_gap_ok] of [mvp_env_okb_direct_okb_restricted]
    holds on this environment since run 310 (run 309 proved its negation). *)
Module G := GateImplication.GateImplication Z C.

Example wtree_Σ_gap : G.nested_gap_ok wtree_Σ.(universes).2 wtree_Σ.(declarations).
Proof.
  unfold wtree_Σ, T.wtree_env, nmc_wt_env. cbn [declarations G.nested_gap_ok].
  repeat split; intros hp hn;
    first [vm_compute; reflexivity | revert hp hn; vm_compute; intros ? ?; discriminate].
Qed.

End GateImplicationCounterexample.
