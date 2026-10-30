(* Distributed under the terms of the MIT license. *)
(** * VGDeclInj.v — the injectivity of declarations the frozen-spine theory
    uses (WP-V2 §15, R1).  [wf Σ] gives it ([decl_inj_wf]); so does the
    body-stripped [nb Σ] of a well-formed [Σ] ([VGNb.decl_inj_nb]), which is
    in general NOT well formed (a later declaration may type check only by
    unfolding an earlier constant). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Record decl_inj {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Prop := {
  di_ind : forall ind mdecl idecl mdecl' idecl',
    declared_inductive Σ ind mdecl idecl -> declared_inductive Σ ind mdecl' idecl' ->
    mdecl = mdecl' /\ idecl = idecl';
  di_cst : forall c decl decl',
    declared_constant Σ c decl -> declared_constant Σ c decl' -> decl = decl'
}.

Lemma decl_inj_wf {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) : decl_inj Σ.
Proof.
  split.
  - intros ind m i m' i' D1 D2.
    destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) D1) (declared_inductive_to_gen (wfΣ := wfΣ) D2)) as [-> ->]. split; reflexivity.
  - intros c d d' D1 D2.
    exact (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) D1) (declared_constant_to_gen (wfΣ := wfΣ) D2)).
Qed.
