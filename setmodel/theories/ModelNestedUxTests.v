(* Distributed under the terms of the MIT license. *)
(** Run 29 (coordinator ruling 1, S3): tests of the fourth alternative
    [mvp_nested_fu_okb] of [mvp_env_okb_n] (switch [mvp_ux] of
    [mvp_hkcux_on]): an inner occurrence whose container arguments are
    block-free, possibly open in the enclosing λ.  The blocks are the run
    27 one-family blocks [r27_C3_blk F] with node field [F]:

    - B1 [sigT nat (λk. prod (T k) (ctxbox (λ_. nat) k))];
    - B2 the swapped product [prod (ctxbox (λ_. nat) k) (T k)];
    - B4 the closed index [prod (T 0) (ctxbox (λ_. nat) k)].

    The live gate accepts them; the frozen run 27 gate
    [mvp_env_okb_n_r27] and the run 27 arm [mvp_nested_fc_okb] (switch
    off) refuse them.  Refused neighbours: N3 a function type sibling
    (not a container argument), N5 the sibling under a second binder
    through [pbox] with a captured variable, N6 a block occurrence
    inside the block-free position.  For N6 only the new arm is
    evaluated: the earlier gate already takes about 20 s to refuse this
    block (measured, run 29), and the live gate is the earlier
    alternatives followed by the new arm.

    The tests live in their own file so that the compile time of
    [ModelNestedEnvTests] stays comparable with its baseline; each
    statement is checked once, by a VM cast. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv ModelNestedEnv
  ModelNestedEnvTests SupportedNestedSpec.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The old recogniser only narrows the widened one (not used by the
    proofs; kept here so that [NestedMvpIContainer] compiles as fast as
    before). *)
Lemma mvp_inner_occ_u_of Σ kn a : mvp_inner_occ Σ kn a = true -> mvp_inner_occ_u Σ kn a = true.
Proof.
  enough (H : forall a, (mvp_inner_occ Σ kn a = true -> mvp_inner_occ_u Σ kn a = true) /\
    forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_inner_occ Σ kn b = true -> mvp_inner_occ_u Σ kn b = true)
    by exact (proj1 (H a)).
  clear a. induction a using term_forall_list_ind.
  all: split; [|intros na0 sA0 sS0 A0 B0 b0 e; try discriminate].
  all: try (injection e; intros; subst; tauto).
  all: try discriminate.
  cbn [mvp_inner_occ mvp_inner_occ_u].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. rewrite h1 h3 andb_true_r /=.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) h2 x hx).
  have [IH1 IH2] : (mvp_inner_occ Σ kn x = true -> mvp_inner_occ_u Σ kn x = true) /\
    forall na sA sS A B b, x = tLambda na sA sS A B b -> mvp_inner_occ Σ kn b = true -> mvp_inner_occ_u Σ kn b = true.
  { clear -X hx. induction X; [destruct hx|destruct hx; [subst; assumption|auto]]. }
  move=> /orP [h|/orP [h|h]].
  - by rewrite h !orb_true_r.
  - by rewrite (IH1 h) !orb_true_r.
  - destruct x; try discriminate. move: h => /andP [/andP [ha hc] ht].
    by rewrite ha hc (IH2 _ _ _ _ _ _ eq_refl ht) /= !orb_true_r.
Qed.

Lemma mvp_lam_inner_occ_u_of Σ kn a : mvp_lam_inner_occ Σ kn a = true -> mvp_lam_inner_occ_u Σ kn a = true.
Proof. destruct a; try discriminate. cbn. move=> /andP [h1 h2]. by rewrite h1 (mvp_inner_occ_u_of _ _ _ h2). Qed.

Lemma mvp_inner_x_u_of Σ kn a : mvp_inner_x Σ kn a = true -> mvp_inner_x_u Σ kn a = true.
Proof.
  rewrite /mvp_inner_x /mvp_inner_x_u. move=> /orP [h|h].
  - by rewrite (mvp_inner_occ_u_of _ _ _ h).
  - by rewrite (mvp_lam_inner_occ_u_of _ _ _ h) orb_true_r.
Qed.

Module ModelNestedUxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
  Local Open Scope bs_scope.

  Definition r29_env := (r12_sig_name, InductiveDecl r12_sig_block) :: (r12_prod_name, InductiveDecl r12_prod_block) ::
    (ctxbox_name, InductiveDecl ctxbox_block) :: pbox_env.
  Definition r29_cb n := tInd (mkInd ctxbox_name 0) [] [r9_lam nmc_nat; n].
  Definition r29_E md := (nm_source, InductiveDecl md) :: r29_env.
  (** live gate, frozen run 27 gate *)
  Definition r29_V md := (E.mvp_env_okb_n [] (r29_E md), E.mvp_env_okb_n_r27 [] (r29_E md)).
  Definition r29_B1 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (tRel 0))))).
  Definition r29_B2 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (r29_cb (tRel 0)) (kidx_at (tRel 0))))).
  Definition r29_B4 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at idx_zero) (r29_cb (tRel 0))))).
  Definition r29_N3 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0))
    (tProd nm_name r12_t0 r12_t0 (kidx_at (tRel 0)) nmc_nat)))).
  Definition r29_N5 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (kidx_pbox (r9_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (tRel 1))))))).
  Definition r29_N6 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (kidx_at (tRel 0)))))).

  Example r29_S3_accepted : map r29_V [r29_B1; r29_B2; r29_B4] = [(true, false); (true, false); (true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, false); (true, false)]). Qed.

  (** Switch off: the run 27 arm (the same arm at [mvp_hkcx_on]) refuses. *)
  Example r29_S3_switch_off : map (E.mvp_nested_fc_okb [] r29_env nm_source) [r29_B1; r29_B2; r29_B4] = [false; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; false]). Qed.

  Example r29_S3_neighbours_refused :
    map r29_V [r29_N3; r29_N5] = [(false, false); (false, false)]
    /\ E.mvp_nested_fu_okb [] r29_env nm_source r29_N6 = false.
  Proof.
    split.
    - vm_cast_no_check (@eq_refl _ [(false, false); (false, false)]).
    - vm_cast_no_check (@eq_refl _ false).
  Qed.
End ModelNestedUxTests.
