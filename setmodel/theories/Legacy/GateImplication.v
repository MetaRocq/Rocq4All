(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory SupportedSpec SupportedTyped SupportedDec NestedMvpTarget NestedMvpInfer.
From MetaRocq.PCUIC Require PCUICTyping PCUICGuard.
From MetaRocq.SetModel Require ModelNestedEnv NestedDirectConsistency ContFreshTyped.

(** * Comparing the encoding with direct interpretation

    Every plain block passes directly. On environments accepted by
    [mvp_env_okb], the exact remaining condition is [nested_reg_ok]:
    each block that needs the encoding must pass [nested_okcb].
    Well-formedness supplies registry freshness independently. See
    [GateGapWitnesses.v] for both accepted and rejected examples. *)

(** Run 317 (moved from [tests/Legacy/GateGapWitnesses.v], run 311): on the
    old nested disjuncts, [mvp_source_shapeb] gives [sprop_elim_proofsb]. *)
Lemma mvp_source_shapeb_sprop_elim md : mvp_source_shapeb md = true -> sprop_elim_proofsb md = true.
Proof.
  unfold mvp_source_shapeb, sprop_elim_proofsb.
  induction (ind_bodies md) as [|b bs IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h as [hb hbs]. apply andb_prop in hb as [hp _].
  rw (IH hbs). destruct (ind_sort b); cbn in hp |- *; try discriminate;
    destruct (ind_kelim b) as [[]|]; reflexivity.
Qed.

Module GateImplication (Import Z : IZFU) (Import C : ChoiceOp Z).
Module E := ModelNestedEnv.ModelNestedEnv Z C.
Module F := ContFreshTyped.ContFreshTyped Z C.
Module D := F.D.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** The blocks the old gate accepts only through a nested disjunct pass
    the direct per-block check. *)
Fixpoint nested_gap_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_gap_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     D.direct_blockb φ rest kn md = true) /\ nested_gap_ok φ rest
  end.

(** Run 317: [supported_declb] follows from [nested_okcb] (its first
    conjunct is [rel_blockb]).  [sprop_elim_proofsb] follows from
    [mvp_source_shapeb], the first conjunct of both old nested disjuncts
    (no longer needed by the direct check, kept as facts about the old
    gate). *)
Lemma nested_okcb_rel_blockb φ rest kn md :
  D.nested_okcb φ rest kn md = true -> rel_blockb kn md = true.
Proof.
  rw /D.nested_okcb /D.nested_okgb. by case: (rel_blockb kn md).
Qed.

Lemma nested_okcb_supported_declb φ rest kn md :
  D.nested_okcb φ rest kn md = true -> supported_declb kn md = true.
Proof.
  move=> h. by rw /supported_declb (nested_okcb_rel_blockb φ rest kn md h) !orbT.
Qed.

Lemma mvp_nested_okb_sprop_elim rest kn md :
  E.mvp_nested_okb rest kn md = true -> sprop_elim_proofsb md = true.
Proof.
  rw /E.mvp_nested_okb /E.mvp_nested_block_checksb. cbv zeta.
  case hs: (mvp_source_shapeb md) => h; [exact (mvp_source_shapeb_sprop_elim md hs)|discriminate h].
Qed.

Lemma mvp_nested_cap_okb_sprop_elim rest kn md :
  E.mvp_nested_cap_okb rest kn md = true -> sprop_elim_proofsb md = true.
Proof.
  rw E.mvp_nested_cap_okb_r30_eq /E.mvp_nested_cap_okb_r30 /E.mvp_nested_cap_checksb. cbv zeta.
  case hs: (mvp_source_shapeb md) => h; [exact (mvp_source_shapeb_sprop_elim md hs)|discriminate h].
Qed.

Lemma plain_blockb_direct φ rest kn md :
  E.plain_blockb kn md = true -> D.direct_blockb φ rest kn md = true.
Proof.
  rw /E.plain_blockb /plain_declb D.direct_blockb_spec.
  move=> /andP [_ ->]. reflexivity.
Qed.

Lemma mvp_nested_direct_blockb φ rest kn md :
  E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
  D.nested_okcb φ rest kn md = true -> D.direct_blockb φ rest kn md = true.
Proof.
  move=> _ hn. by rw D.direct_blockb_spec hn orbT.
Qed.

Fixpoint nested_reg_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_reg_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     D.nested_okcb φ rest kn md = true) /\ nested_reg_ok φ rest
  end.

Lemma nested_reg_ok_nested_gap_ok φ decls :
  nested_reg_ok φ decls -> nested_gap_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn [nested_reg_ok nested_gap_ok]. move=> [hreg hrr].
  split; [|exact (IH hrr)].
  move=> hp hd. exact (mvp_nested_direct_blockb φ rest kn md hd (hreg hp hd)).
Qed.

(** The direct check no longer tests [supported_declb]; the converse
    direction needs it as a premise (it follows from typing,
    [SupportedTyped.wf_supported]). *)
Lemma direct_blockb_nested_okcb φ rest kn md :
  supported_declb kn md = true ->
  E.plain_blockb kn md = false -> D.direct_blockb φ rest kn md = true ->
  D.nested_okcb φ rest kn md = true.
Proof.
  rw /E.plain_blockb /plain_declb D.direct_blockb_spec.
  move=> hs hp h. rw hs andTb in hp. rw hp orFb in h.
  exact h.
Qed.

Lemma nested_gap_ok_nested_reg_ok φ decls :
  ind_decls_all supported_decl decls -> nested_gap_ok φ decls -> nested_reg_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I| |].
  - intros hsd. apply IH. inversion hsd; assumption.
  - intros hsd. have hsr : ind_decls_all supported_decl rest by (inversion hsd; assumption).
    have hs : supported_decl kn md by (inversion hsd; assumption).
    cbn [nested_reg_ok nested_gap_ok]. move=> [hgap hr]. split; [|exact (IH hsr hr)].
    move=> hp hd. exact (direct_blockb_nested_okcb φ rest kn md (proj2 (supported_declb_spec _ _) hs) hp (hgap hp hd)).
Qed.

Lemma mvp_env_okb_nested_env_okcb φ decls :
  E.mvp_env_okb decls = true -> nested_gap_ok φ decls -> D.nested_env_okcb φ decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity|exact IH|].
  cbn [E.mvp_env_okb D.nested_env_okcb nested_gap_ok].
  move=> /andP [hd hr] [hgap hgr]. rw (IH hr hgr).
  case hp: (E.plain_blockb kn md) hd => /= hd.
  - by rw (plain_blockb_direct φ rest kn md hp).
  - by rw (hgap hp hd).
Qed.

Lemma nested_env_okcb_nested_gap_ok φ decls :
  D.nested_env_okcb φ decls = true -> nested_gap_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn [D.nested_env_okcb nested_gap_ok]. move=> /andP [hd hr].
  split; [intros _ _; exact hd|exact (IH hr)].
Qed.

Theorem mvp_env_okb_direct_okb_restricted (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  nested_gap_ok Σ.(universes).2 Σ.(declarations) ->
  D.direct_okb Σ = true.
Proof. rw D.direct_okb_spec. exact (mvp_env_okb_nested_env_okcb _ _). Qed.

Theorem mvp_env_okb_direct_okb (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  nested_reg_ok Σ.(universes).2 Σ.(declarations) ->
  D.direct_okb Σ = true.
Proof.
  move=> hold hreg. exact (mvp_env_okb_direct_okb_restricted Σ hold (nested_reg_ok_nested_gap_ok _ _ hreg)).
Qed.

(** Compatibility with the well-formed environment statement. The
    executable verdict now reads only the shape component. *)
Theorem mvp_env_okb_direct_okb_wf {cf : checker_flags} {pc : PositivityCriterion}
    {gc : PCUICGuard.GuardChecker} (Σ : global_env) :
  PCUICTyping.wf Σ ->
  E.mvp_env_okb Σ.(declarations) = true ->
  nested_reg_ok Σ.(universes).2 Σ.(declarations) ->
  D.direct_okb Σ = true.
Proof.
  intros _. exact (mvp_env_okb_direct_okb Σ).
Qed.

Theorem mvp_env_okb_direct_iff (Σ : global_env) :
  ind_decls_all supported_decl Σ.(declarations) ->
  E.mvp_env_okb Σ.(declarations) = true ->
  (D.direct_okb Σ = true <-> nested_reg_ok Σ.(universes).2 Σ.(declarations)).
Proof.
  intros hsd hold. split; [|exact (mvp_env_okb_direct_okb Σ hold)].
  rw D.direct_okb_spec. intros hd.
  exact (nested_gap_ok_nested_reg_ok _ _ hsd (nested_env_okcb_nested_gap_ok _ _ hd)).
Qed.

(** On a well-formed environment the premise is given by typing. *)
Theorem mvp_env_okb_direct_iff_wf {cf : checker_flags} {pc : PositivityCriterion}
    {gc : PCUICGuard.GuardChecker} (Σ : global_env) :
  PCUICTyping.wf Σ ->
  E.mvp_env_okb Σ.(declarations) = true ->
  (D.direct_okb Σ = true <-> nested_reg_ok Σ.(universes).2 Σ.(declarations)).
Proof.
  intros wfΣ. exact (mvp_env_okb_direct_iff Σ (wf_supported Σ wfΣ)).
Qed.

(** Boolean version, for [vm_compute] on a concrete environment. *)
Fixpoint nested_reg_okb φ (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => nested_reg_okb φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md || negb (E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md) ||
     D.nested_okcb φ rest kn md) && nested_reg_okb φ rest
  end.

Lemma nested_reg_okb_spec φ decls : nested_reg_okb φ decls = true -> nested_reg_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn [nested_reg_okb nested_reg_ok]. move=> /andP [hb hr]. split; [|exact (IH hr)].
  move=> hp hd. move: hb. by rw hp hd.
Qed.

Lemma nested_reg_ok_nested_reg_okb φ decls : nested_reg_ok φ decls -> nested_reg_okb φ decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; reflexivity|exact IH|].
  cbn [nested_reg_okb nested_reg_ok]. move=> [hb hr]. rw (IH hr) andbT.
  case hp: (E.plain_blockb kn md) => //=.
  case hd: (E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md) => //=.
  exact (hb hp hd).
Qed.

(** Every inductive block passes the plain disjunct. *)
Fixpoint plain_envb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => plain_envb rest
  | (kn, InductiveDecl md) :: rest =>
    E.plain_blockb kn md && plain_envb rest
  end.

Lemma plain_envb_mvp_env_okb decls : plain_envb decls = true -> E.mvp_env_okb decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity|exact IH|].
  cbn. move=> /andP [-> hr]. by rw (IH hr).
Qed.

Lemma plain_envb_nested_gap_ok φ decls : plain_envb decls = true -> nested_gap_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn. move=> /andP [hp hr]. split; [by rw hp|exact (IH hr)].
Qed.

(** The plain check suffices for direct acceptance. *)
Corollary plain_env_nested_env_okcb φ decls :
  plain_envb decls = true -> D.nested_env_okcb φ decls = true.
Proof.
  move=> h. exact (mvp_env_okb_nested_env_okcb φ decls
    (plain_envb_mvp_env_okb _ h) (plain_envb_nested_gap_ok _ _ h)).
Qed.

Corollary plain_env_direct_okb (Σ : global_env) :
  plain_envb Σ.(declarations) = true ->
  D.direct_okb Σ = true.
Proof.
  move=> h. exact (mvp_env_okb_direct_okb_restricted Σ
    (plain_envb_mvp_env_okb _ h) (plain_envb_nested_gap_ok _ _ h)).
Qed.

End GateImplication.
