(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory SupportedDec NestedMvpTarget NestedMvpInfer.
From MetaRocq.SetModel Require ModelNestedEnv NestedDirectConsistency.

(** * The old gate and the direct gate (run 309)

    The full implication [mvp_env_okb Σ.(declarations) = true -> direct_okb Σ = true]
    is FALSE: [tests/Nested/GateImplicationCounterexample.v] gives an axiom
    free environment (empty retroknowledge, kernel-accepted definitions)
    nesting [Tree] through [WTree A := wnode : (nat -> WTree A) -> WTree A],
    accepted by the closed-mode nested disjunct [mvp_nested_okb] of the
    old gate and rejected by [nested_env_okcb] (the container is not
    registered by [cs_ofA (valtC φ)]).

    What holds is proved here: the old gate gives the direct gate block by
    block on its plain disjunct; the two direct-gate facts the old gate
    does not provide are explicit hypotheses:
    - [cont_okbA] (freshness of every later name against the registered
      containers), which the old gate never checks;
    - [nested_gap_ok]: on a block accepted by the old gate only through a
      nested disjunct, the direct per-block check.  The counterexample
      shows this hypothesis cannot be dropped;
    - [plain_proofs_ok]: a block accepted by the plain disjunct passes
      [sprop_elim_proofsb].  The plain disjunct no longer contains this
      test (strict propositions with fields supplied by the result
      indices are plain), while the direct gate still asks it of every
      block.

    Run 317: [mvp_env_okb_direct_okb] weakens [nested_gap_ok] to
    [nested_reg_ok], which only asks for the registration check
    [nested_okcb] on those blocks; the other two conjuncts follow from the
    old gate in both modes.  It keeps [cont_okbA] and [plain_proofs_ok]. *)

(** Run 317 (moved from [tests/Nested/GateGapWitnesses.v], run 311): on the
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
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** The direct per-block check of [nested_env_okcb]. *)
Definition direct_blockb φ rest kn md : bool :=
  supported_declb kn md && sprop_elim_proofsb md &&
  (plain_positivityb kn md || D.nested_okcb φ rest kn md).

(** The blocks the old gate accepts only through a nested disjunct pass
    the direct per-block check. *)
Fixpoint nested_gap_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_gap_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     direct_blockb φ rest kn md = true) /\ nested_gap_ok φ rest
  end.

(** The blocks the old gate accepts through its plain disjunct pass
    [sprop_elim_proofsb], which the direct gate asks of every block. *)
Fixpoint plain_proofs_ok (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => plain_proofs_ok rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = true -> sprop_elim_proofsb md = true) /\ plain_proofs_ok rest
  end.

(** Run 317: the per-block conjuncts of the direct check that the old
    nested disjuncts give.  [supported_declb] follows from [nested_okcb]
    (its first conjunct is [rel_blockb]); [sprop_elim_proofsb] follows from
    [mvp_source_shapeb], the first conjunct of both nested disjuncts. *)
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

(** Both modes: on a block the old gate accepts through a nested disjunct,
    [nested_okcb] alone gives the direct per-block check. *)
Lemma mvp_nested_direct_blockb φ rest kn md :
  E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
  D.nested_okcb φ rest kn md = true -> direct_blockb φ rest kn md = true.
Proof.
  move=> hd hn. rw /direct_blockb (nested_okcb_supported_declb φ rest kn md hn) hn orbT andbT /=.
  case/orP: hd => [h|h]; [exact (mvp_nested_okb_sprop_elim _ _ _ h)|exact (mvp_nested_cap_okb_sprop_elim _ _ _ h)].
Qed.

(** Plain case: the plain disjunct with [sprop_elim_proofsb] is the direct
    per-block check. *)
Lemma plain_blockb_direct φ rest kn md :
  E.plain_blockb kn md = true -> sprop_elim_proofsb md = true ->
  direct_blockb φ rest kn md = true.
Proof.
  rw /E.plain_blockb /plain_declb /direct_blockb. move=> h ->.
  move: h. case: (supported_declb kn md) => //=.
  by case: (plain_positivityb kn md).
Qed.

Lemma nested_env_okcb_cons φ kn md rest :
  D.nested_env_okcb φ ((kn, InductiveDecl md) :: rest) =
  direct_blockb φ rest kn md && D.nested_env_okcb φ rest.
Proof.
  rw /= /direct_blockb.
  case: (supported_declb kn md); case: (sprop_elim_proofsb md);
    case: (plain_positivityb kn md); case: (D.nested_okcb φ rest kn md); reflexivity.
Qed.

(** The environment induction. *)
Lemma mvp_env_okb_nested_env_okcb φ decls :
  E.mvp_env_okb decls = true -> nested_gap_ok φ decls -> plain_proofs_ok decls ->
  D.nested_env_okcb φ decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. exact IH.
  - cbn [E.mvp_env_okb nested_gap_ok plain_proofs_ok]. rw nested_env_okcb_cons.
    move=> /andP [hd hr] [hgap hgr] [hpp hpr]. rw (IH hr hgr hpr) andbT.
    case hp: (E.plain_blockb kn md) hd => /= hd.
    + exact (plain_blockb_direct φ rest kn md hp (hpp hp)).
    + exact (hgap hp hd).
Qed.

(** The restricted implication. *)
Theorem mvp_env_okb_direct_okb_restricted (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  D.cont_okbA (D.valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true ->
  nested_gap_ok Σ.(universes).2 Σ.(declarations) ->
  plain_proofs_ok Σ.(declarations) ->
  D.direct_okb Σ = true.
Proof.
  move=> hold hcont hgap hpp. rw /D.direct_okb hcont /=.
  exact (mvp_env_okb_nested_env_okcb _ _ hold hgap hpp).
Qed.

(** * Run 317: the implication with hypothesis [nested_reg_ok]

    [nested_gap_ok] asks for the whole direct per-block check on the blocks
    the old gate accepts only through a nested disjunct.  Of its three
    conjuncts, [supported_declb] and [sprop_elim_proofsb] follow from the
    old gate ([mvp_nested_direct_blockb]); only the registration check
    [nested_okcb] is left as a hypothesis. *)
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
  E.mvp_env_okb decls = true -> nested_reg_ok φ decls -> nested_gap_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn [E.mvp_env_okb nested_reg_ok nested_gap_ok]. move=> /andP [_ hr] [hreg hrr].
  split; [|exact (IH hr hrr)].
  move=> hp hd. exact (mvp_nested_direct_blockb φ rest kn md hd (hreg hp hd)).
Qed.

(** The implication. *)
Theorem mvp_env_okb_direct_okb (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  D.cont_okbA (D.valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true ->
  nested_reg_ok Σ.(universes).2 Σ.(declarations) ->
  plain_proofs_ok Σ.(declarations) ->
  D.direct_okb Σ = true.
Proof.
  move=> hold hcont hreg hpp. exact (mvp_env_okb_direct_okb_restricted Σ hold hcont
    (nested_reg_ok_nested_gap_ok _ _ hold hreg) hpp).
Qed.

(** The new hypothesis is weaker than the old one: on a block that fails
    [plain_blockb] but passes [direct_blockb], [plain_positivityb] fails
    (the other two conjuncts of [plain_blockb] hold), so [nested_okcb]
    holds. *)
Lemma direct_blockb_nested_okcb φ rest kn md :
  E.plain_blockb kn md = false -> direct_blockb φ rest kn md = true -> D.nested_okcb φ rest kn md = true.
Proof.
  rw /E.plain_blockb /plain_declb /direct_blockb.
  case: (supported_declb kn md); case: (sprop_elim_proofsb md);
    case: (plain_positivityb kn md); case: (D.nested_okcb φ rest kn md); by [].
Qed.

Lemma nested_gap_ok_nested_reg_ok φ decls : nested_gap_ok φ decls -> nested_reg_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn [nested_reg_ok nested_gap_ok]. move=> [hgap hr]. split; [|exact (IH hr)].
  move=> hp hd. exact (direct_blockb_nested_okcb φ rest kn md hp (hgap hp hd)).
Qed.

(** So, under the old gate, [nested_reg_ok] and [nested_gap_ok] are
    equivalent ([nested_reg_ok_nested_gap_ok], [nested_gap_ok_nested_reg_ok]);
    [mvp_env_okb_direct_okb_restricted] is the new theorem composed with
    [nested_gap_ok_nested_reg_ok], and conversely. *)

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

(** Every inductive block passes the plain disjunct and [sprop_elim_proofsb]. *)
Fixpoint plain_envb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => plain_envb rest
  | (kn, InductiveDecl md) :: rest =>
    E.plain_blockb kn md && sprop_elim_proofsb md && plain_envb rest
  end.

Lemma plain_envb_mvp_env_okb decls : plain_envb decls = true -> E.mvp_env_okb decls = true.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity|exact IH|].
  cbn. move=> /andP [/andP [-> _] hr]. by rw (IH hr).
Qed.

Lemma plain_envb_nested_gap_ok φ decls : plain_envb decls = true -> nested_gap_ok φ decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn. move=> /andP [/andP [hp _] hr]. split; [by rw hp|exact (IH hr)].
Qed.

Lemma plain_envb_plain_proofs_ok decls : plain_envb decls = true -> plain_proofs_ok decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [intros; exact I|exact IH|].
  cbn. move=> /andP [/andP [_ hs] hr]. split; [intros _; exact hs|exact (IH hr)].
Qed.

(** On plain environments, the old gate gives the shape half of the direct
    gate with no further hypothesis, and the direct gate given [cont_okbA]. *)
Corollary plain_env_nested_env_okcb φ decls :
  plain_envb decls = true -> D.nested_env_okcb φ decls = true.
Proof.
  move=> h. exact (mvp_env_okb_nested_env_okcb φ decls
    (plain_envb_mvp_env_okb _ h) (plain_envb_nested_gap_ok _ _ h)
    (plain_envb_plain_proofs_ok _ h)).
Qed.

Corollary plain_env_direct_okb (Σ : global_env) :
  plain_envb Σ.(declarations) = true ->
  D.cont_okbA (D.valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true ->
  D.direct_okb Σ = true.
Proof.
  move=> h hcont. exact (mvp_env_okb_direct_okb_restricted Σ
    (plain_envb_mvp_env_okb _ h) hcont (plain_envb_nested_gap_ok _ _ h)
    (plain_envb_plain_proofs_ok _ h)).
Qed.

End GateImplication.
