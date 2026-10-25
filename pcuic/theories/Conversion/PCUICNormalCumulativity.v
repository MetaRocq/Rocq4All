(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICNormalForms PCUICNormalFormEquality.
From Stdlib Require Import RelationClasses ssreflect ssrbool.
Set Default Goal Selector "!".

(** Experimental universe cumulativity on comparison normal forms.

    Conversion remains [normal_form_eqb]. Cumulativity orders Type universes
    and product codomains; product domains and global instances remain
    invariant. SProp and Prop remain separate, as in [leq_sort].

    This file proves properties of a total, structural comparison. Connecting
    it to cumulative typing and the raw-term checker is a separate obligation;
    the existing conversion-only typing relation is not changed here. *)

Definition normal_sort_leqb (phi : UnivConstraintSet.t) (s t : sort) : bool :=
  match s, t with
  | sSProp, sSProp | sProp, sProp => true
  | sType u, sType v => if leq_universe_dec phi u v then true else false
  | _, _ => false
  end.

Lemma normal_sort_leqb_spec phi s t :
  normal_sort_leqb phi s t = true <-> leq_sort phi s t.
Proof.
  destruct s, t; cbn [normal_sort_leqb leq_sort leq_sort_]; try tauto; try (split; [discriminate|contradiction]).
  match goal with |- context [leq_universe_dec phi ?u ?v] =>
    destruct (leq_universe_dec phi u v) as [h|h] end; split; intro e;
    try reflexivity; try exact h; try discriminate; contradiction.
Qed.



Lemma normal_sort_eqb_leqb phi s t :
  normal_sort_eqb phi s t = true -> normal_sort_leqb phi s t = true.
Proof. rw normal_sort_eqb_spec normal_sort_leqb_spec. apply eq_leq_sort. Qed.

Lemma normal_sort_leqb_trans phi s t u :
  normal_sort_leqb phi s t = true -> normal_sort_leqb phi t u = true ->
  normal_sort_leqb phi s u = true.
Proof. rw !normal_sort_leqb_spec. intros h h'. now transitivity t. Qed.

Lemma normal_sort_leqb_antisym phi s t :
  normal_sort_leqb phi s t = true -> normal_sort_leqb phi t s = true ->
  normal_sort_eqb phi s t = true.
Proof.
  rw !normal_sort_leqb_spec normal_sort_eqb_spec.
  apply leq_sort_antisym.
Qed.

Local Opaque normal_sort_leqb normal_sort_eqb normal_universe_eqb.

Fixpoint normal_form_leqb (phi : UnivConstraintSet.t) (x y : normal_form) : bool :=
  match x, y with
  | nfSort s, nfSort t => normal_sort_leqb phi s t
  | nfProd r sa sb a b, nfProd r' sa' sb' a' b' =>
      eqb r r' && normal_sort_eqb phi sa sa' && normal_sort_leqb phi sb sb'
        && normal_form_eqb phi a a' && normal_form_leqb phi b b'
  | _, _ => normal_form_eqb phi x y
  end.

(** A declarative specification of exactly the structural order above.
    In particular, this does not introduce cumulative inductive instances. *)
Inductive normal_form_cumul phi : normal_form -> normal_form -> Prop :=
| normal_cumul_conv x y :
    normal_form_eqb phi x y = true -> normal_form_cumul phi x y
| normal_cumul_sort s t :
    leq_sort phi s t -> normal_form_cumul phi (nfSort s) (nfSort t)
| normal_cumul_prod r r' sa sa' sb sb' a a' b b' :
    r = r' -> eq_sort phi sa sa' -> leq_sort phi sb sb' ->
    normal_form_eqb phi a a' = true -> normal_form_cumul phi b b' ->
    normal_form_cumul phi (nfProd r sa sb a b) (nfProd r' sa' sb' a' b').

Lemma normal_form_eqb_leqb phi x y :
  normal_form_eqb phi x y = true -> normal_form_leqb phi x y = true.
Proof.
  induction x in y |- *; destruct y; cbn [normal_form_leqb]; intro h;
    try exact h; try discriminate h.
  - apply normal_sort_eqb_leqb. exact h.
  - cbn [normal_form_eqb] in h.
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    repeat (apply andb_true_iff; split); eauto using normal_sort_eqb_leqb.
Qed.

Lemma normal_form_leqb_spec phi x y :
  normal_form_leqb phi x y = true <-> normal_form_cumul phi x y.
Proof.
  split.
  - induction x in y |- *; destruct y; cbn [normal_form_leqb]; intro h;
      try solve [apply normal_cumul_conv; exact h].
    + apply normal_cumul_sort. now apply normal_sort_leqb_spec.
    + repeat match goal with h : (_ && _) = true |- _ =>
        apply andb_true_iff in h; destruct h end.
      eapply normal_cumul_prod.
      * now apply eqb_eq.
      * now apply normal_sort_eqb_spec.
      * now apply normal_sort_leqb_spec.
      * eassumption.
      * eauto.
  - intro h. induction h.
    + now apply normal_form_eqb_leqb.
    + now apply normal_sort_leqb_spec.
    + cbn [normal_form_leqb]. subst r'.
      rw eqb_refl. repeat (apply andb_true_iff; split); try reflexivity; try assumption.
      * now apply normal_sort_eqb_spec.
      * now apply normal_sort_leqb_spec.
Qed.

Lemma normal_form_leqb_refl phi x : normal_form_leqb phi x x = true.
Proof. apply normal_form_eqb_leqb, normal_form_eqb_refl. Qed.

Lemma normal_form_leqb_trans phi x y z :
  normal_form_leqb phi x y = true -> normal_form_leqb phi y z = true ->
  normal_form_leqb phi x z = true.
Proof.
  induction x in y, z |- *; destruct y; cbn [normal_form_leqb]; intro h; try discriminate h;
    destruct z; cbn [normal_form_leqb]; intro h'; try discriminate h';
    try solve [eapply normal_form_eqb_trans; eassumption].
  - eapply normal_sort_leqb_trans; eassumption.
  - repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    repeat (apply andb_true_iff; split);
      eauto using normal_sort_eqb_trans, normal_sort_leqb_trans, normal_form_eqb_trans.
    match goal with h : eqb _ _ = true, h' : eqb _ _ = true |- _ =>
      apply eqb_eq in h, h'; subst; apply eqb_refl end.
Qed.

Lemma normal_form_leqb_antisym phi x y :
  normal_form_leqb phi x y = true -> normal_form_leqb phi y x = true ->
  normal_form_eqb phi x y = true.
Proof.
  induction x in y |- *; destruct y; cbn [normal_form_leqb]; intros h h';
    try exact h; try discriminate h.
  - apply normal_sort_leqb_antisym; assumption.
  - repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    cbn [normal_form_eqb]. repeat (apply andb_true_iff; split);
      eauto using normal_sort_leqb_antisym.
Qed.

(** Equivalent choices of normal forms preserve acceptance AND rejection. *)
Lemma normal_form_leqb_compat phi a a' b b' :
  normal_form_eqb phi a a' = true -> normal_form_eqb phi b b' = true ->
  normal_form_leqb phi a b = normal_form_leqb phi a' b'.
Proof.
  intros ha hb.
  destruct (normal_form_leqb phi a b) eqn:e, (normal_form_leqb phi a' b') eqn:e';
    try reflexivity.
  - assert (normal_form_leqb phi a' b' = true).
    { eapply normal_form_leqb_trans.
      - apply normal_form_eqb_leqb, normal_form_eqb_sym. exact ha.
      - eapply normal_form_leqb_trans; [exact e|now apply normal_form_eqb_leqb]. }
    congruence.
  - assert (normal_form_leqb phi a b = true).
    { eapply normal_form_leqb_trans; [now apply normal_form_eqb_leqb|].
      eapply normal_form_leqb_trans; [exact e'|].
      apply normal_form_eqb_leqb, normal_form_eqb_sym. exact hb. }
    congruence.
Qed.

#[global] Instance normal_form_cumul_preorder phi : PreOrder (normal_form_cumul phi).
Proof.
  split.
  - intros x. apply normal_form_leqb_spec, normal_form_leqb_refl.
  - intros x y z h h'. apply normal_form_leqb_spec.
    eapply normal_form_leqb_trans; apply normal_form_leqb_spec; eassumption.
Qed.

#[global] Instance normal_form_cumul_partial_order phi :
  PartialOrder (normal_form_eq phi) (normal_form_cumul phi).
Proof.
  intros x y. change (normal_form_eqb phi x y = true <->
    normal_form_cumul phi x y /\ normal_form_cumul phi y x).
  split.
  - intro h. split; apply normal_form_leqb_spec, normal_form_eqb_leqb.
    + exact h.
    + now apply normal_form_eqb_sym.
  - intros [h h']. apply normal_form_leqb_antisym;
      apply normal_form_leqb_spec; assumption.
Qed.
