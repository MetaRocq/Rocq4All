(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICNormalForms PCUICNormalFormEquality
  PCUICNormalCumulativity.
From Stdlib Require Import RelationClasses ssreflect ssrbool.
Set Default Goal Selector "!".

(** * Irrelevant universe variance on normal forms

    A cumulative inductive block may declare a universe position
    [Variance.Irrelevant].  This is how a Rocq template inductive is imported:
    one universe variable per template level, all irrelevant (see TO_REVIEW.md,
    "Template inductives").  Since [tInd] and [tConstruct] are always fully
    applied, the parameters an occurrence carries determine its sort, and the
    instance at an irrelevant position is redundant: [prod@{w,w} nat nat] and
    [prod@{Set,Set} nat nat] denote the same type.

    The comparison below is the variance-aware order on normal forms.  It
    erases the irrelevant positions of the instance of every [nfInd] and
    [nfConstruct] node, and then reuses [normal_form_eqb] and
    [normal_form_leqb] unchanged.  Relevant positions stay invariant, as in
    [normal_form_leqb]: covariant inductive cumulativity is not introduced
    here.  The comparison stays syntax directed: erasure is a structural
    pass, and the variance of a block is read from a lookup [vl], which a
    checker obtains from the declaration of the block ([ind_variance]).
    Without irrelevant positions erasure is the identity
    ([nf_erase_no_irrelevant]), so the existing comparators are recovered.

    Erased entries are replaced by [nfNil], which keeps the instance length. *)

Definition variance_lookup := inductive -> option (list Variance.t).

Fixpoint erase_instance (v : list Variance.t) (u : normal_form) : normal_form :=
  match v, u with
  | Variance.Irrelevant :: v, nfCons _ t => nfCons nfNil (erase_instance v t)
  | _ :: v, nfCons h t => nfCons h (erase_instance v t)
  | _, _ => u
  end.

Definition erase_at (vl : variance_lookup) (i : inductive) (u : normal_form) :=
  match vl i with
  | Some v => erase_instance v u
  | None => u
  end.

Fixpoint nf_erase (vl : variance_lookup) (x : normal_form) : normal_form :=
  match x with
  | nfProof a => nfProof (nf_erase vl a)
  | nfRel i => nfRel i
  | nfSort s => nfSort s
  | nfProd r sa sb a b => nfProd r sa sb (nf_erase vl a) (nf_erase vl b)
  | nfLambda r sa sb a b t =>
      nfLambda r sa sb (nf_erase vl a) (nf_erase vl b) (nf_erase vl t)
  | nfConst c u => nfConst c u
  | nfInd i u a => nfInd i (erase_at vl i u) (nf_erase vl a)
  | nfConstruct i k u a => nfConstruct i k (erase_at vl i u) (nf_erase vl a)
  | nfApp r sa sb f a b t =>
      nfApp r sa sb (nf_erase vl f) (nf_erase vl a) (nf_erase vl b) (nf_erase vl t)
  | nfCase i n r s u a ctx p bs c ts =>
      nfCase i n r s u (nf_erase vl a) (nf_erase vl ctx) (nf_erase vl p)
        (nf_erase vl bs) (nf_erase vl c) (nf_erase vl ts)
  | nfProj p u a s c => nfProj p u (nf_erase vl a) s (nf_erase vl c)
  | nfFix i ds a => nfFix i (nf_erase vl ds) (nf_erase vl a)
  | nfCoFix i ds a => nfCoFix i (nf_erase vl ds) (nf_erase vl a)
  | nfMfix r i s a b => nfMfix r i s (nf_erase vl a) (nf_erase vl b)
  | nfBranch ctx a t => nfBranch (nf_erase vl ctx) (nf_erase vl a) (nf_erase vl t)
  | nfAssum r s a => nfAssum r s (nf_erase vl a)
  | nfDef r s a t => nfDef r s (nf_erase vl a) (nf_erase vl t)
  | nfUniverse u => nfUniverse u
  | nfArg r sa sb a b t =>
      nfArg r sa sb (nf_erase vl a) (nf_erase vl b) (nf_erase vl t)
  | nfNil => nfNil
  | nfCons h t => nfCons (nf_erase vl h) (nf_erase vl t)
  end.

Definition normal_form_variance_eqb phi vl x y :=
  normal_form_eqb phi (nf_erase vl x) (nf_erase vl y).

Definition normal_form_variance_leqb phi vl x y :=
  normal_form_leqb phi (nf_erase vl x) (nf_erase vl y).

Section Properties.
Context (phi : UnivConstraintSet.t) (vl : variance_lookup).

Lemma normal_form_variance_eqb_refl x : normal_form_variance_eqb phi vl x x.
Proof. apply normal_form_eqb_refl. Qed.

Lemma normal_form_variance_eqb_sym x y :
  normal_form_variance_eqb phi vl x y -> normal_form_variance_eqb phi vl y x.
Proof. apply normal_form_eqb_sym. Qed.

Lemma normal_form_variance_eqb_trans x y z :
  normal_form_variance_eqb phi vl x y -> normal_form_variance_eqb phi vl y z ->
  normal_form_variance_eqb phi vl x z.
Proof. apply normal_form_eqb_trans. Qed.

Lemma normal_form_variance_leqb_refl x : normal_form_variance_leqb phi vl x x.
Proof. apply normal_form_leqb_refl. Qed.

Lemma normal_form_variance_leqb_trans x y z :
  normal_form_variance_leqb phi vl x y -> normal_form_variance_leqb phi vl y z ->
  normal_form_variance_leqb phi vl x z.
Proof. apply normal_form_leqb_trans. Qed.

Lemma normal_form_variance_leqb_antisym x y :
  normal_form_variance_leqb phi vl x y -> normal_form_variance_leqb phi vl y x ->
  normal_form_variance_eqb phi vl x y.
Proof. apply normal_form_leqb_antisym. Qed.

Lemma normal_form_variance_eqb_leqb x y :
  normal_form_variance_eqb phi vl x y -> normal_form_variance_leqb phi vl x y.
Proof. apply normal_form_eqb_leqb. Qed.

Lemma erase_instance_eqb v u u' :
  normal_form_eqb phi u u' -> normal_form_eqb phi (erase_instance v u) (erase_instance v u').
Proof.
  induction v as [|var v IH] in u, u' |- *; [easy|].
  destruct u, u'; cbn [normal_form_eqb]; intro h; try discriminate;
    try (destruct var; exact h).
  apply andb_true_iff in h as [hh ht].
  destruct var; cbn [erase_instance normal_form_eqb]; apply andb_true_iff;
    (split; [first [exact hh|reflexivity]|now apply IH]).
Qed.

(** Erasure respects equality: the variance-aware comparison contains the
    invariant one. *)
Lemma nf_erase_eqb x y :
  normal_form_eqb phi x y -> normal_form_eqb phi (nf_erase vl x) (nf_erase vl y).
Proof.
  unfold is_true.
  induction x in y |- *; destruct y; cbn [nf_erase normal_form_eqb]; intro h;
    try discriminate; try exact h;
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end;
    try match goal with H : eqb ?i ?i' = true |- context [erase_at _ ?i _] =>
      apply eqb_eq in H; subst i'; unfold erase_at; destruct (vl i) end;
    try match goal with H : normal_form_eqb phi ?x ?y = true
        |- context [erase_instance ?v ?x] =>
      rw (erase_instance_eqb v x y H); clear H end;
    repeat match goal with H : normal_form_eqb phi ?x ?y = true,
        IH : forall y, normal_form_eqb phi ?x y = true -> _ |- _ =>
      rw (IH _ H); clear H end;
    repeat match goal with H : ?b = true |- context [?b] => rw H; clear H end;
    rw ?eqb_refl ?andb_true_r; reflexivity.
Qed.

Lemma normal_form_eqb_variance_eqb x y :
  normal_form_eqb phi x y -> normal_form_variance_eqb phi vl x y.
Proof. apply nf_erase_eqb. Qed.

Lemma normal_form_leqb_variance_leqb x y :
  normal_form_leqb phi x y -> normal_form_variance_leqb phi vl x y.
Proof.
  unfold normal_form_variance_leqb, is_true.
  induction x in y |- *; destruct y; cbn [nf_erase normal_form_leqb]; intro h;
    try exact h; try (apply (nf_erase_eqb _ _ h)).
  repeat match goal with h : (_ && _) = true |- _ =>
    apply andb_true_iff in h; destruct h end.
  repeat match goal with H : normal_form_leqb phi ?x ?y = true,
      IH : forall y, normal_form_leqb phi ?x y = true -> _ |- _ =>
    rw (IH _ H); clear H end.
  repeat match goal with H : normal_form_eqb phi ?x ?y = true |- _ =>
    rw (nf_erase_eqb x y H); clear H end.
  repeat match goal with H : ?b = true |- context [?b] => rw H; clear H end.
  reflexivity.
Qed.

(** Without irrelevant positions, erasure is the identity, so the
    variance-aware comparison is exactly the invariant one. *)
Lemma erase_instance_no_irrelevant v u :
  ~ In Variance.Irrelevant v -> erase_instance v u = u.
Proof.
  induction v as [|var v IH] in u |- *; [easy|].
  intro hin. destruct u; cbn; try (destruct var; reflexivity).
  destruct var; [now (exfalso; apply hin; left)| |];
    rw IH; [|reflexivity| |reflexivity]; intro h; apply hin; now right.
Qed.

Lemma nf_erase_no_irrelevant x :
  (forall i v, vl i = Some v -> ~ In Variance.Irrelevant v) -> nf_erase vl x = x.
Proof.
  intro hvl.
  assert (he : forall i u, erase_at vl i u = u).
  { intros i u. unfold erase_at. destruct (vl i) eqn:e; [|reflexivity].
    eapply erase_instance_no_irrelevant, hvl, e. }
  induction x; cbn [nf_erase]; rw ?he; congruence.
Qed.

(** Two instances of a block that agree at every relevant position become
    syntactically equal after erasure. *)
Lemma erase_instance_agree v u u' :
  #|v| = #|u| -> #|u| = #|u'| ->
  (forall k var, nth_error v k = Some var -> var <> Variance.Irrelevant ->
     nth_error u k = nth_error u' k) ->
  erase_instance v (normal_instance u) = erase_instance v (normal_instance u').
Proof.
  induction v as [|var v IH] in u, u' |- *; intros hl hl' hag.
  - destruct u, u'; cbn in *; congruence.
  - destruct u as [|l u], u' as [|l' u']; cbn in hl, hl'; try congruence.
    cbn [normal_instance erase_instance].
    rw (IH u u'); [lia|lia| |].
    + intros k var' h hne. exact (hag (S k) var' h hne).
    + destruct var; [reflexivity| |];
        (assert (l = l') as -> by (specialize (hag 0 _ eq_refl); cbn in hag;
          (unshelve epose proof (hag _) as hag; [discriminate|]); congruence));
        reflexivity.
Qed.

Theorem normal_form_variance_eqb_ind i v u u' a :
  vl i = Some v -> #|v| = #|u| -> #|u| = #|u'| ->
  (forall k var, nth_error v k = Some var -> var <> Variance.Irrelevant ->
     nth_error u k = nth_error u' k) ->
  normal_form_variance_eqb phi vl
    (nfInd i (normal_instance u) a) (nfInd i (normal_instance u') a).
Proof.
  intros hv hl hl' hag. unfold normal_form_variance_eqb. cbn [nf_erase].
  unfold erase_at. rw hv (erase_instance_agree v u u' hl hl' hag).
  apply normal_form_eqb_refl.
Qed.

Theorem normal_form_variance_eqb_construct i k v u u' a :
  vl i = Some v -> #|v| = #|u| -> #|u| = #|u'| ->
  (forall n var, nth_error v n = Some var -> var <> Variance.Irrelevant ->
     nth_error u n = nth_error u' n) ->
  normal_form_variance_eqb phi vl
    (nfConstruct i k (normal_instance u) a) (nfConstruct i k (normal_instance u') a).
Proof.
  intros hv hl hl' hag. unfold normal_form_variance_eqb. cbn [nf_erase].
  unfold erase_at. rw hv (erase_instance_agree v u u' hl hl' hag).
  apply normal_form_eqb_refl.
Qed.

End Properties.
