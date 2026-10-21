(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelRel.

(** * Blocks of fixpoints in the model

    A block of fixpoints denotes the unique solution of its equations
    ([ModelInterp.fix_val]).  The solution is built by recursion on the
    values of the inductive type the block recurses on: the value at a
    constructor value is the block's branch for that constructor, read with
    the induction hypotheses bound to the values at the constructor's
    recursive arguments. *)

Module ModelFix (Import Z : IZFU).
Include ModelRel.ModelRel Z.
Import L.

Set Default Goal Selector "!".

(** ** Well-founded recursion

    Over the elements [t] of a predicate [L] with a well-founded relation
    [child], a step [H] that only reads its argument at the children of [t]
    determines a unique function [rval] with [rval t ≡ H t rval].  Its graph
    is the least relation closed under the step. *)

Section WfRec.
  Context {T : Set} (L : T -> SProp) (child : T -> T -> SProp).
  Context (hwf : forall P : T -> SProp,
    (forall t, L t -> (forall c, child c t -> P c) -> P t) -> forall t, L t -> P t).
  Context (H : T -> (T -> ZFSet) -> ZFSet).
  Context (Hext : forall t f f', L t -> (forall c, child c t -> f c ≡ f' c) -> H t f ≡ H t f').

  Definition rclosed (Q : T -> ZFSet -> SProp) : SProp :=
    forall t (f : T -> ZFSet), L t -> (forall c, child c t -> Q c (f c)) -> Q t (H t f).

  Definition rgraph (t : T) (y : ZFSet) : SProp := forall Q, rclosed Q -> Q t y.

  Lemma rgraph_closed : rclosed rgraph.
  Proof. intros t f hL hc Q hQ. apply hQ; [exact hL|]. intros c hcc. exact (hc c hcc Q hQ). Qed.

  Lemma rgraph_inv t y : rgraph t y ->
    L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f).
  Proof.
    intros h.
    pose (Q := fun t y => rgraph t y ∧
      (L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f))).
    assert (hQ : rclosed Q).
    { intros t' f hL hc. split.
      - apply rgraph_closed; [exact hL|]. intros c hcc. exact (fstS (hc c hcc)).
      - split; [exact hL|]. exists f. split; [intros c hcc; exact (fstS (hc c hcc))|reflexivity]. }
    exact (sndS (h Q hQ)).
  Qed.

  Definition rval (t : T) : ZFSet := ⋃ (ZFreplacement oneS (fun _ y => rgraph t y)).

  Lemma rval_of t y : rgraph t y -> (forall y', rgraph t y' -> y' ≡ y) -> rval t ≡ y.
  Proof.
    intros hy hu. unfold rval.
    assert (hex : ∀ x ∈ oneS, exU ZFSet (fun y => rgraph t y)).
    { intros _ _. exists y. split; [exact hy|]. intros y' hy'. exact (sym (hu y' hy')). }
    assert (e : ZFreplacement oneS (fun _ y => rgraph t y) ≡ setSingl y).
    { apply ZFext.
      - intros z hz. apply (ZFinreplacement _ _ _ hex) in hz. destruct hz as [_ [_ hz]].
        apply inSetSingl. exact (hu z hz).
      - intros z hz. apply inSetSingl in hz. apply (ZFinreplacement _ _ _ hex).
        exists ∅. split; [exact empty_in_oneS|]. exact (transpS (rgraph t) (sym hz) hy). }
    exact (trans (fequal ⋃ e) (union_singl y)).
  Qed.

  Lemma rgraph_unique : forall t, L t -> rgraph t (H t rval) ∧ (forall y, rgraph t y -> y ≡ H t rval).
  Proof.
    apply hwf. intros t hL IH.
    assert (hc : forall c, child c t -> rgraph c (rval c)).
    { intros c hcc. destruct (IH c hcc) as [h1 h2]. exact (transpS (rgraph c) (sym (rval_of _ _ h1 h2)) h1). }
    split; [exact (rgraph_closed t rval hL hc)|].
    intros y hy. destruct (rgraph_inv t y hy) as [_ [f [hf e]]]. refine (trans e _).
    apply Hext; [exact hL|]. intros c hcc. destruct (IH c hcc) as [h1 h2].
    exact (trans (h2 _ (hf c hcc)) (sym (rval_of _ _ h1 h2))).
  Qed.

  Lemma rval_eq t : L t -> rval t ≡ H t rval.
  Proof. intros hL. destruct (rgraph_unique t hL) as [h1 h2]. exact (rval_of _ _ h1 h2). Qed.

  (** What the step preserves, given it at the children, holds of [rval]. *)
  Lemma rval_in (P : T -> ZFSet -> SProp) :
    (forall t f, L t -> (forall c, child c t -> P c (f c)) -> P t (H t f)) ->
    forall t, L t -> P t (rval t).
  Proof.
    intros hP. apply hwf. intros t hL IH.
    refine (transpS (P t) (sym (rval_eq t hL)) _). exact (hP t rval hL IH).
  Qed.

  (** Any function that satisfies the equation is [rval]. *)
  Lemma rval_unique (F : T -> ZFSet) :
    (forall t, L t -> F t ≡ H t F) -> forall t, L t -> F t ≡ rval t.
  Proof.
    intros hF. apply hwf. intros t hL IH.
    refine (trans (hF t hL) (trans _ (sym (rval_eq t hL)))).
    apply Hext; [exact hL|]. exact IH.
  Qed.
End WfRec.

(** ** Induction on the values of a block

    The children of a value [x] of a block's [j]-th type are the values
    that every family [R] holds of when [x] is built from [R]'s values: the
    values of its recursive arguments, at the tuples of their domains.  On
    the least fixed point, they are well founded. *)

Lemma vagree_refl' w : vagree w w.
Proof. split; reflexivity. Qed.

Lemma vagree_trans'' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Definition bnode : Set := (nat * list ZFSet * ZFSet)%type.

Section BlockWf.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Context (hg0 : genv_ok g0).
  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Definition bchild (w : valuation) (c t : bnode) : SProp :=
    let '(j', a', x') := c in
    let '(j, a, x) := t in
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => forall R : vfam, vfam_inv R ->
        x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w a -> R w j' a' x'
    | None => TrueS
    end.

  Definition bL (w : valuation) (t : bnode) : SProp :=
    let '(j, a, x) := t in block_lfp g0 kn mdecl w j a x.

  Lemma block_wf_ind w (P : bnode -> SProp) :
    (forall t, bL w t -> (forall c, bchild w c t -> P c) -> P t) -> forall t, bL w t -> P t.
  Proof.
    intros hP.
    pose (R := fun w1 j a x => block_lfp g0 kn mdecl w1 j a x ∧ (vagree w1 w -> P (j, a, x))).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j a x [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j a x h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R (block_lfp g0 kn mdecl)) by (intros w1 j a x h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn mdecl R) R).
    { intros w1 j a x h. split.
      - apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
        exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w1 j a x h).
      - intros hw.
        have h1 := blockΨ_inv g0 kn mdecl hg0 R hRi w1 w hw j a x h.
        apply hP.
        + apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
          exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w j a x h1).
        + intros [[j2 a2] x2] hc. cbn in hc. unfold blockΨ in h1.
          destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h1].
          destruct h1 as [_ [_ [hx _]]].
          exact (sndS (hc R hRi hx) (vagree_refl' w)). }
    intros [[j a] x] hL.
    exact (sndS (block_lfp_least g0 kn mdecl R hRi hRc w j a x hL) (vagree_refl' w)).
  Qed.
End BlockWf.

End ModelFix.
