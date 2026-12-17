(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelAccess ModelParamAcc.

(** * Accessibility of a match on a scrutinee free of the family (run 279)

    Run 279 (attempt 2 of T1): read as a virtual block member, the parameter
    [P] of [convSpec0] occurs in [All_local_env (lift_typing0 (P Σ Γ))]; after
    eta, delta and beta the family body of [All_local_env] is a pair whose
    first component is the match of [option_default] on [j_term j], with a
    [P]-occurrence in one branch.  The block check has no class for a match;
    this file gives its semantic half: a [case_sel] on a scrutinee that does
    not depend on the family is accessible when every branch is, with the
    supports themselves selected by the same scrutinee. *)

Module ModelCaseAcc (Import Z : IZFU).
Module PA := ModelParamAcc.ModelParamAcc Z.
Import PA. Import PA.AC. Import PA.AC.L.
Set Default Goal Selector "!".

Lemma ctor_guard_uniq cv j k : ctor_guard j cv -> ctor_guard k cv -> j ≡ k.
Proof.
  intros [[e he]|hj] hk.
  - exact (sym (ctor_guard_pair j k e (transpS (ctor_guard k) he hk))).
  - destruct j as [|j]; [|destruct hj].
    exact (sym (ctor_guard_empty k (transpS (ctor_guard k) hj hk))).
Qed.

Lemma case_sel_at cv k vals : ctor_guard k cv -> k < #|vals| -> case_sel cv vals ≡ nth k vals ∅.
Proof.
  intros hk hl. unfold case_sel, mapi. apply choose_eq.
  - apply (mapi_rec_guards (fun j => j ≡ k)).
    + intros j hj. exact (ctor_guard_uniq cv j k hj hk).
    + intros j hj _ _. rw Nat.sub_0_r. destruct hj. reflexivity.
  - apply (mapi_rec_some _ _ _ 0 k); [exact hk|lia|lia|now rw Nat.sub_0_r].
Qed.

Lemma in_select_mapi cv vals n x : x ∈ select (mapi_rec (fun k y => (ctor_guard k cv, y)) vals n) ->
  exS nat (fun k => ctor_guard (n + k) cv ∧ x ≡ nth k vals ∅).
Proof.
  induction vals as [|y vals IH] in n |- *; cbn; intros hx; [destruct (ZFinempty _ hx)|].
  apply inSetUnion in hx. destruct hx as [hx|hx].
  - apply ZFincomp in hx. destruct hx as [hx hg]. apply inSetSingl in hx.
    exists 0. rw Nat.add_0_r. split; [exact hg|exact hx].
  - destruct (IH (S n) hx) as [k [hg e]]. exists (S k).
    rw Nat.add_succ_r. split; [exact hg|exact e].
Qed.

Lemma in_case_sel cv vals x : x ∈ case_sel cv vals ->
  exS nat (fun k => ctor_guard k cv ∧ x ∈ nth k vals ∅).
Proof.
  unfold case_sel, choose, mapi. intros hx. apply ZFinunion in hx. destruct hx as [y [hy hxy]].
  destruct (in_select_mapi cv vals 0 y hy) as [k [hg e]]. exists k.
  split; [exact hg|]. exact (transpS (fun s => x ∈ s) e hxy).
Qed.

Lemma select_mapi_small n cv l j : (forall y, In y l -> y ∈ 𝕍 n) ->
  select (mapi_rec (fun k y => (ctor_guard k cv, y)) l j) ∈ 𝕍 n
  ∧ (∀ a ∈ select (mapi_rec (fun k y => (ctor_guard k cv, y)) l j), a ∈ 𝕍 n).
Proof.
  induction l as [|y l IH] in j |- *; cbn; intros hl.
  - split; [apply empty_in_univ|intros a ha; destruct (ZFinempty _ ha)].
  - have hy : y ∈ 𝕍 n := hl y (or_introl eq_refl).
    destruct (IH (S j) (fun z hz => hl z (or_intror hz))) as [h1 h2]. split.
    + apply setUnion_typing; [|exact h1].
      apply (ZFuniv_trans _ _ (𝒫 (setSingl y))); [|apply ZFuniv_power, ZFuniv_pair; exact hy].
      apply ZFinpower. intros z hz. apply ZFincomp in hz. exact (fstS hz).
    + intros a ha. apply inSetUnion in ha. destruct ha as [ha|ha]; [|exact (h2 a ha)].
      apply ZFincomp in ha. destruct ha as [ha _]. apply inSetSingl in ha.
      exact (transpS (fun s => s ∈ 𝕍 n) (sym ha) hy).
Qed.

Lemma small_case_sel_gen n cv vals : (forall y, In y vals -> y ∈ 𝕍 n) -> case_sel cv vals ∈ 𝕍 n.
Proof.
  intros hv. unfold case_sel, choose, mapi.
  destruct (select_mapi_small n cv vals 0 hv) as [h1 h2]. exact (union_in_univ n _ h1 h2).
Qed.

Section CaseAcc.
Context (n : nat) (cv : ZFSet) (m : nat) (F : nat -> (ZFSet -> ZFSet) -> ZFSet) (A : ZFSet)
  (B : nat -> ZFSet -> ZFSet) (g : nat -> ZFSet -> ZFSet -> ZFSet)
  (hacc : forall k, k < m -> AccR n (F k) A (B k) (g k)).

Let sel (f : nat -> ZFSet) : ZFSet := case_sel cv (map f (seq 0 m)).

Lemma nth_map_seq (f : nat -> ZFSet) k : k < m -> nth k (map f (seq 0 m)) ∅ = f k.
Proof.
  intros h. rw (nth_indep _ ∅ (f 0)); [rw length_map length_seq; exact h|].
  rw map_nth seq_nth; [exact h|]. reflexivity.
Qed.

Lemma sel_at (f : nat -> ZFSet) k : ctor_guard k cv -> k < m -> sel f ≡ f k.
Proof.
  intros hk h. unfold sel. rw -(nth_map_seq f k h).
  apply case_sel_at; [exact hk|]. rw length_map length_seq. exact h.
Qed.

Lemma acc_case_sel : AccR n (fun X => sel (fun k => F k X)) A (fun x => sel (fun k => B k x))
  (fun x b => sel (fun k => g k x b)).
Proof.
  intros X hX x hx. unfold sel in hx. destruct (in_case_sel _ _ _ hx) as [k [hg hxk]].
  destruct (Nat.lt_ge_cases k m) as [hk|hk];
    [|rw nth_overflow in hxk; [rw length_map length_seq; exact hk|]; destruct (ZFinempty _ hxk)].
  rw (nth_map_seq (fun k => F k X) k hk) in hxk.
  have eB := sel_at (fun k => B k x) k hg hk.
  have eg : forall b, sel (fun k => g k x b) ≡ g k x b := fun b => sel_at (fun k => g k x b) k hg hk.
  destruct (hacc k hk X hX x hxk) as [hB [hgx hc]].
  split; [|split].
  - exact (transpS (fun s => s ⊂ A) (sym eB) hB).
  - intros b hb. apply (transpS (fun s => b ∈ s) eB) in hb.
    exact (transpS (InT X) (sym (eg b)) (hgx b hb)).
  - intros X' hX' hit. refine (transpS (fun s => x ∈ s) (sym (sel_at (fun k => F k X') k hg hk)) _).
    apply (hc X' hX'). intros b hb.
    exact (transpS (InT X') (eg b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
Qed.

(** Smallness: a match whose branches are all small is small. *)
Lemma small_case_sel (f : nat -> ZFSet) : (forall k, k < m -> f k ∈ 𝕍 n) -> sel f ∈ 𝕍 n.
Proof.
  intros hf. unfold sel. apply small_case_sel_gen. intros y hy.
  apply in_map_iff in hy. destruct hy as [k [<- hk]]. apply in_seq in hk. apply hf. lia.
Qed.
End CaseAcc.

Lemma mapi_rec_seq {T U : Type} (f : nat -> T -> U) (d : T) l j :
  mapi_rec f l j = map (fun k => f k (nth (k - j) l d)) (seq j #|l|).
Proof.
  induction l as [|y l IH] in j |- *; cbn; [reflexivity|].
  rw Nat.sub_diag IH. f_equal. apply map_ext_in. intros k hk. apply in_seq in hk.
  now replace (k - j) with (S (k - S j)) by lia.
Qed.

(** The form [interp] gives a match ([case_val]): branches indexed by [mapi]. *)
Lemma acc_case_mapi {T : Type} (d : T) n cv (brs : list T) (F : nat -> T -> (ZFSet -> ZFSet) -> ZFSet)
  A (B : nat -> T -> ZFSet -> ZFSet) (g : nat -> T -> ZFSet -> ZFSet -> ZFSet) :
  (forall k, k < #|brs| -> AccR n (F k (nth k brs d)) A (B k (nth k brs d)) (g k (nth k brs d))) ->
  AccR n (fun X => case_sel cv (mapi (fun k b => F k b X) brs)) A
    (fun x => case_sel cv (mapi (fun k b => B k b x) brs))
    (fun x y => case_sel cv (mapi (fun k b => g k b x y) brs)).
Proof.
  intros h. unfold mapi.
  have e : forall (h : nat -> T -> ZFSet), mapi_rec h brs 0 = map (fun k => h k (nth k brs d)) (seq 0 #|brs|).
  { intros h0. rw (mapi_rec_seq h0 d). apply map_ext. intros k. now rw Nat.sub_0_r. }
  refine (AccR_ext n _ _ _ _ _ _ _ _ _ _ (acc_case_sel n cv #|brs| (fun k => F k (nth k brs d)) A
    (fun k => B k (nth k brs d)) (fun k => g k (nth k brs d)) h)).
  - intros X. rw (e (fun k b => F k b X)). reflexivity.
  - intros x. rw (e (fun k b => B k b x)). reflexivity.
  - intros x y. rw (e (fun k b => g k b x y)). reflexivity.
Qed.
End ModelCaseAcc.
