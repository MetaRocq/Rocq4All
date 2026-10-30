(* Distributed under the terms of the MIT license. *)
(** * PartialDirect.v — the calls of a call-tree fragment, and a direct runner (WP-U8drv)

    [PartialLazy.orec_lt] (the calls a call's body makes) is stated for
    trees of a response type [B a]; a direct-style function that follows
    a body through its [orec_bind]s meets fragments of any result type
    (a view, an injection).  [tlt y t]: the fragment [t] makes the call
    [y] (every earlier call answering by [graph f]); it agrees with
    [orec_lt] on response trees ([tlt_lt], [lt_tlt]) and composes with
    [orec_bind] ([tlt_bind_l], [tlt_bind_r]).

    [run_t t r]: the fragment [t] run directly, its calls answered by
    [r] (which receives the call's [tlt] proof); the result carries its
    [orec_returns].  It is [orec_inst] for fragments: used by the
    direct-style driver ([ValueDriverDirect]) for the parts of a body it
    does not write out (cold paths), with [r] its own dispatcher.
    Extracted: a loop over the tree, [Rocq_o_lazy] as [lazy (r x)],
    [Rocq_o_tail] as the call; proofs erased. *)
From Stdlib Require Import Utf8.
From MetaRocq.Lazy Require Import PartialLazy.
From IL2 Require Import Thunk.

Set Default Goal Selector "!".

Section Direct.
  Context {A : Type} {B : A → Type} (f : ∀ x : A, lorec A B (B x)).

  Inductive tlt {C} (y : A) : lorec A B C → Prop :=
  | tlt_top k : tlt y (o_rec y k)
  | tlt_rec x k v : graph f x v → tlt y (k v) → tlt y (o_rec x k)
  | tlt_lazy_top m k : tlt y (o_lazy m y k)
  | tlt_lazy m x k v : graph f x v → tlt y (k (Thunk.pure v)) → tlt y (o_lazy m x k)
  | tlt_tail e : tlt y (o_tail y e).

  Lemma tlt_lt {a} y (o : lorec A B (B a)) : tlt y o → orec_lt f y o.
  Proof.
    induction 1.
    - apply top_lt.
    - eapply rec_lt; eassumption.
    - apply lazy_top_lt.
    - eapply lazy_lt; eassumption.
    - apply tail_top_lt.
  Qed.

  Lemma lt_tlt {a} y (o : lorec A B (B a)) : orec_lt f y o → tlt y o.
  Proof.
    induction 1.
    - apply tlt_top.
    - eapply tlt_rec; eassumption.
    - apply tlt_lazy_top.
    - eapply tlt_lazy; eassumption.
    - apply tlt_tail.
  Qed.

  Lemma tlt_bind_l {C D} (t : lorec A B C) (d : C → lorec A B D) y :
    tlt y t → tlt y (orec_bind t d).
  Proof.
    induction 1; cbn.
    - apply tlt_top.
    - eapply tlt_rec; eassumption.
    - apply tlt_lazy_top.
    - eapply tlt_lazy; eassumption.
    - apply tlt_top.
  Qed.

  Lemma tlt_bind_r {C D} (t : lorec A B C) (d : C → lorec A B D) x y :
    orec_returns f t x → tlt y (d x) → tlt y (orec_bind t d).
  Proof.
    induction 1 as [x|a k v r hv _ IH|m a k v r hv _ IH|a e v r hv hr]; cbn; intros h.
    - exact h.
    - eapply tlt_rec; [exact hv|]. apply IH. exact h.
    - eapply tlt_lazy; [exact hv|]. apply IH. exact h.
    - apply orec_returns_ret_inv in hr. subst r. eapply tlt_rec; [exact hv|exact h].
  Qed.

  Lemma returns_det {C} (t : lorec A B C) x y : orec_returns f t x → orec_returns f t y → x = y.
  Proof.
    intros h. revert y.
    induction h as [x|a k v r hv _ IH|m a k v r hv _ IH|a e v r hv hr]; intros y h'.
    - exact (orec_returns_ret_inv f _ _ h').
    - destruct (orec_returns_call_inv f _ _ _ h') as (v' & hv' & h2).
      assert (v = v') as <- by (eapply graph_functional; eassumption). exact (IH _ h2).
    - destruct (orec_returns_lazy_inv f _ _ _ _ h') as (v' & hv' & h2).
      assert (v = v') as <- by (eapply graph_functional; eassumption). exact (IH _ h2).
    - destruct (orec_returns_tail_inv f _ _ _ h') as (v' & hv' & h2).
      assert (v = v') as <- by (eapply graph_functional; eassumption).
      apply orec_returns_ret_inv in hr. apply orec_returns_ret_inv in h2. congruence.
  Qed.

  (** A call of a call's body is in the domain and below it. *)
  Lemma tlt_domain a y : domain f a → tlt y (f a) → domain f y.
  Proof. intros d h. exact (lt_preserves_domain f a y d (tlt_lt y _ h)). Qed.

  (** The direct runner. *)
  Fixpoint run_t {C} (t : lorec A B C) :
      (∀ y, tlt y t → {v : B y | graph f y v}) → {x : C | orec_returns f t x} :=
    match t return (∀ y, tlt y t → {v : B y | graph f y v}) → {x : C | orec_returns f t x} with
    | o_ret x => fun _ => exist _ x (returns_ret x)
    | o_rec x k => fun r =>
        let v := r x (tlt_top x k) in
        let s := run_t (k (proj1_sig v)) (fun y h => r y (tlt_rec y x k (proj1_sig v) (proj2_sig v) h)) in
        exist _ (proj1_sig s) (returns_call x k (proj1_sig v) (proj1_sig s) (proj2_sig v) (proj2_sig s))
    | o_lazy m x k => fun r =>
        let s := run_t (k (Thunk.delay (fun _ => proj1_sig (r x (tlt_lazy_top x m k)))))
                   (fun y h => r y (tlt_lazy y m x k (proj1_sig (r x (tlt_lazy_top x m k)))
                                      (proj2_sig (r x (tlt_lazy_top x m k))) h)) in
        exist _ (proj1_sig s)
          (returns_lazy m x k (proj1_sig (r x (tlt_lazy_top x m k))) (proj1_sig s)
             (proj2_sig (r x (tlt_lazy_top x m k))) (proj2_sig s))
    | o_tail x e => fun r =>
        let v := r x (tlt_tail x e) in
        exist _ (tcast e (proj1_sig v)) (returns_tail x e (proj1_sig v) _ (proj2_sig v) (returns_ret _))
    end.
End Direct.

Arguments tlt_top {A B f C y} k.
Arguments tlt_rec {A B f C y} x k v _ _.
Arguments tlt_lazy_top {A B f C y} m k.
Arguments tlt_lazy {A B f C y} m x k v _ _.
Arguments tlt_tail {A B f C y} e.
