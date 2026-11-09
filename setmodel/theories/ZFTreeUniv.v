(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTreeOps ZFTower.

(** * Grothendieck universes on canonical trees

    [ZFuniv n] is the set of embeddings of coded trees [Vc n].  The
    [ZFuniv_*] fields of [SetTheory.IZFU] are proved here, except [ZFuniv_W].
    Indexed unions and [ι] are images of functional families
    ([ZFimg_union], from [in_univ_img_union], by collection).  Axioms: those
    of [ZFTreeOps.v]. *)

Implicit Types n : nat.

Lemma small_of (n : nat) s : in_univ n s -> small s.
Proof. apply (in_univ_up (to_top tower n)). Qed.

Lemma small_univ (n : nat) : small (univ_tree n).
Proof. apply (in_univ_univ (to_top tower n)). Qed.

Definition ZFuniv (n : nat) : ZFSet := can (univ_tree n) (small_univ n).
Definition 𝕍 := ZFuniv.

Lemma ZFin_univ n x : x ∈ ZFuniv n <-> in_univ n (tr x).
Proof. apply in_can. Qed.

Lemma can_in_univ n s hs : in_univ n s -> can s hs ∈ ZFuniv n.
Proof. intros h. apply ZFin_univ. exact (in_univ_eqv n _ _ (eqv_sym _ _ (tr_can_eqv s hs)) h). Qed.

(** The union of a functional family over [I ∈ 𝕍 n] with values in [𝕍 n]. *)
Lemma ZFimg_union n (I X : ZFSet) (S : ZFSet -> ZFSet -> Prop) : I ∈ ZFuniv n ->
  (forall i s s', i ∈ I -> S i s -> S i s' -> s = s') ->
  (forall i s, i ∈ I -> S i s -> s ∈ ZFuniv n) ->
  (forall z, z ∈ X <-> exists i s, i ∈ I /\ S i s /\ z ∈ s) -> X ∈ ZFuniv n.
Proof.
  intros hI fS sS hX. apply ZFin_univ.
  apply (in_univ_img_union n (tr I) (fun y s => exists i x, tr i ≈ y /\ S i x /\ tr x ≈ s) (tr X));
    [apply ZFin_univ, hI | ..].
  - intros y y' s e [i [x [ei h]]]. exists i, x. split; [exact (eqv_trans _ _ _ ei e) | exact h].
  - intros y s s' hy [i [x [ei [hx ex]]]] [i' [x' [ei' [hx' ex']]]].
    assert (hi : i ∈ I) by exact (mem_eqv_l _ _ _ (eqv_sym _ _ ei) hy).
    rewrite <- (ZF_eqv i i' (eqv_trans _ _ _ ei (eqv_sym _ _ ei'))) in hx'.
    rewrite (fS _ _ _ hi hx hx') in ex. exact (eqv_trans _ _ _ (eqv_sym _ _ ex) ex').
  - intros y s hy [i [x [ei [hx ex]]]].
    exact (in_univ_eqv _ _ _ ex (proj1 (ZFin_univ n x) (sS _ _ (mem_eqv_l _ _ _ (eqv_sym _ _ ei) hy) hx))).
  - intros z; split.
    + intros hz. destruct (mem_ZF z X hz) as [z' [hz' ez]].
      destruct (proj1 (hX z') hz') as [i [x [hi [hx hzx]]]].
      exists (tr i), (tr x). split; [exact hi |]. split; [| exact (mem_eqv_l _ _ _ ez hzx)].
      exists i, x. split; [apply eqv_refl | split; [exact hx | apply eqv_refl]].
    + intros [y [s [hy [[i [x [ei [hx ex]]]] hz]]]].
      assert (hi : i ∈ I) by exact (mem_eqv_l _ _ _ (eqv_sym _ _ ei) hy).
      destruct (mem_ZF z x (mem_eqv_r _ _ _ (eqv_sym _ _ ex) hz)) as [z' [hz' ez]].
      apply (mem_eqv_l _ _ _ ez), (proj2 (hX z')). exists i, x. split; [exact hi | split; [exact hx | exact hz']].
Qed.

(** ** Universe axioms *)

Theorem ZFuniv_trans n x y : x ∈ y -> y ∈ ZFuniv n -> x ∈ ZFuniv n.
Proof.
  intros h hy. apply ZFin_univ. exact (in_univ_mem n _ _ h (proj1 (ZFin_univ n y) hy)).
Qed.

Theorem ZFuniv_hierarchy n : ZFuniv n ∈ ZFuniv (S n).
Proof.
  apply ZFin_univ, (in_univ_eqv _ _ _ (eqv_sym _ _ (tr_can_eqv _ (small_univ n)))).
  apply (in_univ_univ (step tower n)).
Qed.

Theorem ZFuniv_uncountable n : ω ∈ ZFuniv n.
Proof. apply ZFin_univ. exact (in_univ_eqv n _ _ (eqv_sym _ _ tr_ZFinfinity) (in_univ_omega n)). Qed.

Theorem ZFuniv_pair n x y : x ∈ ZFuniv n -> y ∈ ZFuniv n -> { x ; y } ∈ ZFuniv n.
Proof.
  intros hx hy. apply ZFin_univ, (in_univ_eqv n _ _ (eqv_sym _ _ (tr_ZFpairing x y))).
  apply in_univ_pair; apply ZFin_univ; assumption.
Qed.

Theorem ZFuniv_power n x : x ∈ ZFuniv n -> 𝒫 x ∈ ZFuniv n.
Proof.
  intros hx. apply ZFin_univ, (in_univ_eqv n _ _ (eqv_sym _ _ (tr_ZFpower x))).
  apply in_univ_pow, ZFin_univ, hx.
Qed.

Theorem ZFuniv_empty n : ∅ ∈ ZFuniv n.
Proof. apply ZFin_univ. exact (in_univ_eqv n _ _ (eqv_sym _ _ tr_ZFempty) (in_univ_empty n)). Qed.

Theorem ZFuniv_union : forall n I (φ : ZFSet -> ZFSet -> Prop), I ∈ ZFuniv n ->
  (∀ i ∈ I, ∃! x ∈ ZFuniv n, φ i x) -> ⋃ { x ϵ ZFuniv n ∣ ∃ i ∈ I, φ i x } ∈ ZFuniv n.
Proof.
  intros n I φ hI hφ. apply (ZFimg_union n I _ (fun i x => x ∈ ZFuniv n ∧ φ i x) hI).
  - intros i s s' hi hs hs'. destruct (hφ i hi) as [x0 [_ u]].
    exact (eqS_eq _ _ (trans (sym (u _ hs)) (u _ hs'))).
  - intros i s _ [hs _]. exact hs.
  - intros z; split.
    + intros hz. destruct (fstS (ZFinunion _ _) hz) as [x [hx hzx]].
      destruct (fstS (ZFincomp _ _ _) hx) as [hxU [i [hi hφi]]].
      exists i, x. split; [exact hi | split; [split; assumption | exact hzx]].
    + intros [i [x [hi [[hxU hφi] hzx]]]]. apply (sndS (ZFinunion _ _)). exists x. split; [| exact hzx].
      apply (sndS (ZFincomp _ _ _)). split; [exact hxU |]. exists i. split; assumption.
Qed.

(** [ι x] is the union of the family over [{∅ ; ∅}] picking the unique
    element of [x]. *)
Theorem ZFuniv_descr n x : x ⊂ ZFuniv n -> ι x ∈ ZFuniv n.
Proof.
  intros hx. unfold ι, ZFdescr.
  apply (ZFimg_union n { ∅ ; ∅ } _ (fun _ s => s ∈ x ∧ (∀ z ∈ x, z ≡ s))).
  - apply ZFuniv_pair; apply ZFuniv_empty.
  - intros _ s s' _ [hs us] [hs' us']. exact (eqS_eq _ _ (us' _ hs)).
  - intros _ s _ [hs _]. exact (hx _ hs).
  - intros z; split.
    + intros hz. destruct (fstS (ZFinunion _ _) hz) as [y [hy hzy]].
      destruct (fstS (ZFincomp _ _ _) hy) as [hyx uy].
      exists ∅, y. split; [apply pairing_l | split; [split; assumption | exact hzy]].
    + intros [_ [y [_ [[hyx uy] hzy]]]]. apply (sndS (ZFinunion _ _)). exists y. split; [| exact hzy].
      apply (sndS (ZFincomp _ _ _)). split; assumption.
Qed.
