(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTreeOps ZFTower.

(** * Grothendieck universes on canonical trees

    [ZFuniv n] is the set of embeddings of coded trees [Vc n].  The
    [ZFuniv_*] fields of [SetTheory.IZFU] are proved here, except [ZFuniv_W].

    Membership in [ZFuniv n] needs a code of the index type and of every
    child ([in_univ_sup]); children are coded through [δc] ([code_spec]),
    so no choice is needed to pick their codes.  Axioms: those of [ZFTower.v]. *)

Implicit Types n : nat.

Definition ZFuniv (n : nat) : ZFSet := can (univ_tree n).
Definition 𝕍 := ZFuniv.

Lemma small_of (n : nat) s : in_univ n s -> small s.
Proof. apply (in_univ_up (to_top tower n)). Qed.

Lemma small_univ (n : nat) : small (univ_tree n).
Proof. apply (in_univ_univ (to_top tower n)). Qed.

Lemma ZFin_univ n x : x ∈ ZFuniv n <-> in_univ n (tr x).
Proof. split; [apply in_can_r | apply can_in_r]; apply small_univ. Qed.

Lemma can_in_univ n s : in_univ n s -> can s ∈ ZFuniv n.
Proof. apply can_in_l, small_univ. Qed.

Definition code_of n (x : ZFSet) : Vc n := code n (tr x).

Lemma code_of_spec n x : x ∈ ZFuniv n -> embed (code_of n x) ≈ tr x.
Proof. intros h. apply code_spec, (proj1 (ZFin_univ n x) h). Qed.

Lemma code_of_inj n x a a' :
  embed (kids (code_of n x) a) ≈ embed (kids (code_of n x) a') -> a = a'.
Proof. apply code_inj. Qed.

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

Section Union.
  Context (n : nat) (I : ZFSet) (φ : ZFSet -> ZFSet -> Prop).
  Let tI := code_of n I.
  Let idx_of (a : El n (root tI)) : ZFSet := can (embed (kids tI a)).
  (** The code of the image of [idx_of a], by [δc]. *)
  Let img (a : El n (root tI)) : Vc n := δc n (fun t => φ (idx_of a) (can (embed t))).
  Let R : V := sup (fun p : sigT (fun a : El n (root tI) => El n (root (img a))) =>
                      embed (kids (img (projT1 p)) (projT2 p))).

  Hypothesis hI : I ∈ ZFuniv n.
  Hypothesis hφ : ∀ i ∈ I, ∃! x ∈ ZFuniv n, φ i x.

  Lemma idx_of_in a : idx_of a ∈ I.
  Proof.
    apply can_in. apply (mem_eqv_r _ _ _ (code_of_spec n I hI)).
    change (code_of n I) with tI. rewrite (embed_kids tI). exists a; apply eqv_refl.
  Qed.

  Lemma idx_of_onto i : i ∈ I -> exists a, i = idx_of a.
  Proof.
    intros hi. pose proof (mem_eqv_r _ _ _ (eqv_sym _ _ (code_of_spec n I hI)) hi) as h.
    change (code_of n I) with tI in h. rewrite (embed_kids tI) in h. destruct h as [a e]. exists a. symmetry; exact (can_eqv _ _ e).
  Qed.

  Lemma img_spec a : φ (idx_of a) (can (embed (img a))).
  Proof.
    destruct (hφ _ (idx_of_in a)) as [x0 [[hx0 h0] u0]].
    refine (descc1 n (fun t => φ (idx_of a) (can (embed t))) _).
    exists (code_of n x0). intros t; split; intros h.
    - pose proof (u0 _ (mkAndS (can_in_univ n _ (in_univ_embed n t)) h)) as e.
      apply (eqv_trans _ _ _ (eqv_sym _ _ (tr_can_eqv (embed t) (small_of n _ (in_univ_embed n t))))).
      rewrite <- (eqS_eq _ _ e). exact (eqv_sym _ _ (code_of_spec n x0 hx0)).
    - rewrite (can_sound _ _ h), (can_eqv _ _ (eqv_sym _ _ (code_of_spec n x0 hx0))). exact h0.
  Qed.

  Lemma img_uniq a x : x ∈ ZFuniv n -> φ (idx_of a) x -> x = can (embed (img a)).
  Proof.
    intros hx h. destruct (hφ _ (idx_of_in a)) as [x0 [_ u0]].
    rewrite <- (eqS_eq _ _ (u0 _ (mkAndS hx h))).
    exact (eqS_eq _ _ (u0 _ (mkAndS (can_in_univ n _ (in_univ_embed n _)) (img_spec a)))).
  Qed.

  Lemma in_univ_R : in_univ n R.
  Proof.
    apply (in_univ_sup n (c_sig (CL n) (root tI) (fun a => root (img a))) (unsig n)).
    - intros p. exists (resig n p). rewrite unsig_resig. apply eqv_refl.
    - intros p. apply in_univ_embed.
  Qed.

  Lemma union_eq : ⋃ { x ϵ ZFuniv n ∣ ∃ i ∈ I, φ i x } = can R.
  Proof.
    apply eqS_eq, ZFext; intros z hz.
    - destruct (fstS (ZFinunion _ _) hz) as [x [hx hzx]].
      destruct (fstS (ZFincomp _ _ _) hx) as [hxU [i [hi hφi]]].
      destruct (idx_of_onto i hi) as [a ->].
      rewrite (img_uniq a x hxU hφi) in hzx. apply (in_can_r _ _ (small_of n _ (in_univ_embed n _))) in hzx.
      rewrite (embed_kids (img a)) in hzx. destruct hzx as [b e].
      apply (can_in_r _ _ (small_of n _ in_univ_R)). exists (existT _ a b). exact e.
    - apply (in_can_r _ _ (small_of n _ in_univ_R)) in hz. destruct hz as [[a b] e].
      apply (sndS (ZFinunion _ _)). exists (can (embed (img a))). split.
      + apply (sndS (ZFincomp _ _ _)). split; [apply can_in_univ, in_univ_embed |].
        exists (idx_of a). split; [apply idx_of_in | apply img_spec].
      + apply (can_in_r _ _ (small_of n _ (in_univ_embed n _))). rewrite (embed_kids (img a)). exists b. exact e.
  Qed.
End Union.

Theorem ZFuniv_union : forall n I (φ : ZFSet -> ZFSet -> Prop), I ∈ ZFuniv n ->
  (∀ i ∈ I, ∃! x ∈ ZFuniv n, φ i x) -> ⋃ { x ϵ ZFuniv n ∣ ∃ i ∈ I, φ i x } ∈ ZFuniv n.
Proof. intros n I φ hI hφ. rewrite union_eq by assumption. apply can_in_univ, in_univ_R. Qed.

(** Kirst–Smolka's [δ_U] trick: [ι x] is a comprehension over the code [δc]
    describes from the unique element of [x], without a case split. *)
Theorem ZFuniv_descr n x : x ⊂ ZFuniv n -> ι x ∈ ZFuniv n.
Proof.
  intros hx. set (T := δc n (fun t => uniq x (embed t))).
  set (Q := fun z => exists a, uniq x a /\ mem z a).
  apply (proj2 (ZFin_univ n (ι x))).
  apply (in_univ_eqv n (sup (fun p : sigT (fun k : El n (root T) => Q (embed (kids T k))) =>
                                embed (kids T (projT1 p))))).
  - apply eqv_sym, (eqv_trans _ _ _ (tr_ZFdescr x)), eqv_ext; intros z hz.
    + apply mem_descr_tree in hz. destruct hz as [a [ha hz]].
      assert (hua : in_univ n a).
      { apply (in_univ_eqv n _ _ (tr_can_eqv a (in_univ_mem _ _ _ (proj1 ha) (tr_small x)))), ZFin_univ, hx, can_in, (proj1 ha). }
      assert (hT : uniq x (embed T)).
      { refine (descc1 n (fun t => uniq x (embed t)) _). exists (code n a).
        intros t; rewrite (uniq_class x a ha). split; intros e.
        - exact (eqv_trans _ _ _ e (eqv_sym _ _ (code_spec n a hua))).
        - exact (eqv_trans _ _ _ e (code_spec n a hua)). }
      pose proof (mem_eqv_r _ _ _ (eqv_sym _ _ (proj1 (uniq_class x a ha _) hT)) hz) as hzT.
      rewrite (embed_kids T) in hzT. destruct hzT as [k e].
      exists (existT _ k (ex_intro _ a (conj ha (mem_eqv_l _ _ _ e hz)))). exact e.
    + destruct hz as [[k [a [ha hk]]] e]. apply mem_descr_tree.
      exists a; split; [exact ha | exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) hk)].
  - apply (in_univ_comp n (root T) (fun k => Q (embed (kids T k))) (fun k => embed (kids T k))).
    intros k; apply in_univ_embed.
Qed.
