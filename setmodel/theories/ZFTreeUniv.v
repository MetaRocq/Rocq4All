(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTreeOps ZFTower.

(** * Grothendieck universes on canonical trees

    [ZFuniv n] is the set of embeddings of coded trees [Vc n].  The
    [ZFuniv_*] fields of [SetTheory.IZFU] are proved here, except [ZFuniv_W].

    Membership in [ZFuniv n] needs a code of the index type and of every
    child ([in_univ_sup]); children are coded through [δc] ([code_spec]),
    so no choice is needed to pick their codes.  Axioms: those of [ZFTrees.v]
    and [ZFTower.v]. *)

Definition univ_tree (n : nat) : V := sup (fun t : Vc n => embed t).
Definition ZFuniv (n : nat) : ZFSet := can (univ_tree n).
Definition 𝕍 := ZFuniv.

(** ** Raw trees in a universe *)

Definition in_univ n (s : V) : Prop := mem s (univ_tree n).

Lemma ZFin_univ n x : x ∈ ZFuniv n <-> in_univ n (tr x).
Proof. split; [apply in_can_r | apply can_in_r]. Qed.

Lemma can_in_univ n s : in_univ n s -> can s ∈ ZFuniv n.
Proof. apply can_in_l. Qed.

Lemma in_univ_embed n (t : Vc n) : in_univ n (embed t).
Proof. exists t; apply eqv_refl. Qed.

Lemma in_univ_eqv n s s' : s ≈ s' -> in_univ n s -> in_univ n s'.
Proof. apply mem_eqv_l. Qed.

Lemma in_univ_mem n s s' : mem s s' -> in_univ n s' -> in_univ n s.
Proof.
  intros h [[c f] e]. destruct (mem_eqv_r _ _ _ e h) as [a ea]. exists (f a); exact ea.
Qed.

Lemma in_univ_cumul n s : in_univ n s -> in_univ (S n) s.
Proof.
  intros [t e]. exists (up n t). exact (eqv_trans _ _ _ e (eqv_sym _ _ (embed_up n t))).
Qed.

Definition code_of n (x : ZFSet) : Vc n := code n (tr x).

Lemma code_of_spec n x : x ∈ ZFuniv n -> embed (code_of n x) ≈ tr x.
Proof. intros h. apply code_spec, (proj1 (ZFin_univ n x) h). Qed.

Lemma code_of_inj n x a a' : x ∈ ZFuniv n ->
  embed (kids (code_of n x) a) ≈ embed (kids (code_of n x) a') -> a = a'.
Proof. intros h. apply code_inj, (proj1 (ZFin_univ n x) h). Qed.

(** A tree is in [ZFuniv n] if its children are, and its index type is the
    image of a coded type, up to bisimilarity of children. *)
Lemma in_univ_sup n (c : U n) {A : Type@{ZFTrees.i}} (k : El n c -> A) (f : A -> V) :
  (forall x, exists a, f (k a) ≈ f x) -> (forall x, in_univ n (f x)) -> in_univ n (sup f).
Proof.
  intros hk hf. exists (wsup c (fun a => code n (f (k a)))). split.
  - intros x. destruct (hk x) as [a e]. exists a.
    exact (eqv_trans _ _ _ (eqv_sym _ _ e) (eqv_sym _ _ (code_spec n _ (hf _)))).
  - intros a. exists (k a). exact (eqv_sym _ _ (code_spec n _ (hf _))).
Qed.

Lemma in_univ_sup_eq n (c : U n) {A : Type@{ZFTrees.i}} (e : El n c = A) (f : A -> V) :
  (forall x, in_univ n (f x)) -> in_univ n (sup f).
Proof.
  apply (in_univ_sup n c (fun a => cst e a)). intros x.
  exists (cst (eq_sym e) x). rewrite cst_cst'. apply eqv_refl.
Qed.

(** ** Raw operations in a universe *)

(** A comprehension over a coded index type. *)
Lemma in_univ_comp n (c : U n) (P : El n c -> Prop) (g : El n c -> V) :
  (forall a, in_univ n (g a)) -> in_univ n (sup (fun p : sigT (fun a : El n c => P a) => g (projT1 p))).
Proof.
  intros hg. apply (in_univ_sup n (c_sig (CL n) c (fun a => c_Prop (CL n) (P a)))
                      (fun p => existT P (projT1 (unsig n p)) (toP n (projT2 (unsig n p))))).
  - intros [a q]. exists (resig n (existT _ a (ofP n q))). rewrite unsig_resig. apply eqv_refl.
  - intros p; apply hg.
Qed.

Lemma in_univ_empty n : in_univ n empty_tree.
Proof. apply (in_univ_sup_eq n _ (El_Prop (CL n) False)). intros []. Qed.

Lemma in_univ_pair n s t : in_univ n s -> in_univ n t -> in_univ n (pair_tree s t).
Proof. intros hs ht. apply (in_univ_sup_eq n _ (El_bool (CL n))). intros [|]; assumption. Qed.

Lemma in_univ_omega n : in_univ n omega_tree.
Proof.
  apply (in_univ_sup_eq n _ (El_nat (CL n))). intros k; induction k as [|k IH].
  - apply in_univ_empty.
  - apply in_univ_pair; [| apply in_univ_pair]; exact IH.
Qed.

Lemma in_univ_pow n v : in_univ n v -> in_univ n (pow_tree v).
Proof.
  intros hv. apply (in_univ_eqv n _ _ (pow_tree_eqv _ _ (code_spec n v hv))).
  destruct (code n v) as [c f]; cbn.
  apply (in_univ_sup n (c_pi (CL n) c (fun _ => c_PropU (CL n))) (dec n)).
  - intros P. exists (enc n P). rewrite dec_enc. apply eqv_refl.
  - intros P. apply in_univ_comp. intros a; apply in_univ_embed.
Qed.

(** ** Universe axioms *)

Theorem ZFuniv_trans n x y : x ∈ y -> y ∈ ZFuniv n -> x ∈ ZFuniv n.
Proof.
  intros h hy. apply ZFin_univ. exact (in_univ_mem n _ _ h (proj1 (ZFin_univ n y) hy)).
Qed.

Theorem ZFuniv_hierarchy n : ZFuniv n ∈ ZFuniv (S n).
Proof.
  apply ZFin_univ. exists (univ_code n). cbn.
  exact (eqv_trans _ _ _ (tr_can_eqv _) (eqv_sym _ _ (embed_univ_code n))).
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
      apply (eqv_trans _ _ _ (eqv_sym _ _ (tr_can_eqv (embed t)))).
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
      rewrite (img_uniq a x hxU hφi) in hzx. apply in_can_r in hzx.
      rewrite (embed_kids (img a)) in hzx. destruct hzx as [b e].
      apply can_in_r. exists (existT _ a b). exact e.
    - apply in_can_r in hz. destruct hz as [[a b] e].
      apply (sndS (ZFinunion _ _)). exists (can (embed (img a))). split.
      + apply (sndS (ZFincomp _ _ _)). split; [apply can_in_univ, in_univ_embed |].
        exists (idx_of a). split; [apply idx_of_in | apply img_spec].
      + apply can_in_r. rewrite (embed_kids (img a)). exists b. exact e.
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
      { apply (in_univ_eqv n _ _ (tr_can_eqv a)), ZFin_univ, hx, can_in, (proj1 ha). }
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
