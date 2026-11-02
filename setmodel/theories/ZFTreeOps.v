(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTower.

(** * The set operations of [IZFU] on canonical trees

    Every operation is [can t] for a raw tree [t] built from the
    representatives of its arguments.  The fields [ZFin*] are stated as in
    [SetTheory.IZFU], and the defined notions ([setSingl], [ω], [ZFsuc], [𝒫],
    [ι], [ZFpair], [ZFgraph]) have the same bodies.  The [tr_*] and [mem_*]
    lemmas describe each operation on raw trees, for the universe closure
    proofs.  Axioms: those of [ZFTower.v]. *)

(** ** Canonical representatives

    The model lives at level [ltop]: a tree is [small] if it is in
    [𝕍 ltop].  [γ0 s] is the coded tree [code ltop s] ([δc]); it represents
    [s] when [s] is small and depends only on the class of [s].
    [γ := γ0 ∘ γ0] is idempotent on all trees. *)

Abbreviation small := (in_univ ltop).

Definition γ0 (s : V) : V := embed (code ltop s).
Definition γ (s : V) : V := γ0 (γ0 s).

Lemma γ0_eqv s : small s -> γ0 s ≈ s.
Proof. exact (code_spec ltop s). Qed.

Lemma γ_small s : small (γ s).
Proof. apply in_univ_embed. Qed.

Lemma γ_eqv s : small s -> γ s ≈ s.
Proof. intros h. exact (eqv_trans _ _ _ (γ0_eqv _ (in_univ_embed _ _)) (γ0_eqv _ h)). Qed.

Lemma γ_sound s t : s ≈ t -> γ s = γ t.
Proof. intros e; unfold γ, γ0; rewrite (code_sound _ _ _ e); reflexivity. Qed.

Lemma γ_idem s : γ (γ s) = γ s.
Proof.
  assert (e : γ0 (γ0 s) ≈ γ0 s) by apply γ0_eqv, in_univ_embed.
  transitivity (γ (γ0 s)); [exact (γ_sound _ _ e) |].
  exact (f_equal embed (code_sound ltop _ _ e)).
Qed.

Global Opaque γ.

(** ** The carrier *)

Record ZFSet : Type@{ZFTrees.j} := mkZF { tr : V ; tr_can : γ tr = tr }.

Definition can (s : V) : ZFSet := mkZF (γ s) (γ_idem s).

Lemma tr_small x : small (tr x).
Proof. rewrite <- (tr_can x). apply γ_small. Qed.

Lemma ZF_eq (x y : ZFSet) : tr x = tr y -> x = y.
Proof.
  destruct x as [s hs], y as [t ht]; cbn; intros e; destruct e.
  f_equal; apply proof_irrel.
Qed.

Lemma ZF_eqv (x y : ZFSet) : tr x ≈ tr y -> x = y.
Proof.
  intros e; apply ZF_eq. rewrite <- (tr_can x), <- (tr_can y). exact (γ_sound _ _ e).
Qed.

Lemma tr_can_eqv s : small s -> tr (can s) ≈ s.
Proof. exact (γ_eqv s). Qed.

Lemma can_tr x : can (tr x) = x.
Proof. apply ZF_eq; exact (tr_can x). Qed.

Lemma can_sound s t : s ≈ t -> can s = can t.
Proof. intros e; apply ZF_eq; exact (γ_sound _ _ e). Qed.

Lemma can_eqv x s : tr x ≈ s -> can s = x.
Proof. intros e; rewrite <- (can_tr x); exact (can_sound _ _ (eqv_sym _ _ e)). Qed.

Lemma can_inj s t : small s -> small t -> can s = can t -> s ≈ t.
Proof.
  intros hs ht e. apply (eqv_trans _ (tr (can s))); [exact (eqv_sym _ _ (tr_can_eqv s hs)) |].
  rewrite e; apply tr_can_eqv, ht.
Qed.

Lemma eq_eqS {A : Type} (x y : A) : x = y -> x ≡ y.
Proof. intros []; reflexivity. Qed.

Lemma eqS_eq {A : Type} (x y : A) : x ≡ y -> x = y.
Proof. intros []; reflexivity. Qed.

(** ** Membership and extensionality, as in [SetTheory.IZFU] *)

Definition ZFin (x y : ZFSet) : Prop := mem (tr x) (tr y).
Notation "A ∈ B" := (ZFin A B) (at level 45, no associativity).

Definition ZFsub : ZFSet -> ZFSet -> Prop :=
  fun A B => forall (a : ZFSet), a ∈ A -> a ∈ B.
Notation "A ⊂ B" := (ZFsub A B) (at level 45, no associativity).

Lemma in_can_r a w : small w -> a ∈ can w -> mem (tr a) w.
Proof. intros hw; exact (mem_eqv_r _ _ _ (γ_eqv w hw)). Qed.

Lemma can_in_r a w : small w -> mem (tr a) w -> a ∈ can w.
Proof. intros hw; exact (mem_eqv_r _ _ _ (eqv_sym _ _ (γ_eqv w hw))). Qed.

Lemma can_in_l z w : small w -> mem z w -> can z ∈ can w.
Proof.
  intros hw h; apply (can_in_r _ _ hw).
  exact (mem_eqv_l _ _ _ (eqv_sym _ _ (γ_eqv z (in_univ_mem _ _ _ h hw))) h).
Qed.

Lemma can_in z (A : ZFSet) : mem z (tr A) -> can z ∈ A.
Proof. intros h; rewrite <- (can_tr A); exact (can_in_l _ _ (tr_small A) h). Qed.

Lemma in_can z (A : ZFSet) : small z -> can z ∈ A -> mem z (tr A).
Proof. intros hz; exact (mem_eqv_l _ _ _ (γ_eqv z hz)). Qed.

Lemma can_sub_in (A : ZFSet) (a : idx (tr A)) : can (sub (tr A) a) ∈ A.
Proof. apply can_in, mem_sub. Qed.

Lemma ZFin_inv (x A : ZFSet) : x ∈ A -> exists a : idx (tr A), x = can (sub (tr A) a).
Proof. intros [a e]; exists a; symmetry; exact (can_eqv _ _ e). Qed.

Lemma sub_mem (A B : ZFSet) : A ⊂ B -> forall z, mem z (tr A) -> mem z (tr B).
Proof.
  intros h z hz; exact (in_can _ _ (in_univ_mem _ _ _ hz (tr_small A)) (h _ (can_in _ _ hz))).
Qed.

Theorem ZFext : forall (A B : ZFSet), A ⊂ B -> B ⊂ A -> A ≡ B.
Proof.
  intros A B h1 h2.
  apply eq_eqS, ZF_eqv, eqv_ext; [exact (sub_mem _ _ h1) | exact (sub_mem _ _ h2)].
Qed.

(** ** The operations, as in [SetTheory.IZFU] *)

Notation "'∃' a '∈' A ',' P" := (exS ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
Notation "'∃!' a '∈' A ',' P" := (exU ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
Notation "'∀' a '∈' A ',' P" := (forall x : ZFSet, x ∈ A -> (fun a => P) x) (at level 100, a at level 44).

(** *** Empty set *)

Definition ZFempty : ZFSet := can empty_tree.
Notation "∅" := ZFempty.

Lemma tr_ZFempty : tr ∅ ≈ empty_tree.
Proof. apply tr_can_eqv, in_univ_empty. Qed.

Theorem ZFinempty : ∀ a ∈ ∅, FalseS.
Proof. intros a h. destruct (mem_empty_tree _ (in_can_r _ _ (in_univ_empty _) h)). Qed.

(** *** Comprehension *)

Definition ZFcomp (A : ZFSet) (φ : ZFSet -> Prop) : ZFSet :=
  can (comp_tree (tr A) (fun w => φ (can w))).
Notation "'{' x 'ϵ' A '∣' F '}'" := (ZFcomp A (fun x => F)) (at level 0).

Lemma small_comp A φ : small (comp_tree (tr A) (fun w => φ (can w))).
Proof. apply in_univ_comp_tree, tr_small. Qed.

Lemma tr_ZFcomp A φ : tr (ZFcomp A φ) ≈ comp_tree (tr A) (fun w => φ (can w)).
Proof. apply tr_can_eqv, small_comp. Qed.

Theorem ZFincomp : forall (A : ZFSet) (φ : ZFSet -> Prop) (a : ZFSet),
  a ∈ { x ϵ A ∣ φ x } ↔ (a ∈ A) ∧ φ a.
Proof.
  intros A φ a; split.
  - intros h. apply (in_can_r _ _ (small_comp A φ)), mem_comp_tree in h. destruct h as [k [hφ e]].
    cbv beta in hφ; rewrite (can_eqv _ _ e) in hφ.
    split; [exists k; exact e | exact hφ].
  - intros [[k e] hφ]. apply (can_in_r _ _ (small_comp A φ)), mem_comp_tree. exists k. split; [| exact e].
    cbv beta; rewrite (can_eqv _ _ e). exact hφ.
Qed.

(** *** Pairing *)

Definition ZFpairing (a b : ZFSet) : ZFSet := can (pair_tree (tr a) (tr b)).
Notation "'{' a ';' b '}'" := (ZFpairing a b) (at level 0).

Lemma small_pair a b : small (pair_tree (tr a) (tr b)).
Proof. apply in_univ_pair; apply tr_small. Qed.

Lemma tr_ZFpairing a b : tr { a ; b } ≈ pair_tree (tr a) (tr b).
Proof. apply tr_can_eqv, small_pair. Qed.

Theorem ZFinpairing : forall (a b x : ZFSet), x ∈ { a ; b } ↔ x ≡ a ∨ x ≡ b.
Proof.
  intros a b x; split.
  - intros h. apply (in_can_r _ _ (small_pair a b)), mem_pair_tree in h.
    destruct h as [e | e]; [left | right]; exact (eq_eqS _ _ (ZF_eqv _ _ e)).
  - intros [e | e]; destruct e; (apply can_in_r; [apply small_pair |]);
      apply mem_pair_tree; [left | right]; apply eqv_refl.
Qed.

Definition setSingl : ZFSet -> ZFSet := fun a => { a ; a }.

(** *** Union *)

Definition ZFunion (A : ZFSet) : ZFSet := can (union_tree (tr A)).
Notation "⋃" := ZFunion.

Lemma small_sub A a : small (sub (tr A) a).
Proof. exact (in_univ_mem _ _ _ (mem_sub _ a) (tr_small A)). Qed.

Lemma tr_ZFunion A : tr (⋃ A) ≈ union_tree (tr A).
Proof. apply tr_can_eqv, in_univ_union, tr_small. Qed.

Theorem ZFinunion : forall (A a : ZFSet), a ∈ ⋃ A ↔ ∃ x ∈ A, a ∈ x.
Proof.
  intros A a; split.
  - intros h. apply (in_can_r _ _ (in_univ_union _ _ (tr_small A))), mem_union_tree in h. destruct h as [k h].
    exists (can (sub (tr A) k)). split; [apply can_sub_in | exact (can_in_r _ _ (small_sub A k) h)].
  - intros [x [hx h]]. destruct (ZFin_inv _ _ hx) as [k ->].
    apply (can_in_r _ _ (in_univ_union _ _ (tr_small A))), mem_union_tree.
    exists k. exact (in_can_r _ _ (small_sub A k) h).
Qed.

(** *** Replacement

    The image of a child [y] is the coded tree [δc] describes from the
    class [{t | φ (can y) (can (embed t))}]. *)

Definition repl_fun (φ : ZFSet -> ZFSet -> Prop) (y : V) : V :=
  embed (δc ltop (fun t => φ (can y) (can (embed t)))).

Definition ZFreplacement (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) : ZFSet :=
  can (repl_tree (tr A) (repl_fun φ)).
Notation "'{' y '∥' P '∥' x 'ϵ' A '}'" := (ZFreplacement A (fun x y => P)) (at level 0).

Lemma small_repl A φ : small (repl_tree (tr A) (repl_fun φ)).
Proof.
  apply in_univ_repl; [| intros y; apply in_univ_embed | apply tr_small].
  intros y y' e; unfold repl_fun; rewrite (can_sound _ _ e); apply eqv_refl.
Qed.

Lemma tr_ZFreplacement A φ : tr (ZFreplacement A φ) ≈ repl_tree (tr A) (repl_fun φ).
Proof. apply tr_can_eqv, small_repl. Qed.

Lemma repl_fun_spec (φ : ZFSet -> ZFSet -> Prop) y :
  exU ZFSet (φ (can y)) -> φ (can y) (can (repl_fun φ y)).
Proof.
  intros [b0 [hb0 ub0]]. apply (descc1 ltop (fun t => φ (can y) (can (embed t)))).
  pose proof (code_spec ltop _ (tr_small b0)) as hc.
  exists (code ltop (tr b0)); intros t; split.
  - intros h. rewrite (eqS_eq _ _ (ub0 _ h)).
    exact (eqv_sym _ _ (eqv_trans _ _ _ (code_spec _ _ (tr_small _)) (tr_can_eqv _ (in_univ_embed _ _)))).
  - intros e. rewrite (can_eqv _ _ (eqv_trans _ _ _ (eqv_sym _ _ hc) (eqv_sym _ _ e))). exact hb0.
Qed.

Theorem ZFinreplacement : forall (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) (b : ZFSet),
  (∀ x ∈ A, exU ZFSet (φ x)) -> (b ∈ { y ∥ φ x y ∥ x ϵ A } ↔ ∃ x ∈ A, φ x b).
Proof.
  intros A φ b hf; split.
  - intros h. apply (in_can_r _ _ (small_repl A φ)), mem_repl_tree in h. destruct h as [k e].
    exists (can (sub (tr A) k)). split; [apply can_sub_in |].
    rewrite <- (can_eqv _ _ e).
    exact (repl_fun_spec φ _ (hf _ (can_sub_in A k))).
  - intros [x [hx hφ]]. destruct (ZFin_inv _ _ hx) as [k ->].
    destruct (hf _ hx) as [y0 [_ uy0]].
    pose proof (repl_fun_spec φ _ (hf _ hx)) as hφ'.
    pose proof (eqS_eq _ _ (trans (sym (uy0 _ hφ')) (uy0 _ hφ))) as eb.
    apply (can_in_r _ _ (small_repl A φ)), mem_repl_tree. exists k. rewrite <- eb. apply tr_can_eqv, in_univ_embed.
Qed.

(** *** Infinity *)

Definition ZFinfinity : ZFSet := can omega_tree.
Definition ω := ZFinfinity.
Definition ZFsuc : ZFSet -> ZFSet := fun x => { x ; setSingl x }.

Lemma small_num k : small (num k).
Proof. exact (in_univ_mem _ _ _ (mem_sub omega_tree k) (in_univ_omega _)). Qed.

Lemma tr_ZFinfinity : tr ω ≈ omega_tree.
Proof. apply tr_can_eqv, in_univ_omega. Qed.

Lemma tr_setSingl a : tr (setSingl a) ≈ pair_tree (tr a) (tr a).
Proof. apply tr_can_eqv, small_pair. Qed.

Lemma tr_ZFsuc x : tr (ZFsuc x) ≈ suc_tree (tr x).
Proof.
  apply (eqv_trans _ _ _ (tr_ZFpairing _ _)), pair_tree_eqv;
    [apply eqv_refl | apply tr_setSingl].
Qed.

Lemma can_num_S k : can (num (S k)) = ZFsuc (can (num k)).
Proof.
  apply can_eqv. exact (eqv_trans _ _ _ (tr_ZFsuc _) (suc_tree_eqv _ _ (tr_can_eqv _ (small_num k)))).
Qed.

Theorem ZFininfinity : forall (x : ZFSet), x ∈ ω ↔
  forall (P : ZFSet -> Prop), P ∅ -> (forall x, P x -> P (ZFsuc x)) -> P x.
Proof.
  intros x; split.
  - intros h P h0 hS. apply (in_can_r _ _ (in_univ_omega _)), mem_omega_tree in h. destruct h as [k e].
    rewrite <- (can_eqv _ _ e). clear e. induction k as [| k IH]; [exact h0 |].
    rewrite can_num_S. exact (hS _ IH).
  - intros h. apply (h (fun y => y ∈ ω)); clear x h.
    + apply (can_in_r _ _ (in_univ_omega _)), mem_omega_tree. exists 0. apply tr_can_eqv, in_univ_empty.
    + intros x h. apply (in_can_r _ _ (in_univ_omega _)), mem_omega_tree in h. destruct h as [k e].
      apply (can_in_r _ _ (in_univ_omega _)), mem_omega_tree. exists (S k).
      exact (eqv_trans _ _ _ (tr_ZFsuc x) (suc_tree_eqv _ _ e)).
Qed.

(** *** Power set *)

Definition ZFpower (A : ZFSet) : ZFSet := can (pow_tree (tr A)).
Definition 𝒫 := ZFpower.

Lemma tr_ZFpower A : tr (𝒫 A) ≈ pow_tree (tr A).
Proof. apply tr_can_eqv, in_univ_pow, tr_small. Qed.

Theorem ZFinpower : forall (A x : ZFSet), x ∈ 𝒫 A ↔ x ⊂ A.
Proof.
  intros A x; split.
  - intros h a ha. apply (in_can_r _ _ (in_univ_pow _ _ (tr_small A))), mem_pow_tree in h. destruct h as [P e].
    destruct (proj1 (mem_comp_idx _ _ _) (mem_eqv_r _ _ _ e ha)) as [k [_ ek]].
    exists k; exact ek.
  - intros h. apply (can_in_r _ _ (in_univ_pow _ _ (tr_small A))), mem_pow_tree.
    exists (fun k => mem (sub (tr A) k) (tr x)). apply eqv_ext; intros z hz.
    + apply mem_comp_idx. destruct (sub_mem _ _ h z hz) as [k e].
      exists k. split; [exact (mem_eqv_l _ _ _ e hz) | exact e].
    + apply mem_comp_idx in hz. destruct hz as [k [hk e]].
      exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) hk).
Qed.

(** *** Description

    [ι A] is [⋃ {a ϵ A ∣ ∀ b ∈ A, b ≡ a}], written as a comprehension over
    the coded tree [δc] describes from the unique element of [A], so that no
    case split on uniqueness is needed. *)

Definition uniq (A : ZFSet) (y : V) : Prop :=
  mem y (tr A) /\ forall z, mem z (tr A) -> z ≈ y.

Definition descr_tree (A : ZFSet) : V :=
  comp_tree (embed (δc ltop (fun t => uniq A (embed t)))) (fun z => exists a, uniq A a /\ mem z a).

Definition ZFdescr (A : ZFSet) : ZFSet := can (descr_tree A).
Definition ι := ZFdescr.

Lemma tr_ZFdescr A : tr (ι A) ≈ descr_tree A.
Proof. apply tr_can_eqv, in_univ_comp_tree, in_univ_embed. Qed.

Lemma uniq_class A a : uniq A a -> forall y, uniq A y <-> y ≈ a.
Proof.
  intros [ha ua] y; split; [intros [hy _]; exact (ua y hy) |].
  intros e; split; [exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) ha) |].
  intros z hz; exact (eqv_trans _ _ _ (ua z hz) (eqv_sym _ _ e)).
Qed.

Lemma mem_descr_tree A z : mem z (descr_tree A) <-> exists a, uniq A a /\ mem z a.
Proof.
  split.
  - intros h. apply mem_comp_tree in h. destruct h as [k [[a [ha hk]] e]].
    exists a; split; [exact ha | exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) hk)].
  - intros [a [ha hz]].
    pose proof (code_spec ltop a (in_univ_mem _ _ _ (proj1 ha) (tr_small A))) as hc.
    assert (eδ : embed (δc ltop (fun t => uniq A (embed t))) ≈ a).
    { apply (proj1 (uniq_class A a ha _)).
      refine (descc1 ltop (fun t => uniq A (embed t)) _).
      exists (code ltop a); intros t. rewrite (uniq_class A a ha). split; intros e.
      - exact (eqv_trans _ _ _ e (eqv_sym _ _ hc)).
      - exact (eqv_trans _ _ _ e hc). }
    destruct (mem_eqv_r _ _ _ (eqv_sym _ _ eδ) hz) as [k e].
    apply mem_comp_tree. exists k; split; [| exact e].
    exists a; split; [exact ha | exact (mem_eqv_r _ _ _ eδ (mem_sub _ k))].
Qed.

Lemma descr_tree_eqv A a : uniq A a -> descr_tree A ≈ a.
Proof.
  intros ha; apply eqv_ext; intros z hz.
  - apply mem_descr_tree in hz as [b [hb hz]].
    exact (mem_eqv_r _ _ _ (proj1 (uniq_class A a ha b) hb) hz).
  - apply mem_descr_tree; exists a; split; [exact ha | exact hz].
Qed.

Theorem ZFindescr : forall (A : ZFSet), (exU ZFSet (fun a => a ∈ A)) -> ι A ∈ A.
Proof.
  intros A [a0 [ha0 ua0]].
  assert (hu : uniq A (tr a0)).
  { split; [exact ha0 |]. intros z hz.
    rewrite (eqS_eq _ _ (ua0 _ (can_in _ _ hz))).
    exact (eqv_sym _ _ (tr_can_eqv z (in_univ_mem _ _ _ hz (tr_small A)))). }
  rewrite (ZF_eqv (ι A) a0 (eqv_trans _ _ _ (tr_ZFdescr A) (descr_tree_eqv _ _ hu))).
  exact ha0.
Qed.

(** ** Ordered pairs and graphs, as in [SetTheory.IZFU] *)

Definition ZFpair (a b : ZFSet) : ZFSet := { setSingl a ; { a ; b } }.

Definition ZFgraph (f X Y : ZFSet) : Prop :=
  (∀ p ∈ f, ∃ x ∈ X, ∃ y ∈ Y, p ≡ ZFpair x y) ∧
  (∀ x ∈ X, ∃! y ∈ Y, ZFpair x y ∈ f).

Lemma tr_ZFpair a b : tr (ZFpair a b) ≈ kpair_tree (tr a) (tr b).
Proof.
  apply (eqv_trans _ _ _ (tr_ZFpairing _ _)), pair_tree_eqv;
    [apply tr_setSingl | apply tr_ZFpairing].
Qed.

Lemma can_kpair_tree s t : small s -> small t -> can (kpair_tree s t) = ZFpair (can s) (can t).
Proof.
  intros hs ht. apply can_eqv.
  exact (eqv_trans _ _ _ (tr_ZFpair _ _) (kpair_tree_eqv _ _ _ _ (tr_can_eqv s hs) (tr_can_eqv t ht))).
Qed.

Lemma pairing_l a b : a ∈ { a ; b }.
Proof. apply ZFinpairing; left; reflexivity. Qed.

Lemma pairing_r a b : b ∈ { a ; b }.
Proof. apply ZFinpairing; right; reflexivity. Qed.

Lemma singl_eq a b c : setSingl a ≡ { b ; c } -> a ≡ b ∧ a ≡ c.
Proof.
  intros e. split.
  - apply sym. destruct (fstS (ZFinpairing a a b) (transpS (fun s => b ∈ s) (sym e) (pairing_l b c))) as [h | h]; exact h.
  - apply sym. destruct (fstS (ZFinpairing a a c) (transpS (fun s => c ∈ s) (sym e) (pairing_r b c))) as [h | h]; exact h.
Qed.

Theorem ZFpair_inj a b c d : ZFpair a b ≡ ZFpair c d -> a ≡ c ∧ b ≡ d.
Proof.
  intros e.
  assert (ac : a ≡ c).
  { destruct (fstS (ZFinpairing _ _ _) (transpS (fun s => setSingl c ∈ s) (sym e) (pairing_l _ _))) as [h | h].
    - exact (sym (fstS (singl_eq _ _ _ h))).
    - exact (sym (fstS (singl_eq _ _ _ h))). }
  apply eqS_eq in ac; subst c. split; [reflexivity |].
  destruct (fstS (ZFinpairing _ _ _) (transpS (fun s => { a ; b } ∈ s) e (pairing_r _ _))) as [h | h].
  - destruct (sndS (singl_eq _ _ _ (sym h))).
    destruct (fstS (ZFinpairing _ _ _) (transpS (fun s => { a ; d } ∈ s) (sym e) (pairing_r _ _))) as [h' | h'];
      exact (sndS (singl_eq _ _ _ (sym h'))).
  - destruct (fstS (ZFinpairing a d b) (transpS (fun s => b ∈ s) h (pairing_r _ _))) as [h' | h'];
      [| exact h'].
    destruct h'.
    destruct (fstS (ZFinpairing _ _ _) (transpS (fun s => { b ; d } ∈ s) (sym e) (pairing_r _ _))) as [h'' | h''];
      exact (sndS (singl_eq _ _ _ (sym h''))).
Qed.

Lemma kpair_tree_inj s t s' t' : small s -> small t -> small s' -> small t' ->
  kpair_tree s t ≈ kpair_tree s' t' -> s ≈ s' /\ t ≈ t'.
Proof.
  intros hs ht hs' ht' e. pose proof (can_sound _ _ e) as e'.
  rewrite !can_kpair_tree in e' by assumption.
  destruct (ZFpair_inj _ _ _ _ (eq_eqS _ _ e')) as [h1 h2].
  split; apply can_inj, eqS_eq; assumption.
Qed.

Lemma ZFgraph_in f X Y x y : ZFgraph f X Y -> ZFpair x y ∈ f -> x ∈ X ∧ y ∈ Y.
Proof.
  intros [hf _] h. destruct (hf _ h) as [x' [hx' [y' [hy' e]]]].
  destruct (ZFpair_inj _ _ _ _ e) as [e1 e2]. destruct (sym e1), (sym e2).
  split; assumption.
Qed.

Lemma ZFgraph_fun f X Y x y y' :
  ZFgraph f X Y -> ZFpair x y ∈ f -> ZFpair x y' ∈ f -> y ≡ y'.
Proof.
  intros hg h h'. destruct (ZFgraph_in _ _ _ _ _ hg h) as [hx hy].
  destruct (ZFgraph_in _ _ _ _ _ hg h') as [_ hy'].
  destruct (sndS hg x hx) as [y0 [_ u]].
  exact (trans (sym (u _ (mkAndS hy h))) (u _ (mkAndS hy' h'))).
Qed.
