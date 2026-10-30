(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees.

(** * The set operations of [IZFU] on canonical trees

    Every operation is [can t] for a raw tree [t] built from the
    representatives of its arguments.  The fields [ZFin*] are stated as in
    [SetTheory.IZFU], and the defined notions ([setSingl], [ω], [ZFsuc], [𝒫],
    [ι], [ZFpair], [ZFgraph]) have the same bodies.  The [tr_*] and [mem_*]
    lemmas describe each operation on raw trees, for the universe closure
    proofs.  Axioms: those of [ZFTrees.v]. *)

(** ** Raw trees *)

Definition empty_tree : V := sup (fun e : False => match e with end).
Definition pair_tree (s t : V) : V := sup (fun b : bool => if b then s else t).
Definition comp_idx (v : V) (P : idx v -> Prop) : V :=
  sup (fun p : {a : idx v & P a} => sub v (projT1 p)).
Definition comp_tree (v : V) (P : V -> Prop) : V := comp_idx v (fun a => P (sub v a)).
Definition union_tree (v : V) : V :=
  sup (fun p : {a : idx v & idx (sub v a)} => sub (sub v (projT1 p)) (projT2 p)).
Definition repl_tree (v : V) (F : V -> V) : V := sup (fun a : idx v => F (sub v a)).
Definition suc_tree (s : V) : V := pair_tree s (pair_tree s s).
Fixpoint num (k : nat) : V := match k with 0 => empty_tree | S k => suc_tree (num k) end.
Definition omega_tree : V := sup num.
(** Subsets are indexed by [Prop]-valued predicates; this needs [Set < i]. *)
Definition pow_tree (v : V) : V := sup (fun P : idx v -> Prop => comp_idx v P).
Definition kpair_tree (s t : V) : V := pair_tree (pair_tree s s) (pair_tree s t).

Lemma mem_empty_tree z : ~ mem z empty_tree.
Proof. intros [[] _]. Qed.

Lemma mem_pair_tree z s t : mem z (pair_tree s t) <-> z ≈ s \/ z ≈ t.
Proof.
  split; [intros [[|] e]; [left | right]; exact e |].
  intros [e | e]; [exists true | exists false]; exact e.
Qed.

Lemma mem_comp_idx z v P : mem z (comp_idx v P) <-> exists a, P a /\ z ≈ sub v a.
Proof.
  split; [intros [[a p] e]; exists a; split; [exact p | exact e] |].
  intros [a [p e]]; exists (existT _ a p); exact e.
Qed.

Lemma mem_comp_tree z v P : mem z (comp_tree v P) <-> exists a, P (sub v a) /\ z ≈ sub v a.
Proof. exact (mem_comp_idx z v _). Qed.

Lemma mem_union_tree z v : mem z (union_tree v) <-> exists a, mem z (sub v a).
Proof.
  split; [intros [[a b] e]; exists a, b; exact e |].
  intros [a [b e]]; exists (existT _ a b); exact e.
Qed.

Lemma mem_repl_tree z v F : mem z (repl_tree v F) <-> exists a, z ≈ F (sub v a).
Proof. split; intros h; exact h. Qed.

Lemma mem_omega_tree z : mem z omega_tree <-> exists k, z ≈ num k.
Proof. split; intros h; exact h. Qed.

Lemma mem_pow_tree z v : mem z (pow_tree v) <-> exists P, z ≈ comp_idx v P.
Proof. split; intros h; exact h. Qed.

Lemma eqv_sub x y (a : idx x) : x ≈ y -> exists b, sub x a ≈ sub y b.
Proof. intros e; exact (mem_eqv_r _ _ _ e (mem_sub x a)). Qed.

Lemma pair_tree_eqv s s' t t' : s ≈ s' -> t ≈ t' -> pair_tree s t ≈ pair_tree s' t'.
Proof.
  intros e1 e2; split; intros [|]; [exists true | exists false | exists true | exists false];
    assumption.
Qed.

Lemma suc_tree_eqv s s' : s ≈ s' -> suc_tree s ≈ suc_tree s'.
Proof. intros e; exact (pair_tree_eqv _ _ _ _ e (pair_tree_eqv _ _ _ _ e e)). Qed.

Lemma kpair_tree_eqv s s' t t' : s ≈ s' -> t ≈ t' -> kpair_tree s t ≈ kpair_tree s' t'.
Proof. intros e1 e2; exact (pair_tree_eqv _ _ _ _ (pair_tree_eqv _ _ _ _ e1 e1) (pair_tree_eqv _ _ _ _ e1 e2)). Qed.

Lemma union_tree_eqv v v' : v ≈ v' -> union_tree v ≈ union_tree v'.
Proof.
  intros e; apply eqv_ext; intros z hz; apply mem_union_tree in hz as [a hz];
    apply mem_union_tree.
  - destruct (eqv_sub _ _ a e) as [b eb]; exists b; exact (mem_eqv_r _ _ _ eb hz).
  - destruct (eqv_sub _ _ a (eqv_sym _ _ e)) as [b eb]; exists b.
    exact (mem_eqv_r _ _ _ eb hz).
Qed.

Lemma pow_tree_eqv v v' : v ≈ v' -> pow_tree v ≈ pow_tree v'.
Proof.
  intros e. destruct v as [A f], v' as [B g]. destruct e as [h1 h2]. split.
  - intros P. exists (fun b => exists a, P a /\ f a ≈ g b). split.
    + intros [a p]. destruct (h1 a) as [b eb].
      exists (existT _ b (ex_intro _ a (conj p eb))). exact eb.
    + intros [b [a [p eb]]]. exists (existT _ a p). exact eb.
  - intros Q. exists (fun a => exists b, Q b /\ g b ≈ f a). split.
    + intros [a [b [q eb]]]. exists (existT _ b q). exact (eqv_sym _ _ eb).
    + intros [b q]. destruct (h2 b) as [a ea].
      exists (existT _ a (ex_intro _ b (conj q (eqv_sym _ _ ea)))). exact ea.
Qed.

Lemma can_inj s t : can s = can t -> s ≈ t.
Proof.
  intros e. apply (eqv_trans _ (tr (can s))); [exact (eqv_sym _ _ (tr_can_eqv s)) |].
  rewrite e; apply tr_can_eqv.
Qed.

(** ** The operations, as in [SetTheory.IZFU] *)

Notation "'∃' a '∈' A ',' P" := (exS ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
Notation "'∃!' a '∈' A ',' P" := (exU ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
Notation "'∀' a '∈' A ',' P" := (forall x : ZFSet, x ∈ A -> (fun a => P) x) (at level 100, a at level 44).

(** *** Empty set *)

Definition ZFempty : ZFSet := can empty_tree.
Notation "∅" := ZFempty.

Lemma tr_ZFempty : tr ∅ ≈ empty_tree.
Proof. apply tr_can_eqv. Qed.

Theorem ZFinempty : ∀ a ∈ ∅, FalseS.
Proof. intros a h. destruct (mem_empty_tree _ (in_can_r _ _ h)). Qed.

(** *** Comprehension *)

Definition ZFcomp (A : ZFSet) (φ : ZFSet -> Prop) : ZFSet :=
  can (comp_tree (tr A) (fun w => φ (can w))).
Notation "'{' x 'ϵ' A '∣' F '}'" := (ZFcomp A (fun x => F)) (at level 0).

Lemma tr_ZFcomp A φ : tr (ZFcomp A φ) ≈ comp_tree (tr A) (fun w => φ (can w)).
Proof. apply tr_can_eqv. Qed.

Theorem ZFincomp : forall (A : ZFSet) (φ : ZFSet -> Prop) (a : ZFSet),
  a ∈ { x ϵ A ∣ φ x } ↔ (a ∈ A) ∧ φ a.
Proof.
  intros A φ a; split.
  - intros h. apply in_can_r, mem_comp_tree in h. destruct h as [k [hφ e]].
    cbv beta in hφ; rewrite (can_eqv _ _ e) in hφ.
    split; [exists k; exact e | exact hφ].
  - intros [[k e] hφ]. apply can_in_r, mem_comp_tree. exists k. split; [| exact e].
    cbv beta; rewrite (can_eqv _ _ e). exact hφ.
Qed.

(** *** Pairing *)

Definition ZFpairing (a b : ZFSet) : ZFSet := can (pair_tree (tr a) (tr b)).
Notation "'{' a ';' b '}'" := (ZFpairing a b) (at level 0).

Lemma tr_ZFpairing a b : tr { a ; b } ≈ pair_tree (tr a) (tr b).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinpairing : forall (a b x : ZFSet), x ∈ { a ; b } ↔ x ≡ a ∨ x ≡ b.
Proof.
  intros a b x; split.
  - intros h. apply in_can_r, mem_pair_tree in h.
    destruct h as [e | e]; [left | right]; exact (eq_eqS _ _ (ZF_eqv _ _ e)).
  - intros [e | e]; destruct e; apply can_in_r, mem_pair_tree;
      [left | right]; apply eqv_refl.
Qed.

Definition setSingl : ZFSet -> ZFSet := fun a => { a ; a }.

(** *** Union *)

Definition ZFunion (A : ZFSet) : ZFSet := can (union_tree (tr A)).
Notation "⋃" := ZFunion.

Lemma tr_ZFunion A : tr (⋃ A) ≈ union_tree (tr A).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinunion : forall (A a : ZFSet), a ∈ ⋃ A ↔ ∃ x ∈ A, a ∈ x.
Proof.
  intros A a; split.
  - intros h. apply in_can_r, mem_union_tree in h. destruct h as [k h].
    exists (can (sub (tr A) k)). split; [apply can_sub_in | exact (can_in_r _ _ h)].
  - intros [x [hx h]]. destruct (ZFin_inv _ _ hx) as [k ->].
    apply can_in_r, mem_union_tree. exists k. exact (in_can_r _ _ h).
Qed.

(** *** Replacement

    The image of a child [y] is the tree [δ] describes from the class
    [{z | φ (can y) (can z)}]. *)

Definition repl_fun (φ : ZFSet -> ZFSet -> Prop) (y : V) : V := δ (fun z => φ (can y) (can z)).

Definition ZFreplacement (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) : ZFSet :=
  can (repl_tree (tr A) (repl_fun φ)).
Notation "'{' y '∥' P '∥' x 'ϵ' A '}'" := (ZFreplacement A (fun x y => P)) (at level 0).

Lemma tr_ZFreplacement A φ : tr (ZFreplacement A φ) ≈ repl_tree (tr A) (repl_fun φ).
Proof. apply tr_can_eqv. Qed.

Lemma repl_fun_spec (φ : ZFSet -> ZFSet -> Prop) y :
  exU ZFSet (φ (can y)) -> φ (can y) (can (repl_fun φ y)).
Proof.
  intros [b0 [hb0 ub0]]. apply (desc1 (fun z => φ (can y) (can z))).
  exists (tr b0); intros z; split.
  - intros h. rewrite (eqS_eq _ _ (ub0 _ h)). exact (eqv_sym _ _ (tr_can_eqv z)).
  - intros e. rewrite (can_eqv _ _ (eqv_sym _ _ e)). exact hb0.
Qed.

Theorem ZFinreplacement : forall (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) (b : ZFSet),
  (∀ x ∈ A, exU ZFSet (φ x)) -> (b ∈ { y ∥ φ x y ∥ x ϵ A } ↔ ∃ x ∈ A, φ x b).
Proof.
  intros A φ b hf; split.
  - intros h. apply in_can_r, mem_repl_tree in h. destruct h as [k e].
    exists (can (sub (tr A) k)). split; [apply can_sub_in |].
    rewrite <- (can_eqv _ _ e).
    exact (repl_fun_spec φ _ (hf _ (can_sub_in A k))).
  - intros [x [hx hφ]]. destruct (ZFin_inv _ _ hx) as [k ->].
    destruct (hf _ hx) as [y0 [_ uy0]].
    pose proof (repl_fun_spec φ _ (hf _ hx)) as hφ'.
    pose proof (eqS_eq _ _ (trans (sym (uy0 _ hφ')) (uy0 _ hφ))) as eb.
    apply can_in_r, mem_repl_tree. exists k. rewrite <- eb. apply tr_can_eqv.
Qed.

(** Functional replacement, without description. *)

Definition ZFrepl (A : ZFSet) (F : ZFSet -> ZFSet) : ZFSet :=
  can (repl_tree (tr A) (fun y => tr (F (can y)))).

Lemma ZFinrepl (A : ZFSet) (F : ZFSet -> ZFSet) (b : ZFSet) :
  b ∈ ZFrepl A F ↔ (∃ x ∈ A, b ≡ F x).
Proof.
  split.
  - intros h. apply in_can_r, mem_repl_tree in h. destruct h as [k e].
    exists (can (sub (tr A) k)). split; [apply can_sub_in | exact (eq_eqS _ _ (ZF_eqv _ _ e))].
  - intros [x [hx e]]. destruct (ZFin_inv _ _ hx) as [k ->]. rewrite (eqS_eq _ _ e).
    apply can_in_r, mem_repl_tree. exists k. apply eqv_refl.
Qed.

(** *** Infinity *)

Definition ZFinfinity : ZFSet := can omega_tree.
Definition ω := ZFinfinity.
Definition ZFsuc : ZFSet -> ZFSet := fun x => { x ; setSingl x }.

Lemma tr_ZFinfinity : tr ω ≈ omega_tree.
Proof. apply tr_can_eqv. Qed.

Lemma tr_setSingl a : tr (setSingl a) ≈ pair_tree (tr a) (tr a).
Proof. apply tr_can_eqv. Qed.

Lemma tr_ZFsuc x : tr (ZFsuc x) ≈ suc_tree (tr x).
Proof.
  apply (eqv_trans _ _ _ (tr_ZFpairing _ _)), pair_tree_eqv;
    [apply eqv_refl | apply tr_setSingl].
Qed.

Lemma can_num_S k : can (num (S k)) = ZFsuc (can (num k)).
Proof.
  apply can_eqv. exact (eqv_trans _ _ _ (tr_ZFsuc _) (suc_tree_eqv _ _ (tr_can_eqv _))).
Qed.

Theorem ZFininfinity : forall (x : ZFSet), x ∈ ω ↔
  forall (P : ZFSet -> Prop), P ∅ -> (forall x, P x -> P (ZFsuc x)) -> P x.
Proof.
  intros x; split.
  - intros h P h0 hS. apply in_can_r, mem_omega_tree in h. destruct h as [k e].
    rewrite <- (can_eqv _ _ e). clear e. induction k as [| k IH]; [exact h0 |].
    rewrite can_num_S. exact (hS _ IH).
  - intros h. apply (h (fun y => y ∈ ω)); clear x h.
    + apply can_in_r, mem_omega_tree. exists 0. apply tr_can_eqv.
    + intros x h. apply in_can_r, mem_omega_tree in h. destruct h as [k e].
      apply can_in_r, mem_omega_tree. exists (S k).
      exact (eqv_trans _ _ _ (tr_ZFsuc x) (suc_tree_eqv _ _ e)).
Qed.

(** *** Power set *)

Definition ZFpower (A : ZFSet) : ZFSet := can (pow_tree (tr A)).
Definition 𝒫 := ZFpower.

Lemma tr_ZFpower A : tr (𝒫 A) ≈ pow_tree (tr A).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinpower : forall (A x : ZFSet), x ∈ 𝒫 A ↔ x ⊂ A.
Proof.
  intros A x; split.
  - intros h a ha. apply in_can_r, mem_pow_tree in h. destruct h as [P e].
    destruct (proj1 (mem_comp_idx _ _ _) (mem_eqv_r _ _ _ e ha)) as [k [_ ek]].
    exists k; exact ek.
  - intros h. apply can_in_r, mem_pow_tree.
    exists (fun k => mem (sub (tr A) k) (tr x)). apply eqv_ext; intros z hz.
    + apply mem_comp_idx. destruct (sub_mem _ _ h z hz) as [k e].
      exists k. split; [exact (mem_eqv_l _ _ _ e hz) | exact e].
    + apply mem_comp_idx in hz. destruct hz as [k [hk e]].
      exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) hk).
Qed.

(** *** Description

    [ι A] is [⋃ {a ϵ A ∣ ∀ b ∈ A, b ≡ a}], written as a comprehension over
    the tree [δ] describes from the unique element of [A], so that no case
    split on uniqueness is needed. *)

Definition uniq (A : ZFSet) (y : V) : Prop :=
  mem y (tr A) /\ forall z, mem z (tr A) -> z ≈ y.

Definition descr_tree (A : ZFSet) : V :=
  comp_tree (δ (uniq A)) (fun z => exists a, uniq A a /\ mem z a).

Definition ZFdescr (A : ZFSet) : ZFSet := can (descr_tree A).
Definition ι := ZFdescr.

Lemma tr_ZFdescr A : tr (ι A) ≈ descr_tree A.
Proof. apply tr_can_eqv. Qed.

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
    assert (eδ : δ (uniq A) ≈ a)
      by exact (proj1 (uniq_class A a ha _) (desc1 _ (ex_intro _ a (uniq_class A a ha)))).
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
    rewrite (eqS_eq _ _ (ua0 _ (can_in _ _ hz))). exact (eqv_sym _ _ (tr_can_eqv z)). }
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

Lemma can_kpair_tree s t : can (kpair_tree s t) = ZFpair (can s) (can t).
Proof.
  apply can_eqv. exact (eqv_trans _ _ _ (tr_ZFpair _ _) (kpair_tree_eqv _ _ _ _ (tr_can_eqv s) (tr_can_eqv t))).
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

Lemma kpair_tree_inj s t s' t' : kpair_tree s t ≈ kpair_tree s' t' -> s ≈ s' /\ t ≈ t'.
Proof.
  intros e. pose proof (can_sound _ _ e) as e'.
  rewrite !can_kpair_tree in e'. destruct (ZFpair_inj _ _ _ _ (eq_eqS _ _ e')) as [h1 h2].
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
