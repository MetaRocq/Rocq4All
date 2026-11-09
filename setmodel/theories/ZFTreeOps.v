(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import FunctionalExtensionality PropExtensionality Description.
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTower.

(** * The set operations of [IZFU] on canonical trees

    The carrier is the canonical trees ([Canon]) in [𝕍 ltop].  Every
    operation is [can t _] for a raw tree [t] built from its arguments.  The
    fields [ZFin*] are stated as in [SetTheory.IZFU], and the defined notions
    ([setSingl], [ω], [ZFsuc], [𝒫], [ι], [ZFpair], [ZFgraph]) have the same
    bodies.  The [tr_*] lemmas describe each operation on raw trees, for the
    universe closure proofs.  Axioms: those of [ZFTower.v] and
    [constructive_definite_description]. *)

(** ** Canonical representatives

    A tree is [small] if it is in [𝕍 ltop].  A canonical tree is indexed by
    the bisimilarity classes [cls] of its children, each child canonical and
    in its class.  Classes are taken among the coded trees [Vc ltop], so the
    index type depends only on the bisimilarity class of the tree. *)

Abbreviation small := (in_univ ltop).

Definition cls (v : V) : Vc ltop -> Prop := fun t => embed t ≈ v.

Lemma cls_eqv v w : v ≈ w -> cls v = cls w.
Proof.
  intros e. apply functional_extensionality; intros t; apply propositional_extensionality.
  split; intros h; [exact (eqv_trans _ _ _ h e) | exact (eqv_trans _ _ _ h (eqv_sym _ _ e))].
Qed.

Lemma cls_inj v w : small v -> cls v = cls w -> v ≈ w.
Proof.
  intros [t e] h. assert (ht : cls w t) by (rewrite <- h; exact (eqv_sym _ _ e)).
  exact (eqv_trans _ _ _ e ht).
Qed.

Inductive Canon : V -> Prop :=
| canon (Q : (Vc ltop -> Prop) -> Prop) (h : sig Q -> V) :
    (forall q, Canon (h q)) -> (forall q, small (h q)) -> (forall q, cls (h q) = proj1_sig q) ->
    Canon (sup h).

Lemma canon_sub x : Canon x -> forall a : idx x, Canon (sub x a).
Proof. intros [Q h hc _ _]. apply hc. Qed.

Lemma sig_eq {A} {Q : A -> Prop} (q q' : sig Q) : proj1_sig q = proj1_sig q' -> q = q'.
Proof. destruct q as [x p], q' as [x' p']; cbn; intros <-. f_equal; apply proof_irrel. Qed.

Lemma canon_uniq x y : Canon x -> Canon y -> x ≈ y -> x = y.
Proof.
  intros cx; revert y; induction cx as [Q h hc IH hs hcl].
  intros y [Q' h' hc' hs' hcl'] e. cbn in e; destruct e as [e1 e2].
  assert (hq : forall q q', h q ≈ h' q' -> proj1_sig q = proj1_sig q').
  { intros q q' e. rewrite <- (hcl q), <- (hcl' q'). exact (cls_eqv _ _ e). }
  assert (eQ : Q = Q').
  { apply functional_extensionality; intros P; apply propositional_extensionality; split; intros p.
    - destruct (e1 (exist _ P p)) as [q' e']. pose proof (hq _ _ e') as E; cbn in E.
      rewrite E. exact (proj2_sig q').
    - destruct (e2 (exist _ P p)) as [q e']. pose proof (hq _ _ e') as E; cbn in E.
      rewrite <- E. exact (proj2_sig q). }
  subst Q'. f_equal. apply functional_extensionality; intros q.
  destruct (e1 q) as [q' e']. pose proof (sig_eq _ _ (hq _ _ e')) as <-.
  exact (IH q _ (hc' q) e').
Qed.

Lemma canon_ex s : (forall b, small (sub s b)) -> exists y, Canon y /\ y ≈ s.
Proof.
  induction s as [A f IH]; intros hs; cbn in hs.
  pose (Q := fun P => exists b, P = cls (f b)).
  assert (H : forall q : sig Q, exists! y, Canon y /\ small y /\ cls y = proj1_sig q).
  { intros [P [b ->]]; cbn.
    assert (hb : forall c, small (sub (f b) c)).
    { intros c; exact (in_univ_mem _ _ _ (mem_sub _ c) (hs b)). }
    destruct (IH b hb) as [y [cy ey]].
    assert (sy : small y) by exact (in_univ_eqv _ _ _ (eqv_sym _ _ ey) (hs b)).
    exists y; split; [split; [exact cy | split; [exact sy | exact (cls_eqv _ _ ey)]] |].
    intros y' [cy' [_ ey']]. apply (canon_uniq _ _ cy cy'), (cls_inj _ _ sy).
    rewrite ey'. exact (cls_eqv _ _ ey). }
  pose (h q := proj1_sig (constructive_definite_description _ (H q))).
  assert (hh : forall q, Canon (h q) /\ small (h q) /\ cls (h q) = proj1_sig q).
  { intros q; exact (proj2_sig (constructive_definite_description _ (H q))). }
  exists (sup h); split; [constructor; intros q; apply hh |]. split.
  - intros [P [b eb]]. exists b.
    destruct (hh (exist _ P (ex_intro _ b eb))) as [_ [sq cq]].
    apply (cls_inj _ _ sq). rewrite cq. exact eb.
  - intros b. set (q := exist Q (cls (f b)) (ex_intro _ b eq_refl)). exists q.
    destruct (hh q) as [_ [sq cq]]. exact (cls_inj _ _ sq cq).
Qed.

Lemma canon_unique s : small s -> exists! y, Canon y /\ y ≈ s.
Proof.
  intros hs. destruct (canon_ex s (fun b => in_univ_mem _ _ _ (mem_sub s b) hs)) as [y [cy ey]].
  exists y; split; [split; assumption |].
  intros y' [cy' ey']. exact (canon_uniq _ _ cy cy' (eqv_trans _ _ _ ey (eqv_sym _ _ ey'))).
Qed.

(** ** The carrier *)

Record ZFSet : Type@{ZFTrees.j} := mkZF { tr : V ; tr_canon : Canon tr ; tr_small : small tr }.

Definition can (s : V) (hs : small s) : ZFSet :=
  let y := constructive_definite_description _ (canon_unique s hs) in
  mkZF (proj1_sig y) (proj1 (proj2_sig y)) (in_univ_eqv _ _ _ (eqv_sym _ _ (proj2 (proj2_sig y))) hs).

Lemma tr_can_eqv s hs : tr (can s hs) ≈ s.
Proof. exact (proj2 (proj2_sig (constructive_definite_description _ (canon_unique s hs)))). Qed.

Global Opaque can.

Lemma ZF_eq (x y : ZFSet) : tr x = tr y -> x = y.
Proof.
  destruct x as [s cs hs], y as [t ct ht]; cbn; intros e; destruct e.
  f_equal; apply proof_irrel.
Qed.

Lemma ZF_eqv (x y : ZFSet) : tr x ≈ tr y -> x = y.
Proof. intros e; apply ZF_eq, canon_uniq; [apply tr_canon | apply tr_canon | exact e]. Qed.

Lemma can_eqv x s hs : tr x ≈ s -> can s hs = x.
Proof. intros e; apply ZF_eqv. exact (eqv_trans _ _ _ (tr_can_eqv s hs) (eqv_sym _ _ e)). Qed.

Lemma can_sound s t hs ht : s ≈ t -> can s hs = can t ht.
Proof. intros e; apply can_eqv. exact (eqv_trans _ _ _ (tr_can_eqv t ht) (eqv_sym _ _ e)). Qed.

Lemma can_inj s t hs ht : can s hs = can t ht -> s ≈ t.
Proof.
  intros e. apply (eqv_trans _ (tr (can s hs))); [exact (eqv_sym _ _ (tr_can_eqv s hs)) |].
  rewrite e; apply tr_can_eqv.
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

Lemma small_sub A a : small (sub (tr A) a).
Proof. exact (in_univ_mem _ _ _ (mem_sub _ a) (tr_small A)). Qed.

(** The children of a set are sets. *)
Definition child (A : ZFSet) (a : idx (tr A)) : ZFSet :=
  mkZF (sub (tr A) a) (canon_sub _ (tr_canon A) a) (small_sub A a).

Lemma in_can a w hw : a ∈ can w hw <-> mem (tr a) w.
Proof. split; apply mem_eqv_r; [| apply eqv_sym]; apply tr_can_eqv. Qed.

Lemma child_in (A : ZFSet) a : child A a ∈ A.
Proof. exists a; apply eqv_refl. Qed.

Lemma ZFin_inv (x A : ZFSet) : x ∈ A -> exists a, x = child A a.
Proof. intros [a e]; exists a; exact (ZF_eqv x (child A a) e). Qed.

Lemma mem_ZF z (A : ZFSet) : mem z (tr A) -> exists x, x ∈ A /\ tr x ≈ z.
Proof. intros [a e]. exists (child A a); split; [apply child_in | exact (eqv_sym _ _ e)]. Qed.

Lemma sub_mem (A B : ZFSet) : A ⊂ B -> forall z, mem z (tr A) -> mem z (tr B).
Proof.
  intros h z hz. destruct (mem_ZF z A hz) as [x [hx e]]. exact (mem_eqv_l _ _ _ e (h _ hx)).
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

Definition ZFempty : ZFSet := can empty_tree (in_univ_empty _).
Notation "∅" := ZFempty.

Lemma tr_ZFempty : tr ∅ ≈ empty_tree.
Proof. apply tr_can_eqv. Qed.

Theorem ZFinempty : ∀ a ∈ ∅, FalseS.
Proof. intros a h. destruct (mem_empty_tree _ (proj1 (in_can _ _ _) h)). Qed.

(** *** Comprehension *)

Definition comp_pred (φ : ZFSet -> Prop) (w : V) : Prop := exists x, tr x ≈ w /\ φ x.

Definition ZFcomp (A : ZFSet) (φ : ZFSet -> Prop) : ZFSet :=
  can (comp_tree (tr A) (comp_pred φ)) (in_univ_comp_tree _ _ _ (tr_small A)).
Notation "'{' x 'ϵ' A '∣' F '}'" := (ZFcomp A (fun x => F)) (at level 0).

Lemma tr_ZFcomp A φ : tr (ZFcomp A φ) ≈ comp_tree (tr A) (comp_pred φ).
Proof. apply tr_can_eqv. Qed.

Theorem ZFincomp : forall (A : ZFSet) (φ : ZFSet -> Prop) (a : ZFSet),
  a ∈ { x ϵ A ∣ φ x } ↔ (a ∈ A) ∧ φ a.
Proof.
  intros A φ a; split.
  - intros h. apply in_can, mem_comp_tree in h. destruct h as [k [[x [ex hφ]] e]].
    rewrite (ZF_eqv x a (eqv_trans _ _ _ ex (eqv_sym _ _ e))) in hφ.
    split; [exists k; exact e | exact hφ].
  - intros [[k e] hφ]. apply in_can, mem_comp_tree. exists k. split; [| exact e].
    exists a; split; [exact e | exact hφ].
Qed.

(** *** Pairing *)

Lemma small_pair a b : small (pair_tree (tr a) (tr b)).
Proof. apply in_univ_pair; apply tr_small. Qed.

Definition ZFpairing (a b : ZFSet) : ZFSet := can (pair_tree (tr a) (tr b)) (small_pair a b).
Notation "'{' a ';' b '}'" := (ZFpairing a b) (at level 0).

Lemma tr_ZFpairing a b : tr { a ; b } ≈ pair_tree (tr a) (tr b).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinpairing : forall (a b x : ZFSet), x ∈ { a ; b } ↔ x ≡ a ∨ x ≡ b.
Proof.
  intros a b x; split.
  - intros h. apply in_can, mem_pair_tree in h.
    destruct h as [e | e]; [left | right]; exact (eq_eqS _ _ (ZF_eqv _ _ e)).
  - intros [e | e]; destruct e; apply in_can, mem_pair_tree; [left | right]; apply eqv_refl.
Qed.

Definition setSingl : ZFSet -> ZFSet := fun a => { a ; a }.

(** *** Union *)

Definition ZFunion (A : ZFSet) : ZFSet := can (union_tree (tr A)) (in_univ_union _ _ (tr_small A)).
Notation "⋃" := ZFunion.

Lemma tr_ZFunion A : tr (⋃ A) ≈ union_tree (tr A).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinunion : forall (A a : ZFSet), a ∈ ⋃ A ↔ ∃ x ∈ A, a ∈ x.
Proof.
  intros A a; split.
  - intros h. apply in_can, mem_union_tree in h. destruct h as [k h].
    exists (child A k). split; [apply child_in | exact h].
  - intros [x [hx h]]. destruct (ZFin_inv _ _ hx) as [k ->].
    apply in_can, mem_union_tree. exists k. exact h.
Qed.

(** *** Replacement

    The image of [A] collects, for each child [x] of [A], the coded trees
    bisimilar to the unique [y] with [φ x y]. *)

Definition uniq (φ : ZFSet -> ZFSet -> Prop) (x y : ZFSet) : Prop :=
  φ x y /\ forall y', φ x y' -> y' = y.

Definition repl_idx (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) : Type@{ZFTrees.i} :=
  sigT (fun a : idx (tr A) => sig (fun t : Vc ltop => exists y, uniq φ (child A a) y /\ embed t ≈ tr y)).

Definition repl_tree' (A : ZFSet) φ : V :=
  sup (fun p : repl_idx A φ => embed (proj1_sig (projT2 p))).

Lemma mem_repl_tree' A φ z :
  mem z (repl_tree' A φ) <-> exists a y, uniq φ (child A a) y /\ z ≈ tr y.
Proof.
  split.
  - intros [[a [t [y [hy e]]]] hz]. exists a, y. split; [exact hy | exact (eqv_trans _ _ _ hz e)].
  - intros [a [y [hy hz]]]. destruct (tr_small y) as [t e].
    exists (existT _ a (exist _ t (ex_intro _ y (conj hy (eqv_sym _ _ e))))).
    exact (eqv_trans _ _ _ hz e).
Qed.

Lemma small_repl A φ : small (repl_tree' A φ).
Proof.
  apply (in_univ_img ltop (tr A) (fun w s => exists x y, tr x ≈ w /\ uniq φ x y /\ s ≈ tr y));
    [apply tr_small | ..].
  - intros w w' s e [x [y [ex h]]]. exists x, y. split; [exact (eqv_trans _ _ _ ex e) | exact h].
  - intros w s s' _ [x [y [ex [hy es]]]] [x' [y' [ex' [hy' es']]]].
    rewrite <- (ZF_eqv x x' (eqv_trans _ _ _ ex (eqv_sym _ _ ex'))) in hy'.
    rewrite ((proj2 hy) _ (proj1 hy')) in es'. exact (eqv_trans _ _ _ es (eqv_sym _ _ es')).
  - intros w s _ [x [y [_ [_ es]]]]. exact (in_univ_eqv _ _ _ (eqv_sym _ _ es) (tr_small y)).
  - intros z; rewrite mem_repl_tree'. split.
    + intros [a [y [hy hz]]]. exists (sub (tr A) a), (tr y).
      split; [apply mem_sub | split; [| exact hz]].
      exists (child A a), y. split; [apply eqv_refl | split; [exact hy | apply eqv_refl]].
    + intros [w [s [hw [[x [y [ex [hy es]]]] hz]]]].
      destruct (ZFin_inv x A (mem_eqv_l _ _ _ (eqv_sym _ _ ex) hw)) as [a ->].
      exists a, y. split; [exact hy | exact (eqv_trans _ _ _ hz es)].
Qed.

Definition ZFreplacement (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) : ZFSet :=
  can (repl_tree' A φ) (small_repl A φ).
Notation "'{' y '∥' P '∥' x 'ϵ' A '}'" := (ZFreplacement A (fun x y => P)) (at level 0).

Theorem ZFinreplacement : forall (A : ZFSet) (φ : ZFSet -> ZFSet -> Prop) (b : ZFSet),
  (∀ x ∈ A, exU ZFSet (φ x)) -> (b ∈ { y ∥ φ x y ∥ x ϵ A } ↔ ∃ x ∈ A, φ x b).
Proof.
  intros A φ b hf; split.
  - intros h. apply in_can, mem_repl_tree' in h. destruct h as [a [y [hy e]]].
    rewrite (ZF_eqv _ _ e). exists (child A a). split; [apply child_in | exact (proj1 hy)].
  - intros [x [hx hφ]]. destruct (ZFin_inv _ _ hx) as [a ->].
    apply in_can, mem_repl_tree'. exists a, b. split; [| apply eqv_refl].
    split; [exact hφ |]. intros y' hy'. destruct (hf _ hx) as [y0 [_ u]].
    exact (eqS_eq _ _ (trans (sym (u _ hy')) (u _ hφ))).
Qed.

(** *** Infinity *)

Definition ZFinfinity : ZFSet := can omega_tree (in_univ_omega _).
Definition ω := ZFinfinity.
Definition ZFsuc : ZFSet -> ZFSet := fun x => { x ; setSingl x }.

Lemma small_num k : small (num k).
Proof. exact (in_univ_mem _ _ _ (mem_sub omega_tree k) (in_univ_omega _)). Qed.

Lemma tr_ZFinfinity : tr ω ≈ omega_tree.
Proof. apply tr_can_eqv. Qed.

Lemma tr_setSingl a : tr (setSingl a) ≈ pair_tree (tr a) (tr a).
Proof. apply tr_can_eqv. Qed.

Lemma tr_ZFsuc x : tr (ZFsuc x) ≈ suc_tree (tr x).
Proof.
  apply (eqv_trans _ _ _ (tr_ZFpairing _ _)), pair_tree_eqv;
    [apply eqv_refl | apply tr_setSingl].
Qed.

Theorem ZFininfinity : forall (x : ZFSet), x ∈ ω ↔
  forall (P : ZFSet -> Prop), P ∅ -> (forall x, P x -> P (ZFsuc x)) -> P x.
Proof.
  intros x; split.
  - intros h P h0 hS. apply in_can, mem_omega_tree in h. destruct h as [k e].
    revert x e; induction k as [| k IH]; intros x e.
    + rewrite (ZF_eqv x ∅ (eqv_trans _ _ _ e (eqv_sym _ _ tr_ZFempty))). exact h0.
    + pose (y := can (num k) (small_num k)).
      rewrite (ZF_eqv x (ZFsuc y)); [exact (hS _ (IH y (tr_can_eqv _ _))) |].
      exact (eqv_trans _ _ _ e (eqv_sym _ _ (eqv_trans _ _ _ (tr_ZFsuc y) (suc_tree_eqv _ _ (tr_can_eqv _ _))))).
  - intros h. apply (h (fun y => y ∈ ω)); clear x h.
    + apply in_can, mem_omega_tree. exists 0. apply tr_ZFempty.
    + intros x h. apply in_can, mem_omega_tree in h. destruct h as [k e].
      apply in_can, mem_omega_tree. exists (S k).
      exact (eqv_trans _ _ _ (tr_ZFsuc x) (suc_tree_eqv _ _ e)).
Qed.

(** *** Power set *)

Definition ZFpower (A : ZFSet) : ZFSet := can (pow_tree (tr A)) (in_univ_pow _ _ (tr_small A)).
Definition 𝒫 := ZFpower.

Lemma tr_ZFpower A : tr (𝒫 A) ≈ pow_tree (tr A).
Proof. apply tr_can_eqv. Qed.

Theorem ZFinpower : forall (A x : ZFSet), x ∈ 𝒫 A ↔ x ⊂ A.
Proof.
  intros A x; split.
  - intros h a ha. apply in_can, mem_pow_tree in h. destruct h as [P e].
    destruct (proj1 (mem_comp_idx _ _ _) (mem_eqv_r _ _ _ e ha)) as [k [_ ek]].
    exists k; exact ek.
  - intros h. apply in_can, mem_pow_tree.
    exists (fun k => mem (sub (tr A) k) (tr x)). apply eqv_ext; intros z hz.
    + apply mem_comp_idx. destruct (sub_mem _ _ h z hz) as [k e].
      exists k. split; [exact (mem_eqv_l _ _ _ e hz) | exact e].
    + apply mem_comp_idx in hz. destruct hz as [k [hk e]].
      exact (mem_eqv_l _ _ _ (eqv_sym _ _ e) hk).
Qed.

(** *** Description: [ι A := ⋃ {y ϵ A ∣ ∀ z ∈ A, z ≡ y}] *)

Definition ZFdescr (A : ZFSet) : ZFSet := ⋃ { y ϵ A ∣ ∀ z ∈ A, z ≡ y }.
Definition ι := ZFdescr.

Lemma in_descr A a : a ∈ A -> (∀ z ∈ A, z ≡ a) -> ι A ≡ a.
Proof.
  intros ha ua. apply ZFext; intros z hz.
  - destruct (fstS (ZFinunion _ _) hz) as [y [hy hzy]].
    destruct (fstS (ZFincomp _ _ _) hy) as [hyA uy].
    rewrite (eqS_eq _ _ (uy _ ha)). exact hzy.
  - apply (sndS (ZFinunion _ _)). exists a. split; [| exact hz].
    apply (sndS (ZFincomp _ _ _)). split; [exact ha | exact ua].
Qed.

Theorem ZFindescr : forall (A : ZFSet), (exU ZFSet (fun a => a ∈ A)) -> ι A ∈ A.
Proof.
  intros A [a0 [ha0 ua0]].
  rewrite (eqS_eq _ _ (in_descr A a0 ha0 (fun z hz => sym (ua0 z hz)))). exact ha0.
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
  intros hs ht hs' ht' e.
  assert (h : ZFpair (can s hs) (can t ht) = ZFpair (can s' hs') (can t' ht')).
  { apply ZF_eqv. refine (eqv_trans _ _ _ (tr_ZFpair _ _) _).
    refine (eqv_trans _ _ _ _ (eqv_sym _ _ (tr_ZFpair _ _))).
    refine (eqv_trans _ _ _ (kpair_tree_eqv _ _ _ _ (tr_can_eqv _ _) (tr_can_eqv _ _)) _).
    exact (eqv_trans _ _ _ e (eqv_sym _ _ (kpair_tree_eqv _ _ _ _ (tr_can_eqv _ _) (tr_can_eqv _ _)))). }
  destruct (ZFpair_inj _ _ _ _ (eq_eqS _ _ h)) as [h1 h2].
  split; eapply can_inj, eqS_eq; eassumption.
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
