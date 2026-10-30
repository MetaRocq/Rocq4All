(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import PropExtensionality FunctionalExtensionality ClassicalFacts.
From MetaRocq.SetModel Require Import SetLogic.

(** * Canonical Aczel trees: the carrier of the model of [IZFU]

    Sets are well-founded trees [V] with index types in [Type@{i}], up to
    bisimulation [≈].  A tree description operator [δ] (Kirst and Smolka,
    "Large Model Constructions for Second-Order ZF in Dependent Type Theory",
    CPP 2018, §5) picks a canonical representative [γ s] of the class of [s].
    The carrier is the type of canonical trees, so that bisimilar sets are
    equal ([ZF_eqv]) and extensionality holds ([ZFext]).

    Axioms: [δ], [desc1], [propositional_extensionality] and
    [functional_extensionality_dep].  No choice, no excluded middle. *)

Universe i j.
Constraint i < j.

(** ** Trees and bisimulation *)

Inductive V : Type@{j} := sup (A : Type@{i}) (f : A -> V).
Arguments sup {A} f.

Definition idx (v : V) : Type@{i} := match v with @sup A _ => A end.
Definition sub (v : V) : idx v -> V := match v with sup f => f end.

Fixpoint eqv (x y : V) : Prop :=
  match x, y with
  | @sup A f, @sup B g =>
      (forall a, exists b, eqv (f a) (g b)) /\ (forall b, exists a, eqv (f a) (g b))
  end.
Notation "x ≈ y" := (eqv x y) (at level 70).

Definition mem (x y : V) : Prop := exists b, x ≈ sub y b.

Lemma eqv_refl x : x ≈ x.
Proof. induction x as [A f IH]; split; intros a; exists a; exact (IH a). Qed.

Lemma eqv_sym x y : x ≈ y -> y ≈ x.
Proof.
  revert y; induction x as [A f IH]; intros [B g] [h1 h2]; split.
  - intros b; destruct (h2 b) as [a e]; exists a; exact (IH a _ e).
  - intros a; destruct (h1 a) as [b e]; exists b; exact (IH a _ e).
Qed.

Lemma eqv_trans x y z : x ≈ y -> y ≈ z -> x ≈ z.
Proof.
  revert y z; induction x as [A f IH]; intros [B g] [C h] [h1 h2] [k1 k2]; split.
  - intros a; destruct (h1 a) as [b e]; destruct (k1 b) as [c e'].
    exists c; exact (IH a _ _ e e').
  - intros c; destruct (k2 c) as [b e']; destruct (h2 b) as [a e].
    exists a; exact (IH a _ _ e e').
Qed.

Lemma mem_sub v (a : idx v) : mem (sub v a) v.
Proof. exists a; apply eqv_refl. Qed.

Lemma mem_eqv_r x y y' : y ≈ y' -> mem x y -> mem x y'.
Proof.
  destruct y as [B g], y' as [B' g']; intros [h1 _] [b e].
  destruct (h1 b) as [b' e']; exists b'; exact (eqv_trans _ _ _ e e').
Qed.

Lemma mem_eqv_l x x' y : x ≈ x' -> mem x y -> mem x' y.
Proof. intros e [b e']; exists b; exact (eqv_trans _ _ _ (eqv_sym _ _ e) e'). Qed.

Lemma eqv_ext x y :
  (forall z, mem z x -> mem z y) -> (forall z, mem z y -> mem z x) -> x ≈ y.
Proof.
  destruct x as [A f], y as [B g]; intros h1 h2; split.
  - intros a; destruct (h1 (f a) (mem_sub (sup f) a)) as [b e]; exists b; exact e.
  - intros b; destruct (h2 (g b) (mem_sub (sup g) b)) as [a e].
    exists a; exact (eqv_sym _ _ e).
Qed.

(** ** Tree description

    [δ P] is a tree of [P] whenever [P] is a bisimulation class, and depends
    only on the extension of [P].  Model in ZF + inaccessibles: [δ P] is the
    canonical tree of the unique set denoted by the trees in [P] (by
    ∈-recursion, without choice), and [canon ∅] otherwise. *)

Axiom δ : (V -> Prop) -> V.
Axiom desc1 : forall P : V -> Prop, (exists x, forall y, P y <-> y ≈ x) -> P (δ P).

Lemma desc2 (P Q : V -> Prop) : (forall x, P x <-> Q x) -> δ P = δ Q.
Proof.
  intros h; f_equal; apply functional_extensionality; intros x.
  apply propositional_extensionality, h.
Qed.

Lemma proof_irrel (P : Prop) (p q : P) : p = q.
Proof. exact (ext_prop_dep_proof_irrel_cic propositional_extensionality P p q). Qed.

(** ** Canonical representatives *)

Definition γ (s : V) : V := δ (fun t => t ≈ s).

Lemma γ_eqv s : γ s ≈ s.
Proof. apply (desc1 (fun t => t ≈ s)). exists s; intros y; reflexivity. Qed.

Lemma γ_sound s t : s ≈ t -> γ s = γ t.
Proof.
  intros e; apply desc2; intros x; split; intros h.
  - exact (eqv_trans _ _ _ h e).
  - exact (eqv_trans _ _ _ h (eqv_sym _ _ e)).
Qed.

Lemma γ_idem s : γ (γ s) = γ s.
Proof. apply γ_sound, γ_eqv. Qed.

Lemma γ_inj s t : γ s = γ t -> s ≈ t.
Proof.
  intros e. apply (eqv_trans _ (γ s)); [exact (eqv_sym _ _ (γ_eqv s)) |].
  rewrite e; apply γ_eqv.
Qed.

Global Opaque γ.

(** ** The carrier *)

Record ZFSet : Type@{j} := mkZF { tr : V ; tr_can : γ tr = tr }.

Definition can (s : V) : ZFSet := mkZF (γ s) (γ_idem s).

Lemma ZF_eq (x y : ZFSet) : tr x = tr y -> x = y.
Proof.
  destruct x as [s hs], y as [t ht]; cbn; intros e; destruct e.
  f_equal; apply proof_irrel.
Qed.

Lemma ZF_eqv (x y : ZFSet) : tr x ≈ tr y -> x = y.
Proof.
  intros e; apply ZF_eq. rewrite <- (tr_can x), <- (tr_can y). exact (γ_sound _ _ e).
Qed.

Lemma tr_can_eqv s : tr (can s) ≈ s.
Proof. exact (γ_eqv s). Qed.

Lemma can_tr x : can (tr x) = x.
Proof. apply ZF_eq; exact (tr_can x). Qed.

Lemma can_sound s t : s ≈ t -> can s = can t.
Proof. intros e; apply ZF_eq; exact (γ_sound _ _ e). Qed.

Lemma can_eqv x s : tr x ≈ s -> can s = x.
Proof. intros e; rewrite <- (can_tr x); exact (can_sound _ _ (eqv_sym _ _ e)). Qed.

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

Lemma in_can_r a w : a ∈ can w -> mem (tr a) w.
Proof. exact (mem_eqv_r _ _ _ (γ_eqv w)). Qed.

Lemma can_in_r a w : mem (tr a) w -> a ∈ can w.
Proof. exact (mem_eqv_r _ _ _ (eqv_sym _ _ (γ_eqv w))). Qed.

Lemma can_in_l z w : mem z w -> can z ∈ can w.
Proof. intros h; apply can_in_r; exact (mem_eqv_l _ _ _ (eqv_sym _ _ (γ_eqv z)) h). Qed.

Lemma can_in z (A : ZFSet) : mem z (tr A) -> can z ∈ A.
Proof. intros h; rewrite <- (can_tr A); exact (can_in_l _ _ h). Qed.

Lemma in_can z (A : ZFSet) : can z ∈ A -> mem z (tr A).
Proof. exact (mem_eqv_l _ _ _ (γ_eqv z)). Qed.

Lemma can_sub_in (A : ZFSet) (a : idx (tr A)) : can (sub (tr A) a) ∈ A.
Proof. apply can_in, mem_sub. Qed.

Lemma ZFin_inv (x A : ZFSet) : x ∈ A -> exists a : idx (tr A), x = can (sub (tr A) a).
Proof. intros [a e]; exists a; symmetry; exact (can_eqv _ _ e). Qed.

Lemma sub_mem (A B : ZFSet) : A ⊂ B -> forall z, mem z (tr A) -> mem z (tr B).
Proof. intros h z hz; exact (in_can _ _ (h _ (can_in _ _ hz))). Qed.

Theorem ZFext : forall (A B : ZFSet), A ⊂ B -> B ⊂ A -> A ≡ B.
Proof.
  intros A B h1 h2.
  apply eq_eqS, ZF_eqv, eqv_ext; [exact (sub_mem _ _ h1) | exact (sub_mem _ _ h2)].
Qed.
