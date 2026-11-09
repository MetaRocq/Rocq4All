(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import PropExtensionality ClassicalFacts.

(** * Aczel trees

    Sets are well-founded trees [V] with index types in [Type@{i}], up to
    bisimulation [≈], with the raw set operations on trees.  The carrier of
    the model, canonical trees, is in [ZFTreeOps.v].

    Axioms: [propositional_extensionality] (for [proof_irrel]). *)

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

Lemma proof_irrel (P : Prop) (p q : P) : p = q.
Proof. exact (ext_prop_dep_proof_irrel_cic propositional_extensionality P p q). Qed.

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
