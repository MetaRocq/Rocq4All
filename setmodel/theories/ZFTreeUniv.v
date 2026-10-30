(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTower.

(** * Grothendieck universes on canonical trees

    [ZFuniv n] is the set of embeddings of coded trees [Vc n].  The
    [ZFuniv_*] fields of [SetTheory.IZFU] are proved here, except [ZFuniv_W].

    Membership in [ZFuniv n] needs a code of the index type and of every
    child ([in_univ_sup]); children are coded through [δc] ([code_spec]),
    so no choice is needed to pick their codes. *)

Definition univ_tree (n : nat) : V := sup (fun t : Vc n => embed t).
Definition ZFuniv (n : nat) : ZFSet := can (univ_tree n).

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

(** ** Universe axioms not involving set operations *)

Theorem ZFuniv_trans n x y : x ∈ y -> y ∈ ZFuniv n -> x ∈ ZFuniv n.
Proof.
  intros h hy. apply ZFin_univ. exact (in_univ_mem n _ _ h (proj1 (ZFin_univ n y) hy)).
Qed.

Theorem ZFuniv_hierarchy n : ZFuniv n ∈ ZFuniv (S n).
Proof.
  apply ZFin_univ. exists (univ_code n). cbn.
  exact (eqv_trans _ _ _ (tr_can_eqv _) (eqv_sym _ _ (embed_univ_code n))).
Qed.
