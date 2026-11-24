(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia Bool.
From MetaRocq.Common Require Import Universes.

(** An isolated candidate order for [Prop <= Type]. It is deliberately not
    installed as [leq_sort]: the current product-lift conversion requires
    stronger hypotheses, as [product_lift_counterexample] proves below.
    Ordinary sort equality and SProp's position are unchanged. *)
Module PropTypeCumulativity.

Definition leq {U} (R : U -> U -> Prop) (s t : Sort.t_ U) : Prop :=
  match s, t with
  | Sort.sProp, Sort.sType _ => True
  | _, _ => leq_sort_ R s t
  end.

Definition leb {U} (compare : U -> U -> bool) (s t : Sort.t_ U) : bool :=
  match s, t with
  | Sort.sProp, Sort.sType _ => true
  | _, _ => leqb_sort_ (fun _ => compare) false s t
  end.

Lemma extends {U} (R : U -> U -> Prop) s t :
  leq_sort_ R s t -> leq R s t.
Proof. destruct s, t; cbn; auto. Qed.

Lemma reflexive {U} (R : U -> U -> Prop) :
  (forall u, R u u) -> forall s, leq R s s.
Proof. intros h []; cbn; auto. Qed.

Lemma transitive {U} (R : U -> U -> Prop) :
  (forall u v w, R u v -> R v w -> R u w) ->
  forall s t r, leq R s t -> leq R t r -> leq R s r.
Proof. intros h [] [] []; cbn; intuition eauto. Qed.

Lemma antisymmetric {U} (R : U -> U -> Prop) :
  (forall u v, R u v -> R v u -> u = v) ->
  forall s t, leq R s t -> leq R t s -> s = t.
Proof. intros h [] []; cbn; intros first second; try contradiction; try reflexivity. f_equal. now apply h. Qed.

Lemma leb_spec {U} (R : U -> U -> Prop) compare :
  (forall u v, compare u v = true <-> R u v) ->
  forall s t, leb compare s t = true <-> leq R s t.
Proof. intros h [] []; cbn; first [apply h | intuition congruence]. Qed.

Example prop_below_type n : leq (fun x y : nat => (x <= y)%nat) Sort.sProp (Sort.sType n).
Proof. exact I. Qed.

Example type_not_below_prop n : ~ leq (fun x y : nat => (x <= y)%nat) (Sort.sType n) Sort.sProp.
Proof. exact (fun impossible => impossible). Qed.

Example sprop_not_below_type n : ~ leq (fun x y : nat => (x <= y)%nat) Sort.sSProp (Sort.sType n).
Proof. exact (fun impossible => impossible). Qed.

Example prop_not_equal_type n :
  ~ eq_sort_ (@eq nat) Sort.sProp (Sort.sType n).
Proof. exact (fun impossible => impossible). Qed.

(** For every target level, an impredicative product can quantify over a
    still larger domain. Pushing its Prop-to-Type lift into the codomain
    raises the product above that target level. This refutes the conclusion
    of [Universes.sort_of_product_up] for the proposed order. *)
Lemma product_lift_counterexample n :
  leq (fun x y : nat => (x <= y)%nat)
    (Sort.csort_of_product (Sort.sType (S n)) Sort.sProp) (Sort.sType n) /\
  ~ eq_sort_ (@eq nat)
    (Sort.csort_of_product (Sort.sType (S n)) (Sort.sType n)) (Sort.sType n).
Proof.
  split; [exact I | ].
  change (PeanoNat.Nat.max (S n) n <> n).
  pose proof (PeanoNat.Nat.le_max_l (S n) n). lia.
Qed.

(** Any order admitting even one Prop-to-Type comparison is incompatible
    with the unrestricted product-lift law, regardless of its other cases. *)
Lemma unrestricted_product_lift_impossible
    (R : Sort.t_ nat -> Sort.t_ nat -> Prop) n
    (below : R Sort.sProp (Sort.sType n)) :
  ~ (forall A B target,
      R (Sort.csort_of_product A B) target ->
      eq_sort_ (@eq nat) (Sort.csort_of_product A target) target).
Proof.
  intro law. destruct (product_lift_counterexample n) as [_ impossible].
  apply impossible.
  exact (law (Sort.sType (S n)) Sort.sProp (Sort.sType n) below).
Qed.

Lemma propositional_status_counterexample n :
  leq (fun x y : nat => (x <= y)%nat) Sort.sProp (Sort.sType n) /\
  Sort.is_propositional (@Sort.sProp nat) <>
    Sort.is_propositional (Sort.sType n).
Proof. split; [exact I | discriminate]. Qed.

(** The numerical product-lift law survives if a lift is required to
    preserve whether the codomain is propositional. This recovers the
    numerical law, but does not by itself implement opaque lifts or
    establish their conversion semantics. *)
Lemma product_lift_preserving_kind A B target :
  leq (fun x y : nat => (x <= y)%nat) (Sort.csort_of_product A B) target ->
  Sort.is_propositional B = Sort.is_propositional target ->
  leq (fun x y : nat => (x <= y)%nat) B target /\
    eq_sort_ (@eq nat) (Sort.csort_of_product A target) target.
Proof. destruct A, B, target; cbn; intuition lia. Qed.

End PropTypeCumulativity.
