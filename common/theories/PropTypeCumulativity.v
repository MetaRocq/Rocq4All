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

(** A domain bound repairs the universe calculation even across families.
    The set-model investigation separately tests whether that is enough
    for an equality of the resulting products. *)
Lemma product_lift_with_domain_bound A B target :
  leq (fun x y : nat => (x <= y)%nat) (Sort.csort_of_product A B) target ->
  leq (fun x y : nat => (x <= y)%nat) A target ->
  leq (fun x y : nat => (x <= y)%nat) B target /\
    eq_sort_ (@eq nat) (Sort.csort_of_product A target) target.
Proof. destruct A, B, target; cbn; intuition lia. Qed.

(** Equality of propositional flags is lost, but the one-sided fact used
    for lowering inferred field sorts survives. *)
Lemma propositional_lower {U} (R : U -> U -> Prop) s t :
  leq R s t -> Sort.is_propositional t = true ->
  Sort.is_propositional s = true.
Proof. destruct s, t; cbn; intuition discriminate. Qed.

Lemma propositional_fields_lower {U} (R : U -> U -> Prop) ss tt :
  List.Forall2 (leq R) ss tt ->
  List.forallb Sort.is_propositional tt = true ->
  List.forallb Sort.is_propositional ss = true.
Proof.
  intro related; induction related; cbn; [auto | ].
  rewrite !Bool.andb_true_iff; intros [head tail]; split.
  - exact (propositional_lower R x y H head).
  - exact (IHrelated tail).
Qed.

(** Assaf, TYPES 2014, Definition 3.2: a codomain lift induces a root
    lift to R(domain_sort, new_codomain_sort), rather than simply to the
    new codomain sort. This verifies the numerical premise of that equation;
    it does not assert the equation in the current calculus or model. *)
Lemma assaf_computed_product_target A B lifted_B :
  leq (fun x y : nat => (x <= y)%nat) B lifted_B ->
  leq (fun x y : nat => (x <= y)%nat)
    (Sort.csort_of_product A B) (Sort.csort_of_product A lifted_B).
Proof. destruct A, B, lifted_B; cbn; intuition lia. Qed.

Example assaf_prop_product_target n :
  Sort.csort_of_product (Sort.sType n) Sort.sProp = Sort.sProp /\
  Sort.csort_of_product (Sort.sType n) (Sort.sType 0) = Sort.sType n.
Proof. split; [reflexivity | ]. cbn. f_equal. apply PeanoNat.Nat.max_0_r. Qed.

(** Unlike unrestricted absorption at an arbitrary target, absorption at
    the COMPUTED product root does not assume any sort inequality. *)
Lemma computed_product_root_absorbs phi (s t : Sort.t) :
  eq_sort phi (Sort.sort_of_product s (Sort.sort_of_product s t))
    (Sort.sort_of_product s t).
Proof.
  destruct s, t; cbn; try reflexivity.
  unfold eq_universe, eq0_universe. intros v Hv; rewrite !val_sup; lia.
Qed.

Lemma symbolic_computed_product_target phi s t t' :
  leq (leq_universe phi) t t' ->
  leq (leq_universe phi) (Sort.sort_of_product s t) (Sort.sort_of_product s t').
Proof.
  destruct s, t, t'; cbn; intro below; try contradiction;
    try exact I; try exact below.
  unfold leq_universe, leq0_universe in *.
  intros v Hv; specialize (below v Hv); rewrite !val_sup; lia.
Qed.

(** An informative codomain forces the product into [Type]. Here a
    product-root bound really does bound the domain universe, even under
    the extended order. The formula also covers propositional domains. *)
Lemma informative_product_absorbs phi domain codomain target :
  Sort.is_propositional codomain = false ->
  leq (leq_universe phi) (Sort.sort_of_product domain codomain) target ->
  eq_sort phi (Sort.sort_of_product domain target) target.
Proof.
  destruct domain, codomain, target; cbn; try discriminate;
    intros informative bound; try contradiction; try reflexivity.
  unfold eq_universe, eq0_universe, leq_universe, leq0_universe in *.
  intros v valid. specialize (bound v valid).
  rewrite !val_sup in bound |- *. lia.
Qed.

Lemma informative_products_join_absorbs phi d d' c c' target :
  Sort.is_propositional c = false ->
  Sort.is_propositional c' = false ->
  leq (leq_universe phi) (Sort.sort_of_product d c) target ->
  leq (leq_universe phi) (Sort.sort_of_product d' c') target ->
  eq_sort phi (Sort.sort_of_product (Sort.sup d d') target) target.
Proof.
  destruct d, d', c, c', target; cbn; try discriminate;
    intros informative informative' bound bound'; try contradiction; try reflexivity.
  all: unfold eq_universe, eq0_universe, leq_universe, leq0_universe in *.
  all: intros v valid; specialize (bound v valid); specialize (bound' v valid).
  all: repeat rewrite val_sup in bound; repeat rewrite val_sup in bound'; repeat rewrite val_sup; lia.
Qed.

End PropTypeCumulativity.
