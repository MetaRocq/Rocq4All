(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes PropTypeCumulativity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalFormEquality.

(** Outward product/lift canonicalization on the ACTUAL normal-form data.
    Sort comparisons use the environment's constraints; universe expressions
    are not replaced by a numerical valuation. Other heads remain opaque.
    [well_sorted] checks the product/lift skeleton, not dependent typing.
    Connecting the result to the full source normalization judgment remains
    a separate obligation; this module does not enable Prop <= Type. *)
Module ProductLiftForms.
Module C := PropTypeCumulativity.PropTypeCumulativity.
Section Constraints.
Context (phi : UnivConstraintSet.t).
Local Abbreviation below := (C.leq (leq_universe phi)).

Record view := pack { origin : sort; core : normal_form }.

Fixpoint canonical (s : sort) (n : normal_form) : view :=
  match n with
  | nfProd r sa sb a b =>
      let a' := canonical sa a in let b' := canonical sb b in
      pack (Sort.sort_of_product a'.(origin) b'.(origin))
        (nfProd r a'.(origin) b'.(origin) a'.(core) b'.(core))
  | nfUp source _ a => canonical source a
  | _ => pack s n
  end.

Definition render (target : sort) (v : view) : normal_form :=
  if normal_sort_eqb phi v.(origin) target then v.(core)
  else nfUp v.(origin) target v.(core).
Definition normalize target n := render target (canonical target n).

Fixpoint ready (s : sort) (n : normal_form) : Prop :=
  match n with
  | nfProd _ sa sb a b => s = Sort.sort_of_product sa sb /\ ready sa a /\ ready sb b
  | nfUp _ _ _ => False
  | _ => True
  end.

Fixpoint well_sorted (s : sort) (n : normal_form) : Prop :=
  match n with
  | nfProd _ sa sb a b => eq_sort phi s (Sort.sort_of_product sa sb) /\
      well_sorted sa a /\ well_sorted sb b
  | nfUp source target a => eq_sort phi s target /\ below source target /\ well_sorted source a
  | _ => True
  end.

Lemma below_refl s : below s s.
Proof. apply C.reflexive. intros u; reflexivity. Qed.
Lemma below_trans s t u : below s t -> below t u -> below s u.
Proof.
  apply C.transitive. intros first middle last left right.
  etransitivity; [exact left | exact right].
Qed.
Lemma equal_below s t : eq_sort phi s t -> below s t.
Proof. intros same. apply C.extends. apply eq_leq_sort. exact same. Qed.

Lemma product_domain_monotone s s' t : below s s' ->
  below (Sort.sort_of_product s t) (Sort.sort_of_product s' t).
Proof.
  destruct t, s, s'; cbn; intros bound; try contradiction; try exact I;
    try reflexivity.
  all: unfold leq_universe, leq0_universe in *; intros valuation constraints;
    rewrite !val_sup; try specialize (bound valuation constraints); lia.
Qed.
Lemma product_codomain_monotone s t t' : below t t' ->
  below (Sort.sort_of_product s t) (Sort.sort_of_product s t').
Proof. apply C.symbolic_computed_product_target. Qed.

Lemma canonical_ready s n : ready (canonical s n).(origin) (canonical s n).(core).
Proof. induction n in s |- *; cbn; try exact I; repeat split; auto. Qed.

Lemma canonical_fixed s n : ready s n -> canonical s n = pack s n.
Proof.
  induction n in s |- *; cbn; intro normal; try contradiction; try reflexivity.
  destruct normal as [root [domain codomain]]. subst s.
  rewrite (IHn1 _ domain), (IHn2 _ codomain). reflexivity.
Qed.

Lemma canonical_sorted s n : well_sorted s n ->
  well_sorted (canonical s n).(origin) (canonical s n).(core) /\
  below (canonical s n).(origin) s.
Proof.
  induction n in s |- *; cbn; intro sorted; try (split; [exact I | apply below_refl]).
  - destruct sorted as [root [domain codomain]].
    destruct (IHn1 _ domain) as [domain' domain_below].
    destruct (IHn2 _ codomain) as [codomain' codomain_below]. split.
    + repeat split; try reflexivity; assumption.
    + eapply below_trans.
      * eapply below_trans; [apply product_domain_monotone; exact domain_below | ].
        apply product_codomain_monotone. exact codomain_below.
      * apply equal_below. symmetry. exact root.
  - destruct sorted as [target [bound body]].
    destruct (IHn _ body) as [body' source_below]. split; [exact body' | ].
    eapply below_trans; [exact source_below | ].
    eapply below_trans; [exact bound | ]. apply equal_below. symmetry. exact target.
Qed.

Lemma well_sorted_reindex s t n : eq_sort phi s t ->
  well_sorted s n -> well_sorted t n.
Proof.
  destruct n; cbn; intros same sorted; try exact I.
  all: destruct sorted as [root tail]; split; [ | exact tail];
    etransitivity; [symmetry; exact same | exact root].
Qed.

Lemma below_relevance s t : below s t -> relevance_of_sort s = relevance_of_sort t.
Proof. destruct s, t; cbn; intros bound; try contradiction; reflexivity. Qed.

Lemma canonical_relevance s n : well_sorted s n ->
  relevance_of_sort (canonical s n).(origin) = relevance_of_sort s.
Proof. intro sorted. apply below_relevance. exact (proj2 (canonical_sorted s n sorted)). Qed.

Lemma normalize_sorted s n : well_sorted s n -> well_sorted s (normalize s n).
Proof.
  intro sorted. destruct (canonical_sorted s n sorted) as [normal bound].
  unfold normalize, render. destruct (normal_sort_eqb phi (origin (canonical s n)) s) eqn:same.
  - apply normal_sort_eqb_spec in same. eapply well_sorted_reindex; eassumption.
  - cbn. repeat split; try reflexivity; assumption.
Qed.

Lemma ready_render_identity s t n : ready s n -> normal_sort_eqb phi s t = true ->
  normalize t n = n.
Proof.
  destruct n; cbn [ready]; intros normal same;
    try (unfold normalize, render; cbn; rewrite normal_sort_eqb_refl; reflexivity);
    try contradiction.
  destruct normal as [root [domain codomain]]. subst s.
  unfold normalize, render. cbn [canonical].
  rewrite (canonical_fixed _ _ domain), (canonical_fixed _ _ codomain).
  cbn. rewrite same. reflexivity.
Qed.

Lemma normalize_idempotent s n : normalize s (normalize s n) = normalize s n.
Proof.
  unfold normalize, render at 2 3.
  destruct (normal_sort_eqb phi (origin (canonical s n)) s) eqn:same.
  - apply ready_render_identity with (s:=origin (canonical s n));
      [apply canonical_ready | exact same].
  - unfold normalize, render. cbn [canonical].
    rewrite (canonical_fixed _ _ (canonical_ready s n)). cbn. rewrite same. reflexivity.
Qed.
Lemma canonical_elements s n : well_sorted s n ->
  normal_type_el_eqb phi s n (origin (canonical s n)) (core (canonical s n)) = true.
Proof.
  induction n in s |- *; cbn [canonical origin core]; intro sorted;
    try apply normal_type_el_eqb_refl.
  - destruct sorted as [root [domain codomain]]. cbn [el_gen].
    rewrite (canonical_relevance _ _ domain), (canonical_relevance _ _ codomain).
    rewrite !eqb_refl, (IHn1 _ domain), (IHn2 _ codomain). reflexivity.
  - destruct sorted as [target [bound body]]. cbn [el_gen]. exact (IHn _ body).
Qed.

Lemma normalize_elements s n : well_sorted s n ->
  normal_type_el_eqb phi s n s (normalize s n) = true.
Proof.
  intro sorted. unfold normalize, render.
  destruct (normal_sort_eqb phi (origin (canonical s n)) s) eqn:same.
  - eapply normal_type_el_eqb_trans.
    + exact (canonical_elements s n sorted).
    + apply normal_form_eqb_el; [apply normal_form_eqb_refl | exact same].
  - rewrite normal_type_el_eqb_up_r. exact (canonical_elements s n sorted).
Qed.

Lemma normalize_elements_comparison s n t m : well_sorted s n -> well_sorted t m ->
  (normal_type_el_eqb phi s n t m = true <->
   normal_type_el_eqb phi s (normalize s n) t (normalize t m) = true).
Proof.
  intros left_sorted right_sorted.
  pose proof (normalize_elements s n left_sorted) as left.
  pose proof (normalize_elements t m right_sorted) as right. split; intro compared.
  - eapply normal_type_el_eqb_trans.
    + apply normal_type_el_eqb_sym. exact left.
    + eapply normal_type_el_eqb_trans; [exact compared | exact right].
  - eapply normal_type_el_eqb_trans; [exact left | ].
    eapply normal_type_el_eqb_trans; [exact compared | ].
    apply normal_type_el_eqb_sym. exact right.
Qed.

Lemma render_target_equal s t v : normal_sort_eqb phi s t = true ->
  normal_form_eqb phi (render s v) (render t v) = true.
Proof.
  intro targets. unfold render.
  destruct (normal_sort_eqb phi (origin v) s) eqn:left,
    (normal_sort_eqb phi (origin v) t) eqn:right.
  - apply normal_form_eqb_refl.
  - pose proof (normal_sort_eqb_trans _ _ _ _ left targets) as impossible.
    rewrite right in impossible. discriminate impossible.
  - pose proof (normal_sort_eqb_trans _ _ _ _ right
      (normal_sort_eqb_sym _ _ _ targets)) as impossible.
    rewrite left in impossible. discriminate impossible.
  - cbn [normal_form_eqb]. rewrite normal_sort_eqb_refl, targets,
      normal_form_eqb_refl. reflexivity.
Qed.

Lemma normalize_target_equal s t n : normal_sort_eqb phi s t = true ->
  normal_form_eqb phi (normalize s n) (normalize t n) = true.
Proof.
  intro targets. destruct n; unfold normalize; cbn [canonical];
    try (apply render_target_equal; exact targets).
  all: unfold render; cbn; rewrite !normal_sort_eqb_refl; apply normal_form_eqb_refl.
Qed.

Lemma normalize_reflexive_lift source target n :
  normal_sort_eqb phi source target = true ->
  normal_form_eqb phi (normalize target (nfUp source target n))
    (normalize target n) = true.
Proof.
  intro same. destruct n; unfold normalize; cbn [canonical];
    try apply normal_form_eqb_refl.
  all: unfold render; cbn; rewrite same, normal_sort_eqb_refl;
    apply normal_form_eqb_refl.
Qed.

Lemma normalize_compose outer a b c n :
  normalize outer (nfUp b c (nfUp a b n)) = normalize outer (nfUp a c n).
Proof. reflexivity. Qed.

Lemma normalize_domain outer r a a' b A B :
  normalize outer (nfProd r a' b (nfUp a a' A) B) =
  normalize outer (nfUp (Sort.sort_of_product a b) (Sort.sort_of_product a' b)
    (nfProd r a b A B)).
Proof. reflexivity. Qed.

Lemma normalize_codomain outer r a b b' A B :
  normalize outer (nfProd r a b' A (nfUp b b' B)) =
  normalize outer (nfUp (Sort.sort_of_product a b) (Sort.sort_of_product a b')
    (nfProd r a b A B)).
Proof. reflexivity. Qed.

Lemma constrained_atom source target index : eq_sort phi source target ->
  normalize target (nfUp source target (nfRel index)) = nfRel index.
Proof.
  intro same.
  change ((if normal_sort_eqb phi source target then nfRel index
    else nfUp source target (nfRel index)) = nfRel index).
  assert (checked : normal_sort_eqb phi source target = true)
    by (apply normal_sort_eqb_spec; exact same).
  rewrite checked. reflexivity.
Qed.

End Constraints.

Definition high_wrapper : normal_form :=
  nfUp Sort.sProp Sort.type0
    (nfProd Relevant Sort.type1 Sort.sProp
      (nfUp Sort.sProp Sort.type1 (nfRel 1)) (nfRel 2)).
Definition low_product : normal_form :=
  nfProd Relevant Sort.sProp Sort.type0 (nfRel 1)
    (nfUp Sort.sProp Sort.type0 (nfRel 2)).
Definition mixed_canonical : normal_form :=
  nfUp Sort.sProp Sort.type0
    (nfProd Relevant Sort.sProp Sort.sProp (nfRel 1) (nfRel 2)).

Example high_wrapper_sorted : well_sorted UnivConstraintSet.empty Sort.type0 high_wrapper.
Proof. unfold high_wrapper; cbn [well_sorted]; repeat split; try exact I; reflexivity. Qed.
Example low_product_sorted : well_sorted UnivConstraintSet.empty Sort.type0 low_product.
Proof. unfold low_product; cbn [well_sorted]; repeat split; try exact I; reflexivity. Qed.
Example high_wrapper_normalizes :
  normalize UnivConstraintSet.empty Sort.type0 high_wrapper = mixed_canonical.
Proof. vm_compute; reflexivity. Qed.
Example low_product_normalizes :
  normalize UnivConstraintSet.empty Sort.type0 low_product = mixed_canonical.
Proof. vm_compute; reflexivity. Qed.
Example mixed_forms_compare :
  normal_form_eqb UnivConstraintSet.empty
    (normalize UnivConstraintSet.empty Sort.type0 high_wrapper)
    (normalize UnivConstraintSet.empty Sort.type0 low_product) = true.
Proof. vm_compute; reflexivity. Qed.
Example inward_forms_disagree :
  normal_form_eqb UnivConstraintSet.empty high_wrapper low_product = false.
Proof. vm_compute; reflexivity. Qed.
Example whole_lift_keeps_small_target :
  match normalize UnivConstraintSet.empty Sort.type0 high_wrapper with
  | nfUp _ target _ => normal_sort_eqb UnivConstraintSet.empty target Sort.type0
  | _ => false
  end = true.
Proof. vm_compute; reflexivity. Qed.
End ProductLiftForms.
