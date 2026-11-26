(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool Lia Relations Relation_Operators Wf_nat.
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICProductLiftForms.

(** The structural product and universe-lift equations on comparison
    forms. Beta and zeta reduction, typing of opaque leaves, and
    extensional conversion are separate from this relation. *)
Module OutwardProductCompleteness.
Module N := ProductLiftForms.

Section Constraints.
Context (phi : UnivConstraintSet.t).
Local Abbreviation Same := (eq_sort phi).
Local Abbreviation Below := (N.C.leq (leq_universe phi)).
Local Abbreviation R := Sort.sort_of_product.

Lemma product_sort_equal a a' b b' :
  Same a a' -> Same b b' -> Same (R a b) (R a' b').
Proof.
  destruct a, a', b, b'; cbn; intros domain codomain; try contradiction;
    try exact I; try assumption.
  intros v valid. specialize (domain v valid). specialize (codomain v valid).
  now rewrite !val_sup, domain, codomain.
Qed.

(** The relative and sort leaves used by the checked source normalizer. *)
Inductive product_code : normal_form -> Prop :=
| code_rel i : product_code (nfRel i)
| code_sort s : product_code (nfSort s)
| code_prod r a b A B : product_code A -> product_code B ->
    product_code (nfProd r a b A B)
| code_up a b A : product_code A -> product_code (nfUp a b A).

(** Reindexing uses the logical universe constraints. Product binder
    names have already been erased by the normal-form syntax. *)
Inductive form_equal : normal_form -> normal_form -> Prop :=
| equal_rel i : form_equal (nfRel i) (nfRel i)
| equal_sort a b : Same a b -> form_equal (nfSort a) (nfSort b)
| equal_prod r a a' b b' A A' B B' :
    Same a a' -> Same b b' -> form_equal A A' -> form_equal B B' ->
    form_equal (nfProd r a b A B) (nfProd r a' b' A' B')
| equal_up a a' b b' A A' :
    Same a a' -> Same b b' -> form_equal A A' ->
    form_equal (nfUp a b A) (nfUp a' b' A').

Lemma form_equal_refl n : product_code n -> form_equal n n.
Proof. induction 1; constructor; try reflexivity; assumption. Qed.

Lemma form_equal_sym n m : form_equal n m -> form_equal m n.
Proof. induction 1; constructor; try assumption; now symmetry. Qed.

Lemma form_equal_trans n m p : form_equal n m -> form_equal m p -> form_equal n p.
Proof.
  intros first. induction first in p |- *; intros second; inversion second; subst;
    constructor; try solve [etransitivity; eassumption | eauto].
Qed.

Fixpoint form_eqb n m : bool :=
  match n, m with
  | nfRel i, nfRel j => eqb i j
  | nfSort a, nfSort b => normal_sort_eqb phi a b
  | nfProd r a b A B, nfProd r' a' b' A' B' =>
      eqb r r' && normal_sort_eqb phi a a' && normal_sort_eqb phi b b' &&
      form_eqb A A' && form_eqb B B'
  | nfUp a b A, nfUp a' b' A' =>
      normal_sort_eqb phi a a' && normal_sort_eqb phi b b' && form_eqb A A'
  | _, _ => false
  end.

Lemma form_eqb_spec n m : form_eqb n m = true <-> form_equal n m.
Proof.
  split.
  - induction n in m |- *; destruct m; cbn [form_eqb]; try discriminate;
      rewrite ?andb_true_iff; intros checked.
    + apply eqb_eq in checked. subst. constructor.
    + constructor. now apply normal_sort_eqb_spec.
    + destruct checked as [[[[relevance dom] cod] arg] body].
      apply eqb_eq in relevance. subst.
      constructor; [now apply normal_sort_eqb_spec | now apply normal_sort_eqb_spec |
        now apply IHn1 | now apply IHn2].
    + destruct checked as [[src dst] body].
      constructor; [now apply normal_sort_eqb_spec | now apply normal_sort_eqb_spec | now apply IHn].
  - induction 1; cbn [form_eqb]; rewrite ?eqb_refl, ?IHform_equal,
      ?IHform_equal1, ?IHform_equal2; try reflexivity;
      now rewrite ?andb_true_iff, !normal_sort_eqb_spec.
Qed.

Definition view_equal (first second : N.view) : Prop :=
  Same first.(N.origin) second.(N.origin) /\ form_equal first.(N.core) second.(N.core).

Lemma view_equal_sym v w : view_equal v w -> view_equal w v.
Proof. intros [sorts codes]. split; [now symmetry | now apply form_equal_sym]. Qed.
Lemma view_equal_trans v w x : view_equal v w -> view_equal w x -> view_equal v x.
Proof.
  intros [vw vw'] [wx wx']. split; [etransitivity | eapply form_equal_trans]; eassumption.
Qed.

Lemma canonical_code s n : product_code n -> product_code (N.canonical s n).(N.core).
Proof. intros code. induction code in s |- *; cbn [N.canonical N.core]; try constructor; auto. Qed.

Lemma canonical_equal s t n m :
  Same s t -> form_equal n m -> view_equal (N.canonical s n) (N.canonical t m).
Proof.
  intros targets codes. induction codes in s, t, targets |- *.
  - split; [exact targets | constructor].
  - split; [exact targets | now constructor].
  - destruct (IHcodes1 _ _ H) as [dom arg].
    destruct (IHcodes2 _ _ H0) as [cod body].
    split; cbn [N.canonical N.origin N.core].
    + now apply product_sort_equal.
    + now constructor.
  - exact (IHcodes _ _ H).
Qed.

Lemma canonical_carried_sort s t n :
  Same s t ->
  Same (N.canonical s n).(N.origin) (N.canonical t n).(N.origin) /\
  (N.canonical s n).(N.core) = (N.canonical t n).(N.core).
Proof. destruct n; cbn; intros; split; try reflexivity; assumption. Qed.

Lemma render_equal s t v w :
  Same s t -> view_equal v w -> form_equal (N.render phi s v) (N.render phi t w).
Proof.
  intros targets [origins cores]. unfold N.render.
  destruct (normal_sort_eqb phi (N.origin v) s) eqn:left,
    (normal_sort_eqb phi (N.origin w) t) eqn:right.
  - exact cores.
  - exfalso. apply normal_sort_eqb_spec in left.
    assert (same : Same (N.origin w) t).
    { etransitivity; [symmetry; exact origins | now transitivity s]. }
    apply normal_sort_eqb_spec in same. congruence.
  - exfalso. apply normal_sort_eqb_spec in right.
    assert (same : Same (N.origin v) s).
    { etransitivity; [exact origins | transitivity t; [exact right | now symmetry]]. }
    apply normal_sort_eqb_spec in same. congruence.
  - now constructor.
Qed.

(** Every rule preserves the outer sort. The middle lift metadata and
    an operand's carried sort can agree by constraints. *)
Inductive step : sort -> normal_form -> normal_form -> Prop :=
| drop_lift s a b A : Same a b ->
    step s (nfUp a b A) A
| compose_lifts s a b c d A :
    step s (nfUp c d (nfUp a b A)) (nfUp a d A)
| reflect_domain s r a a' t b A B :
    step s (nfProd r a' b (nfUp a t A) B)
      (nfUp (R a b) (R a' b) (nfProd r a b A B))
| reflect_codomain s r a b b' t A B :
    step s (nfProd r a b' A (nfUp b t B))
      (nfUp (R a b) (R a b') (nfProd r a b A B))
| step_domain s r a b A A' B : step a A A' ->
    step s (nfProd r a b A B) (nfProd r a b A' B)
| step_codomain s r a b A B B' : step b B B' ->
    step s (nfProd r a b A B) (nfProd r a b A B')
| step_lift s a b A A' : step a A A' ->
    step s (nfUp a b A) (nfUp a b A').

Local Abbreviation sorted := (N.well_sorted phi).
Local Abbreviation leq_reindex := (N.equal_below phi).

Lemma step_sorted s n m : step s n m -> sorted s n -> sorted s m.
Proof.
  induction 1; cbn [N.well_sorted]; intro ok.
  - destruct ok as [target [_ body]].
    eapply N.well_sorted_reindex; [ | exact body].
    etransitivity; [eassumption | now symmetry].
  - destruct ok as [target [outer [middle [inner body]]]].
    split; [exact target | split; [ | exact body]].
    eapply N.below_trans; [exact inner | ].
    eapply (N.below_trans phi b c d); [apply leq_reindex; now symmetry | exact outer].
  - destruct ok as [target [[between [bound domain]] codomain]].
    split; [exact target | split; [ | split; [reflexivity | now split]]].
    apply N.product_domain_monotone.
    eapply N.below_trans; [exact bound | apply leq_reindex; now symmetry].
  - destruct ok as [target [domain [between [bound codomain]]]].
    split; [exact target | split; [ | split; [reflexivity | now split]]].
    apply N.product_codomain_monotone.
    eapply N.below_trans; [exact bound | apply leq_reindex; now symmetry].
  - destruct ok as [root [domain codomain]]. auto.
  - destruct ok as [root [domain codomain]]. auto.
  - destruct ok as [root [bound body]]. auto.
Qed.

Lemma step_code s n m : step s n m -> product_code n -> product_code m.
Proof.
  induction 1; inversion 1; subst;
    repeat match goal with H : product_code (nfUp _ _ _) |- _ =>
      inversion H; subst; clear H end;
    eauto using product_code.
Qed.

Fixpoint weight n : nat :=
  match n with
  | nfProd _ _ _ d b => weight d * weight b
  | nfUp _ _ a => S (weight a)
  | _ => 2
  end.

Lemma weight_positive n : 2 <= weight n.
Proof. induction n; cbn; nia. Qed.

Lemma step_decreases s n m : step s n m -> weight m < weight n.
Proof.
  induction 1; cbn in *; try pose proof (weight_positive A);
    try pose proof (weight_positive B); nia.
Qed.

Lemma outward_steps_well_founded s : well_founded (fun m n => step s n m).
Proof. apply well_founded_lt_compat with (f := weight). intros; now apply step_decreases in H. Qed.

Lemma step_canonical s n m : step s n m -> product_code n -> sorted s n ->
  view_equal (N.canonical s n) (N.canonical s m).
Proof.
  induction 1; intros code ok.
  - cbn [N.canonical]. inversion code; subst.
    apply canonical_equal; [ | now apply form_equal_refl].
    cbn [N.well_sorted] in ok. destruct ok as [targets _].
    etransitivity; [eassumption | now symmetry].
  - cbn [N.canonical]. inversion code; subst.
    match goal with H : product_code (nfUp _ _ _) |- _ => inversion H; subst end.
    split; [reflexivity | now apply form_equal_refl, canonical_code].
  - cbn [N.canonical]. inversion code; subst.
    match goal with H : product_code (nfUp _ _ _) |- _ => inversion H; subst end.
    split; [reflexivity | apply form_equal_refl; cbn [N.core]; constructor; now apply canonical_code].
  - cbn [N.canonical]. inversion code; subst.
    match goal with H : product_code (nfUp _ _ _) |- _ => inversion H; subst end.
    split; [reflexivity | apply form_equal_refl; cbn [N.core]; constructor; now apply canonical_code].
  - inversion code; subst. cbn [N.canonical N.well_sorted] in *.
    destruct ok as [_ [domain _]].
    destruct (IHstep ltac:(assumption) domain) as [origins cores].
    split; cbn; [apply product_sort_equal | constructor]; try reflexivity; try assumption.
    now apply form_equal_refl, canonical_code.
  - inversion code; subst. cbn [N.canonical N.well_sorted] in *.
    destruct ok as [_ [_ codomain]].
    destruct (IHstep ltac:(assumption) codomain) as [origins cores].
    split; cbn; [apply product_sort_equal | constructor]; try reflexivity; try assumption.
    now apply form_equal_refl, canonical_code.
  - inversion code; subst. cbn [N.canonical N.well_sorted] in *.
    destruct ok as [_ [_ body]]. apply IHstep; assumption.
Qed.

Inductive bare_code : normal_form -> Prop :=
| bare_rel i : bare_code (nfRel i)
| bare_sort s : bare_code (nfSort s)
| bare_prod r a b A B : bare_code A -> bare_code B ->
    bare_code (nfProd r a b A B).

Definition outward_normal n : Prop :=
  bare_code n \/
  exists a b A, n = nfUp a b A /\ ~ Same a b /\ bare_code A.

Lemma bare_no_step n : bare_code n -> forall s m, ~ step s n m.
Proof.
  induction 1; intros target m moves; inversion moves; subst;
    try match goal with H : bare_code (nfUp _ _ _) |- _ => inversion H end;
    first [eapply IHbare_code1; eassumption | eapply IHbare_code2; eassumption].
Qed.

Lemma outward_normal_no_step n s : outward_normal n -> forall m, ~ step s n m.
Proof.
  intros [bare | [a [b [body [-> [distinct bare]]]]]] m moves.
  - exact (bare_no_step _ bare _ _ moves).
  - inversion moves; subst; try contradiction.
    + inversion bare.
    + eapply bare_no_step; eassumption.
Qed.

Lemma outward_progress s n : product_code n -> sorted s n ->
  outward_normal n \/ exists m, step s n m.
Proof.
  intros code. induction code in s |- *; intro ok.
  - left. left. constructor.
  - left. left. constructor.
  - cbn [N.well_sorted] in ok. destruct ok as [_ [domain codomain]].
    destruct (IHcode1 _ domain) as [[domain_bare | [x [y [d [-> _]]]]] | [d moves]].
    + destruct (IHcode2 _ codomain) as [[codomain_bare | [x [y [c [-> _]]]]] | [c moves]].
      * left. left. now constructor.
      * right. eexists. apply reflect_codomain.
      * right. eexists. now apply step_codomain.
    + right. eexists. apply reflect_domain.
    + right. eexists. now apply step_domain.
  - cbn [N.well_sorted] in ok. destruct ok as [_ [_ body]].
    destruct (normal_sort_eqb phi a b) eqn:same.
    + right. exists A. apply drop_lift. now apply normal_sort_eqb_spec.
    + destruct (IHcode _ body) as [[body_bare | [x [y [d [-> _]]]]] | [d moves]].
      * left. right. exists a, b, A. repeat split; try assumption.
        intros equal. apply normal_sort_eqb_spec in equal. congruence.
      * right. eexists. apply compose_lifts.
      * right. eexists. now apply step_lift.
Qed.

Lemma bare_canonical s n : bare_code n -> sorted s n ->
  view_equal (N.canonical s n) (N.pack s n).
Proof.
  intros bare. induction bare in s |- *; intro ok.
  - split; [reflexivity | constructor].
  - split; [reflexivity | constructor; reflexivity].
  - cbn [N.well_sorted] in ok. destruct ok as [root [domain codomain]].
    destruct (IHbare1 _ domain) as [dom d].
    destruct (IHbare2 _ codomain) as [cod c].
    split; cbn [N.canonical N.origin N.core] in *.
    + transitivity (R a b); [now apply product_sort_equal | now symmetry].
    + now constructor.
Qed.

Lemma normalize_fixed_up_to_equality s n :
  sorted s n -> outward_normal n -> form_equal (N.normalize phi s n) n.
Proof.
  intros ok [bare | [a [b [body [-> [distinct bare]]]]]].
  - pose proof (render_equal s s _ _ ltac:(reflexivity) (bare_canonical s n bare ok)) as same.
    unfold N.render at 2 in same.
    cbn [N.origin N.core] in same. now rewrite normal_sort_eqb_refl in same.
  - cbn [N.well_sorted] in ok. destruct ok as [target [_ body_ok]].
    pose proof (bare_canonical a body bare body_ok) as same.
    unfold N.normalize. cbn [N.canonical].
    eapply form_equal_trans; [apply (render_equal s b); eassumption | ].
    unfold N.render. cbn [N.origin N.core].
    destruct (normal_sort_eqb phi a b) eqn:check.
    + exfalso. apply distinct. now apply normal_sort_eqb_spec.
    + constructor; try reflexivity.
      apply form_equal_refl. clear body_ok same. induction bare; eauto using product_code.
Qed.

Local Abbreviation steps s := (clos_refl_trans normal_form (step s)).

Lemma steps_preserve s n m : steps s n m -> product_code n -> sorted s n ->
  product_code m /\ sorted s m /\ view_equal (N.canonical s n) (N.canonical s m).
Proof.
  induction 1 as [x y moved | x | x y z xy IHxy yz IHyz]; intros code ok.
  - split; [eapply step_code; eassumption | split].
    + eapply step_sorted; eassumption.
    + eapply step_canonical; eassumption.
  - repeat split; try assumption; try reflexivity.
    now apply form_equal_refl, canonical_code.
  - destruct (IHxy code ok) as [code_y [ok_y ey]].
    destruct (IHyz code_y ok_y) as [code_z [ok_z ez]].
    split; [exact code_z | split; [exact ok_z | ]].
    eapply view_equal_trans; eassumption.
Qed.

Theorem outward_normalization_complete s n : product_code n -> sorted s n ->
  exists m, steps s n m /\ outward_normal m /\ form_equal (N.normalize phi s n) m.
Proof.
  revert n. refine (well_founded_ind (outward_steps_well_founded s) (fun n => product_code n -> sorted s n -> exists m, steps s n m /\ outward_normal m /\ form_equal (N.normalize phi s n) m) _).
  intros n IH code ok.
  destruct (outward_progress s n code ok) as [normal | [next move]].
  - exists n. split; [apply rt_refl | split; [exact normal | ]].
    now apply normalize_fixed_up_to_equality.
  - destruct (IH _ move (step_code _ _ _ move code) (step_sorted _ _ _ move ok))
      as [m [path [normal output]]].
    exists m. split; [eapply rt_trans; [now apply rt_step | exact path] | ].
    split; [exact normal | ].
    eapply form_equal_trans; [ | exact output].
    apply render_equal; [reflexivity | now apply step_canonical].
Qed.

Lemma canonical_bare s n : product_code n -> bare_code (N.canonical s n).(N.core).
Proof. intros code. induction code in s |- *; cbn [N.canonical N.core]; try constructor; auto. Qed.

Theorem outward_normalizer_produces_normal s n :
  product_code n -> outward_normal (N.normalize phi s n).
Proof.
  intro code. pose proof (canonical_bare s n code) as bare.
  unfold N.normalize, N.render.
  destruct (normal_sort_eqb phi (N.origin (N.canonical s n)) s) eqn:same.
  - now left.
  - right. do 3 eexists. split; [reflexivity | split; [ | exact bare]].
    intro equal. apply normal_sort_eqb_spec in equal. congruence.
Qed.

(** The normal outputs of any two reduction paths are equal modulo
    the universe constraints. *)
Theorem outward_normal_forms_unique s n a b :
  product_code n -> sorted s n ->
  steps s n a -> outward_normal a ->
  steps s n b -> outward_normal b -> form_equal a b.
Proof.
  intros code ok path_a normal_a path_b normal_b.
  destruct (steps_preserve _ _ _ path_a code ok) as [_ [sorted_a view_a]].
  destruct (steps_preserve _ _ _ path_b code ok) as [_ [sorted_b view_b]].
  apply (form_equal_trans _ (N.normalize phi s a)).
  - apply form_equal_sym. now apply normalize_fixed_up_to_equality.
  - apply (form_equal_trans _ (N.normalize phi s b)).
    + apply render_equal; [reflexivity | ].
      eapply view_equal_trans; [exact (view_equal_sym _ _ view_a) | exact view_b].
    + now apply normalize_fixed_up_to_equality.
Qed.

(** Any two reducts of a checked input can be reduced further to
    normal forms with logically equal annotations. *)
Theorem outward_confluence s n a b :
  product_code n -> sorted s n ->
  steps s n a -> steps s n b ->
  exists a' b', steps s a a' /\ steps s b b' /\
    outward_normal a' /\ outward_normal b' /\ form_equal a' b'.
Proof.
  intros code sorted_n path_a path_b.
  destruct (steps_preserve _ _ _ path_a code sorted_n) as [code_a [sorted_a _]].
  destruct (steps_preserve _ _ _ path_b code sorted_n) as [code_b [sorted_b _]].
  destruct (outward_normalization_complete s a code_a sorted_a)
    as [a' [path_a' [normal_a _]]].
  destruct (outward_normalization_complete s b code_b sorted_b)
    as [b' [path_b' [normal_b _]]].
  exists a', b'. repeat split; try assumption.
  eapply (outward_normal_forms_unique s n a' b'); try assumption.
  - eapply rt_trans; [exact path_a | exact path_a'].
  - eapply rt_trans; [exact path_b | exact path_b'].
Qed.

(** The weight bounds the length of every structural reduction,
    independently of the order in which redexes are chosen. *)
Inductive counted_steps s : nat -> normal_form -> normal_form -> Prop :=
| counted_refl n : counted_steps s 0 n n
| counted_step k n m p : step s n m -> counted_steps s k m p ->
    counted_steps s (S k) n p.

Lemma outward_step_bound s k n m : counted_steps s k n m ->
  k + weight m <= weight n.
Proof.
  induction 1; [apply PeanoNat.Nat.le_refl | ].
  pose proof (step_decreases _ _ _ H). lia.
Qed.

(** Joinability uses logical annotation equality at the endpoints. In
    particular, taking two different paths can leave different universe
    expressions in their normal forms. *)
Definition outward_join s n m : Prop :=
  exists n' m',
    steps s n n' /\ steps s m m' /\ form_equal n' m'.

Definition compare_outward s n m : bool :=
  form_eqb (N.normalize phi s n) (N.normalize phi s m).

Lemma normalized_view s n : product_code n ->
  view_equal (N.canonical s (N.normalize phi s n)) (N.canonical s n).
Proof.
  intro code. unfold N.normalize, N.render.
  pose proof (canonical_code s n code) as canonical_shape.
  pose proof (N.canonical_ready s n) as ready.
  pose proof (N.canonical_fixed _ _ ready) as fixed.
  destruct (normal_sort_eqb phi (N.canonical s n).(N.origin) s) eqn:check.
  - apply normal_sort_eqb_spec in check.
    destruct (canonical_carried_sort s (N.canonical s n).(N.origin)
      (N.canonical s n).(N.core) ltac:(now symmetry)) as [sorts shape].
    rewrite fixed in sorts, shape. destruct (N.canonical s n).
    cbn in *. split; [exact sorts | ].
    rewrite shape. apply form_equal_refl.
    exact canonical_shape.
  - cbn [N.canonical]. rewrite fixed.
    split; [reflexivity | apply form_equal_refl; now apply canonical_code].
Qed.

Lemma compare_outward_view s n m : product_code n -> product_code m ->
  compare_outward s n m = true ->
  view_equal (N.canonical s n) (N.canonical s m).
Proof.
  intros left right equal. apply form_eqb_spec in equal.
  eapply view_equal_trans; [apply view_equal_sym; now apply normalized_view | ].
  eapply view_equal_trans.
  - apply canonical_equal; [reflexivity | exact equal].
  - now apply normalized_view.
Qed.

Theorem outward_comparison_complete s n m :
  product_code n -> sorted s n -> product_code m -> sorted s m ->
  (compare_outward s n m = true <-> outward_join s n m).
Proof.
  intros left_code left_ok right_code right_ok. unfold compare_outward.
  rewrite form_eqb_spec. split.
  - intros compares.
    destruct (outward_normalization_complete s n left_code left_ok)
      as [n' [left_path [_ left_form]]].
    destruct (outward_normalization_complete s m right_code right_ok)
      as [m' [right_path [_ right_form]]].
    exists n', m'. split; [exact left_path | split; [exact right_path | ]].
    eapply form_equal_trans; [now apply form_equal_sym | ].
    eapply form_equal_trans; [exact compares | exact right_form].
  - intros [n' [m' [left_path [right_path compares]]]].
    destruct (steps_preserve _ _ _ left_path left_code left_ok) as [_ [_ left_view]].
    destruct (steps_preserve _ _ _ right_path right_code right_ok) as [_ [_ right_view]].
    apply render_equal; [reflexivity | ].
    eapply view_equal_trans; [exact left_view | ].
    eapply view_equal_trans.
    + now apply canonical_equal.
    + now apply view_equal_sym.
Qed.

(** A negative result refutes structural joinability. This statement
    refers to the equations above, rather than to every PCUIC conversion. *)
Corollary outward_comparison_refutes s n m :
  product_code n -> sorted s n -> product_code m -> sorted s m ->
  compare_outward s n m = false -> ~ outward_join s n m.
Proof.
  intros nc ns mc ms declined joins.
  apply (proj2 (outward_comparison_complete s n m nc ns mc ms)) in joins.
  congruence.
Qed.

(** The symmetric equational closure on well-sorted forms. Requiring
    each node to be sorted prevents paths through ill-sorted metadata. *)
Inductive outward_equation s : normal_form -> normal_form -> Prop :=
| equation_step n m : product_code n -> sorted s n -> step s n m ->
    outward_equation s n m
| equation_annotations n m : sorted s n -> sorted s m -> form_equal n m ->
    outward_equation s n m
| equation_sym n m : outward_equation s n m -> outward_equation s m n
| equation_trans n m p : outward_equation s n m -> outward_equation s m p ->
    outward_equation s n p.

Lemma equation_canonical s n m : outward_equation s n m ->
  view_equal (N.canonical s n) (N.canonical s m).
Proof.
  induction 1.
  - now apply step_canonical.
  - now apply canonical_equal.
  - now apply view_equal_sym.
  - eapply view_equal_trans; eassumption.
Qed.

Lemma steps_to_equation s n m : steps s n m -> product_code n -> sorted s n ->
  outward_equation s n m.
Proof.
  induction 1 as [n m moved | n | n m p nm IHnm mp IHmp]; intros code ok.
  - now apply equation_step.
  - apply equation_annotations; [exact ok | exact ok | now apply form_equal_refl].
  - destruct (steps_preserve _ _ _ nm code ok) as [code_m [ok_m _]].
    apply (equation_trans s n m p); auto.
Qed.

Theorem outward_equations_decided s n m :
  product_code n -> sorted s n -> product_code m -> sorted s m ->
  (compare_outward s n m = true <-> outward_equation s n m).
Proof.
  intros nc ns mc ms. split.
  - intros accepted.
    apply (proj1 (outward_comparison_complete s n m nc ns mc ms)) in accepted.
    destruct accepted as [x [y [nx [my xy]]]].
    destruct (steps_preserve _ _ _ nx nc ns) as [_ [sx _]].
    destruct (steps_preserve _ _ _ my mc ms) as [_ [sy _]].
    apply (equation_trans s n x m); [now apply steps_to_equation | ].
    apply (equation_trans s x y m).
    + now apply equation_annotations.
    + apply equation_sym. now apply steps_to_equation.
  - intro convert. unfold compare_outward. apply form_eqb_spec.
    apply render_equal; [reflexivity | now apply equation_canonical].
Qed.

End Constraints.
End OutwardProductCompleteness.
