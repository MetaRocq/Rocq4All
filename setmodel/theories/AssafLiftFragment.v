(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool Arith Lia Relations Relation_Operators Wf_nat.
From MetaRocq.SetModel Require Import AssafFiniteDecoding.
From MetaRocq.Common Require Import Universes PropTypeCumulativity.

(** A first-order skeleton of the product/lift rewrite system, parameterized
    by a sort algebra and instantiated on ALL numerical universes. It checks
    sort annotations and reflection, not dependent typing, beta/eta or inductives. The separate
    AssafConstrainedFragment supplies a symbolic-universe/constraint instance;
    rewrite indices still use syntactic rather than logical sort equality. *)
Module AssafLiftFragment.
(** The rewrite proofs use an explicit algebra value, not postulated
    axioms. Both the finite decoding example and the full numerical sort
    hierarchy below provide all its required laws. *)
Record algebra := Algebra {
  carrier : Type;
  equality_test : carrier -> carrier -> bool;
  equality_spec : forall s t, equality_test s t = true <-> s = t;
  pi_sort : carrier -> carrier -> carrier;
  order : carrier -> carrier -> Prop;
  order_reflexive : forall s, order s s;
  order_transitive : forall s t r, order s t -> order t r -> order s r;
  pi_domain_monotone : forall s s' t, order s s' -> order (pi_sort s t) (pi_sort s' t);
  pi_codomain_monotone : forall s t t', order t t' -> order (pi_sort s t) (pi_sort s t')
}.

Section Theory.
Context {alg : algebra}.
Local Abbreviation kind := (carrier alg).
Local Abbreviation same := (equality_test alg).
Local Abbreviation same_spec := (equality_spec alg).
Local Abbreviation product_sort := (pi_sort alg).
Local Abbreviation below := (order alg).
Local Abbreviation below_transitive := (order_transitive alg).
Local Abbreviation product_domain_monotone := (pi_domain_monotone alg).
Local Abbreviation product_codomain_monotone := (pi_codomain_monotone alg).

Lemma same_refl s : same s s = true.
Proof. apply same_spec; reflexivity. Qed.

Inductive code :=
| atom (sort : kind) (name : nat)
| product (domain_sort codomain_sort : kind) (domain codomain : code)
| up (source target : kind) (body : code).

Definition level c :=
  match c with atom s _ => s | product s t _ _ => product_sort s t | up _ t _ => t end.

Fixpoint sorted c : Prop :=
  match c with
  | atom _ _ => True
  | product s t A B => sorted A /\ sorted B /\ level A = s /\ level B = t
  | up s t A => sorted A /\ level A = s /\ below s t
  end.

Fixpoint bare c : Prop :=
  match c with atom _ _ => True | product _ _ A B => bare A /\ bare B | up _ _ _ => False end.

Definition normal c : Prop :=
  match c with up s t A => s <> t /\ bare A | _ => bare c end.

Record view := pack { origin : kind; upper : kind; core : code }.

Fixpoint canonical c : view :=
  match c with
  | atom s _ => pack s s c
  | product s t A B =>
    let a := canonical A in let b := canonical B in
    pack (product_sort a.(origin) b.(origin)) (product_sort s t)
      (product a.(origin) b.(origin) a.(core) b.(core))
  | up _ t A => let a := canonical A in pack a.(origin) t a.(core)
  end.

Definition render a :=
  if same a.(origin) a.(upper) then a.(core)
  else up a.(origin) a.(upper) a.(core).
Definition normalize c := render (canonical c).

Lemma canonical_upper c : (canonical c).(upper) = level c.
Proof. destruct c; reflexivity. Qed.

Lemma canonical_core c : sorted c ->
  sorted (canonical c).(core) /\
  level (canonical c).(core) = (canonical c).(origin) /\ bare (canonical c).(core).
Proof.
  induction c; cbn; intro well.
  - auto.
  - destruct well as [wa [wb [la lb]]].
    destruct (IHc1 wa) as [a [la' ba]].
    destruct (IHc2 wb) as [b [lb' bb]].
    cbn. repeat split; auto.
  - exact (IHc (proj1 well)).
Qed.

Lemma canonical_bound c : sorted c -> below (canonical c).(origin) (canonical c).(upper).
Proof.
  induction c; cbn; intro well.
  - apply order_reflexive.
  - destruct well as [wa [wb [la lb]]].
    pose proof (IHc1 wa) as ha; pose proof (IHc2 wb) as hb.
    rewrite !canonical_upper in ha, hb. rewrite la in ha. rewrite lb in hb.
    eapply below_transitive.
    + exact (product_domain_monotone _ _ _ ha).
    + exact (product_codomain_monotone _ _ _ hb).
  - destruct well as [wa [la below]].
    pose proof (IHc wa) as h. rewrite canonical_upper, la in h.
    exact (below_transitive _ _ _ h below).
Qed.

Lemma normalize_sorted c : sorted c -> sorted (normalize c) /\ level (normalize c) = level c.
Proof.
  intro well. destruct (canonical_core c well) as [wc [lc bc]].
  pose proof (canonical_bound c well) as bound.
  pose proof (canonical_upper c) as target.
  unfold normalize, render.
  destruct (same (origin (canonical c)) (upper (canonical c))) eqn:eq.
  - apply same_spec in eq. split; [exact wc | now rewrite lc, eq].
  - cbn. repeat split; auto.
Qed.

Inductive step : code -> code -> Prop :=
| drop s A : step (up s s A) A
| merge a b c A : step (up b c (up a b A)) (up a c A)
| pull_domain s s' t A B : step (product s' t (up s s' A) B)
    (up (product_sort s t) (product_sort s' t) (product s t A B))
| pull_codomain s t t' A B : step (product s t' A (up t t' B))
    (up (product_sort s t) (product_sort s t') (product s t A B))
| in_domain s t A A' B : step A A' -> step (product s t A B) (product s t A' B)
| in_codomain s t A B B' : step B B' -> step (product s t A B) (product s t A B')
| in_up s t A A' : step A A' -> step (up s t A) (up s t A').

Fixpoint weight c :=
  match c with atom _ _ => 2 | product _ _ A B => weight A * weight B | up _ _ A => S (weight A) end.
Lemma weight_positive c : 2 <= weight c.
Proof. induction c; cbn; nia. Qed.
Lemma step_decreases c d : step c d -> weight d < weight c.
Proof.
  intro moved; induction moved; cbn in *;
    try pose proof (weight_positive A); try pose proof (weight_positive B); nia.
Qed.

Lemma step_sorted c d : step c d -> sorted c -> sorted d /\ level d = level c.
Proof.
  intro moved; induction moved; cbn; intro well.
  - destruct well as [wa [la _]]. auto.
  - destruct well as [[wa [la ab]] [_ bc]].
    split; [repeat split; auto; exact (below_transitive _ _ _ ab bc) | reflexivity].
  - destruct well as [[wa [la ab]] [wb [_ lb]]].
    split; [repeat split; auto; exact (product_domain_monotone _ _ _ ab) | reflexivity].
  - destruct well as [wa [[wb [lb ab]] [la _]]].
    split; [repeat split; auto; exact (product_codomain_monotone _ _ _ ab) | reflexivity].
  - destruct well as [wa [wb [la lb]]].
    destruct (IHmoved wa) as [wa' same]. split; [repeat split; auto; congruence | reflexivity].
  - destruct well as [wa [wb [la lb]]].
    destruct (IHmoved wb) as [wb' same]. split; [repeat split; auto; congruence | reflexivity].
  - destruct well as [wa [la ab]].
    destruct (IHmoved wa) as [wa' same]. split; [repeat split; auto; congruence | reflexivity].
Qed.

Lemma step_canonical c d : step c d -> sorted c -> canonical c = canonical d.
Proof.
  intro moved; induction moved; cbn; intro well; try reflexivity.
  - destruct well as [wa [la ab]].
    pose proof (canonical_upper A) as target.
    destruct (canonical A); cbn in *; subst; reflexivity.
  - rewrite (IHmoved (proj1 well)); reflexivity.
  - rewrite (IHmoved (proj1 (proj2 well))); reflexivity.
  - rewrite (IHmoved (proj1 well)); reflexivity.
Qed.

(** The central two-reflection critical pair joins at the SAME computed
    root, independently of the order in which domain/codomain lifts move. *)
Lemma domain_codomain_overlap s s' t t' A B :
  clos_refl_trans code step
    (up (product_sort s t') (product_sort s' t') (product s t' A (up t t' B)))
    (up (product_sort s t) (product_sort s' t') (product s t A B)) /\
  clos_refl_trans code step
    (up (product_sort s' t) (product_sort s' t') (product s' t (up s s' A) B))
    (up (product_sort s t) (product_sort s' t') (product s t A B)).
Proof.
  split.
  - eapply rt_trans; [apply rt_step; apply in_up; apply pull_codomain | ].
    apply rt_step; apply merge.
  - eapply rt_trans; [apply rt_step; apply in_up; apply pull_domain | ].
    apply rt_step; apply merge.
Qed.

Lemma bare_normal c : bare c -> normal c.
Proof. destruct c; cbn; tauto. Qed.

Lemma normalize_normal c : sorted c -> normal (normalize c).
Proof.
  intro well. destruct (canonical_core c well) as [_ [_ bc]].
  unfold normalize, render.
  destruct (same (origin (canonical c)) (upper (canonical c))) eqn:eq.
  - exact (bare_normal _ bc).
  - cbn. split; [ | exact bc].
    intro equal; rewrite equal, same_refl in eq; discriminate.
Qed.

Lemma bare_canonical c : bare c -> sorted c ->
  canonical c = pack (level c) (level c) c.
Proof.
  induction c as [s n | s t A IHA B IHB | s t A IHA]; cbn;
    intros bare_code well; [reflexivity | | contradiction].
  destruct bare_code as [ba bb]; destruct well as [wa [wb [la lb]]].
  rewrite (IHA ba wa), (IHB bb wb); cbn; now rewrite la, lb.
Qed.

Lemma normalize_bare c : bare c -> sorted c -> normalize c = c.
Proof.
  intros b w. unfold normalize; rewrite (bare_canonical c b w).
  unfold render; cbn; now rewrite same_refl.
Qed.

Lemma normalize_self c : normal c -> sorted c -> normalize c = c.
Proof.
  destruct c as [s n | s t A B | s t A]; intros nrm well;
    try (apply normalize_bare; assumption).
  destruct nrm as [different ba]; destruct well as [wa [la below]].
  unfold normalize; cbn; rewrite (bare_canonical A ba wa); cbn.
  rewrite la. unfold render; cbn.
  destruct (same s t) eqn:eq; [apply same_spec in eq; contradiction | reflexivity].
Qed.

Lemma normal_shape c : normal c -> bare c \/ exists s t A, c = up s t A.
Proof. destruct c; cbn; auto; right; eauto. Qed.

Lemma progress c : sorted c -> normal c \/ exists d, step c d.
Proof.
  induction c as [s n | s t A IHA B IHB | s t A IHA]; cbn; intro well.
  - left; exact I.
  - destruct well as [wa [wb [la lb]]].
    destruct (IHA wa) as [na | [a moved]].
    + destruct (normal_shape A na) as [ba | [a [a' [raw eq]]]].
      * destruct (IHB wb) as [nb | [b moved]].
        -- destruct (normal_shape B nb) as [bb | [b [b' [raw eq]]]].
           ++ left; auto.
           ++ subst B; cbn in lb; subst t; right; eexists; apply pull_codomain.
        -- right; eexists; apply in_codomain; exact moved.
      * subst A; cbn in la; subst s; right; eexists; apply pull_domain.
    + right; eexists; apply in_domain; exact moved.
  - destruct well as [wa [la below]].
    destruct (same s t) eqn:eq.
    + apply same_spec in eq; subst t; right; eexists; apply drop.
    + destruct (IHA wa) as [na | [a moved]].
      * destruct (normal_shape A na) as [ba | [a [a' [raw equal]]]].
        -- left; split; [ | exact ba].
           intro equal; subst t; rewrite same_refl in eq; discriminate.
        -- subst A; cbn in la; subst s; right; eexists; apply merge.
      * right; eexists; apply in_up; exact moved.
Qed.

Lemma bare_no_step c : bare c -> forall d, ~ step c d.
Proof.
  induction c; cbn; intros b d moved; [inversion moved | | contradiction].
  destruct b as [ba bb]. inversion moved; subst; cbn in *;
    try contradiction.
  all: first [eapply (IHc1 ba); eassumption | eapply (IHc2 bb); eassumption].
Qed.

Lemma normal_no_step c : normal c -> forall d, ~ step c d.
Proof.
  destruct c; intros n d moved;
    try (exact (bare_no_step _ n _ moved)).
  destruct n as [different b]. inversion moved; subst; cbn in *;
    try contradiction; eauto using bare_no_step.
  eapply (bare_no_step _ b); eassumption.
Qed.

Lemma steps_sorted c d : clos_refl_trans code step c d -> sorted c -> sorted d.
Proof.
  intro path; induction path; intro well.
  - exact (proj1 (step_sorted _ _ H well)).
  - exact well.
  - exact (IHpath2 (IHpath1 well)).
Qed.

Lemma steps_canonical c d : clos_refl_trans code step c d -> sorted c ->
  canonical c = canonical d.
Proof.
  intro path; induction path; intro well.
  - exact (step_canonical _ _ H well).
  - reflexivity.
  - rewrite (IHpath1 well). exact (IHpath2 (steps_sorted _ _ path1 well)).
Qed.

Lemma normal_form_exists c : sorted c ->
  exists n, clos_refl_trans code step c n /\ normal n.
Proof.
  refine (well_founded_induction (well_founded_ltof code weight)
    (fun c => sorted c -> exists n, clos_refl_trans code step c n /\ normal n) _ c).
  intros a IH well. destruct (progress a well) as [done | [next moved]].
  - exists a; split; [apply rt_refl | exact done].
  - destruct (IH next (step_decreases _ _ moved) (proj1 (step_sorted _ _ moved well)))
      as [answer [path done]].
    exists answer; split; [ | exact done].
    eapply rt_trans; [apply rt_step; exact moved | exact path].
Qed.

Lemma normal_form_unique c a b : sorted c ->
  clos_refl_trans code step c a -> normal a ->
  clos_refl_trans code step c b -> normal b -> a = b.
Proof.
  intros well left normal_left right normal_right.
  assert (first : normalize c = a).
  { unfold normalize; rewrite (steps_canonical _ _ left well).
    exact (normalize_self _ normal_left (steps_sorted _ _ left well)). }
  assert (second : normalize c = b).
  { unfold normalize; rewrite (steps_canonical _ _ right well).
    exact (normalize_self _ normal_right (steps_sorted _ _ right well)). }
  congruence.
Qed.

Theorem fragment_confluent c a b : sorted c ->
  clos_refl_trans code step c a -> clos_refl_trans code step c b ->
  exists join, clos_refl_trans code step a join /\ clos_refl_trans code step b join.
Proof.
  intros well left right.
  destruct (normal_form_exists a (steps_sorted _ _ left well)) as [na [pa normal_a]].
  destruct (normal_form_exists b (steps_sorted _ _ right well)) as [nb [pb normal_b]].
  assert (same : na = nb).
  { eapply normal_form_unique; [exact well | | exact normal_a | | exact normal_b].
    - eapply rt_trans; [exact left | exact pa].
    - eapply rt_trans; [exact right | exact pb]. }
  subst nb; exists na; auto.
Qed.

End Theory.

Module K := MetaRocq.SetModel.AssafFiniteDecoding.AssafFiniteDecoding.
Definition finite_same (s t : K.kind) : bool :=
  match s, t with K.kProp,K.kProp | K.k0,K.k0 | K.k1,K.k1 => true | _,_ => false end.
Lemma finite_same_spec s t : finite_same s t = true <-> s = t.
Proof. destruct s, t; cbn; intuition discriminate. Qed.

Definition finite_algebra : algebra.
Proof.
  refine (Algebra K.kind finite_same finite_same_spec K.product_sort K.below
    _ K.below_transitive K.product_domain_monotone K.product_codomain_monotone).
  intro s; destruct s; exact I.
Defined.

Definition numerical_same (s t : Sort.t_ nat) : bool :=
  match s, t with
  | Sort.sSProp,Sort.sSProp | Sort.sProp,Sort.sProp => true
  | Sort.sType n,Sort.sType m => Nat.eqb n m
  | _,_ => false
  end.
Lemma numerical_same_spec s t : numerical_same s t = true <-> s = t.
Proof.
  destruct s, t; cbn; try (solve [intuition discriminate]).
  rewrite Nat.eqb_eq; intuition congruence.
Qed.

Module C := MetaRocq.Common.PropTypeCumulativity.PropTypeCumulativity.
Lemma numerical_domain_monotone s s' t :
  C.leq (fun x y : nat => (x <= y)%nat) s s' ->
  C.leq (fun x y : nat => (x <= y)%nat)
    (Sort.csort_of_product s t) (Sort.csort_of_product s' t).
Proof. destruct s, s', t; cbn; intuition lia. Qed.

Definition numerical_algebra : algebra.
Proof.
  refine (Algebra (Sort.t_ nat) numerical_same numerical_same_spec
    Sort.csort_of_product (C.leq (fun x y : nat => (x <= y)%nat))
    _ _ numerical_domain_monotone C.assaf_computed_product_target).
  - apply C.reflexive; intros; lia.
  - apply C.transitive; intros; lia.
Defined.

(** The general confluence theorem therefore covers SProp, Prop, and
    arbitrarily large numerical universes, with only Prop <= Type added. *)
Corollary numerical_fragment_confluent (c a b : @code numerical_algebra) :
  sorted c -> clos_refl_trans _ step c a -> clos_refl_trans _ step c b ->
  exists join, clos_refl_trans _ step a join /\ clos_refl_trans _ step b join.
Proof. apply fragment_confluent. Qed.

Import K.
Local Abbreviation f_atom := (@atom finite_algebra).
Local Abbreviation f_product := (@product finite_algebra).
Local Abbreviation f_up := (@up finite_algebra).

Example low_root_is_preserved :
  normalize (f_up kProp k0 (f_product k1 kProp (f_atom k1 0) (f_atom kProp 1))) =
    f_up kProp k0 (f_product k1 kProp (f_atom k1 0) (f_atom kProp 1)).
Proof. reflexivity. Qed.

Example lifted_codomain_has_high_root :
  normalize (f_product k1 k0 (f_atom k1 0) (f_up kProp k0 (f_atom kProp 1))) =
    f_up kProp k1 (f_product k1 kProp (f_atom k1 0) (f_atom kProp 1)).
Proof. reflexivity. Qed.

Example reflection_agrees_at_common_root :
  normalize (f_up k0 k1 (f_up kProp k0 (f_product k1 kProp (f_atom k1 0) (f_atom kProp 1)))) =
  normalize (f_product k1 k0 (f_atom k1 0) (f_up kProp k0 (f_atom kProp 1))).
Proof. reflexivity. Qed.

End AssafLiftFragment.
