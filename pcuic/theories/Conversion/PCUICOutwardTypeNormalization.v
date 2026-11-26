(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool Lia.
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Common Require Import config Universes PropTypeUniverseGraph uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICGuard.
From MetaRocq.PCUIC.Syntax Require Import PCUICLiftSubst PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICWfUniverses PCUICPropTypeFunctions.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICDeepNormal
  PCUICProductLiftForms PCUICProductLiftNormalization PCUICProductCommonLift
  PCUICUnivSubstitutionConv PCUICOutwardProductCompleteness.

(** A source derivation for outward product/lift normalization. Existing
    certificates can supply normal forms at leaves. A product normalizes
    its domain and dependent codomain. A lift keeps its target and does
    not require a head step that pushes it into the codomain. *)
Module OutwardTypeNormalization.
Module Forms := ProductLiftForms.
Module Bridge := ProductLiftNormalization.
Module F := PropTypeFunctions.
Module Equations := OutwardProductCompleteness.

Fixpoint quote_product_form (atom : normal_form -> term) (n : normal_form) : term :=
  match n with
  | nfProd r sa sb a b =>
      tProd {| binder_name := nAnon; binder_relevance := r |} sa sb
        (quote_product_form atom a) (quote_product_form atom b)
  | nfUp sa sb a => tUp sa sb (quote_product_form atom a)
  | _ => atom n
  end.

Definition lift_allowed phi (source target : sort) : bool :=
  match source, target with
  | Sort.sProp, Sort.sType _ => true
  | Sort.sType _, Sort.sType _ => normal_sort_eqb phi (Sort.sup source target) target
  | _, _ => normal_sort_eqb phi source target
  end.

Lemma lift_allowed_spec phi source target :
  lift_allowed phi source target = true <->
  Forms.C.leq (leq_universe phi) source target.
Proof.
  destruct source, target; cbn [lift_allowed Forms.C.leq leq_sort_];
    rewrite ?normal_sort_eqb_spec; try (cbn; tauto).
  cbn [Sort.sup Sort.sup_ eq_sort eq_sort_].
  unfold eq_universe, eq0_universe, leq_universe, leq0_universe.
  split.
  - intros bound v valid. specialize (bound v valid).
    rewrite (val_sup v t t0) in bound. lia.
  - intros bound v valid. rewrite (val_sup v t t0).
    apply PeanoNat.Nat.max_r, bound. exact valid.
Qed.

(** A graph satisfying the existing universe-checking contract computes
    the exact same lift verdict as the normalization guard. *)
Lemma lift_allowed_graph_verdict
    (m : universe_model) (uctx : ContextSet.t)
    (invariants : global_uctx_invariants uctx) (model : model_of_uctx m uctx)
    check (correct : check_spec uctx check) source target
    (source_declared : levels_declared_sort uctx source)
    (target_declared : levels_declared_sort uctx target) :
  lift_allowed (snd uctx) source target =
  check_leqb_prop_type_gen check source target.
Proof.
  apply eq_true_iff_eq.
  rewrite lift_allowed_spec.
  symmetry. exact (check_leqb_prop_type_spec_gen m uctx invariants model
    check correct source target source_declared target_declared).
Qed.

(** Valid universe instantiation preserves acceptance of an explicit lift. *)
Lemma lift_allowed_subst_instance {cf : checker_flags} phi phi' u source target :
  valid_constraints phi' (subst_instance_cstrs u phi) ->
  lift_allowed phi source target = true ->
  lift_allowed phi' (subst_instance u source) (subst_instance u target) = true.
Proof.
  intros valid accepted.
  apply lift_allowed_spec in accepted. apply lift_allowed_spec.
  destruct source, target; cbn in accepted |- *; try exact accepted.
  exact (leq_universe_subst_instance phi phi' u valid _ _ accepted).
Qed.

(** The supersort comparison stays in Type even for the new Prop-to-Type edge. *)
Lemma lift_allowed_super phi source target :
  lift_allowed phi source target = true ->
  leq_sort phi (Sort.super source) (Sort.super target).
Proof.
  intros accepted. apply lift_allowed_spec in accepted.
  destruct source, target; try solve [apply leq_sort_super; exact accepted].
  change (forall v, satisfies v phi ->
    (val v (Universe.make LevelExpr.type1) <= val v (Universe.succ t))%nat).
  intros v valid.
  rewrite Universe.val_make, val_succ.
  change (1 <= val v t + 1)%nat.
  pose proof (val_zero_exprs v t). lia.
Qed.

Lemma sort_wellformed_check {cf : checker_flags} (Σ : global_env_ext) s :
  wf_sortb Σ s = true <-> wf_sort Σ s.
Proof. destruct (wf_sort_reflect Σ (s := s)); intuition congruence. Qed.

Section Derivations.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Inductive type_form_derivation : context -> term -> normal_form -> sort -> Type :=
| existing_form Γ A n s :
    deep_type Σ Γ A n s ->
    type_form_derivation Γ A n s
| product_form Γ na sa sb A B nA nB :
    wf_sort Σ (Sort.sort_of_product sa sb) ->
    isSortRel sa na.(binder_relevance) ->
    type_form_derivation Γ A nA sa ->
    type_form_derivation (Γ ,, vass na sa A) B nB sb ->
    type_form_derivation Γ (tProd na sa sb A B)
      (nfProd na.(binder_relevance) sa sb nA nB) (Sort.sort_of_product sa sb)
| lifted_form Γ s t A n :
    wf_sort Σ t ->
    Forms.C.leq (leq_universe (global_ext_constraints Σ)) s t ->
    type_form_derivation Γ A n s ->
    type_form_derivation Γ (tUp s t A) (nfUp s t n) t
| reindexed_form Γ A n s t :
    wf_sort Σ t ->
    eq_sort Σ s t ->
    type_form_derivation Γ A n s ->
    type_form_derivation Γ A n t.

Lemma sort_deep_type Γ r s :
  wf_sort Σ r -> wf_sort Σ s ->
  normal_sort_eqb Σ s (Sort.super r) = true ->
  deep_type Σ Γ (tSort r) (nfSort r) s.
Proof.
  intros source_ok target_ok sorts.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl | apply dn_whnf_sort].
  - now apply dn_type_sort.
Qed.

Lemma relative_sort_deep_type Γ i na k r s :
  nth_error Γ i = Some (vass na k (tSort r)) ->
  wf_sort Σ r -> wf_sort Σ s ->
  normal_sort_eqb Σ (Sort.super r) k = true ->
  normal_type_el_eqb Σ (Sort.super s) (nfSort s) (Sort.super r) (nfSort r) = true ->
  deep_type Σ Γ (tRel i) (nfRel i) s.
Proof.
  intros lookup actual expected recorded same.
  assert (neutral : normal_derivation Σ (nj_whne Γ (tRel i))).
  { apply dn_whne_rel. now rewrite lookup. }
  assert (type : deep_type Σ Γ (tSort r) (nfSort r) (Sort.super r)).
  { apply sort_deep_type; [exact actual | now apply wf_sort_super | apply normal_sort_eqb_refl]. }
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl | now apply dn_whnf_ne].
  - eapply dn_type_neutral; [exact expected | exact type | exact neutral | | exact same].
    change (normal_derivation Σ
      (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) (tSort r)) (Sort.super r))).
    eapply dn_neutral_rel with (decl := vass na k (tSort r));
      [exact lookup | exact recorded | exact neutral | exact type].
Qed.

Lemma relative_sort_form Γ i na s :
  nth_error Γ i = Some (vass na (Sort.super s) (tSort s)) ->
  wf_sort Σ s ->
  type_form_derivation Γ (tRel i) (nfRel i) s.
Proof.
  intros lookup sort_ok. apply existing_form.
  eapply relative_sort_deep_type; [exact lookup | exact sort_ok | exact sort_ok
    | apply normal_sort_eqb_refl | apply normal_type_el_eqb_refl].
Qed.

Definition sort_leaf (Γ : context) (A : term) (s : sort) : option normal_form :=
  match A with
  | tSort r =>
      if wf_sortb Σ r && wf_sortb Σ s && normal_sort_eqb Σ s (Sort.super r)
      then Some (nfSort r) else None
  | tRel i =>
      match nth_error Γ i with
      | Some {| decl_body := None; decl_type := tSort r; decl_sort := k |} =>
          if wf_sortb Σ r && wf_sortb Σ s && normal_sort_eqb Σ (Sort.super r) k &&
             normal_type_el_eqb Σ (Sort.super s) (nfSort s) (Sort.super r) (nfSort r)
          then Some (nfRel i) else None
      | _ => None
      end
  | _ => None
  end.

Lemma sort_leaf_sound Γ A s n : sort_leaf Γ A s = Some n -> deep_type Σ Γ A n s.
Proof.
  destruct A; cbn [sort_leaf]; try discriminate.
  - destruct (nth_error Γ n0) as [[name body code recorded] | ] eqn:lookup; try discriminate.
    destruct body; try discriminate. destruct code; try discriminate.
    match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks eqn:tests; try discriminate
    end.
    rewrite !andb_true_iff in tests.
    destruct tests as [[[source_ok target_ok] actual] same].
    intros found. injection found as <-.
    eapply relative_sort_deep_type; [exact lookup | | | exact actual | exact same];
      now apply sort_wellformed_check.
  - match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks eqn:tests; try discriminate
    end.
    rewrite !andb_true_iff in tests. destruct tests as [[source_ok target_ok] actual].
    intros found. injection found as <-.
    apply sort_deep_type; [ | | exact actual]; now apply sort_wellformed_check.
Qed.

Lemma source_sort_reindex Γ A s t :
  F.typing Σ Γ A (tSort s) -> eq_sort Σ s t -> F.typing Σ Γ A (tSort t).
Proof.
  intros typed sorts.
  eapply F.ty_conversion; [exact typed | apply F.ty_sort | now apply F.cv_sort].
Qed.

Definition quote_sort_leaf (n : normal_form) : term :=
  match n with
  | nfRel i => tRel i
  | nfSort s => tSort s
  | _ => tRel 0
  end.

Lemma sort_leaf_quote Γ A s n : sort_leaf Γ A s = Some n ->
  match n with
  | nfSort _ | nfRel _ => quote_sort_leaf n = A
  | _ => False
  end.
Proof.
  destruct A; cbn [sort_leaf]; try discriminate.
  - destruct (nth_error Γ n0) as [[name body code recorded] | ]; try discriminate.
    destruct body; try discriminate. destruct code; try discriminate.
    match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks; try discriminate
    end.
    intros found. now injection found as <-.
  - match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks; try discriminate
    end.
    intros found. now injection found as <-.
Qed.

Lemma sort_leaf_typed Γ A s n :
  sort_leaf Γ A s = Some n -> F.typing Σ Γ A (tSort s).
Proof.
  destruct A; cbn [sort_leaf]; try discriminate.
  - destruct (nth_error Γ n0) as [[name body code recorded] | ] eqn:lookup; try discriminate.
    destruct body; try discriminate. destruct code; try discriminate.
    match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks eqn:tests; try discriminate
    end.
    intros _.
    apply andb_true_iff in tests as [_ same].
    match type of same with
    | normal_type_el_eqb _ _ (nfSort ?expected) _ (nfSort ?actual) = true =>
      change (normal_sort_eqb Σ (Sort.super expected) (Sort.super actual) &&
        normal_sort_eqb Σ expected actual = true) in same;
      apply andb_true_iff in same as [_ same];
      apply normal_sort_eqb_spec in same;
      eapply source_sort_reindex with (s := actual);
      [exact (F.ty_rel Σ Γ n0 _ lookup) | symmetry; exact same]
    end.
  - match goal with |- (if ?checks then _ else _) = _ -> _ =>
      destruct checks eqn:tests; try discriminate
    end.
    intros _.
    apply andb_true_iff in tests as [_ same].
    apply normal_sort_eqb_spec in same.
    eapply source_sort_reindex; [apply F.ty_sort | symmetry; exact same].
Qed.

Lemma source_form_sorted Γ A n s :
  type_form_derivation Γ A n s -> Forms.well_sorted Σ s n.
Proof.
  induction 1 as [Γ A n s derive | Γ na sa sb A B nA nB sorted relevant left IHleft right IHright
    | Γ s t A n sorted bound derive IH | Γ A n s t sorted same derive IH].
  - exact (Bridge.computational_skeleton Σ _ derive).
  - cbn. split; [reflexivity | now split].
  - cbn. split; [reflexivity | now split].
  - exact (Forms.well_sorted_reindex Σ s t n same IH).
Qed.

Definition source_normalizes Γ A n s : Type :=
  ∑ raw, type_form_derivation Γ A raw s × (Bridge.type_form Σ s raw = n).

Section Compute.
Context (leaf : context -> term -> sort -> option normal_form).

Fixpoint raw_form Γ A s : option normal_form :=
  match A with
  | tProd na sa sb domain codomain =>
      let root := Sort.sort_of_product sa sb in
      if wf_sortb Σ root && wf_sortb Σ s && normal_sort_eqb Σ root s &&
         eqb (relevance_of_sort sa) na.(binder_relevance) then
        match raw_form Γ domain sa, raw_form (Γ ,, vass na sa domain) codomain sb with
        | Some nA, Some nB => Some (nfProd na.(binder_relevance) sa sb nA nB)
        | _, _ => None
        end
      else None
  | tUp source target body =>
      if wf_sortb Σ target && wf_sortb Σ s && normal_sort_eqb Σ target s &&
         lift_allowed (global_ext_constraints Σ) source target then
        option_map (nfUp source target) (raw_form Γ body source)
      else None
  | head => leaf Γ head s
  end.

Definition normalize_source Γ A s : option normal_form :=
  option_map (Bridge.type_form Σ s) (raw_form Γ A s).

Lemma raw_form_induction (P : context -> term -> normal_form -> sort -> Type)
  (leaf_case : forall Γ A n s, leaf Γ A s = Some n -> P Γ A n s)
  (prod_case : forall Γ na sa sb A B nA nB,
    wf_sort Σ (Sort.sort_of_product sa sb) -> isSortRel sa na.(binder_relevance) ->
    P Γ A nA sa -> P (Γ ,, vass na sa A) B nB sb ->
    P Γ (tProd na sa sb A B) (nfProd na.(binder_relevance) sa sb nA nB)
      (Sort.sort_of_product sa sb))
  (up_case : forall Γ s t A n,
    wf_sort Σ t -> Forms.C.leq (leq_universe (global_ext_constraints Σ)) s t ->
    P Γ A n s -> P Γ (tUp s t A) (nfUp s t n) t)
  (reindex_case : forall Γ A n s t,
    wf_sort Σ t -> eq_sort Σ s t -> P Γ A n s -> P Γ A n t)
  Γ A s n : raw_form Γ A s = Some n -> P Γ A n s.
Proof.
  induction A in Γ, s, n |- *; cbn [raw_form];
    try solve [apply leaf_case].
  - destruct (wf_sortb Σ s' && wf_sortb Σ s && normal_sort_eqb Σ s' s &&
      lift_allowed (global_ext_constraints Σ) s0 s')
      eqn:checks; try discriminate.
    rewrite !andb_true_iff in checks.
    destruct checks as [[[target_ok sort_ok] target] allowed].
    destruct (raw_form Γ A s0) eqn:body; try discriminate.
    intros found. injection found as <-.
    apply normal_sort_eqb_spec in target. apply lift_allowed_spec in allowed.
    eapply reindex_case; [exact (proj1 (sort_wellformed_check Σ _) sort_ok) | exact target | ].
    apply up_case; [exact (proj1 (sort_wellformed_check Σ _) target_ok) | exact allowed | now apply IHA].
  - destruct (wf_sortb Σ (Sort.sort_of_product sA sB) && wf_sortb Σ s &&
      normal_sort_eqb Σ (Sort.sort_of_product sA sB) s &&
      eqb (relevance_of_sort sA) na.(binder_relevance)) eqn:checks; try discriminate.
    rewrite !andb_true_iff in checks.
    destruct checks as [[[root_ok sort_ok] root] relevant].
    destruct (raw_form Γ A1 sA) eqn:left, (raw_form (Γ ,, vass na sA A1) A2 sB) eqn:right;
      try discriminate.
    intros found. injection found as <-.
    apply normal_sort_eqb_spec in root.
    eapply reindex_case; [exact (proj1 (sort_wellformed_check Σ _) sort_ok) | exact root | ].
    apply prod_case.
    + exact (proj1 (sort_wellformed_check Σ _) root_ok).
    + now apply eqb_eq in relevant.
    + now apply IHA1.
    + now apply IHA2.
Qed.

Context (leaf_sound : forall Γ A s n, leaf Γ A s = Some n -> deep_type Σ Γ A n s).

Lemma raw_form_sound Γ A s n : raw_form Γ A s = Some n ->
  type_form_derivation Γ A n s.
Proof.
  intros parsed.
  eapply (raw_form_induction type_form_derivation);
    [ | exact product_form | exact lifted_form | exact reindexed_form | exact parsed].
  intros; apply existing_form; now apply leaf_sound.
Qed.

Lemma normalize_source_sound Γ A s n : normalize_source Γ A s = Some n ->
  source_normalizes Γ A n s.
Proof.
  unfold normalize_source. destruct (raw_form Γ A s) as [raw | ] eqn:found; try discriminate.
  intros result. injection result as <-. exists raw. split.
  - now apply raw_form_sound.
  - reflexivity.
Qed.
End Compute.

Definition normalize_sort_products := normalize_source sort_leaf.

(** The syntax covered by the built-in leaves and outward product and
    lift cases. Sort equality here is relative to the constraints, including
    equality between a node's recorded root and the requested sort. *)
Inductive sort_product_input : context -> term -> sort -> Type :=
| input_sort Γ r s :
    wf_sort Σ r -> wf_sort Σ s ->
    eq_sort Σ s (Sort.super r) ->
    sort_product_input Γ (tSort r) s
| input_relative Γ i na recorded r s :
    nth_error Γ i = Some (vass na recorded (tSort r)) ->
    wf_sort Σ r -> wf_sort Σ s ->
    eq_sort Σ (Sort.super r) recorded ->
    eq_sort Σ s r ->
    sort_product_input Γ (tRel i) s
| input_product Γ na sa sb A B s :
    wf_sort Σ (Sort.sort_of_product sa sb) -> wf_sort Σ s ->
    eq_sort Σ (Sort.sort_of_product sa sb) s ->
    isSortRel sa na.(binder_relevance) ->
    sort_product_input Γ A sa ->
    sort_product_input (Γ ,, vass na sa A) B sb ->
    sort_product_input Γ (tProd na sa sb A B) s
| input_lift Γ source target A s :
    wf_sort Σ target -> wf_sort Σ s ->
    eq_sort Σ target s ->
    Forms.C.leq (leq_universe (global_ext_constraints Σ)) source target ->
    sort_product_input Γ A source ->
    sort_product_input Γ (tUp source target A) s.

Lemma sort_super_equal r s : eq_sort Σ r s -> eq_sort Σ (Sort.super r) (Sort.super s).
Proof.
  destruct r, s; cbn; try tauto; try reflexivity.
  intros same v valid. specialize (same v valid).
  now rewrite !val_succ, same.
Qed.

Lemma sort_product_raw_total Γ A s :
  sort_product_input Γ A s -> ∑ n, raw_form sort_leaf Γ A s = Some n.
Proof.
  induction 1 as
    [Γ r s source_ok sort_ok same
    |Γ i na recorded r s lookup source_ok sort_ok actual same
    |Γ na sa sb A B s root_ok sort_ok same relevance left [nA parseA] right [nB parseB]
    |Γ source target A s target_ok sort_ok same allowed body [n parse]].
  - exists (nfSort r). cbn [raw_form sort_leaf].
    apply sort_wellformed_check in source_ok, sort_ok.
    apply normal_sort_eqb_spec in same. now rewrite source_ok, sort_ok, same.
  - exists (nfRel i). cbn [raw_form sort_leaf]. rewrite lookup.
    pose proof (sort_super_equal _ _ same) as super.
    apply sort_wellformed_check in source_ok, sort_ok.
    apply normal_sort_eqb_spec in same, super, actual.
    cbn [vass decl_body decl_type decl_sort].
    change ((if wf_sortb Σ r && wf_sortb Σ s &&
        normal_sort_eqb Σ (Sort.super r) recorded &&
        (normal_sort_eqb Σ (Sort.super s) (Sort.super r) &&
         normal_sort_eqb Σ s r) then Some (nfRel i) else None) = Some (nfRel i)).
    now rewrite source_ok, sort_ok, actual, super, same.
  - exists (nfProd na.(binder_relevance) sa sb nA nB).
    cbn [raw_form]. apply sort_wellformed_check in root_ok, sort_ok.
    apply normal_sort_eqb_spec in same.
    change (relevance_of_sort sa = na.(binder_relevance)) in relevance.
    rewrite relevance, eqb_refl.
    now rewrite root_ok, sort_ok, same, parseA, parseB.
  - exists (nfUp source target n). cbn [raw_form].
    apply sort_wellformed_check in target_ok, sort_ok.
    apply normal_sort_eqb_spec in same. apply lift_allowed_spec in allowed.
    now rewrite target_ok, sort_ok, same, allowed, parse.
Qed.

Theorem normalize_sort_products_total Γ A s :
  sort_product_input Γ A s -> ∑ n, normalize_sort_products Γ A s = Some n.
Proof.
  intros syntax. destruct (sort_product_raw_total _ _ _ syntax) as [n parsed].
  exists (Bridge.type_form Σ s n).
  unfold normalize_sort_products, normalize_source. now rewrite parsed.
Qed.

Lemma normalize_sort_products_sound Γ A s n :
  normalize_sort_products Γ A s = Some n -> source_normalizes Γ A n s.
Proof. apply normalize_source_sound, sort_leaf_sound. Qed.

Lemma normalize_sort_products_typed Γ A s n :
  normalize_sort_products Γ A s = Some n -> F.typing Σ Γ A (tSort s).
Proof.
  unfold normalize_sort_products, normalize_source.
  destruct (raw_form sort_leaf Γ A s) as [raw | ] eqn:parsed; try discriminate.
  intros _.
  eapply (raw_form_induction sort_leaf (fun Γ A _ s => F.typing Σ Γ A (tSort s)));
    [now intros Γ0 A0 n0 s0 found; eapply sort_leaf_typed | | | | exact parsed].
  - intros; now apply F.ty_prod.
  - intros; now apply F.ty_up.
  - intros; eapply source_sort_reindex; eassumption.
Qed.

Local Abbreviation quote := (quote_product_form quote_sort_leaf).
Local Abbreviation canonical := Forms.canonical.
Local Abbreviation below := (Forms.C.leq (leq_universe (global_ext_constraints Σ))).

Lemma conversion_sort_reindex Γ A B s t :
  F.conversion Σ Γ A B (tSort s) -> eq_sort Σ s t ->
  F.conversion Σ Γ A B (tSort t).
Proof.
  intros related same.
  eapply F.cv_retype; [exact related | apply F.ty_sort | now apply F.cv_sort].
Qed.

(** Keeping a lift even when it is reflexive makes the certificate
    compositional. The renderer removes reflexive lifts at the end. *)
Lemma sort_product_form_code Γ A s n :
  raw_form sort_leaf Γ A s = Some n -> Equations.product_code n.
Proof.
  intro parsed.
  eapply (raw_form_induction sort_leaf
    (fun _ _ n _ => Equations.product_code n)); [ | | | | exact parsed].
  - intros Δ a form target found.
    pose proof (sort_leaf_quote Δ a target form found) as quoted.
    destruct form; cbn in quoted; try contradiction; constructor.
  - intros. now constructor.
  - intros. now constructor.
  - intros. assumption.
Qed.

Local Definition quotation_certificate Γ A s origin core : Type :=
  F.typing Σ Γ A (tSort s) × F.typing Σ Γ (quote core) (tSort origin) ×
  below origin s × F.conversion Σ Γ A (tUp origin s (quote core)) (tSort s).

Local Lemma quotation_origin_reindex Γ A s origin origin' core :
  quotation_certificate Γ A s origin core -> eq_sort Σ origin origin' ->
  quotation_certificate Γ A s origin' core.
Proof.
  intros [typed [body [bound converts]]] sorts.
  assert (bound' : below origin' s).
  { apply (Forms.below_trans Σ origin' origin s); [apply Forms.equal_below; now symmetry | exact bound]. }
  split; [exact typed | ]. split; [now eapply source_sort_reindex | ].
  split; [exact bound' | ]. eapply F.cv_trans; [exact converts | ].
  eapply F.cv_up_reindex; [exact body | exact sorts | reflexivity | exact bound | exact bound'].
Qed.

Local Lemma quotation_target_reindex Γ A s s' origin core :
  quotation_certificate Γ A s origin core -> eq_sort Σ s s' ->
  quotation_certificate Γ A s' origin core.
Proof.
  intros [typed [body [bound converts]]] sorts.
  assert (bound' : below origin s').
  { eapply Forms.below_trans; [exact bound | now apply Forms.equal_below]. }
  split; [now eapply source_sort_reindex | ]. split; [exact body | ].
  split; [exact bound' | ].
  apply conversion_sort_reindex with (s := s); [ | exact sorts].
  eapply F.cv_trans; [exact converts | ].
  eapply F.cv_up_reindex; [exact body | reflexivity | exact sorts | exact bound | exact bound'].
Qed.

(** Keep a proof of conversion to any logically equal quotation. The
    induction retains the original binder context for each codomain. *)
Lemma sort_products_logical_certificate Γ A s raw :
  raw_form sort_leaf Γ A s = Some raw ->
  forall origin core,
    Equations.view_equal Σ (canonical s raw) (Forms.pack origin core) ->
    quotation_certificate Γ A s origin core.
Proof.
  apply (raw_form_induction sort_leaf
    (fun Γ A raw s => forall origin core,
      Equations.view_equal Σ (canonical s raw) (Forms.pack origin core) ->
      quotation_certificate Γ A s origin core)).
  - intros Γ0 A0 n s0 found origin core [sorts cores].
    pose proof (sort_leaf_typed Γ0 A0 s0 n found) as typed.
    pose proof (sort_leaf_quote Γ0 A0 s0 n found) as quotation.
    destruct n; try contradiction;
      cbn [quote_sort_leaf canonical Forms.core Forms.origin] in *;
      subst A0.
    + destruct core; try solve [exfalso; inversion cores].
      match type of cores with Equations.form_equal _ (nfRel ?i) (nfRel ?j) =>
        assert (indices : i = j) by (now inversion cores); rewrite <- indices
      end.
      eapply quotation_origin_reindex; [ | exact sorts ].
      split; [exact typed | ]. split; [exact typed | ].
      split; [apply Forms.below_refl | apply F.cv_sym; now apply F.cv_up_refl].
    + destruct core; try solve [exfalso; inversion cores].
      match type of cores with Equations.form_equal _ (nfSort ?u) (nfSort ?v) =>
        assert (same : eq_sort Σ u v) by (now inversion cores);
        assert (super : eq_sort Σ (Sort.super u) s0);
        [cbn [sort_leaf] in found;
         match type of found with (if ?tests then _ else _) = _ => destruct tests eqn:checks end;
           try discriminate;
         apply andb_true_iff in checks as [_ supersort]; symmetry; now apply normal_sort_eqb_spec |
         assert (wanted : eq_sort Σ (Sort.super v) s0) by
           (etransitivity; [apply sort_super_equal; symmetry; exact same | exact super]);
         pose proof (conversion_sort_reindex _ _ _ _ _ (F.cv_sort Σ Γ0 u v same) wanted) as codes;
         pose proof (source_sort_reindex _ _ _ _ (F.ty_sort Σ Γ0 v) wanted) as other]
      end.
      eapply quotation_origin_reindex; [ | exact sorts ].
      cbn [quote_product_form quote_sort_leaf].
      split; [exact typed | ]. split; [exact other | ].
      split; [apply Forms.below_refl | ].
      eapply F.cv_trans; [exact codes | apply F.cv_sym; now apply F.cv_up_refl].
  - intros Γ0 na sa sb A0 B0 nA nB _ _ left right origin core [root_equal cores].
    cbn [canonical Forms.core Forms.origin] in root_equal, cores.
    destruct core; try solve [exfalso; inversion cores].
    match type of cores with
    | Equations.form_equal _ (nfProd ?rel ?d0 ?c0 ?old_a ?old_b) (nfProd ?rel' ?d ?c ?af ?bf) =>
      assert (relevance : rel = rel') by (now inversion cores);
      assert (dd : eq_sort Σ d0 d) by (now inversion cores);
      assert (cc : eq_sort Σ c0 c) by (now inversion cores);
      assert (aa : Equations.form_equal Σ old_a af) by (now inversion cores);
      assert (bb : Equations.form_equal Σ old_b bf) by (now inversion cores);
      subst rel'; rename d into domain_sort; rename c into codomain_sort;
      rename af into domain_form; rename bf into codomain_form
    end.
    set (d := domain_sort) in *. set (c := codomain_sort) in *.
    set (af := domain_form) in *. set (bf := codomain_form) in *.
    destruct (left d af (conj dd aa)) as [domain [core_domain [domain_bound domain_eq]]].
    destruct (right c bf (conj cc bb)) as [family [core_family [family_bound family_eq]]].
    set (a := quote af) in *.
    set (b := quote bf) in *.
    set (anon := {| binder_name := nAnon; binder_relevance := na.(binder_relevance) |}).
    pose proof (Forms.below_refl Σ sa) as reflexive.
    pose proof (F.ty_up Σ Γ0 _ _ _ core_domain domain_bound) as raised_domain.
    pose proof (F.cv_up_congr Σ Γ0 _ _ _ _ domain_eq reflexive) as raised_domain_eq.
    pose proof (F.cv_trans Σ Γ0 _ _ _ _
      (F.cv_up_refl Σ Γ0 A0 sa domain) domain_eq) as lower_domain_eq.
    assert (core_family_named : F.typing Σ (Γ0 ,, vass na d a) b (tSort c)).
    { exact (F.ty_change_domain Σ Γ0 na na A0 a sa d sa _ _
        core_domain reflexive domain_bound lower_domain_eq core_family). }
    assert (core_family_anon : F.typing Σ (Γ0 ,, vass anon d a) b (tSort c)).
    { exact (F.ty_change_domain Σ Γ0 na anon A0 a sa d sa _ _
        core_domain reflexive domain_bound lower_domain_eq core_family). }
    assert (raised_family : F.typing Σ (Γ0 ,, vass na sa (tUp d sa a))
      (tUp c sb b) (tSort sb)).
    { eapply F.ty_change_domain with (s := sa) (upper := sa) (A := A0).
      - exact raised_domain.
      - exact reflexive.
      - exact reflexive.
      - exact raised_domain_eq.
      - exact (F.ty_up Σ _ _ _ _ core_family family_bound). }
    pose proof (F.ty_prod Σ Γ0 na sa sb A0 B0 domain family) as original.
    pose proof (F.ty_prod Σ Γ0 na d c a b core_domain core_family_named) as core_named.
    pose proof (F.ty_prod Σ Γ0 anon d c a b core_domain core_family_anon) as core_anon.
    assert (root_bound : below (Sort.sort_of_product d c) (Sort.sort_of_product sa sb)).
    { eapply Forms.below_trans.
      - apply Forms.product_domain_monotone. exact domain_bound.
      - apply Forms.product_codomain_monotone. exact family_bound. }
    assert (related_root : eq_sort Σ (Sort.sort_of_product d c) origin).
    { etransitivity; [ | exact root_equal].
      apply Equations.product_sort_equal; now symmetry. }
    eapply quotation_origin_reindex; [ | exact related_root].
    split; [exact original | ]. split; [exact core_anon | ]. split; [exact root_bound | ].
    eapply F.cv_trans.
    + apply F.cv_prod; [exact original | | exact domain_eq | exact family_eq].
      exact (F.ty_prod Σ Γ0 na sa sb _ _ raised_domain raised_family).
    + eapply F.cv_trans.
      * exact (ProductCommonLift.reflect_product_lifts Σ Γ0 na a b d c sa sb
          core_domain core_family_named domain_bound family_bound).
      * apply F.cv_up_congr; [apply F.cv_prod_rename; [reflexivity | exact core_named | exact core_anon] |
          exact root_bound].
  - intros Γ0 source target A0 body_form _ allowed IH origin core equal.
    destruct (IH origin core equal) as [typed [body [bound converts]]].
    split; [now apply F.ty_up | ]. split; [exact body | ].
    split; [eapply Forms.below_trans; eassumption | ].
    eapply F.cv_trans.
    + exact (F.cv_up_congr Σ Γ0 _ _ _ _ converts allowed).
    + exact (F.cv_up_compose Σ Γ0 _ _ _ _ body bound allowed).
  - intros Γ0 A0 body_form source target _ same IH origin core [origins cores].
    destruct (Equations.canonical_carried_sort Σ source target body_form same) as [related shapes].
    apply quotation_target_reindex with (s := source); [ | exact same].
    apply IH. split.
    + etransitivity; eassumption.
    + now rewrite shapes.
Qed.

Definition canonical_certificate Γ A body_form s : Type :=
  let view := canonical s body_form in
  let core := quote view.(Forms.core) in
  let origin := view.(Forms.origin) in
  F.typing Σ Γ A (tSort s) × F.typing Σ Γ core (tSort origin) ×
  below origin s × F.conversion Σ Γ A (tUp origin s core) (tSort s).

Lemma sort_products_canonical_certificate Γ A s raw :
  raw_form sort_leaf Γ A s = Some raw -> canonical_certificate Γ A raw s.
Proof.
  intro found. apply (sort_products_logical_certificate Γ A s raw found).
  split; [reflexivity | ].
  apply Equations.form_equal_refl, Equations.canonical_code.
  now eapply sort_product_form_code.
Qed.

Local Lemma render_quotation_certificate Γ A s origin core :
  quotation_certificate Γ A s origin core ->
  F.typing Σ Γ (quote (Forms.render Σ s (Forms.pack origin core))) (tSort s) ×
  F.conversion Σ Γ A (quote (Forms.render Σ s (Forms.pack origin core))) (tSort s).
Proof.
  intro certificate. unfold Forms.render. cbn [Forms.origin Forms.core].
  destruct (normal_sort_eqb Σ origin s) eqn:same.
  - apply normal_sort_eqb_spec in same.
    destruct (quotation_origin_reindex _ _ _ _ _ _ certificate same)
      as [_ [body [_ converts]]].
    split; [exact body | ].
    eapply F.cv_trans; [exact converts | now apply F.cv_up_refl].
  - destruct certificate as [_ [body [bound converts]]].
    split; [now apply F.ty_up | exact converts].
Qed.

Theorem normalize_sort_products_conversion Γ A s n :
  normalize_sort_products Γ A s = Some n ->
  F.typing Σ Γ (quote n) (tSort s) × F.conversion Σ Γ A (quote n) (tSort s).
Proof.
  unfold normalize_sort_products, normalize_source.
  destruct (raw_form sort_leaf Γ A s) as [raw | ] eqn:parsed; try discriminate.
  intros result. injection result as <-.
  pose proof (sort_products_canonical_certificate Γ A s raw parsed) as certificate.
  unfold canonical_certificate in certificate.
  unfold Bridge.type_form, Forms.normalize.
  destruct (canonical s raw) as [origin core].
  exact (render_quotation_certificate _ _ _ _ _ certificate).
Qed.

(** An equal canonical view gives source conversion, even when the two
    normal forms still use different universe expressions. *)
Lemma canonical_product_comparison_sound Γ A B s a b :
  raw_form sort_leaf Γ A s = Some a ->
  raw_form sort_leaf Γ B s = Some b ->
  Equations.view_equal Σ (canonical s a) (canonical s b) ->
  F.conversion Σ Γ A B (tSort s).
Proof.
  intros left right equal.
  pose proof (sort_products_canonical_certificate Γ B s b right) as right_cert.
  unfold canonical_certificate in right_cert.
  destruct (canonical s b) as [origin core] eqn:view.
  destruct (sort_products_logical_certificate Γ A s a left origin core equal)
    as [_ [_ [_ left_eq]]].
  destruct right_cert as [_ [_ [_ right_eq]]].
  eapply F.cv_trans; [exact left_eq | now apply F.cv_sym].
Qed.

Corollary compare_common_sort_products Γ A B s n :
  normalize_sort_products Γ A s = Some n ->
  normalize_sort_products Γ B s = Some n ->
  F.conversion Σ Γ A B (tSort s).
Proof.
  intros left right.
  destruct (normalize_sort_products_conversion _ _ _ _ left) as [_ left_conv].
  destruct (normalize_sort_products_conversion _ _ _ _ right) as [_ right_conv].
  eapply F.cv_trans; [exact left_conv | now apply F.cv_sym].
Qed.

Definition compare_sort_products Γ A B s : bool :=
  match normalize_sort_products Γ A s, normalize_sort_products Γ B s with
  | Some first, Some second => eqb (quote first) (quote second)
  | _, _ => false
  end.

(** On the supported input syntax, a false verdict arises from comparing
    two canonical results. It cannot arise from a failed normalization. *)
Theorem compare_sort_products_total Γ A B s :
  sort_product_input Γ A s -> sort_product_input Γ B s ->
  ∑ n m,
    (normalize_sort_products Γ A s = Some n) ×
    (normalize_sort_products Γ B s = Some m) ×
    (compare_sort_products Γ A B s = true <-> quote n = quote m).
Proof.
  intros left right.
  destruct (normalize_sort_products_total _ _ _ left) as [n Hn].
  destruct (normalize_sort_products_total _ _ _ right) as [m Hm].
  exists n, m. split; [exact Hn |]. split; [exact Hm |].
  unfold compare_sort_products. rewrite Hn, Hm.
  split; [apply eqb_eq |]. intros ->. apply eqb_refl.
Qed.

Lemma compare_sort_products_sound Γ A B s :
  compare_sort_products Γ A B s = true ->
  F.conversion Σ Γ A B (tSort s).
Proof.
  unfold compare_sort_products.
  destruct (normalize_sort_products Γ A s) as [left | ] eqn:found_left;
    destruct (normalize_sort_products Γ B s) as [right | ] eqn:found_right;
    try discriminate.
  intros same. apply eqb_eq in same.
  destruct (normalize_sort_products_conversion _ _ _ _ found_left) as [_ left_conv].
  destruct (normalize_sort_products_conversion _ _ _ _ found_right) as [_ right_conv].
  rewrite <- same in right_conv.
  eapply F.cv_trans; [exact left_conv | now apply F.cv_sym].
Qed.

(** Compare the canonical forms under the active universe constraints. *)
Definition compare_sort_products_logical Γ A B s : bool :=
  match raw_form sort_leaf Γ A s, raw_form sort_leaf Γ B s with
  | Some first, Some second => Equations.compare_outward Σ s first second
  | _, _ => false
  end.

Theorem compare_sort_products_logical_sound Γ A B s :
  compare_sort_products_logical Γ A B s = true ->
  F.conversion Σ Γ A B (tSort s).
Proof.
  unfold compare_sort_products_logical.
  destruct (raw_form sort_leaf Γ A s) as [first|] eqn:left; try discriminate.
  destruct (raw_form sort_leaf Γ B s) as [second|] eqn:right; try discriminate.
  intro equal. eapply (canonical_product_comparison_sound Γ A B s first second left right).
  apply Equations.compare_outward_view; [eapply sort_product_form_code |
    eapply sort_product_form_code | exact equal]; eassumption.
Qed.

(** Application can use a product beneath whole lifts. Each lift is
    removed from the function's assigned type by the candidate lowering
    rule, even when pushing that lift into the product would be ill-sorted. *)
Fixpoint exposed_product (A : term) : option term :=
  match A with
  | tUp _ _ body => exposed_product body
  | tProd _ _ _ _ _ => Some A
  | _ => None
  end.

Lemma exposed_product_typing Γ T s n :
  normalize_sort_products Γ T s = Some n ->
  forall na sa sb A B f,
    exposed_product T = Some (tProd na sa sb A B) ->
    F.typing Σ Γ f T ->
    F.typing Σ Γ f (tProd na sa sb A B) ×
    F.typing Σ Γ A (tSort sa) ×
    F.typing Σ (Γ ,, vass na sa A) B (tSort sb).
Proof.
  unfold normalize_sort_products, normalize_source.
  destruct (raw_form sort_leaf Γ T s) as [raw | ] eqn:parsed; try discriminate.
  intros _.
  set (motive := fun (Γ : context) (T : term) (_ : normal_form) (s : sort) =>
    F.typing Σ Γ T (tSort s) ×
    (forall na sa sb A B f,
      exposed_product T = Some (tProd na sa sb A B) ->
      F.typing Σ Γ f T ->
      F.typing Σ Γ f (tProd na sa sb A B) ×
      F.typing Σ Γ A (tSort sa) ×
      F.typing Σ (Γ ,, vass na sa A) B (tSort sb))).
  assert (result : motive Γ T raw s).
  { eapply (raw_form_induction sort_leaf motive); [ | | | | exact parsed].
    - intros Δ head nf u found. split.
      + exact (sort_leaf_typed Δ head u nf found).
      + destruct head; cbn [sort_leaf exposed_product] in *; congruence.
    - intros Δ na sa sb A B nA nB _ _ [A_typed _] [B_typed _].
      split; [now apply F.ty_prod | ].
      intros na' sa' sb' A' B' f equation typed.
      cbn [exposed_product] in equation. inversion equation; subst.
      exact (typed, (A_typed, B_typed)).
    - intros Δ src dst A nf _ bound [typed exposed].
      split; [now apply F.ty_up | ].
      intros na sa sb domain family f found fn.
      apply exposed; [exact found | ].
      eapply F.ty_lower; eassumption.
    - intros Δ A nf u v _ equal [typed exposed].
      split; [eapply source_sort_reindex; eassumption | exact exposed]. }
  exact (snd result).
Qed.

(** Comparison of inhabitants can use the exposed product even when
    the assigned type has no weak-head certificate in the old grammar. *)
Lemma exposed_product_conversion Γ T s n P :
  normalize_sort_products Γ T s = Some n ->
  exposed_product T = Some P ->
  forall f g,
    (F.conversion Σ Γ f g T -> F.conversion Σ Γ f g P) ×
    (F.conversion Σ Γ f g P -> F.conversion Σ Γ f g T).
Proof.
  unfold normalize_sort_products, normalize_source.
  destruct (raw_form sort_leaf Γ T s) as [raw | ] eqn:parsed; try discriminate.
  intros _.
  set (motive := fun (Δ : context) (A : term) (_ : normal_form) (r : sort) =>
    F.typing Σ Δ A (tSort r) ×
    (forall product, exposed_product A = Some product ->
      forall f g,
        (F.conversion Σ Δ f g A -> F.conversion Σ Δ f g product) ×
        (F.conversion Σ Δ f g product -> F.conversion Σ Δ f g A))).
  assert (result : motive Γ T raw s).
  { eapply (raw_form_induction sort_leaf motive); [ | | | | exact parsed].
    - intros Δ A nf r found. split.
      + exact (sort_leaf_typed Δ A r nf found).
      + destruct A; cbn [sort_leaf exposed_product] in *; congruence.
    - intros Δ na sa sb A B nA nB _ _ [A_typed _] [B_typed _].
      split; [now apply F.ty_prod | ].
      intros product found f g.
      cbn [exposed_product] in found. injection found as <-.
      split; exact (fun related => related).
    - intros Δ source target A nf _ bound [typed exposed].
      split; [now apply F.ty_up | ].
      intros product found f g.
      destruct (exposed product found f g) as [lower raise].
      split; intro related.
      + apply lower. exact (F.cv_lower Σ Δ f g A source target related typed bound).
      + exact (F.cv_raise Σ Δ f g A source target (raise related) typed bound).
    - intros Δ A nf u v _ equal [typed exposed].
      split; [eapply source_sort_reindex; eassumption | exact exposed]. }
  exact (snd result P).
Qed.

Lemma exposed_product_application Γ T s n na sa sb A B f a :
  normalize_sort_products Γ T s = Some n ->
  exposed_product T = Some (tProd na sa sb A B) ->
  F.typing Σ Γ f T -> F.typing Σ Γ a A ->
  F.typing Σ Γ (tApp na sa sb A B f a) (B {0 := a}).
Proof.
  intros normalized product fn arg.
  destruct (exposed_product_typing Γ T s n normalized na sa sb A B f product fn)
    as [lowered [domain codomain]].
  now apply F.ty_app.
Qed.

Lemma source_normalization_sorted Γ A n s :
  source_normalizes Γ A n s -> Forms.well_sorted Σ s n.
Proof.
  intros [raw [derive <-]].
  apply Forms.normalize_sorted. exact (source_form_sorted _ _ _ _ derive).
Qed.

Lemma source_normalization_comparison Γ Δ A B n m s t
    (a : type_form_derivation Γ A n s)
    (b : type_form_derivation Δ B m t) :
  Bridge.elements_eqb Σ s n t m = true <->
  normal_type_el_eqb Σ s n t m = true.
Proof.
  symmetry. apply Forms.normalize_elements_comparison.
  - exact (source_form_sorted _ _ _ _ a).
  - exact (source_form_sorted _ _ _ _ b).
Qed.

Lemma sort_product_canonical_sort_origin Γ A s n :
  raw_form sort_leaf Γ A s = Some n ->
  forall u, Forms.core (canonical s n) = nfSort u ->
    eq_sort Σ (Forms.origin (canonical s n)) (Sort.super u).
Proof.
  intro parsed.
  eapply (raw_form_induction sort_leaf (fun _ _ n s =>
    forall u, Forms.core (canonical s n) = nfSort u ->
      eq_sort Σ (Forms.origin (canonical s n)) (Sort.super u)));
    [ | | | | exact parsed].
  - intros Δ head form target found u core.
    destruct head; cbn [sort_leaf] in found; try discriminate.
    + pose proof (sort_leaf_quote Δ (tRel n0) target form found) as quote_eq.
      destruct form; cbn in quote_eq; try contradiction;
        cbn [canonical Forms.core] in core; congruence.
    + match type of found with (if ?test then _ else _) = _ => destruct test eqn:checks end;
        try discriminate.
      injection found as <-. inversion core; subst.
      rewrite !andb_true_iff in checks. apply normal_sort_eqb_spec. exact (proj2 checks).
  - intros. discriminate.
  - intros Δ source target head form _ _ IH. exact IH.
  - intros Δ head form source target _ same IH.
    destruct form; cbn [canonical Forms.core Forms.origin] in *; try discriminate.
    + intros u equal.
      transitivity source; [now symmetry | eapply IH; exact equal].
    + exact IH.
Qed.

Lemma sort_product_form_well_formed Γ A s n :
  raw_form sort_leaf Γ A s = Some n ->
  Equations.product_code n /\ Forms.well_sorted Σ s n.
Proof.
  intro parsed. split.
  - now eapply sort_product_form_code.
  - apply source_form_sorted with (Γ := Γ) (A := A).
    eapply raw_form_sound; [exact sort_leaf_sound | exact parsed].
Qed.

(** A total decision for the outward equations on supported source
    products, lifts, sorts and relative variables. [None] records a
    failure to obtain two checked inputs. A negative answer concerns
    the outward equations, which do not include beta, eta or zeta. *)
Definition compare_product_equations Γ A B s : option bool :=
  match raw_form sort_leaf Γ A s, raw_form sort_leaf Γ B s with
  | Some a, Some b => Some (Equations.compare_outward Σ s a b)
  | _, _ => None
  end.

Theorem compare_product_equations_complete Γ A B s a b :
  raw_form sort_leaf Γ A s = Some a ->
  raw_form sort_leaf Γ B s = Some b ->
  (compare_product_equations Γ A B s = Some true <->
    Equations.outward_equation Σ s a b) /\
  (compare_product_equations Γ A B s = Some false <->
    ~ Equations.outward_equation Σ s a b).
Proof.
  intros left right.
  destruct (sort_product_form_well_formed _ _ _ _ left) as [ac asort].
  destruct (sort_product_form_well_formed _ _ _ _ right) as [bc bsort].
  unfold compare_product_equations. rewrite left, right.
  pose proof (Equations.outward_equations_decided Σ s a b ac asort bc bsort) as exact_decision.
  rewrite <- exact_decision.
  destruct (Equations.compare_outward Σ s a b); intuition congruence.
Qed.

(** The structural decision is also a positive source conversion test.
    A negative verdict only refutes the structural equations. *)
Theorem compare_product_equations_sound Γ A B s :
  compare_product_equations Γ A B s = Some true ->
  F.conversion Σ Γ A B (tSort s).
Proof.
  unfold compare_product_equations. intro result.
  apply compare_sort_products_logical_sound.
  unfold compare_sort_products_logical.
  destruct (raw_form sort_leaf Γ A s), (raw_form sort_leaf Γ B s); congruence.
Qed.

Corollary compare_product_equations_total Γ A B s :
  sort_product_input Γ A s -> sort_product_input Γ B s ->
  exists verdict, compare_product_equations Γ A B s = Some verdict.
Proof.
  intros left right.
  destruct (sort_product_raw_total _ _ _ left) as [a parsed_a].
  destruct (sort_product_raw_total _ _ _ right) as [b parsed_b].
  unfold compare_product_equations. now rewrite parsed_a, parsed_b; eexists.
Qed.

End Derivations.
End OutwardTypeNormalization.
