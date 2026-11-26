(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Arith.PeanoNat.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICDeepNormal
  PCUICProductLiftForms PCUICProductLiftNormalization PCUICOutwardTypeNormalization
  PCUICPropTypeFunctionCheck PCUICOutwardProductCompleteness.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceFunctionsSound.

(** Interpretation of the product and lift fragment of comparison normal
    forms. The caller supplies the source code for the remaining heads. *)
Module ModelTraceProductForms (Import Z : IZFU).
Include ModelTraceFunctionsSound.ModelTraceFunctionsSound Z.
Import L.
Module N := ProductLiftForms.

Section ProductLiftInterpretation.
Context (v : valuation) (atom : normal_form -> (nat -> ZFSet) -> ZFSet).

(** Only products and lifts are interpreted here. Other heads keep the
    interpretation supplied by the caller. *)
Fixpoint interp_product_form (n : normal_form) (γ : nat -> ZFSet) : ZFSet :=
  match n with
  | nfProd _ sa sb a b => trace_pi (lvl v (Sort.sort_of_product sa sb))
      (interp_product_form a γ) (fun x => interp_product_form b (scons x γ))
  | nfUp _ _ a => interp_product_form a γ
  | _ => atom n γ
  end.

Fixpoint sorted_product_atoms (n : normal_form) (s : sort) (γ : nat -> ZFSet) : SProp :=
  match n with
  | nfProd _ sa sb a b =>
      sorted_product_atoms a sa γ ∧
      (∀ x ∈ interp_product_form a γ, sorted_product_atoms b sb (scons x γ))
  | nfUp sa _ a => sorted_product_atoms a sa γ
  | _ => atom n γ ∈ interp_sort v s
  end.

Lemma product_form_canonical_sound phi n s γ :
  satisfies v phi ->
  N.well_sorted phi s n ->
  sorted_product_atoms n s γ ->
  (interp_product_form n γ ∈ interp_sort v s) ∧
  (interp_product_form (N.core (N.canonical s n)) γ
      ∈ interp_sort v (N.origin (N.canonical s n))) ∧
  (interp_product_form n γ ≡ interp_product_form (N.core (N.canonical s n)) γ).
Proof.
  induction n in s, γ |- *; cbn [N.well_sorted N.canonical interp_product_form sorted_product_atoms];
    intros valuation_ok sorted atoms; try (split; [exact atoms | split; [exact atoms | reflexivity]]).
  - destruct sorted as [root [domain_sorted codomain_sorted]].
    destruct atoms as [domain_atoms codomain_atoms].
    destruct (IHn1 _ _ valuation_ok domain_sorted domain_atoms)
      as [domain [domain_core equal_domain]].
    assert (codomain : ∀ x ∈ interp_product_form n1 γ,
      interp_product_form n2 (scons x γ) ∈ interp_sort v codomain_sort).
    { intros x hx. exact (fstS (IHn2 _ _ valuation_ok codomain_sorted (codomain_atoms x hx))). }
    assert (codomain_core : ∀ x ∈ interp_product_form (N.core (N.canonical domain_sort n1)) γ,
      interp_product_form (N.core (N.canonical codomain_sort n2)) (scons x γ)
        ∈ interp_sort v (N.origin (N.canonical codomain_sort n2))).
    { intros x hx.
      pose proof (transpS (fun D => x ∈ D) (sym equal_domain) hx) as member.
      exact (fstS (sndS (IHn2 _ _ valuation_ok codomain_sorted (codomain_atoms x member)))). }
    split.
    { eapply sort_inclusion; [exact valuation_ok | apply N.equal_below; symmetry; exact root | ].
      apply product_sorted; assumption. }
    split; [apply product_sorted; assumption | ].
    pose proof (proj2 (N.canonical_sorted _ _ _ domain_sorted)) as dl.
    pose proof (proj2 (N.canonical_sorted _ _ _ codomain_sorted)) as cl.
    symmetry.
    eapply trans.
    { apply trace_pi_level.
      - eapply PeanoNat.Nat.le_trans; [eapply product_domain_level; eassumption | ].
        eapply product_codomain_level; eassumption.
      - intros x hx y hy. eapply ZFuniv_trans; [exact hy | ].
        apply product_fiber_universe. exact (codomain_core x hx). }
    apply trace_pi_ext; [exact (sym equal_domain) | ].
    intros x hx. symmetry.
    pose proof (transpS (fun D => x ∈ D) (sym equal_domain) hx) as member.
    exact (sndS (sndS (IHn2 _ _ valuation_ok codomain_sorted (codomain_atoms x member)))).
  - destruct sorted as [root [bound inner_sorted]].
    destruct (IHn _ _ valuation_ok inner_sorted atoms) as [body [core_body same]].
    split; [ | split; assumption].
    eapply sort_inclusion; [exact valuation_ok | | exact body].
    eapply N.below_trans; [exact bound | apply N.equal_below; symmetry; exact root].
Qed.

Lemma product_form_normalization_sound phi n s γ :
  satisfies v phi ->
  N.well_sorted phi s n ->
  sorted_product_atoms n s γ ->
  (interp_product_form (N.normalize phi s n) γ ∈ interp_sort v s) ∧
  (interp_product_form n γ ≡ interp_product_form (N.normalize phi s n) γ).
Proof.
  intros valuation_ok sorted atoms.
  destruct (product_form_canonical_sound phi n s γ valuation_ok sorted atoms)
    as [body [core_body equal_core]].
  unfold N.normalize, N.render.
  destruct (normal_sort_eqb phi (N.origin (N.canonical s n)) s); cbn [interp_product_form].
  all: split; [exact (transpS (fun X => X ∈ interp_sort v s) equal_core body) | exact equal_core].
Qed.

End ProductLiftInterpretation.
Module O := OutwardTypeNormalization.
Definition quote_product_form := O.quote_product_form.

Lemma interp_quoted_product_form g v atom n γ :
  interp g v γ (quote_product_form atom n) ≡
    interp_product_form v (fun head ρ => interp g v ρ (atom head)) n γ.
Proof.
  induction n in γ |- *;
    cbn [quote_product_form O.quote_product_form interp_product_form interp];
    try reflexivity; try apply IHn.
  apply trace_pi_ext; [apply IHn1 | intros x _; apply IHn2].
Qed.

Lemma quoted_product_form_normalization_sound phi g v atom n s γ :
  satisfies v phi ->
  N.well_sorted phi s n ->
  sorted_product_atoms v (fun head ρ => interp g v ρ (atom head)) n s γ ->
  (interp g v γ (quote_product_form atom (N.normalize phi s n)) ∈ interp_sort v s) ∧
  (interp g v γ (quote_product_form atom n) ≡
    interp g v γ (quote_product_form atom (N.normalize phi s n))).
Proof.
  intros valuation_ok sorted atoms.
  destruct (product_form_normalization_sound v
    (fun head ρ => interp g v ρ (atom head)) phi n s γ valuation_ok sorted atoms)
    as [member same].
  pose proof (interp_quoted_product_form g v atom (N.normalize phi s n) γ) as quoted.
  split.
  - exact (transpS (fun X => X ∈ interp_sort v s) (sym quoted) member).
  - exact (trans (interp_quoted_product_form g v atom n γ) (trans same (sym quoted))).
Qed.

Module B := ProductLiftNormalization.
Section SourceDerivation.
Context {cf : checker_flags} {gc : GuardChecker}
  (Σ : global_env_ext) (g : genv) (v : valuation) (atom : normal_form -> term).
Context (valuation_ok : satisfies v (global_ext_constraints Σ)).

Local Definition atom_value head γ := interp g v γ (atom head).
Local Definition form_value n γ := interp_product_form v atom_value n γ.
Local Definition atoms_sorted n s γ := sorted_product_atoms v atom_value n s γ.

(** A leaf comes from ordinary normalization. To use its certificate in
    this interpretation, supply semantic equality for the old derivation
    and sorting of its atomic normal forms. *)
Context (leaf_semantics : forall Γ A n s γ, deep_type Σ Γ A n s ->
  (interp g v γ A ≡ form_value n γ) ∧ atoms_sorted n s γ).

Lemma atoms_sorted_reindex n s t γ :
  eq_sort Σ s t -> atoms_sorted n s γ -> atoms_sorted n t γ.
Proof.
  intros same sorted.
  destruct n; cbn [atoms_sorted sorted_product_atoms] in *; try exact sorted.
  all: eapply sort_inclusion; [exact valuation_ok | apply N.equal_below; exact same | exact sorted].
Qed.

Lemma outward_derivation_semantics Γ A n s
    (derive : O.type_form_derivation Σ Γ A n s) γ :
  (interp g v γ A ≡ form_value n γ) ∧ atoms_sorted n s γ.
Proof.
  induction derive in γ |- *.
  - now apply leaf_semantics with (Γ := Γ).
  - destruct (IHderive1 γ) as [domain domain_sorted].
    cbn [form_value atoms_sorted interp_product_form sorted_product_atoms interp] in *.
    split.
    + apply trace_pi_ext; [exact domain | ].
      intros x _. exact (fstS (IHderive2 (scons x γ))).
    + split; [exact domain_sorted | ].
      intros x _. exact (sndS (IHderive2 (scons x γ))).
  - exact (IHderive γ).
  - destruct (IHderive γ) as [same sorted].
    split; [exact same | eapply atoms_sorted_reindex; eassumption].
Qed.

Lemma outward_source_trace_sound Γ A n s γ :
  O.source_normalizes Σ Γ A n s ->
  (interp g v γ (quote_product_form atom n) ∈ interp_sort v s) ∧
  (interp g v γ A ≡ interp g v γ (quote_product_form atom n)).
Proof.
  intros [raw [derive <-]].
  destruct (outward_derivation_semantics Γ A raw s derive γ) as [source atoms].
  pose proof (O.source_form_sorted Σ Γ A raw s derive) as sorted.
  change (N.well_sorted Σ s raw) in sorted.
  unfold B.type_form.
  destruct (quoted_product_form_normalization_sound Σ g v atom raw s γ
    valuation_ok sorted atoms) as [member same].
  split; [exact member | ].
  exact (trans source (trans (sym (interp_quoted_product_form g v atom raw γ)) same)).
Qed.
End SourceDerivation.

Section CheckedSortProducts.
Context {cf : checker_flags} {gc : GuardChecker}
  (Σ : global_env_ext) (g : genv) (v : valuation).
Context (valuation_ok : satisfies v (global_ext_constraints Σ)).

Local Definition sort_atom head γ := interp g v γ (O.quote_sort_leaf head).

Lemma sort_product_raw_semantics Γ A s n :
  O.raw_form Σ (O.sort_leaf Σ) Γ A s = Some n ->
  Box (forall γ, sat_ctx g v γ Γ ->
    interp g v γ A ≡ interp_product_form v sort_atom n γ ∧
    sorted_product_atoms v sort_atom n s γ).
Proof.
  eapply (O.raw_form_induction Σ (O.sort_leaf Σ) (fun Γ A n s =>
    Box (forall γ, sat_ctx g v γ Γ ->
      interp g v γ A ≡ interp_product_form v sort_atom n γ ∧
      sorted_product_atoms v sort_atom n s γ))).
  - intros Δ head nf u parsed.
    pose proof (O.sort_leaf_typed Σ Δ head u nf parsed) as typed_leaf.
    destruct ((fst (functions_sound Σ g)) _ _ _ typed_leaf) as [valid_leaf].
    clear typed_leaf.
    constructor. intros γ ok.
    pose proof (fstS valid_leaf v γ valuation_ok ok) as member.
    pose proof (O.sort_leaf_quote Σ Δ head u nf parsed) as quoted.
    destruct nf; cbn in quoted; try contradiction; subst head;
      split; cbn [interp_product_form sorted_product_atoms sort_atom O.quote_sort_leaf];
      [reflexivity | exact member | reflexivity | exact member].
  - intros Δ na sa sb D cod nD nCod _ _ [domain] [fibers].
    constructor. intros γ ok.
    destruct (domain γ ok) as [same sorted].
    cbn [interp interp_product_form sorted_product_atoms].
    assert (fiber_at : forall a, a ∈ interp_product_form v sort_atom nD γ ->
      interp g v (scons a γ) cod ≡ interp_product_form v sort_atom nCod (scons a γ) ∧
      sorted_product_atoms v sort_atom nCod sb (scons a γ)).
    { intros a member. apply fibers.
      cbn. split; [exact ok | ].
      split; [exact (transpS (fun X => a ∈ X) (sym same) member) | exact ttS]. }
    split.
    + apply trace_pi_ext; [exact same | ].
      intros a member. exact (fstS (fiber_at a (transpS (fun X => a ∈ X) same member))).
    + split; [exact sorted | ]. intros a member. exact (sndS (fiber_at a member)).
  - intros Δ u t head nf _ _ [body]. constructor. exact body.
  - intros Δ head nf u t _ same [body].
    constructor. intros γ ok. destruct (body γ ok) as [eq sorted].
    split; [exact eq | eapply atoms_sorted_reindex; eassumption].
Qed.

(** For the executable fragment, context satisfaction suffices for
    relative variables and the universe hierarchy suffices for sorts. *)
Theorem checked_sort_products_trace_sound Γ A s n γ :
  sat_ctx g v γ Γ ->
  O.normalize_sort_products Σ Γ A s = Some n ->
  (interp g v γ (quote_product_form O.quote_sort_leaf n) ∈ interp_sort v s) ∧
  (interp g v γ A ≡ interp g v γ (quote_product_form O.quote_sort_leaf n)).
Proof.
  unfold O.normalize_sort_products, O.normalize_source.
  destruct (O.raw_form Σ (O.sort_leaf Σ) Γ A s) as [raw | ] eqn:parsed; try discriminate.
  intros ok result. injection result as <-.
  destruct (sort_product_raw_semantics Γ A s raw parsed) as [raw_sound].
  destruct (raw_sound γ ok) as [same atoms].
  pose proof (O.raw_form_sound Σ (O.sort_leaf Σ) (O.sort_leaf_sound Σ) Γ A s raw parsed) as derive.
  pose proof (O.source_form_sorted Σ Γ A raw s derive) as sorted.
  unfold B.type_form.
  destruct (quoted_product_form_normalization_sound Σ g v O.quote_sort_leaf raw s γ
    valuation_ok sorted atoms) as [member normalized].
  split; [exact member | ].
  exact (trans same (trans (sym (interp_quoted_product_form g v O.quote_sort_leaf raw γ)) normalized)).
Qed.

Corollary common_sort_product_form_sound Γ A B s n γ :
  sat_ctx g v γ Γ ->
  O.normalize_sort_products Σ Γ A s = Some n ->
  O.normalize_sort_products Σ Γ B s = Some n ->
  interp g v γ A ≡ interp g v γ B.
Proof.
  intros ok left right.
  destruct (checked_sort_products_trace_sound Γ A s n γ ok left) as [_ left_equal].
  destruct (checked_sort_products_trace_sound Γ B s n γ ok right) as [_ right_equal].
  exact (trans left_equal (sym right_equal)).
Qed.
(** Logical reindexing of canonical annotations preserves their trace
    interpretation. This gives semantic soundness for the structural
    comparison, without treating absence of a structural equation as a
    refutation of general source conversion. *)
Lemma product_forms_equal_interp n m γ :
  OutwardProductCompleteness.form_equal Σ n m ->
  interp g v γ (quote_product_form O.quote_sort_leaf n) ≡
  interp g v γ (quote_product_form O.quote_sort_leaf m).
Proof.
  intros equal. induction equal in γ |- *;
    cbn [quote_product_form O.quote_product_form O.quote_sort_leaf interp].
  - reflexivity.
  - pose proof (sort_equality_concrete _ _ _ _ valuation_ok H) as same.
    unfold interp_sort. now rewrite same.
  - assert (roots : eq_sort Σ (Sort.sort_of_product a b)
        (Sort.sort_of_product a' b')).
    { now apply OutwardProductCompleteness.product_sort_equal. }
    pose proof (sort_equality_concrete _ _ _ _ valuation_ok roots) as same.
    unfold lvl. rewrite same.
    apply trace_pi_ext; [apply IHequal1 | intros x _; apply IHequal2].
  - apply IHequal.
Qed.

Corollary checked_product_equations_trace_sound Γ A B s γ :
  sat_ctx g v γ Γ ->
  O.compare_product_equations Σ Γ A B s = Some true ->
  interp g v γ A ≡ interp g v γ B.
Proof.
  intros ctx. unfold O.compare_product_equations.
  destruct (O.raw_form Σ (O.sort_leaf Σ) Γ A s) as [a | ] eqn:pa,
    (O.raw_form Σ (O.sort_leaf Σ) Γ B s) as [b | ] eqn:pb; try discriminate.
  intros compares. injection compares as compares.
  unfold OutwardProductCompleteness.compare_outward in compares.
  apply OutwardProductCompleteness.form_eqb_spec in compares.
  assert (na : O.normalize_sort_products Σ Γ A s = Some (N.normalize Σ s a)).
  { unfold O.normalize_sort_products, O.normalize_source. now rewrite pa. }
  assert (nb : O.normalize_sort_products Σ Γ B s = Some (N.normalize Σ s b)).
  { unfold O.normalize_sort_products, O.normalize_source. now rewrite pb. }
  destruct (checked_sort_products_trace_sound Γ A s _ γ ctx na) as [_ ea].
  destruct (checked_sort_products_trace_sound Γ B s _ γ ctx nb) as [_ eb].
  exact (trans ea (trans (product_forms_equal_interp _ _ _ compares) (sym eb))).
Qed.
End CheckedSortProducts.

Section CheckedFunctions.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).

Corollary checked_function_trace_sound Γ value A s :
  PropTypeFunctionCheck.check Σ Γ value A s = true ->
  Box (holds Σ g Γ value A).
Proof.
  intros accepted.
  destruct (fst (functions_sound Σ g) _ _ _
    (PropTypeFunctionCheck.check_sound Σ _ _ _ _ accepted)) as [typed_value].
  constructor. exact (fstS typed_value).
Qed.

Corollary checked_function_with_reduction_trace_sound steps Γ value A s :
  PropTypeFunctionCheck.check_with_reduction Σ steps Γ value A s = true ->
  Box (holds Σ g Γ value A).
Proof.
  intros accepted.
  destruct (fst (functions_sound Σ g) _ _ _
    (PropTypeFunctionCheck.check_with_reduction_sound Σ _ _ _ _ _ accepted)) as [typed_value].
  constructor. exact (fstS typed_value).
Qed.

Corollary checked_type_code_comparison_trace_sound steps Γ A B s :
  PropTypeFunctionCheck.compare_type_codes Σ steps Γ A B s = true ->
  Box (equal Σ g Γ A B).
Proof.
  intros accepted.
  exact (snd (functions_sound Σ g) _ _ _ _
    (PropTypeFunctionCheck.compare_type_codes_sound Σ _ _ _ _ _ accepted)).
Qed.

Corollary checked_beta_trace_sound Γ value reduct :
  PropTypeFunctionCheck.beta_step Σ Γ value = Some reduct ->
  Box (equal Σ g Γ value reduct).
Proof.
  intros accepted.
  destruct (PropTypeFunctionCheck.beta_step_sound Σ _ _ _ accepted) as [T converts].
  exact (snd (functions_sound Σ g) _ _ _ T converts).
Qed.

Corollary checked_zeta_trace_sound Γ value reduct :
  PropTypeFunctionCheck.zeta_step Σ Γ value = Some reduct ->
  Box (equal Σ g Γ value reduct).
Proof.
  intros accepted.
  destruct (PropTypeFunctionCheck.zeta_step_sound Σ _ _ _ accepted) as [T converts].
  exact (snd (functions_sound Σ g) _ _ _ T converts).
Qed.
(** On closed Type sort codes, the equality decision is exact. The
    general positive comparison of products has no such refutation rule. *)
Theorem closed_type_sort_comparison u w :
  let compares := normal_sort_eqb (global_ext_constraints Σ) (Sort.sType u) (Sort.sType w) in
  let converts := F.conversion Σ nil (tSort (Sort.sType u)) (tSort (Sort.sType w))
    (tSort (Sort.super (Sort.sType w))) in
  (compares = true -> converts) * (converts -> compares = true).
Proof.
  cbn zeta.
  destruct (closed_type_sort_conversion_iff Σ g u w) as [forward backward].
  split.
  - intro accepted. apply backward. now apply normal_sort_eqb_spec in accepted.
  - intro converts. apply normal_sort_eqb_spec. exact (forward converts).
Qed.

(** A sort code may retain a whole lift in its canonical form. *)
Fixpoint sort_code_of_form (form : normal_form) : option sort :=
  match form with
  | nfSort s => Some s
  | nfUp _ _ body => sort_code_of_form body
  | _ => None
  end.

Lemma sort_code_of_form_interp v γ form s :
  sort_code_of_form form = Some s ->
  interp g v γ (quote_product_form O.quote_sort_leaf form) ≡ interp_sort v s.
Proof.
  induction form; cbn [sort_code_of_form]; try discriminate.
  - intros found. inversion found. reflexivity.
  - exact IHform.
Qed.

Lemma canonical_sort_code gsort raw n u :
  OutwardProductCompleteness.product_code raw ->
  N.normalize Σ gsort raw = n ->
  sort_code_of_form n = Some u ->
  N.core (N.canonical gsort raw) = nfSort u.
Proof.
  intros code <-.
  pose proof (OutwardProductCompleteness.canonical_bare gsort raw code) as bare.
  unfold N.normalize, N.render.
  destruct (normal_sort_eqb Σ (N.origin (N.canonical gsort raw)) gsort);
    cbn [sort_code_of_form].
  all: destruct bare; cbn [sort_code_of_form]; try discriminate;
    intros found; now inversion found.
Qed.

Lemma normalized_sort_code_lift Γ A target n u :
  O.normalize_sort_products Σ Γ A target = Some n ->
  sort_code_of_form n = Some u ->
  F.C.leq (leq_universe (global_ext_constraints Σ)) (Sort.super u) target *
  F.conversion Σ Γ A (tUp (Sort.super u) target (tSort u)) (tSort target).
Proof.
  unfold O.normalize_sort_products, O.normalize_source, ProductLiftNormalization.type_form.
  destruct (O.raw_form Σ (O.sort_leaf Σ) Γ A target) as [raw|] eqn:parsed;
    try discriminate.
  intros normalized observed. injection normalized as normalized.
  pose proof (O.sort_product_form_code Σ _ _ _ _ parsed) as code.
  pose proof (canonical_sort_code _ _ _ _ code normalized observed) as core.
  pose proof (O.sort_product_canonical_sort_origin Σ _ _ _ _ parsed _ core) as origin.
  destruct (O.sort_products_canonical_certificate Σ _ _ _ _ parsed)
    as [_ [typed [bound converts]]].
  rewrite core in typed, converts. cbn [O.quote_product_form O.quote_sort_leaf] in *.
  assert (super_bound : F.C.leq (leq_universe (global_ext_constraints Σ))
      (Sort.super u) target).
  { eapply N.below_trans; [apply N.equal_below; symmetry; exact origin | exact bound]. }
  split; [exact super_bound | ].
  eapply F.cv_trans; [exact converts | ].
  eapply F.cv_up_reindex; [exact typed | exact origin | reflexivity | exact bound | exact super_bound].
Qed.

Lemma reduced_sort_codes_convert steps Γ A B target n m u w :
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target = Some n ->
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ B target) target = Some m ->
  sort_code_of_form n = Some u ->
  sort_code_of_form m = Some w ->
  eq_sort Σ u w ->
  F.conversion Σ Γ A B (tSort target).
Proof.
  intros parses_a parses_b observes_a observes_b same.
  destruct (normalized_sort_code_lift _ _ _ _ _ parses_a observes_a) as [bound_a lift_a].
  destruct (normalized_sort_code_lift _ _ _ _ _ parses_b observes_b) as [bound_b lift_b].
  eapply F.cv_trans.
  { apply PropTypeFunctionCheck.reduce_type_sound. now eapply O.normalize_sort_products_typed. }
  eapply F.cv_trans; [exact lift_a | ].
  eapply (F.cv_trans Σ Γ _ (tUp (Sort.super w) target (tSort w)) _ _).
  { eapply F.cv_trans.
    - apply F.cv_up_congr; [ | exact bound_a].
      apply O.conversion_sort_reindex with (s := Sort.super w).
      + now apply F.cv_sort.
      + apply O.sort_super_equal. now symmetry.
    - eapply F.cv_up_reindex.
      + eapply O.source_sort_reindex; [apply F.ty_sort | apply O.sort_super_equal; now symmetry].
      + now apply O.sort_super_equal.
      + reflexivity.
      + exact bound_a.
      + exact bound_b. }
  eapply F.cv_trans; [now apply F.cv_sym | ].
  apply F.cv_sym, PropTypeFunctionCheck.reduce_type_sound.
  now eapply O.normalize_sort_products_typed.
Qed.

(** Successful normalization to sort codes transfers conversion to
    equality of their interpreted sorts. *)
Lemma reduced_sort_codes_equal steps Γ A B target n m u w v γ :
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target = Some n ->
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ B target) target = Some m ->
  sort_code_of_form n = Some u ->
  sort_code_of_form m = Some w ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v γ Γ ->
  F.conversion Σ Γ A B (tSort target) ->
  interp_sort v u ≡ interp_sort v w.
Proof.
  intros left right left_sort right_sort valid assignment converts.
  destruct (O.normalize_sort_products_conversion Σ _ _ _ _ left) as [_ left_form].
  destruct (O.normalize_sort_products_conversion Σ _ _ _ _ right) as [_ right_form].
  assert (left_reduction :
    F.conversion Σ Γ A (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) (tSort target)).
  { apply PropTypeFunctionCheck.reduce_type_sound.
    now eapply O.normalize_sort_products_typed. }
  assert (right_reduction :
    F.conversion Σ Γ B (PropTypeFunctionCheck.reduce_type Σ steps Γ B target) (tSort target)).
  { apply PropTypeFunctionCheck.reduce_type_sound.
    now eapply O.normalize_sort_products_typed. }
  assert (forms : F.conversion Σ Γ (quote_product_form O.quote_sort_leaf n)
      (quote_product_form O.quote_sort_leaf m) (tSort target)).
  { eapply F.cv_trans; [apply F.cv_sym; exact left_form | ].
    eapply F.cv_trans; [apply F.cv_sym; exact left_reduction | ].
    eapply F.cv_trans; [exact converts | ].
    eapply F.cv_trans; [exact right_reduction | exact right_form]. }
  destruct (snd (functions_sound Σ g) _ _ _ _ forms) as [same].
  exact (trans (sym (sort_code_of_form_interp v γ n u left_sort))
    (trans (same v γ valid assignment)
      (sort_code_of_form_interp v γ m w right_sort))).
Qed.

(** To infer logical universe equality from conversion of open codes,
    each satisfying universe valuation must admit a local assignment. *)
Definition context_realizable Γ : Prop :=
  forall v, satisfies v (global_ext_constraints Σ) ->
    exists γ, Box (sat_ctx g v γ Γ).

Lemma empty_context_realizable : context_realizable nil.
Proof. intros v valid. exists (fun _ => ∅). constructor. exact ttS. Qed.

Lemma definition_context_realizable Γ na s body T :
  context_realizable Γ ->
  F.typing Σ Γ body T ->
  context_realizable (vdef na s body T :: Γ)%list.
Proof.
  intros realizable typed v valid.
  destruct (realizable v valid) as [γ [assignment]].
  destruct (fst (functions_sound Σ g) _ _ _ typed) as [value].
  exists (scons (interp g v γ body) γ). constructor.
  split; [exact assignment | ]. split.
  - exact (fstS value v γ valid assignment).
  - reflexivity.
Qed.

Theorem reduced_type_comparison_complete steps Γ A B target n m u w :
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target = Some n ->
  O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ B target) target = Some m ->
  sort_code_of_form n = Some (Sort.sType u) ->
  sort_code_of_form m = Some (Sort.sType w) ->
  context_realizable Γ ->
  let compares := normal_sort_eqb Σ (Sort.sType u) (Sort.sType w) in
  let converts := F.conversion Σ Γ A B (tSort target) in
  (compares = true -> converts) * (converts -> compares = true).
Proof.
  intros na nb observes_a observes_b realizable. cbn zeta. split.
  - intro accepted. apply normal_sort_eqb_spec in accepted.
    eapply reduced_sort_codes_convert; eassumption.
  - intro converts. apply normal_sort_eqb_spec.
    intros v valid.
    destruct (PeanoNat.Nat.eq_dec (val v u) (val v w)) as [same|different].
    + exact same.
    + destruct (realizable v valid) as [γ [assignment]].
      destruct (universe_levels_separate _ _ different
        (reduced_sort_codes_equal steps Γ A B target n m _ _ v γ
          na nb observes_a observes_b valid assignment converts)).
Qed.

Theorem reduced_closed_type_comparison_complete steps A B target n m u w :
  O.normalize_sort_products Σ nil
    (PropTypeFunctionCheck.reduce_type Σ steps nil A target) target = Some n ->
  O.normalize_sort_products Σ nil
    (PropTypeFunctionCheck.reduce_type Σ steps nil B target) target = Some m ->
  sort_code_of_form n = Some (Sort.sType u) ->
  sort_code_of_form m = Some (Sort.sType w) ->
  let compares := normal_sort_eqb Σ (Sort.sType u) (Sort.sType w) in
  let converts := F.conversion Σ nil A B (tSort target) in
  (compares = true -> converts) * (converts -> compares = true).
Proof.
  intros left right sees_left sees_right.
  exact (reduced_type_comparison_complete steps nil A B target n m u w
    left right sees_left sees_right empty_context_realizable).
Qed.

Definition observed_type_universe steps Γ A target : option Universe.t :=
  match O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target with
  | Some form =>
    match sort_code_of_form form with Some (Sort.sType u) => Some u | _ => None end
  | None => None
  end.

Lemma observed_type_universe_spec steps Γ A target u :
  observed_type_universe steps Γ A target = Some u ->
  sigT (fun form : normal_form => O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target = Some form /\
    sort_code_of_form form = Some (Sort.sType u)).
Proof.
  unfold observed_type_universe.
  destruct (O.normalize_sort_products Σ Γ
    (PropTypeFunctionCheck.reduce_type Σ steps Γ A target) target) as [form|]; try discriminate.
  destruct (sort_code_of_form form) as [[| | level]|] eqn:seen; try discriminate.
  intro found. injection found as <-. now exists form.
Qed.

(** The Boolean compares Type codes observed after checked reduction.
    The realizability premise is used only to turn inequality into a
    refutation of conversion in the given local context. *)
Definition compare_observed_type_universes steps Γ A B target : option bool :=
  match observed_type_universe steps Γ A target, observed_type_universe steps Γ B target with
  | Some u, Some w => Some (normal_sort_eqb Σ (Sort.sType u) (Sort.sType w))
  | _, _ => None
  end.

Theorem compare_observed_type_universes_complete steps Γ A B target u w :
  context_realizable Γ ->
  observed_type_universe steps Γ A target = Some u ->
  observed_type_universe steps Γ B target = Some w ->
  let compares := compare_observed_type_universes steps Γ A B target in
  let converts := F.conversion Σ Γ A B (tSort target) in
  (compares = Some true -> converts) * (converts -> compares = Some true) *
  (compares = Some false -> converts -> False).
Proof.
  intros realizable left right. cbn zeta.
  destruct (observed_type_universe_spec _ _ _ _ _ left) as [n [na sees_left]].
  destruct (observed_type_universe_spec _ _ _ _ _ right) as [m [nb sees_right]].
  destruct (reduced_type_comparison_complete steps Γ A B target n m u w
    na nb sees_left sees_right realizable) as [sound complete].
  unfold compare_observed_type_universes. rewrite left, right.
  split; [split | ].
  - intro verdict. injection verdict. exact sound.
  - intro converts. now rewrite (complete converts).
  - intros verdict converts. rewrite (complete converts) in verdict. discriminate.
Qed.

Definition reduced_type_universe steps := observed_type_universe steps nil.

Theorem decide_reduced_type_universes steps A B target u w :
  reduced_type_universe steps A target = Some u ->
  reduced_type_universe steps B target = Some w ->
  (normal_sort_eqb Σ (Sort.sType u) (Sort.sType w) = true ->
    F.conversion Σ nil A B (tSort target)) *
  (F.conversion Σ nil A B (tSort target) ->
    normal_sort_eqb Σ (Sort.sType u) (Sort.sType w) = true).
Proof.
  intros a b.
  destruct (observed_type_universe_spec _ nil _ _ _ a) as [n [na observes_a]].
  destruct (observed_type_universe_spec _ nil _ _ _ b) as [m [nb observes_b]].
  exact (reduced_closed_type_comparison_complete steps A B target n m u w
    na nb observes_a observes_b).
Qed.

Local Definition sort_codes_refuteb u w : bool :=
  match u, w with
  | Sort.sType _, Sort.sType _ =>
      negb (normal_sort_eqb (global_ext_constraints Σ) u w)
  | Sort.sType _, _ | _, Sort.sType _ =>
      if consistent_dec (global_ext_constraints Σ) then true else false
  | _, _ => false
  end.

(** Return true only after observing sort codes in both normalized
    results and finding evidence that their interpretations differ.
    Prop and SProp share an interpretation in this model. *)
Definition closed_type_code_refutationb steps A B target : bool :=
  let normalize value :=
    O.normalize_sort_products Σ nil
      (PropTypeFunctionCheck.reduce_type Σ steps nil value target) target in
  match normalize A, normalize B with
  | Some first, Some second =>
      match sort_code_of_form first, sort_code_of_form second with
      | Some u, Some w => sort_codes_refuteb u w
      | _, _ => false
      end
  | _, _ => false
  end.

Theorem closed_type_code_refutationb_sound steps A B target :
  closed_type_code_refutationb steps A B target = true ->
  F.conversion Σ nil A B (tSort target) -> FalseS.
Proof.
  unfold closed_type_code_refutationb. cbn zeta.
  destruct (O.normalize_sort_products Σ nil
    (PropTypeFunctionCheck.reduce_type Σ steps nil A target) target) as [first|] eqn:left;
    try discriminate.
  destruct (O.normalize_sort_products Σ nil
    (PropTypeFunctionCheck.reduce_type Σ steps nil B target) target) as [second|] eqn:right;
    try discriminate.
  destruct (sort_code_of_form first) as [u|] eqn:left_sort;
    destruct (sort_code_of_form second) as [w|] eqn:right_sort;
    try discriminate.
  intros rejects converts.
  assert (equal : forall v, satisfies v (global_ext_constraints Σ) ->
      interp_sort v u ≡ interp_sort v w).
  { intros v valid.
    exact (reduced_sort_codes_equal steps nil A B target first second u w
      v (fun _ => ∅) left right left_sort right_sort valid ttS converts). }
  destruct u as [ | | u], w as [ | | w]; cbn [sort_codes_refuteb] in rejects; try discriminate.
  all: try solve [
    destruct (consistent_dec (global_ext_constraints Σ)) as [consistent|]; [ | discriminate ];
    assert (impossible : False) by
      (destruct consistent as [v valid];
       eapply FalseS_rect;
       eapply prop_space_not_universe;
       first [exact (equal v valid) | exact (sym (equal v valid))]);
    destruct impossible].
  assert (same : normal_sort_eqb (global_ext_constraints Σ) (Sort.sType u) (Sort.sType w) = true).
  { apply normal_sort_eqb_spec.
    intros v valid.
    destruct (PeanoNat.Nat.eq_dec (val v u) (val v w)) as [levels|different].
    - exact levels.
    - destruct (universe_levels_separate _ _ different (equal v valid)). }
  now rewrite same in rejects.
Qed.

(** Decide conversion when both reduced codes expose Type universes.
    Use the other checked comparison and refutation rules for any
    remaining inputs, then return [None] if neither rule applies. *)
Definition compare_closed_type_codes steps A B target : option bool :=
  match reduced_type_universe steps A target, reduced_type_universe steps B target with
  | Some u, Some w => Some (normal_sort_eqb Σ (Sort.sType u) (Sort.sType w))
  | _, _ =>
    if PropTypeFunctionCheck.compare_type_codes Σ steps nil A B target then Some true
    else if closed_type_code_refutationb steps A B target then Some false
    else None
  end.

Theorem compare_closed_type_codes_accepts steps A B target :
  compare_closed_type_codes steps A B target = Some true ->
  F.conversion Σ nil A B (tSort target).
Proof.
  unfold compare_closed_type_codes.
  destruct (reduced_type_universe steps A target) eqn:a,
    (reduced_type_universe steps B target) eqn:b.
  all: try solve [intro accepted; injection accepted as accepted;
    exact (fst (decide_reduced_type_universes _ _ _ _ _ _ a b) accepted)].
  all: destruct (PropTypeFunctionCheck.compare_type_codes Σ steps nil A B target) eqn:accepted;
    [intros _; now apply PropTypeFunctionCheck.compare_type_codes_sound in accepted |
      destruct (closed_type_code_refutationb steps A B target); discriminate].
Qed.

Theorem compare_closed_type_codes_rejects steps A B target :
  compare_closed_type_codes steps A B target = Some false ->
  F.conversion Σ nil A B (tSort target) -> FalseS.
Proof.
  unfold compare_closed_type_codes.
  destruct (reduced_type_universe steps A target) eqn:a,
    (reduced_type_universe steps B target) eqn:b.
  all: try solve [intros refutes converts; injection refutes as refutes;
    pose proof (snd (decide_reduced_type_universes _ _ _ _ _ _ a b) converts) as same;
    congruence].
  all: destruct (PropTypeFunctionCheck.compare_type_codes Σ steps nil A B target); try discriminate;
    destruct (closed_type_code_refutationb steps A B target) eqn:refutes; try discriminate;
    intros _; exact (closed_type_code_refutationb_sound steps A B target refutes).
Qed.

Theorem compare_closed_type_codes_complete steps A B target u w :
  reduced_type_universe steps A target = Some u ->
  reduced_type_universe steps B target = Some w ->
  compare_closed_type_codes steps A B target =
    Some (normal_sort_eqb Σ (Sort.sType u) (Sort.sType w)).
Proof.
  intros left right. unfold compare_closed_type_codes. now rewrite left, right.
Qed.

End CheckedFunctions.

Section UniverseRefutationExample.
Context (g : genv).
Local Definition empty_ext : global_env_ext := (empty_global_env, Monomorphic_ctx).
Local Definition type2 := Sort.super Sort.type1.

Local Definition lifted_type0 := tUp Sort.type1 type2 (tSort Sort.type0).

Example lifted_sort_codes_rejected :
  @closed_type_code_refutationb prop_checker_flags empty_ext 0
    lifted_type0 (tSort Sort.type1) type2 = true.
Proof. vm_compute. reflexivity. Qed.

Example lifted_sort_codes_do_not_convert :
  F.conversion empty_ext nil lifted_type0 (tSort Sort.type1) (tSort type2) -> FalseS.
Proof.
  exact (@closed_type_code_refutationb_sound prop_checker_flags empty_ext g
    0 lifted_type0 (tSort Sort.type1) type2 lifted_sort_codes_rejected).
Qed.

Example reflexive_lifted_sort_has_no_refutation :
  @closed_type_code_refutationb prop_checker_flags empty_ext 0 lifted_type0 lifted_type0 type2 = false.
Proof. vm_compute. reflexivity. Qed.
Local Definition delayed_type1 :=
  let domain := tSort Sort.type1 in
  let family := tSort type2 in
  let binder := {| binder_name := nAnon; binder_relevance := Relevant |} in
  tApp binder type2 (Sort.super type2) domain family
    (tLambda binder type2 (Sort.super type2) domain family (tSort Sort.type1))
    (tSort Sort.sProp).

Example closed_code_comparison_accepts_whole_lift :
  @compare_closed_type_codes prop_checker_flags empty_ext 0 lifted_type0 lifted_type0 type2 =
  Some true.
Proof. vm_compute. reflexivity. Qed.

(** The right operand exposes a whole lift after zeta, and the left
    operand starts with that lift. *)
Local Definition delayed_type0 := tLetIn
  {| binder_name := nAnon; binder_relevance := Relevant |} type2
  (tSort Sort.type0) (tSort Sort.type1) lifted_type0 (tSort type2).

Example closed_code_comparison_accepts_after_zeta :
  @compare_closed_type_codes prop_checker_flags empty_ext 1 lifted_type0 delayed_type0 type2 =
  Some true.
Proof. vm_compute. reflexivity. Qed.

Example closed_code_comparison_refutes_after_beta :
  @compare_closed_type_codes prop_checker_flags empty_ext 1 lifted_type0 delayed_type1 type2 =
  Some false.
Proof. vm_compute. reflexivity. Qed.

Local Definition delayed_function_type1 :=
  let domain := tSort Sort.type1 in
  let family := tSort type2 in
  let binder := {| binder_name := nAnon; binder_relevance := Relevant |} in
  let fn := tLambda binder type2 (Sort.super type2) domain family (tSort Sort.type1) in
  let assigned := tProd binder type2 (Sort.super type2) domain family in
  tApp binder type2 (Sort.super type2) domain family
    (tLetIn binder type2 (tSort Sort.type0) (tSort Sort.type1) fn assigned)
    (tSort Sort.sProp).

Example closed_code_comparison_reduces_function_head :
  @compare_closed_type_codes prop_checker_flags empty_ext 2 lifted_type0 delayed_function_type1 type2 =
  Some false.
Proof. vm_compute. reflexivity. Qed.

Example closed_code_comparison_declines_without_beta :
  @compare_closed_type_codes prop_checker_flags empty_ext 0 lifted_type0 delayed_type1 type2 =
  None.
Proof. vm_compute. reflexivity. Qed.
Example closed_code_comparison_refutes_prop_type_equality :
  @compare_closed_type_codes prop_checker_flags empty_ext 0
    (tSort Sort.sProp) (tSort Sort.type0) Sort.type1 = Some false.
Proof. vm_compute. reflexivity. Qed.
(** Reduction of a local definition exposes the two universe codes
    in an open context. The context is realized by the defined value. *)
Local Definition type_alias_context :=
  (vdef {| binder_name := nAnon; binder_relevance := Relevant |}
    (Sort.super type2) lifted_type0 (tSort type2) :: nil)%list.

Example type_alias_comparison_accepts :
  @compare_observed_type_universes prop_checker_flags empty_ext 1 type_alias_context
    (tRel 0) lifted_type0 type2 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example type_alias_comparison_rejects :
  @compare_observed_type_universes prop_checker_flags empty_ext 1 type_alias_context
    (tRel 0) (tSort Sort.type1) type2 = Some false.
Proof. vm_compute. reflexivity. Qed.

Example type_alias_does_not_convert :
  F.conversion empty_ext type_alias_context (tRel 0) (tSort Sort.type1) (tSort type2) -> False.
Proof.
  assert (realizable : context_realizable empty_ext g type_alias_context).
  { unfold type_alias_context. apply definition_context_realizable.
    - apply empty_context_realizable.
    - apply F.ty_up.
      + eapply O.source_sort_reindex; [apply F.ty_sort | ].
        apply normal_sort_eqb_spec. vm_compute. reflexivity.
      + apply O.lift_allowed_spec. vm_compute. reflexivity. }
  assert (left : @observed_type_universe prop_checker_flags empty_ext 1 type_alias_context
    (tRel 0) type2 = match Sort.type0 with Sort.sType u => Some u | _ => None end).
  { vm_compute. reflexivity. }
  assert (right : @observed_type_universe prop_checker_flags empty_ext 1 type_alias_context
    (tSort Sort.type1) type2 = match Sort.type1 with Sort.sType u => Some u | _ => None end).
  { vm_compute. reflexivity. }
  apply (snd (@compare_observed_type_universes_complete prop_checker_flags empty_ext g 1
    type_alias_context (tRel 0) (tSort Sort.type1) type2 _ _ realizable left right)).
  exact type_alias_comparison_rejects.
Qed.

End UniverseRefutationExample.

End ModelTraceProductForms.
