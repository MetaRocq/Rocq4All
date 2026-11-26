(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard PCUICProductReflection PCUICOnFreeVars
  PCUICPropTypeFunctionExamples.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICProductLiftForms PCUICProductLiftNormalization PCUICProductChains
  PCUICNormalDerivationTests PCUICOutwardTypeNormalization PCUICPropTypeFunctionCheck.

(** Production (not candidate-subsystem) typing and normalization evidence.
    These tests expose a codomain lift at the root without pretending that
    the resulting [nfUp ... (nfProd ...)] has an old WHNF certificate. *)
Module ProductLiftNormalizationTests.
Module C := TypingCertificates.
Module N := ProductLiftNormalization.
Section Production.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context).
Context (context_ok : wf_local Σ Γ) (prop_ok : wf_sort Σ Sort.sProp).
Definition low := Sort.super Sort.sProp.
Definition high := Sort.super low.
Definition root := Sort.sort_of_product low high.
Definition name : aname := {|binder_name:=nAnon; binder_relevance:=Relevant|}.
Definition domain := tSort Sort.sProp.
Definition body := tUp low high domain.
Definition code := tProd name low high domain body.
Definition original := nfProd Relevant low high (nfSort Sort.sProp)
  (nfUp low high (nfSort Sort.sProp)).
Context (low_ok : wf_sort Σ low) (high_ok : wf_sort Σ high)
  (root_ok : wf_sort Σ root).
Context (constraints_empty : global_ext_constraints Σ = UnivConstraintSet.empty).

Lemma low_below_high : leq_sort (global_ext_constraints Σ) low high.
Proof.
  unfold high, low. cbn. unfold leq_universe, leq0_universe.
  intros valuation constraints. rewrite val_succ. lia.
Qed.
Lemma unequal : normal_sort_eqb Σ low high = false.
Proof. rewrite constraints_empty. vm_compute; reflexivity. Qed.

Lemma domain_typed : Σ ⨾ Γ ⊢ domain : tSort low.
Proof. apply type_Sort; assumption. Qed.
Lemma domain_binder : lift_typing typing Σ Γ (j_vass_s name domain low).
Proof. apply vass_s_intro; [exact domain_typed | reflexivity]. Qed.
Lemma body_typed : Σ ⨾ Γ ,, vass name low domain ⊢ body : tSort high.
Proof.
  apply type_Up; [ | exact high_ok | exact low_below_high].
  apply type_Sort; [apply All_local_env_snoc; [exact context_ok | exact domain_binder] | exact prop_ok].
Qed.
Lemma code_typed : Σ ⨾ Γ ⊢ code : tSort root.
Proof. apply type_Prod; [exact domain_binder | exact body_typed]. Qed.

Lemma domain_form Δ : deep_type_whnf Σ Δ domain (nfSort Sort.sProp) low.
Proof. apply dn_type_sort; [exact prop_ok | exact low_ok | apply normal_sort_eqb_refl]. Qed.
Lemma domain_normal Δ : deep_type Σ Δ domain (nfSort Sort.sProp) low.
Proof.
  eapply dn_type_red; [ | apply domain_form].
  apply dn_red_type; [apply dn_red_refl | apply dn_whnf_sort].
Qed.
Lemma body_form : deep_type_whnf Σ (Γ ,, vass name low domain) body
  (nfUp low high (nfSort Sort.sProp)) high.
Proof.
  change (deep_type_whnf Σ (Γ ,, vass name low domain) body
    (nf_up low high (nfSort Sort.sProp)) high).
  apply dn_type_up; try assumption; try apply normal_sort_eqb_refl;
    [exact unequal | exact low_below_high | apply domain_form].
Qed.
Lemma body_normal : deep_type Σ (Γ ,, vass name low domain) body
  (nfUp low high (nfSort Sort.sProp)) high.
Proof.
  eapply dn_type_red; [ | exact body_form].
  apply dn_red_type; [apply dn_red_refl | apply dn_whnf_up_sort; exact unequal].
Qed.
Lemma code_normal : deep_type Σ Γ code original root.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl | apply dn_whnf_prod].
  - apply dn_type_prod; [exact root_ok | reflexivity | apply normal_sort_eqb_refl |
      apply domain_normal | exact body_normal].
Qed.

Lemma certified_domain_form : C.deep_type_whnf Σ Γ domain (nfSort Sort.sProp) low.
Proof. apply C.dn_type_sort; [exact domain_typed | apply normal_sort_eqb_refl]. Qed.
Lemma certified_body_form : C.deep_type_whnf Σ (Γ ,, vass name low domain) body
  (nfUp low high (nfSort Sort.sProp)) high.
Proof.
  change (C.deep_type_whnf Σ (Γ ,, vass name low domain) body
    (nf_up low high (nfSort Sort.sProp)) high).
  apply C.dn_type_up; [exact body_typed | exact high_ok | apply normal_sort_eqb_refl |
    exact unequal | exact low_below_high | ].
  apply C.dn_type_sort.
  - apply type_Sort; [apply All_local_env_snoc; [exact context_ok | exact domain_binder] | exact prop_ok].
  - apply normal_sort_eqb_refl.
Qed.

Lemma certified_domain_normal : C.deep_type Σ Γ domain (nfSort Sort.sProp) low.
Proof.
  eapply C.dn_type_red; [ | exact certified_domain_form].
  apply C.dn_red_type; [exact domain_typed | apply C.dn_red_refl | apply C.dn_whnf_sort |
    apply conv_Refl; exact domain_typed].
Qed.
Lemma certified_body_normal : C.deep_type Σ (Γ ,, vass name low domain) body
  (nfUp low high (nfSort Sort.sProp)) high.
Proof.
  eapply C.dn_type_red; [ | exact certified_body_form].
  apply C.dn_red_type; [exact body_typed | apply C.dn_red_refl |
    apply C.dn_whnf_up_sort; exact unequal | apply conv_Refl; exact body_typed].
Qed.
Lemma certified_code_normal : C.deep_type Σ Γ code original root.
Proof.
  eapply C.dn_type_red.
  - apply C.dn_red_type; [exact code_typed | apply C.dn_red_refl | apply C.dn_whnf_prod |
      apply conv_Refl; exact code_typed].
  - apply C.dn_type_prod; [exact code_typed | apply normal_sort_eqb_refl |
      exact certified_domain_normal | exact certified_body_normal].
Qed.

Lemma outward_result : N.type_form Σ root original =
  nfUp (Sort.sort_of_product low low) root
    (nfProd Relevant low low (nfSort Sort.sProp) (nfSort Sort.sProp)).
Proof. unfold N.type_form, original, ProductLiftForms.normalize, ProductLiftForms.render.
  cbn [ProductLiftForms.canonical ProductLiftForms.origin ProductLiftForms.core].
  rewrite constraints_empty. vm_compute; reflexivity.
Qed.
Lemma real_normalization_verdict : N.elements_eqb Σ root original root original = true.
Proof.
  rewrite (N.computational_verdict Σ Γ Γ code code original original root root
    code_normal code_normal). apply normal_type_el_eqb_refl.
Qed.
Lemma real_normalization_sorted : ProductLiftForms.well_sorted Σ root (N.type_form Σ root original).
Proof. exact (N.computational_type_sorted Σ Γ code original root code_normal). Qed.
Lemma real_certified_verdict : N.elements_eqb Σ root original root original = true.
Proof.
  rewrite (N.certified_verdict Σ Γ Γ code code original original root root
    certified_code_normal certified_code_normal). apply normal_type_el_eqb_refl.
Qed.

(** The displayed canonical form also quotes to a typed source code,
    connected to the input by the production conversion rule. *)
Definition outward_code := tUp (Sort.sort_of_product low low) root
  (tProd name low low domain domain).
Lemma source_family_typed : Σ ⨾ Γ ,, vass name low domain ⊢ domain : tSort low.
Proof.
  apply type_Sort; [apply All_local_env_snoc; [exact context_ok | exact domain_binder] | exact prop_ok].
Qed.
Lemma outward_code_typed : Σ ⨾ Γ ⊢ outward_code : tSort root.
Proof.
  apply type_Up.
  - apply type_Prod; [exact domain_binder | exact source_family_typed].
  - exact root_ok.
  - apply leq_sort_product_mon; [reflexivity | exact low_below_high].
Qed.
Lemma outward_code_conversion (context_closed : is_closed_context Γ) :
  Σ ⨾ Γ ⊢ code ≡ outward_code : tSort root.
Proof.
  exact (computed_codomain_reflection Σ Γ name domain domain low low high
    context_ok context_closed domain_binder source_family_typed low_ok high_ok low_below_high).
Qed.
Fixpoint quote (n : normal_form) : option term :=
  match n with
  | nfSort s => Some (tSort s)
  | nfRel k => Some (tRel k)
  | nfUp s t n => option_map (tUp s t) (quote n)
  | nfProd r sa sb a b =>
      match quote a, quote b with
      | Some a, Some b => Some (tProd {|binder_name:=nAnon; binder_relevance:=r|} sa sb a b)
      | _, _ => None end
  | _ => None
  end.
Lemma quote_input : quote original = Some code.
Proof. reflexivity. Qed.
Lemma quote_output : quote (N.type_form Σ root original) = Some outward_code.
Proof. rewrite outward_result. reflexivity. Qed.

(** A second genuine normalization retains a negative universe-code verdict.
    SProp and Prop remain distinct; outward postprocessing accepts no extra
    source equalities. *)
Context (sprop_ok : wf_sort Σ Sort.sSProp).
Definition other_body := tUp low high (tSort Sort.sSProp).
Definition other_code := tProd name low high domain other_body.
Definition other_form := nfProd Relevant low high (nfSort Sort.sProp)
  (nfUp low high (nfSort Sort.sSProp)).
Lemma other_code_normal : deep_type Σ Γ other_code other_form root.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl | apply dn_whnf_prod].
  - apply dn_type_prod; [exact root_ok | reflexivity | apply normal_sort_eqb_refl |
      apply domain_normal | ].
    eapply dn_type_red.
    + apply dn_red_type; [apply dn_red_refl | apply dn_whnf_up_sort; exact unequal].
    + change (deep_type_whnf Σ (Γ ,, vass name low domain) other_body
        (nf_up low high (nfSort Sort.sSProp)) high).
      apply dn_type_up; try assumption; try apply normal_sort_eqb_refl;
        [exact unequal | exact low_below_high | ].
      apply dn_type_sort; [exact sprop_ok | exact low_ok | apply normal_sort_eqb_refl].
Qed.
Lemma real_negative_verdict : N.elements_eqb Σ root original root other_form = false.
Proof.
  rewrite (N.computational_verdict Σ Γ Γ code other_code original other_form root root
    code_normal other_code_normal).
  rewrite constraints_empty. unfold original, other_form. vm_compute; reflexivity.
Qed.
End Production.
Module Mixed := PropTypeFunctionExamples.
Module Outward := OutwardTypeNormalization.
Module Forms := ProductLiftForms.
Section MixedHeadNormalization.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker} {Σ : global_env_ext}.

Lemma product_is_not_neutral Γ na sA sB A B :
  normal_derivation Σ (nj_whne Γ (tProd na sA sB A B)) -> False.
Proof.
  intro neutral. inversion neutral; subst; try congruence.
  all: match goal with
  | equation : mkApps _ _ = tProd _ _ _ _ _ |- _ =>
    apply (f_equal head) in equation; rewrite head_mkApps in equation;
    discriminate equation
  end.
Qed.

Lemma product_lift_is_not_neutral Γ na sA sB s t A B :
  normal_derivation Σ (nj_whne Γ (tUp s t (tProd na sA sB A B))) -> False.
Proof.
  intro neutral. inversion neutral; subst; try congruence.
  all: match goal with
  | equation : mkApps _ _ = tUp _ _ _ |- _ =>
    apply (f_equal head) in equation; rewrite head_mkApps in equation;
    discriminate equation
  end.
Qed.

Lemma product_lift_has_no_whnf Γ na sA sB s t A B :
  normal_derivation Σ (nj_whnf Γ (tUp s t (tProd na sA sB A B))) -> False.
Proof.
  intro whnf. inversion whnf; subst; try congruence.
  all: try solve [
    match goal with
    | equation : mkApps _ _ = tUp _ _ _ |- _ =>
      apply (f_equal head) in equation; rewrite head_mkApps in equation;
      discriminate equation
    end].
  all: eauto using product_is_not_neutral, product_lift_is_not_neutral.
Qed.

Lemma oversized_proof_product_has_no_head_normalization Γ na A B u :
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  normal_derivation Σ
    (nj_red Γ (tUp sProp Sort.type0 (tProd na Sort.type1 sProp A B)) u) ->
  normal_derivation Σ (nj_whnf Γ u) -> False.
Proof.
  intros constraints reduction result.
  inversion reduction; subst.
  - eapply product_lift_has_no_whnf. exact result.
  - eapply oversized_proof_product_no_step; [exact constraints | eassumption].
Qed.

(** The candidate can type the very source code for which the old
    weak-head derivations cannot produce a result. *)
Lemma mixed_product_without_current_head_normalization :
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  let input := tUp Sort.sProp Sort.type0 PropTypeFunctionExamples.high_wrapped_product in
  (PropTypeFunctionExamples.F.typing Σ PropTypeFunctionExamples.context_pP
    input (tSort Sort.type0)) ×
  (forall result, normal_derivation Σ (nj_red PropTypeFunctionExamples.context_pP input result) ->
    normal_derivation Σ (nj_whnf PropTypeFunctionExamples.context_pP result) -> False).
Proof.
  intros constraints. split.
  - exact (PropTypeFunctionExamples.high_wrapper_whole_lift_sorted Σ).
  - intros result reduction head_normal. eapply oversized_proof_product_has_no_head_normalization;
      [exact constraints | exact reduction | exact head_normal].
Qed.

Lemma mixed_source_normalizes_at_type0 :
  wf_sort Σ Sort.sProp ->
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  Outward.source_normalizes Σ Mixed.context_pP
    (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product)
    Forms.mixed_canonical Sort.type0 ×
  Outward.source_normalizes Σ Mixed.context_pP
    Mixed.low_data_product Forms.mixed_canonical Sort.type0.
Proof.
  intros prop_ok constraints.
  assert (domain : Outward.type_form_derivation Σ Mixed.context_pP
    Mixed.domain (nfRel 1) Sort.sProp).
  { apply Outward.relative_sort_form with (na := Mixed.name); [reflexivity | exact prop_ok]. }
  assert (family : forall sort code, Outward.type_form_derivation Σ
    (Mixed.context_pP ,, vass Mixed.name sort code) Mixed.family (nfRel 2) Sort.sProp).
  { intros sort code.
    apply Outward.relative_sort_form with (na := Mixed.name); [reflexivity | exact prop_ok]. }
  split.
  - exists Forms.high_wrapper. split.
    + unfold Mixed.high_wrapped_product, Mixed.high_lifted_domain, Forms.high_wrapper.
      apply Outward.lifted_form; [apply wf_sort_type0 | exact I | ].
      apply Outward.product_form.
      * exact prop_ok.
      * reflexivity.
      * apply Outward.lifted_form; [apply wf_sort_type1 | exact I | exact domain].
      * apply family.
    + unfold N.type_form. rewrite constraints. apply Forms.high_wrapper_normalizes.
  - exists Forms.low_product. split.
    + unfold Mixed.low_data_product, Forms.low_product.
      apply Outward.product_form; [apply wf_sort_type0 | reflexivity | exact domain | ].
      apply Outward.lifted_form; [apply wf_sort_type0 | exact I | apply family].
    + unfold N.type_form. rewrite constraints. apply Forms.low_product_normalizes.
Qed.

Lemma mixed_source_computes_at_type0 :
  wf_sort Σ Sort.sProp ->
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  Outward.normalize_sort_products Σ Mixed.context_pP
    (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product) Sort.type0 =
    Some Forms.mixed_canonical /\
  Outward.normalize_sort_products Σ Mixed.context_pP
    Mixed.low_data_product Sort.type0 =
    Some Forms.mixed_canonical.
Proof.
  intros prop_ok constraints.
  pose proof (proj2 (Outward.sort_wellformed_check Σ Sort.sProp) prop_ok) as prop_check.
  pose proof (proj2 (Outward.sort_wellformed_check Σ Sort.type0) (wf_sort_type0 Σ)) as low_check.
  pose proof (proj2 (Outward.sort_wellformed_check Σ Sort.type1) (wf_sort_type1 Σ)) as high_check.
  unfold Outward.normalize_sort_products, Outward.normalize_source, Mixed.high_wrapped_product, Mixed.high_lifted_domain,
    Mixed.low_data_product, Mixed.context_pP, Mixed.context_P, Mixed.pdecl, Mixed.family, Mixed.domain.
  cbn [Outward.raw_form Outward.sort_leaf nth_error snoc vass decl_body decl_type decl_sort
    Sort.sort_of_product Sort.sort_of_product_ Sort.sup Sort.sup_].
  replace (Sort.sort_of_product Sort.sProp Sort.type0) with Sort.type0 by reflexivity.
  rewrite !prop_check, !low_check, !high_check.
  unfold N.type_form.
  rewrite constraints.
  vm_compute. split; reflexivity.
Qed.

Lemma mixed_source_comparison_total :
  wf_sort Σ Sort.sProp ->
  ∑ left right,
    (Outward.normalize_sort_products Σ Mixed.context_pP
      (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product) Sort.type0 = Some left) ×
    (Outward.normalize_sort_products Σ Mixed.context_pP
      Mixed.low_data_product Sort.type0 = Some right).
Proof.
  intros prop_ok.
  assert (domain : Outward.sort_product_input Σ Mixed.context_pP Mixed.domain Sort.sProp).
  { eapply Outward.input_relative; [reflexivity | exact prop_ok | exact prop_ok |
    reflexivity | reflexivity]. }
  assert (family : forall s A, Outward.sort_product_input Σ
    (Mixed.context_pP ,, vass Mixed.name s A) Mixed.family Sort.sProp).
  { intros s A. eapply Outward.input_relative; [reflexivity | exact prop_ok |
    exact prop_ok | reflexivity | reflexivity]. }
  assert (lifted : Outward.sort_product_input Σ Mixed.context_pP
    (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product) Sort.type0).
  { unfold Mixed.high_wrapped_product, Mixed.high_lifted_domain.
    apply Outward.input_lift; [apply wf_sort_type0 | apply wf_sort_type0 |
      reflexivity | exact I |].
    apply Outward.input_product; [exact prop_ok | exact prop_ok | reflexivity | reflexivity | | apply family].
    apply Outward.input_lift; [apply wf_sort_type1 | apply wf_sort_type1 |
      reflexivity | exact I | exact domain]. }
  assert (raised : Outward.sort_product_input Σ Mixed.context_pP Mixed.low_data_product Sort.type0).
  { unfold Mixed.low_data_product.
    apply Outward.input_product; [apply wf_sort_type0 | apply wf_sort_type0 |
      reflexivity | reflexivity | exact domain |].
    apply Outward.input_lift; [apply wf_sort_type0 | apply wf_sort_type0 |
      reflexivity | exact I | apply family]. }
  destruct (Outward.compare_sort_products_total Σ _ _ _ _ lifted raised)
    as [left [right [parsed_left [parsed_right _]]]].
  exists left, right. exact (parsed_left, parsed_right).
Qed.

Local Definition high_function :=
  tLambda Mixed.name Sort.type1 Sort.sProp Mixed.high_lifted_domain Mixed.family (tRel 1).

Lemma apply_whole_lifted_product :
  wf_sort Σ Sort.sProp ->
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  Mixed.F.typing Σ Mixed.context_pP
    (tApp Mixed.name Sort.type1 Sort.sProp Mixed.high_lifted_domain Mixed.family
      high_function (tRel 0))
    (Mixed.family {0 := tRel 0}).
Proof.
  intros prop_ok constraints.
  eapply Outward.exposed_product_application
    with (T := tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product)
         (s := Sort.type0) (n := Forms.mixed_canonical).
  - exact (proj1 (mixed_source_computes_at_type0 prop_ok constraints)).
  - reflexivity.
  - apply Mixed.F.ty_raise.
    + apply Mixed.F.ty_lambda.
      * apply Mixed.F.ty_up; [apply Mixed.domain_sorted | exact I].
      * apply Mixed.family_sorted.
      * exact (Mixed.F.ty_rel Σ
          (Mixed.context_pP ,, vass Mixed.name Sort.type1 Mixed.high_lifted_domain)
          1 (vass Mixed.name Sort.sProp (tRel 0)) eq_refl).
    + apply Mixed.high_wrapped_product_sorted.
    + exact I.
  - apply Mixed.F.ty_raise.
    + exact (Mixed.F.ty_rel Σ Mixed.context_pP 0 (vass Mixed.name Sort.sProp (tRel 0)) eq_refl).
    + apply Mixed.domain_sorted.
    + exact I.
Qed.
Lemma mixed_source_comparison_certificate :
  wf_sort Σ Sort.sProp ->
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  Mixed.F.conversion Σ Mixed.context_pP
    (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product)
    Mixed.low_data_product (tSort Sort.type0).
Proof.
  intros prop_ok constraints.
  destruct (mixed_source_computes_at_type0 prop_ok constraints) as [left right].
  apply Outward.compare_sort_products_sound.
  unfold Outward.compare_sort_products. rewrite left, right. reflexivity.
Qed.
Lemma compare_inhabitants_of_whole_lifted_product :
  wf_sort Σ Sort.sProp ->
  global_ext_constraints Σ = UnivConstraintSet.empty ->
  forall f g,
    (Mixed.F.conversion Σ Mixed.context_pP f g
      (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product) ->
      Mixed.F.conversion Σ Mixed.context_pP f g Mixed.high_wrapped_product) ×
    (Mixed.F.conversion Σ Mixed.context_pP f g Mixed.high_wrapped_product ->
      Mixed.F.conversion Σ Mixed.context_pP f g
        (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product)).
Proof.
  intros prop_ok constraints.
  apply (Outward.exposed_product_conversion Σ _ _ Sort.type0 Forms.mixed_canonical).
  - exact (proj1 (mixed_source_computes_at_type0 prop_ok constraints)).
  - reflexivity.
Qed.

End MixedHeadNormalization.
Module Check := PropTypeFunctionCheck.
Section ExecutableFunctions.
Local Definition empty : global_env_ext := (empty_global_env, Monomorphic_ctx).
Local Definition assigned := tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product.
Local Definition data_redex :=
  tApp Mixed.name Sort.sProp Sort.type0 Mixed.domain
    (tUp Sort.sProp Sort.type0 Mixed.family) high_function (tRel 0).

Example function_checks_at_stopped_product :
  @Check.check prop_checker_flags empty Mixed.context_pP high_function assigned Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example mixed_beta_reduces :
  @Check.beta_step prop_checker_flags empty Mixed.context_pP data_redex = Some (tRel 0).
Proof. vm_compute. reflexivity. Qed.

Example mixed_beta_rejects_wrong_argument :
  @Check.beta_step prop_checker_flags empty Mixed.context_pP
    (tApp Mixed.name Sort.sProp Sort.type0 Mixed.domain
      (tUp Sort.sProp Sort.type0 Mixed.family) high_function (tSort Sort.sProp)) = None.
Proof. vm_compute. reflexivity. Qed.

Example mixed_application_checks :
  @Check.check prop_checker_flags empty Mixed.context_pP data_redex
    (tUp Sort.sProp Sort.type0 Mixed.domain) Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Local Definition local_function :=
  tLetIn Mixed.name Sort.type0 high_function assigned (tRel 0) (lift0 1 assigned).

Example lifted_function_let_reduces :
  @Check.zeta_step prop_checker_flags empty Mixed.context_pP local_function = Some high_function.
Proof. vm_compute. reflexivity. Qed.

Local Definition delayed_assigned :=
  tApp Mixed.name Sort.sProp (Sort.super Sort.type0) Mixed.domain (tSort Sort.type0)
    (tLambda Mixed.name Sort.sProp (Sort.super Sort.type0) Mixed.domain
      (tSort Sort.type0) (lift0 1 assigned)) (tRel 0).

Example beta_exposes_whole_product :
  @Check.type_step prop_checker_flags empty Mixed.context_pP delayed_assigned Sort.type0 =
    Some assigned.
Proof. vm_compute. reflexivity. Qed.

Example beta_exposed_product_compares :
  @Check.compare_type_codes prop_checker_flags empty 1 Mixed.context_pP
    delayed_assigned Mixed.low_data_product Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example comparison_without_head_steps_declines :
  @Check.compare_type_codes prop_checker_flags empty 0 Mixed.context_pP
    delayed_assigned Mixed.low_data_product Sort.type0 = false.
Proof. vm_compute. reflexivity. Qed.

Example function_checks_at_beta_exposed_type :
  @Check.check_with_reduction prop_checker_flags empty 1 Mixed.context_pP
    high_function delayed_assigned Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example function_without_type_reduction_declines :
  @Check.check_with_reduction prop_checker_flags empty 0 Mixed.context_pP
    high_function delayed_assigned Sort.type0 = false.
Proof. vm_compute. reflexivity. Qed.

Local Definition context_delayed_function :=
  Mixed.context_pP ,, vass Mixed.name Sort.type0 delayed_assigned.
Local Definition apply_delayed_function :=
  tApp Mixed.name Sort.sProp Sort.type0 (lift0 1 Mixed.domain)
    (lift 1 1 (tUp Sort.sProp Sort.type0 Mixed.family)) (tRel 0) (tRel 1).

Example application_uses_beta_exposed_type :
  @Check.check_with_reduction prop_checker_flags empty 1 context_delayed_function
    apply_delayed_function (tUp Sort.sProp Sort.type0 (lift0 1 Mixed.domain)) Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example beta_under_dependent_product_compares :
  @Check.compare_type_codes prop_checker_flags empty 1 Mixed.context_pP
    (tProd Mixed.name Sort.sProp Sort.type0 Mixed.domain (lift0 1 delayed_assigned))
    (tProd Mixed.name Sort.sProp Sort.type0 Mixed.domain (lift0 1 Mixed.low_data_product))
    Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example beta_under_product_domain_compares :
  @Check.compare_type_codes prop_checker_flags empty 1 Mixed.context_pP
    (tProd Mixed.name Sort.type0 Sort.sProp delayed_assigned Mixed.family)
    (tProd Mixed.name Sort.type0 Sort.sProp assigned Mixed.family)
    Sort.sProp = true.
Proof. vm_compute. reflexivity. Qed.

(** The two universes are distinct as syntax. The ambient equality
    constraint identifies them inside the domain of a proof product. *)
Local Definition u := Universe.make (LevelExpr.make (Level.lvar 0)).
Local Definition v := Universe.make (LevelExpr.make (Level.lvar 1)).
Local Definition constrained_environment (phi : UnivConstraintSet.t) : global_env_ext :=
  (empty_global_env, Polymorphic_ctx ([nAnon; nAnon], phi)).
Local Definition equated := constrained_environment (UnivConstraintSet.singleton (u, UnivConstraintType.ConstraintType.Eq, v)).
Local Definition unconnected := constrained_environment UnivConstraintSet.empty.
Local Definition proof_product_at universe :=
  let domain := Sort.sType universe in
  tProd Mixed.name (Sort.super domain) Sort.sProp (tSort domain) Mixed.family.
Local Definition whole_lift_at universe :=
  tUp Sort.sProp Sort.type0 (proof_product_at universe).
Local Definition function_at_u :=
  tLambda Mixed.name (Sort.super (Sort.sType u)) Sort.sProp
    (tSort (Sort.sType u)) Mixed.family (tRel 1).

Example literal_comparison_misses_constraint :
  @Outward.compare_sort_products prop_checker_flags equated Mixed.context_pP
    (whole_lift_at u) (whole_lift_at v) Sort.type0 = false.
Proof. vm_compute. reflexivity. Qed.

Example logical_comparison_uses_constraint :
  @Outward.compare_sort_products_logical prop_checker_flags equated Mixed.context_pP
    (whole_lift_at u) (whole_lift_at v) Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example logical_comparison_requires_constraint :
  @Outward.compare_sort_products_logical prop_checker_flags unconnected Mixed.context_pP
    (whole_lift_at u) (whole_lift_at v) Sort.type0 = false.
Proof. vm_compute. reflexivity. Qed.

Example function_checks_at_logically_equal_product :
  @Check.check prop_checker_flags equated Mixed.context_pP function_at_u
    (whole_lift_at v) Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example outward_equations_compare_mixed_products :
  @Outward.compare_product_equations prop_checker_flags empty Mixed.context_pP
    (tUp Sort.sProp Sort.type0 Mixed.high_wrapped_product)
    Mixed.low_data_product Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example outward_equations_compare_under_constraints :
  @Outward.compare_product_equations prop_checker_flags equated Mixed.context_pP
    (whole_lift_at u) (whole_lift_at v) Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example outward_equations_separate_unrelated_universes :
  @Outward.compare_product_equations prop_checker_flags unconnected Mixed.context_pP
    (whole_lift_at u) (whole_lift_at v) Sort.type0 = Some false.
Proof. vm_compute. reflexivity. Qed.

Example outward_equations_leave_beta_to_source_reduction :
  @Outward.compare_product_equations prop_checker_flags empty Mixed.context_pP
    delayed_assigned Mixed.low_data_product Sort.type0 = None.
Proof. vm_compute. reflexivity. Qed.

Local Definition context_with_definition :=
  (Mixed.context_pP ,, vdef Mixed.name (Sort.super Sort.type0) assigned (tSort Sort.type0))
    ,, vass Mixed.name Sort.sProp (lift0 1 Mixed.domain).

Example local_type_definition_unfolds_beneath_binder :
  @Check.type_step prop_checker_flags empty context_with_definition (tRel 1) Sort.type0 =
    Some (lift0 2 assigned).
Proof. vm_compute. reflexivity. Qed.

Example local_product_definition_compares :
  @Check.compare_type_codes prop_checker_flags empty 1 context_with_definition
    (tRel 1) (lift0 2 Mixed.low_data_product) Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Local Definition family_type :=
  tProd Mixed.name Sort.sProp (Sort.super Sort.sProp) Mixed.domain (tSort Sort.sProp).
Local Definition family_context :=
  Mixed.context_pP ,, vass Mixed.name Sort.type1 family_type.
Local Definition neutral_code :=
  tApp Mixed.name Sort.sProp (Sort.super Sort.sProp)
    (lift0 1 Mixed.domain) (tSort Sort.sProp) (tRel 0) (tRel 1).

Example identical_neutral_types_compare :
  @Check.compare_type_codes prop_checker_flags empty 0 family_context
    neutral_code neutral_code Sort.sProp = true.
Proof. vm_compute. reflexivity. Qed.

Example identical_untyped_codes_decline :
  @Check.compare_type_codes prop_checker_flags empty 0 nil
    (tRel 0) (tRel 0) Sort.sProp = false.
Proof. vm_compute. reflexivity. Qed.

End ExecutableFunctions.
End ProductLiftNormalizationTests.
