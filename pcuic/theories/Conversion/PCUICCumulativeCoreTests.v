(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICNormalCumulativity PCUICNormalSound
  PCUICAnnotatedTypingUnique PCUICTypeCumulativity PCUICCumulativeCore
  PCUICSubslet PCUICCumulativeCoreSubstitution.
Import TypingCertificates.
Set Default Goal Selector "!".

Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition u3 := Sort.super u2.
Local Definition na : binder_annot name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition funty := tProd na u3 u3 (tSort u2) (tSort u2).
Local Definition identity := tLambda na u3 u3 (tSort u2) (tSort u2) (tRel 0).
Local Definition promoted_app := tApp na u3 u3 (tSort u2) (tSort u2) identity (tSort u0).
Local Definition nested := tLambda na u3 u3 (tSort u2) (tSort u2) promoted_app.

Section Tests.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (wfΣ : wf env) (normalizes : DeepNormalizationIn env)
  (injective : Property1 env) (heads : DeclarativeComparisonInjectivity env).

Local Lemma wf0 : wf_sort env u0.
Proof. apply wf_sort_type0. Qed.
Local Lemma wf1 : wf_sort env u1.
Proof. apply wf_sort_super, wf0. Qed.
Local Lemma wf2 : wf_sort env u2.
Proof. apply wf_sort_super, wf1. Qed.

Local Lemma domain Γ : wf_local env Γ ->
  lift_typing typing env Γ (j_vass_s na (tSort u2) u3).
Proof.
  intro local. split; [exact tt|]. exists u3. split.
  - apply type_Sort; [exact local|exact wf2].
  - split; reflexivity.
Qed.

Local Lemma identity_typed Γ : wf_local env Γ -> typing env Γ identity funty.
Proof.
  intro local. assert (extended : wf_local env (Γ ,, vass na u3 (tSort u2))).
  { constructor; [exact local|exact (domain Γ local)]. }
  apply type_Lambda.
  - exact (domain Γ local).
  - apply type_Sort; [exact extended|exact wf2].
  - exact (type_Rel env _ 0 (vass na u3 (tSort u2)) extended eq_refl).
Qed.

Local Lemma funty_sorted Γ : wf_local env Γ ->
  typing env Γ funty (tSort (Sort.sort_of_product u3 u3)).
Proof.
  intro local. apply type_Prod; [exact (domain Γ local)|].
  apply type_Sort; [constructor; [exact local|exact (domain Γ local)]|exact wf2].
Qed.

Local Lemma identity_checked Γ : wf_local env Γ -> cumulative_core_check env Γ identity funty.
Proof.
  intro local. exists funty. split.
  - eapply cci_exact; [exact (identity_typed Γ local)|exact (funty_sorted Γ local)|constructor].
  - exact (type_cumul_refl wfΣ normalizes (funty_sorted Γ local)).
Qed.

Local Lemma argument_inferred Γ : wf_local env Γ -> cumulative_core_infer env Γ (tSort u0) (tSort u1).
Proof.
  intro local. eapply cci_exact.
  - apply type_Sort; [exact local|exact wf0].
  - apply type_Sort; [exact local|exact wf1].
  - constructor.
Qed.

Local Lemma argument_checked Γ : wf_local env Γ -> cumulative_core_check env Γ (tSort u0) (tSort u2).
Proof.
  intro local. exists (tSort u1). split; [exact (argument_inferred Γ local)|].
  apply type_cumul_sort; [exact local|exact wf1|exact wf2|].
  apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Local Lemma application_inferred Γ : wf_local env Γ ->
  cumulative_core_infer env Γ promoted_app (tSort u2).
Proof.
  intro local. eapply (cumulative_core_app (B := tSort u2)).
  - exact (domain Γ local).
  - apply type_Sort; [constructor; [exact local|exact (domain Γ local)]|exact wf2].
  - exact (identity_checked Γ local).
  - exact (argument_checked Γ local).
  - apply type_Sort; [exact local|exact wf2].
Qed.

Example recursive_argument_promotion : cumulative_core_infer env [] promoted_app (tSort u2).
Proof. apply application_inferred; constructor. Qed.

Example accepted_application_has_no_old_typing T : typing env [] promoted_app T -> False.
Proof.
  intro typed. destruct (inversion_App_parts typed) as [binder [body [fn arg]]].
  pose proof (type_Sort env [] u0 localenv_nil wf0) as old.
  pose proof (sort_of_type_unique wfΣ normalizes injective old arg) as equal.
  apply normal_sort_eqb_spec in equal. vm_compute in equal. discriminate.
Qed.

Example application_result_checks_at_its_principal_type :
  cumulative_core_check env [] promoted_app (tSort u2).
Proof.
  exists (tSort u2). split; [exact recursive_argument_promotion|].
  apply type_cumul_sort; [constructor|exact wf2|exact wf2|apply leq_sort_refl].
Qed.

Example application_result_rejects_a_smaller_universe :
  ~ cumulative_core_check env [] promoted_app (tSort u1).
Proof.
  apply (proj1 (cumulative_core_check_reject wfΣ normalizes injective
    recursive_argument_promotion (type_sort_certificate localenv_nil wf2)
    (type_sort_certificate localenv_nil wf1))).
  vm_compute. reflexivity.
Qed.

Example cumulative_check_recurses_inside_lambda : cumulative_core_infer env [] nested funty.
Proof.
  assert (local : wf_local env ([] ,, vass na u3 (tSort u2))).
  { constructor; [constructor|apply domain; constructor]. }
  apply cumulative_core_lambda; [apply domain; constructor| |].
  - apply type_Sort; [exact local|exact wf2].
  - exists (tSort u2). split; [exact (application_inferred _ local)|].
    apply type_cumul_sort; [exact local|exact wf2|exact wf2|apply leq_sort_refl].
Qed.

(** Beta reduction changes principal inference from Type2 to Type1, while
    checking the reduct at the original type still succeeds. *)
Example beta_reduct_has_a_smaller_principal_type :
  cumulative_core_infer env [] (subst10 (tSort u0) (tRel 0)) (tSort u1).
Proof. apply argument_inferred; constructor. Qed.

Example beta_reduct_checks_at_the_application_type :
  cumulative_core_check env [] (subst10 (tSort u0) (tRel 0)) (tSort u2).
Proof. apply argument_checked; constructor. Qed.

Example principal_result_is_unique T : cumulative_core_infer env [] promoted_app T -> T = tSort u2.
Proof. intro inferred. exact (cumulative_core_infer_unique wfΣ inferred recursive_argument_promotion). Qed.

Example recursive_check_survives_exact_substitution :
  cumulative_core_check env [] promoted_app (tSort u2).
Proof.
  pose (decl := vass na (Sort.sort_of_product u3 u3) funty).
  assert (local : wf_local env [decl]).
  { constructor; [constructor|]. split; [exact tt|].
    exists (Sort.sort_of_product u3 u3). split.
    - apply funty_sorted; constructor.
    - split; reflexivity. }
  assert (fn : cumulative_core_check env [decl] (tRel 0) funty).
  { exists funty. split.
    - eapply cci_exact.
      + exact (type_Rel env _ 0 decl local eq_refl).
      + exact (funty_sorted _ local).
      + exact (head_Rel env [decl] 0 decl eq_refl).
    - exact (type_cumul_refl wfΣ normalizes (funty_sorted _ local)). }
  assert (source : cumulative_core_infer env [decl]
    (tApp na u3 u3 (tSort u2) (tSort u2) (tRel 0) (tSort u0)) (tSort u2)).
  { eapply (cumulative_core_app (B := tSort u2)).
    - exact (domain _ local).
    - apply type_Sort; [constructor; [exact local|exact (domain _ local)]|exact wf2].
    - exact fn.
    - exact (argument_checked _ local).
    - apply type_Sort; [exact local|exact wf2]. }
  exact (cumulative_core_check_substitution1 (wfΣ := wfΣ) normalizes injective heads
    (identity_typed [] localenv_nil) (cumulative_core_check_self normalizes source)).
Qed.

(** A boundary counterexample: retaining exact annotation sorting is not just
    a missing generalization. This core is not closed under beta reduction. *)
Local Definition dependent_product := tProd na u2 u2 (tRel 0) (tRel 1).
Local Definition product_sort := Sort.sort_of_product u2 u2.
Local Definition product_maker :=
  tLambda na u3 (Sort.super product_sort) (tSort u2) (tSort product_sort) dependent_product.
Local Definition maker_type :=
  tProd na u3 (Sort.super product_sort) (tSort u2) (tSort product_sort).
Local Definition maker_application :=
  tApp na u3 (Sort.super product_sort) (tSort u2) (tSort product_sort) product_maker (tSort u0).
Local Definition maker_reduct := subst10 (tSort u0) dependent_product.

Local Lemma type_context_local : wf_local env [vass na u3 (tSort u2)].
Proof. constructor; [constructor|apply domain; constructor]. Qed.

Local Lemma dependent_product_typed :
  typing env [vass na u3 (tSort u2)] dependent_product (tSort product_sort).
Proof.
  pose proof (type_Rel env _ 0 (vass na u3 (tSort u2)) type_context_local eq_refl) as variable.
  assert (binder : lift_typing typing env [vass na u3 (tSort u2)]
    (j_vass_s na (tRel 0) u2)).
  { split; [exact tt|]. exists u2. split; [exact variable|split; reflexivity]. }
  apply type_Prod; [exact binder|].
  apply (type_Rel env _ 1 (vass na u3 (tSort u2))); [|reflexivity].
  constructor; [exact type_context_local|exact binder].
Qed.

Local Lemma product_sort_valid : wf_sort env product_sort.
Proof. apply wf_sort_product; exact wf2. Qed.

Local Lemma maker_typed : typing env [] product_maker maker_type.
Proof.
  apply type_Lambda.
  - apply domain; constructor.
  - apply type_Sort; [exact type_context_local|exact product_sort_valid].
  - exact dependent_product_typed.
Qed.

Local Lemma maker_type_sorted : typing env [] maker_type
  (tSort (Sort.sort_of_product u3 (Sort.super product_sort))).
Proof.
  apply type_Prod.
  - apply domain; constructor.
  - apply type_Sort; [exact type_context_local|exact product_sort_valid].
Qed.

Example beta_boundary_source_accepted :
  cumulative_core_infer env [] maker_application (tSort product_sort).
Proof.
  eapply (cumulative_core_app (B := tSort product_sort)).
  - apply domain; constructor.
  - apply type_Sort; [exact type_context_local|exact product_sort_valid].
  - exists maker_type. split.
    + eapply cci_exact; [exact maker_typed|exact maker_type_sorted|constructor].
    + exact (type_cumul_refl wfΣ normalizes maker_type_sorted).
  - apply argument_checked; constructor.
  - apply type_Sort; [constructor|exact product_sort_valid].
Qed.

Example beta_boundary_is_a_step :
  certified_derivation env (nj_step [] maker_application maker_reduct).
Proof. apply dn_beta. Qed.

Example beta_boundary_reduct_has_no_exact_type T : typing env [] maker_reduct T -> False.
Proof.
  intro typed. pose proof (unlift_TypUniv (prod_binder_judgement typed)) as bad.
  pose proof (type_Sort env [] u0 localenv_nil wf0) as good.
  pose proof (sort_of_type_unique wfΣ normalizes injective good bad) as equal.
  apply normal_sort_eqb_spec in equal. vm_compute in equal. discriminate.
Qed.

Example beta_boundary_reduct_has_no_core_type T :
  ~ cumulative_core_infer env [] maker_reduct T.
Proof.
  intro inferred. inversion inferred; subst.
  eapply beta_boundary_reduct_has_no_exact_type; eassumption.
Qed.

Example beta_boundary_reduct_cannot_check T :
  ~ cumulative_core_check env [] maker_reduct T.
Proof. intros [A [inferred ordered]]. exact (beta_boundary_reduct_has_no_core_type A inferred). Qed.

Example cumulative_substitution_source_subtyping :
  type_cumul env [vass na u3 (tSort u2)] dependent_product dependent_product.
Proof. exact (type_cumul_refl wfΣ normalizes dependent_product_typed). Qed.

Example cumulative_substitution_argument_checks :
  cumulative_check env [] (tSort u0) (tSort u2).
Proof.
  exists (tSort u1). split.
  - constructor. apply type_Sort; [constructor|exact wf0].
  - apply type_cumul_sort; [constructor|exact wf1|exact wf2|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Example cumulative_substitution_breaks_exact_type_subtyping :
  ~ type_cumul env [] maker_reduct maker_reduct.
Proof.
  intro ordered. destruct (type_cumul_boundary ordered) as [[[s sorted] target]].
  exact (beta_boundary_reduct_has_no_exact_type _ sorted).
Qed.

Example cumulative_core_subject_reduction_counterexample :
  exists t u A, cumulative_core_infer env [] t A /\
    ∥ certified_derivation env (nj_step [] t u) ∥ /\
    forall B, ~ cumulative_core_check env [] u B.
Proof.
  exists maker_application, maker_reduct, (tSort product_sort). split.
  - exact beta_boundary_source_accepted.
  - split; [constructor; exact beta_boundary_is_a_step|].
    exact beta_boundary_reduct_cannot_check.
Qed.

Example cumulative_substitution_counterexample :
  exists na s U u B,
    cumulative_check env [] u U /\
    type_cumul env [vass na s U] B B /\
    ~ type_cumul env [] (subst10 u B) (subst10 u B).
Proof.
  exists na, u3, (tSort u2), (tSort u0), dependent_product. split.
  - exact cumulative_substitution_argument_checks.
  - split; [exact cumulative_substitution_source_subtyping|].
    exact cumulative_substitution_breaks_exact_type_subtyping.
Qed.
End Tests.
