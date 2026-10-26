(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICSigmaCalculus PCUICNormalCumulativity PCUICUpperBoundEquality
  PCUICUpperBoundTyping PCUICUpperBoundConversion PCUICUpperBoundContext
  PCUICUpperBoundReduction PCUICUpperBoundInjectivityTests PCUICUpperBoundConversionTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Module I := PCUICUpperBoundInjectivityTests.
Module C := PCUICUpperBoundConversionTests.
Local Definition env := I.env.
Local Definition na := I.na.
Local Definition u0 := I.u0.
Local Definition u1 := I.u1.
Local Definition u2 := I.u2.
Local Definition u3 := I.u3.
Local Definition alias := I.alias.
Local Definition domain_context := [vass na u3 alias].
Local Definition reduced_context := [vass na u3 (tSort u1)].
Local Definition alias_identity := tLambda na u3 u3 alias alias (tRel 0).

Section Tests.
Context {cf : checker_flags}.
Local Lemma domain_valid : upper_wf_context env domain_context.
Proof. constructor; [constructor|reflexivity|apply I.alias_sorted_high]. Qed.
Local Lemma variable_alias : upper_typing env domain_context (tRel 0) alias.
Proof. apply ut_rel. exact (ul_here [] na u3 alias). Qed.
Local Lemma variable_sorted : upper_typing env domain_context (tRel 0) (tSort u3).
Proof.
  eapply ut_promote; [| |exact I.wf3].
  - eapply ut_convert; [exact variable_alias|apply ut_sort; exact I.wf1|exact I.alias_conversion].
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
Local Lemma alias_identity_typed : upper_typing env [] alias_identity I.alias_product.
Proof.
  apply ut_lambda; [reflexivity|apply I.alias_sorted_high|apply I.alias_sorted_high|].
  exact variable_alias.
Qed.

Example converting_contexts_with_different_bounds :
  upper_context_conversion (Σ := env) domain_context [vass na u2 (tSort u1)].
Proof.
  constructor; [constructor|reflexivity|reflexivity|apply I.alias_sorted_high|
    apply ut_sort; exact I.wf1|reflexivity|exact I.alias_conversion].
Qed.
Example context_conversion_preserves_the_old_variable_type :
  upper_typing env [vass na u2 (tSort u1)] (tRel 0) alias.
Proof. exact (upper_typing_context_conversion converting_contexts_with_different_bounds variable_alias). Qed.
Example context_conversion_reflects_typing :
  upper_typing env domain_context (tRel 0) (tSort u1) <->
  upper_typing env [vass na u2 (tSort u1)] (tRel 0) (tSort u1).
Proof. apply upper_typing_context_iff, converting_contexts_with_different_bounds. Qed.
Example unequal_universes_cannot_be_hidden_in_context_conversion :
  ~ upper_context_conversion (Σ := env) domain_context [vass na u3 (tSort u0)].
Proof.
  intro equal. inversion equal; subst.
  apply I.distinct_universes_never_convert.
  eapply uc_trans; [apply uc_sym; eassumption|exact I.alias_conversion].
Qed.

Example product_domain_reduces_under_its_dependent_body :
  upper_typing env [] (tProd na u3 u3 (tSort u1) (tRel 0)) (tSort (Sort.sort_of_product u3 u3)).
Proof.
  eapply (upper_typing_step (t := tProd na u3 u3 alias (tRel 0))).
  - apply ut_prod; [reflexivity|apply I.alias_sorted_high|exact variable_sorted].
  - apply ur_prod_domain, ur_beta.
  - constructor.
Qed.
Example product_codomain_reduces_under_a_binder :
  upper_typing env [] (tProd na u3 u3 alias (tSort u1)) (tSort (Sort.sort_of_product u3 u3)).
Proof.
  eapply upper_typing_step; [exact (I.alias_product_sorted [])|apply ur_prod_codomain, ur_beta|constructor].
Qed.
Example lambda_domain_reduction_keeps_its_original_product_type :
  upper_typing env [] (tLambda na u3 u3 (tSort u1) alias (tRel 0)) I.alias_product.
Proof.
  eapply upper_typing_step; [exact alias_identity_typed|apply ur_lambda_domain, ur_beta|constructor].
Qed.
Example lambda_codomain_reduction_retypes_the_body :
  upper_typing env [] (tLambda na u3 u3 alias (tSort u1) (tRel 0)) I.alias_product.
Proof.
  eapply upper_typing_step; [exact alias_identity_typed|apply ur_lambda_codomain, ur_beta|constructor].
Qed.
Example beta_reduction_beneath_a_lambda :
  upper_typing env [] (tLambda na u2 u3 (tSort u1) (tSort u2) (tSort u1))
    (tProd na u2 u3 (tSort u1) (tSort u2)).
Proof.
  eapply upper_typing_step.
  - apply ut_lambda; [reflexivity|apply ut_sort; exact I.wf1|apply ut_sort; exact I.wf2|].
    apply I.alias_sorted.
  - apply ur_lambda_body, ur_beta.
  - constructor.
Qed.

Example beta_beneath_a_binder_preserves_the_bound_argument :
  upper_typing env [] I.identity (tProd na u2 u2 (tSort u1) (tSort u1)).
Proof.
  eapply upper_typing_step.
  - apply ut_lambda; [reflexivity|apply ut_sort; exact I.wf1|apply ut_sort; exact I.wf1|].
    eapply ut_app with (na := na) (sa := u2) (sb := u2) (A := tSort u1) (B := tSort u1); [reflexivity|apply ut_sort; exact I.wf1|
      apply ut_sort; exact I.wf1|apply I.identity_typed|].
    apply ut_rel. exact (ul_here [] na u2 (tSort u1)).
  - apply ur_lambda_body, ur_beta.
  - constructor.
Qed.

Example annotated_application_reduces_in_three_steps :
  upper_steps I.converted_application (tSort u0).
Proof.
  eapply urs_cons; [apply ur_app_domain, ur_beta|].
  eapply urs_cons; [apply ur_app_codomain, ur_beta|].
  eapply urs_cons; [apply ur_beta|apply urs_refl].
Qed.
Example multistep_reduction_keeps_the_converted_result : upper_typing env [] (tSort u0) alias.
Proof.
  eapply upper_typing_steps; [exact (I.beta_application_with_different_annotations [])|
    exact annotated_application_reduces_in_three_steps|constructor].
Qed.

Local Definition plain_product := tProd na u2 u2 (tSort u1) (tSort u1).
Local Definition plain_sort := Sort.sort_of_product u2 u2.
Local Lemma plain_product_sorted Γ : upper_typing env Γ plain_product (tSort plain_sort).
Proof. apply ut_prod; [reflexivity|apply ut_sort; exact I.wf1|apply ut_sort; exact I.wf1]. Qed.
Local Definition function_redex := tApp na u2 plain_sort (tSort u1) plain_product
  (tLambda na u2 plain_sort (tSort u1) plain_product I.identity) (tSort u0).
Local Lemma function_redex_typed : upper_typing env [] function_redex plain_product.
Proof.
  eapply ut_app; [reflexivity|apply ut_sort; exact I.wf1|apply plain_product_sorted| |apply ut_sort; exact I.wf0].
  apply ut_lambda; [reflexivity|apply ut_sort; exact I.wf1|apply plain_product_sorted|apply I.identity_typed].
Qed.
Example beta_reduction_in_function_position :
  upper_typing env [] (tApp na u2 u2 (tSort u1) (tSort u1) I.identity (tSort u0)) (tSort u1).
Proof.
  eapply upper_typing_step.
  - eapply ut_app with (na := na) (sa := u2) (sb := u2) (A := tSort u1) (B := tSort u1); [reflexivity|apply ut_sort; exact I.wf1|apply ut_sort; exact I.wf1|
      exact function_redex_typed|apply ut_sort; exact I.wf0].
  - apply ur_app_function, ur_beta.
  - constructor.
Qed.

(** The original result type is the old argument, not merely a universe sort.
    This exercises dependent conversion back after the argument reduces. *)
Example dependent_argument_reduction_keeps_the_old_result_type :
  upper_typing env C.dependent_context
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) C.reduct) C.redex.
Proof.
  eapply upper_typing_step; [exact (utc_left C.dependent_application_argument_conversion)|
    apply ur_app_argument, ur_beta|exact C.dependent_context_valid].
Qed.
Example subject_and_dependent_result_type_reduce_together :
  upper_typed_conversion (Σ := env) C.dependent_context
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) C.redex) C.redex
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) C.reduct) C.reduct.
Proof.
  eapply upper_typed_reduction; [exact (utc_left C.dependent_application_argument_conversion)|
    exact C.dependent_context_valid| |].
  - eapply urs_cons; [apply ur_app_argument, ur_beta|apply urs_refl].
  - eapply urs_cons; [apply ur_beta|apply urs_refl].
Qed.

Example reducing_a_context_preserves_validity : upper_wf_context env reduced_context.
Proof. eapply (upper_context_step_valid (Γ := domain_context)); [apply urc_domain, ur_beta|exact domain_valid]. Qed.
Example reducing_a_context_preserves_a_variable_at_its_old_type :
  upper_typing env reduced_context (tRel 0) alias.
Proof. eapply (upper_typing_reduce_context (Γ := domain_context)); [apply urc_domain, ur_beta|exact domain_valid|exact variable_alias]. Qed.

Local Definition dependent_context := domain_context ,, vass na u3 (tRel 0).
Local Definition reduced_dependent_context := reduced_context ,, vass na u3 (tRel 0).
Local Lemma dependent_valid : upper_wf_context env dependent_context.
Proof.
  constructor; [exact domain_valid|reflexivity|exact variable_sorted].
Qed.
Example context_reduction_beneath_a_dependent_declaration :
  upper_wf_context env reduced_dependent_context.
Proof.
  eapply (upper_context_step_valid (Γ := dependent_context)); [apply urc_prefix, urc_domain, ur_beta|exact dependent_valid].
Qed.
Example retained_dependent_declaration_still_types_its_variable :
  upper_typing env reduced_dependent_context (tRel 0) (tRel 1).
Proof.
  eapply (upper_typing_reduce_context (Γ := dependent_context)); [apply urc_prefix, urc_domain, ur_beta|exact dependent_valid|].
  apply ut_rel. exact (ul_here domain_context na u3 (tRel 0)).
Qed.
End Tests.
