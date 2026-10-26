(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICSigmaCalculus
  PCUICNormalForms PCUICNormalCumulativity PCUICUpperBoundEquality
  PCUICUpperBoundModel PCUICUpperBoundInjectivity PCUICUpperBoundSubtyping
  PCUICUpperBoundTyping PCUICUpperBoundComparison PCUICUpperBoundContext
  PCUICUpperBoundNarrowing PCUICUpperBoundReduction PCUICUpperBoundInjectivityTests.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".
Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition u3 := Sort.super u2.
Local Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition narrow := tProd na u2 u2 (tSort u1) (tSort u1).
Local Definition wide := tProd na u2 u3 (tSort u1) (tSort u2).
Local Definition narrow_sort := Sort.sort_of_product u2 u2.
Local Definition wide_sort := Sort.sort_of_product u2 u3.
Local Definition identity := tLambda na u2 u2 (tSort u1) (tSort u1) (tRel 0).
Local Definition promoted_app := tApp na u2 u3 (tSort u1) (tSort u2) identity (tSort u0).
Local Definition consumer_body := tApp na u2 u3 (tSort u1) (tSort u2) (tRel 0) (tSort u0).
Local Definition consumer := tLambda na wide_sort u3 wide (tSort u2) consumer_body.
Local Definition higher_app := tApp na wide_sort u3 wide (tSort u2) consumer identity.

Example function_codomains_promote : upper_subtyping_shortcut env narrow wide = true.
Proof. vm_compute. reflexivity. Qed.
Example function_promotion_is_not_conversion : ~ upper_conversion env narrow wide.
Proof.
  intro equal. destruct (upper_conversion_product_injectivity
    (A := tSort u1) (B := tSort u1) (A' := tSort u1) (B' := tSort u2)
    ltac:(repeat constructor) ltac:(repeat constructor) equal) as [_ [_ cod]].
  apply upper_conversion_sort_injectivity, normal_sort_eqb_spec in cod. vm_compute in cod. discriminate.
Qed.
Example reverse_function_promotion_is_impossible : ~ upper_subtype env wide narrow.
Proof.
  intro ordered. destruct (um_subtype_products env ordered) as [_ [_ cod]].
  apply (um_subtype_sorts env), normal_sort_leqb_spec in cod. vm_compute in cod. discriminate.
Qed.
Example product_domains_remain_invariant :
  ~ upper_subtype env (tProd na u1 u2 (tSort u0) (tSort u1)) narrow.
Proof.
  intro ordered. destruct (um_subtype_products env ordered) as [_ [dom _]].
  apply um_join_sorts, normal_sort_eqb_spec in dom. vm_compute in dom. discriminate.
Qed.
Example function_relevance_remains_invariant :
  ~ upper_subtype env narrow (tProd (mkBindAnn nAnon Irrelevant) u2 u3 (tSort u1) (tSort u2)).
Proof. intro ordered. destruct (um_subtype_products env ordered) as [same _]. discriminate. Qed.
Example nested_dependent_codomains_promote : upper_subtyping_shortcut env
  (tProd na u3 u2 (tSort u2) (tProd na u2 u1 (tRel 0) (tSort u0)))
  (tProd na u3 u3 (tSort u2) (tProd na u2 u2 (tRel 0) (tSort u1))) = true.
Proof. vm_compute. reflexivity. Qed.
Example subtyping_shortcut_can_miss_beta :
  upper_subtyping_shortcut env PCUICUpperBoundInjectivityTests.alias (tSort u2) = false /\
  upper_subtype env PCUICUpperBoundInjectivityTests.alias (tSort u2).
Proof.
  split; [vm_compute; reflexivity|].
  eapply upper_subtype_trans.
  - apply upper_subtype_conversion, uc_beta.
  - apply upper_subtype_sort, normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Section TypingTests.
Context {cf : checker_flags}.
Local Lemma wf0 : wf_sort env u0. Proof. apply wf_sort_type0. Qed.
Local Lemma wf1 : wf_sort env u1. Proof. apply wf_sort_super, wf0. Qed.
Local Lemma wf2 : wf_sort env u2. Proof. apply wf_sort_super, wf1. Qed.
Local Lemma wf3 : wf_sort env u3. Proof. apply wf_sort_super, wf2. Qed.
Local Lemma narrow_sorted Γ : upper_typing env Γ narrow (tSort narrow_sort).
Proof. apply ut_prod; [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf1]. Qed.
Local Lemma wide_sorted Γ : upper_typing env Γ wide (tSort wide_sort).
Proof. apply ut_prod; [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf2]. Qed.
Local Lemma identity_typed Γ : upper_typing env Γ identity narrow.
Proof.
  apply ut_lambda; [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf1|].
  apply ut_rel. exact (ul_here Γ na u2 (tSort u1)).
Qed.
Example function_subtyping_is_a_typing_rule Γ : upper_typing env Γ identity wide.
Proof.
  eapply upper_subtyping_shortcut_typing; [exact (identity_typed Γ)|exact (wide_sorted Γ)|].
  exact function_codomains_promote.
Qed.
Example application_uses_promoted_function Γ : upper_typing env Γ promoted_app (tSort u2).
Proof.
  eapply ut_app with (B := tSort u2); [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf2|
    apply function_subtyping_is_a_typing_rule|apply ut_sort; exact wf0].
Qed.
Example beta_preserves_strict_function_promotion : upper_typing env [] (tSort u0) (tSort u2).
Proof. exact (upper_typing_beta (application_uses_promoted_function [])). Qed.

Local Lemma consumer_typed : upper_typing env [] consumer (tProd na wide_sort u3 wide (tSort u2)).
Proof.
  apply ut_lambda; [reflexivity|apply wide_sorted|apply ut_sort; exact wf2|].
  eapply ut_app with (B := tSort u2); [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf2| |apply ut_sort; exact wf0].
  apply ut_rel. exact (ul_here [] na wide_sort wide).
Qed.
Example higher_order_argument_uses_function_subtyping : upper_typing env [] higher_app (tSort u2).
Proof.
  eapply ut_app with (B := tSort u2); [reflexivity|apply wide_sorted|apply ut_sort; exact wf2|
    exact consumer_typed|apply function_subtyping_is_a_typing_rule].
Qed.
Example higher_order_subtyping_beta_steps : upper_steps higher_app (tSort u0).
Proof.
  eapply urs_cons; [apply ur_beta|].
  change (upper_steps promoted_app (tSort u0)).
  eapply urs_cons; [apply ur_beta|constructor].
Qed.
Example higher_order_beta_preserves_assigned_type : upper_typing env [] (tSort u0) (tSort u2).
Proof.
  eapply upper_typing_steps; [exact higher_order_argument_uses_function_subtyping|
    exact higher_order_subtyping_beta_steps|constructor].
Qed.
Example substituted_promoted_function_still_types_application :
  upper_typing env [] (subst10 identity consumer_body) (tSort u2).
Proof.
  eapply (upper_typing_substitution1 (na := na) (s := wide_sort) (A := wide)
    (B := tSort u2) (t := consumer_body) (u := identity)).
  - eapply ut_app with (B := tSort u2); [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf2| |apply ut_sort; exact wf0].
    apply ut_rel. exact (ul_here [] na wide_sort wide).
  - apply function_subtyping_is_a_typing_rule.
Qed.

Local Definition wide_context := [vass na u2 (tSort u1)].
Local Definition narrow_context := [vass na u1 (tSort u0)].
Local Lemma strict_context_narrowing : upper_context_narrowing (Σ := env) wide_context narrow_context.
Proof.
  constructor; [constructor|reflexivity|reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf0|reflexivity|].
  apply upper_subtype_sort, normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
Example narrower_variable_retains_old_type : upper_typing env narrow_context (tRel 0) (tSort u1).
Proof.
  eapply upper_typing_narrowing; [exact strict_context_narrowing|].
  apply ut_rel. exact (ul_here [] na u2 (tSort u1)).
Qed.
Example context_narrowing_is_not_symmetric :
  ~ upper_context_narrowing (Σ := env) narrow_context wide_context.
Proof.
  intro backwards. inversion backwards; subst.
  match goal with ordered : upper_subtype _ _ _ |- _ =>
    apply upper_subtype_sort_inv, normal_sort_leqb_spec in ordered;
    vm_compute in ordered; discriminate end.
Qed.
Example narrowing_beneath_dependent_declaration : upper_context_narrowing (Σ := env)
  (wide_context ,, vass na u1 (tRel 0)) (narrow_context ,, vass na u1 (tRel 0)).
Proof.
  constructor; [exact strict_context_narrowing|reflexivity|reflexivity| |exact narrower_variable_retains_old_type|reflexivity|apply upper_subtype_refl].
  apply ut_rel. exact (ul_here [] na u2 (tSort u1)).
Qed.
Example dependent_variable_keeps_type_after_narrowing :
  upper_typing env (narrow_context ,, vass na u1 (tRel 0)) (tRel 0) (tRel 1).
Proof.
  eapply upper_typing_narrowing; [exact narrowing_beneath_dependent_declaration|].
  apply ut_rel. exact (ul_here wide_context na u1 (tRel 0)).
Qed.
Example function_context_narrows : upper_context_narrowing (Σ := env)
  [vass na wide_sort wide] [vass na narrow_sort narrow].
Proof.
  constructor; [constructor|reflexivity|reflexivity|apply wide_sorted|apply narrow_sorted|reflexivity|].
  apply upper_subtyping_shortcut_sound. exact function_codomains_promote.
Qed.
Example application_survives_function_context_narrowing :
  upper_typing env [vass na narrow_sort narrow] consumer_body (tSort u2).
Proof.
  eapply upper_typing_narrowing; [exact function_context_narrows|].
  eapply ut_app with (B := tSort u2); [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf2| |apply ut_sort; exact wf0].
  apply ut_rel. exact (ul_here [] na wide_sort wide).
Qed.
End TypingTests.
