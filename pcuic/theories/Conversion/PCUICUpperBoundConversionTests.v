(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICSigmaCalculus PCUICNormalForms PCUICNormalCumulativity PCUICUpperBoundTyping
  PCUICUpperBoundTypingTests PCUICUpperBoundConversion PCUICUpperBoundComparison.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition u3 := Sort.super u2.
Local Definition na : binder_annot name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition ps := Sort.sort_of_product u2 u2.
Local Definition redex := PCUICUpperBoundTypingTests.redex.
Local Definition reduct := PCUICUpperBoundTypingTests.reduct.
Local Definition small_product := tProd na u1 u1 (tSort u0) (tSort u0).

Section Tests.
Context {cf : checker_flags}.
Local Lemma wf0 : wf_sort env u0.
Proof. apply wf_sort_type0. Qed.
Local Lemma wf2 : wf_sort env u2.
Proof. apply wf_sort_super, wf_sort_super, wf0. Qed.
Local Lemma wfps : wf_sort env ps.
Proof. apply wf_sort_product; exact wf2. Qed.
Local Lemma small_sorted Γ : upper_typing env Γ small_product
  (tSort (Sort.sort_of_product u1 u1)).
Proof. apply ut_prod; [reflexivity|apply ut_sort; exact wf0|apply ut_sort; exact wf0]. Qed.

Example conversion_ignores_bounds_on_typed_products :
  upper_type_conversion (Σ := env) [] small_product reduct.
Proof.
  split; [eexists; exact (small_sorted [])|]. split.
  - eexists. exact bound_reduct_accepted.
  - apply uc_prod; [reflexivity|apply uc_refl|apply uc_refl].
Qed.

Example converted_product_bounds_really_differ : small_product <> reduct.
Proof. vm_compute. discriminate. Qed.

(** An actual sort promotion is not equality of the sorts. This tests the
    premise of uc_sort, not a decision procedure for upper_conversion. *)
Example universe_promotion_is_not_the_conversion_sort_rule : ~ eq_sort env u1 u2.
Proof. intro equal. apply normal_sort_eqb_spec in equal. vm_compute in equal. discriminate. Qed.

Example product_conversion_at_a_common_bound :
  upper_typed_conversion (Σ := env) [] small_product (tSort ps) reduct (tSort ps).
Proof.
  eapply upper_type_conversion_common_bound.
  - exact (small_sorted []).
  - exact bound_reduct_accepted.
  - apply uc_prod; [reflexivity|apply uc_refl|apply uc_refl].
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
  - reflexivity.
  - exact wfps.
Qed.

Example beta_conversion_of_the_repaired_counterexample :
  upper_typed_conversion (Σ := env) [] redex (tSort ps) reduct (tSort ps).
Proof. exact (upper_typed_beta bound_source_application). Qed.

Example type_alias_conversion : upper_type_conversion (Σ := env) [] redex reduct.
Proof.
  split; [exists ps; exact bound_source_application|].
  split; [exists ps; exact bound_reduct_accepted|apply uc_beta].
Qed.

Example conversion_inside_a_product_domain :
  upper_type_conversion (Σ := env) [] (tProd na ps u1 redex (tSort u0))
    (tProd na ps u1 reduct (tSort u0)).
Proof.
  split.
  - eexists. apply ut_prod; [reflexivity|exact bound_source_application|apply ut_sort; exact wf0].
  - split.
    + eexists. apply ut_prod; [reflexivity|exact bound_reduct_accepted|apply ut_sort; exact wf0].
    + apply uc_prod; [reflexivity|apply uc_beta|apply uc_refl].
Qed.

Local Definition source_context := [vass na (Sort.super ps) (tSort ps)].
Local Definition variable_product := tProd na ps ps (tRel 0) (tRel 1).
Local Lemma source_valid : upper_wf_context env source_context.
Proof. constructor; [constructor|reflexivity|apply ut_sort; exact wfps]. Qed.
Local Lemma variable_product_sorted : upper_typing env source_context variable_product
  (tSort (Sort.sort_of_product ps ps)).
Proof.
  apply ut_prod; [reflexivity| |].
  - apply ut_rel. exact (ul_here [] na (Sort.super ps) (tSort ps)).
  - apply ut_rel. exact (ul_there _ na ps (tRel 0) _ _ (ul_here [] na (Sort.super ps) (tSort ps))).
Qed.

Example conversion_of_two_dependent_instantiations :
  upper_typed_conversion (Σ := env) [] (subst10 redex variable_product)
    (tSort (Sort.sort_of_product ps ps)) (subst10 reduct variable_product)
    (tSort (Sort.sort_of_product ps ps)).
Proof.
  unfold subst10. sigma.
  eapply (upper_typed_conversion_substitution_pair
    (Γ := source_context) (t := variable_product) (u := variable_product)
    (A := tSort (Sort.sort_of_product ps ps)) (B := tSort (Sort.sort_of_product ps ps))
    (σ := redex ⋅ ids) (τ := reduct ⋅ ids)).
  - exact source_valid.
  - apply upper_typed_conversion_refl. exact variable_product_sorted.
  - apply upper_substitution_single. exact bound_source_application.
  - apply upper_substitution_single. exact bound_reduct_accepted.
  - apply upper_pointwise_single, uc_beta.
Qed.

(** f : forall X : Type2, X; changing its argument changes its result type. *)
Local Definition function_type := tProd na u3 u2 (tSort u2) (tRel 0).
Local Definition fs := Sort.sort_of_product u3 u2.
Local Definition dependent_context := [vass na fs function_type].
Local Lemma dependent_context_valid : upper_wf_context env dependent_context.
Proof.
  constructor; [constructor|reflexivity|].
  apply ut_prod; [reflexivity|apply ut_sort; exact wf2|].
  apply ut_rel. exact (ul_here [] na u3 (tSort u2)).
Qed.
Local Lemma redex_argument : upper_typing env dependent_context redex (tSort u2).
Proof.
  eapply ut_promote; [| |exact wf2].
  - exact (upper_typing_weaken na fs function_type bound_source_application).
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
Local Lemma reduct_argument : upper_typing env dependent_context reduct (tSort u2).
Proof.
  eapply ut_promote; [| |exact wf2].
  - exact (upper_typing_weaken na fs function_type bound_reduct_accepted).
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Example dependent_application_argument_conversion :
  upper_typed_conversion (Σ := env) dependent_context
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) redex) redex
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) reduct) reduct.
Proof.
  change (upper_typed_conversion (Σ := env) dependent_context
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) redex) (subst10 redex (tRel 0))
    (tApp na u3 u2 (tSort u2) (tRel 0) (tRel 0) reduct) (subst10 reduct (tRel 0))).
  apply upper_application_argument_conversion.
  - reflexivity.
  - apply ut_sort. exact wf2.
  - apply ut_rel. exact (ul_here dependent_context na u3 (tSort u2)).
  - apply ut_rel. exact (ul_here [] na fs function_type).
  - exact redex_argument.
  - exact reduct_argument.
  - apply uc_beta.
Qed.

Example dependent_result_types_really_differ : redex <> reduct.
Proof. discriminate. Qed.

Example dependent_application_left_type_is_sorted :
  exists s, upper_typing env dependent_context redex (tSort s).
Proof.
  exact (upper_typing_validity (utc_left dependent_application_argument_conversion)
    dependent_context_valid).
Qed.

Example conversion_survives_cumulative_argument_substitution :
  upper_type_conversion (Σ := env) [] (subst10 (tSort u0) variable_product)
    (subst10 (tSort u0) variable_product).
Proof.
  unfold subst10. sigma.
  eapply upper_type_conversion_substitution.
  - eapply upper_type_conversion_refl. exact variable_product_sorted.
  - apply upper_substitution_single.
    eapply ut_promote; [apply ut_sort; exact wf0| |exact wfps].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
(** The structural shortcut accepts the new annotation policy but deliberately
    leaves beta conversion to the future reducing checker. *)
Example shortcut_ignores_checked_product_bounds :
  upper_conversion_shortcut env small_product reduct = true.
Proof. vm_compute. reflexivity. Qed.

Example shortcut_distinguishes_actual_universes :
  upper_conversion_shortcut env (tSort u1) (tSort u2) = false.
Proof. vm_compute. reflexivity. Qed.

Example shortcut_beta_miss_is_not_rejection :
  upper_conversion_shortcut env redex reduct = false /\ upper_conversion env redex reduct.
Proof. split; [vm_compute; reflexivity|apply uc_beta]. Qed.

Example shortcut_still_compares_relevance :
  upper_conversion_shortcut env small_product
    (tProd {| binder_name := nAnon; binder_relevance := Irrelevant |}
      u1 u1 (tSort u0) (tSort u0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example shortcut_certifies_type_conversion : upper_type_conversion (Σ := env) [] small_product reduct.
Proof.
  eapply upper_conversion_shortcut_type_sound.
  - exact (small_sorted []).
  - exact bound_reduct_accepted.
  - exact shortcut_ignores_checked_product_bounds.
Qed.

Example shortcut_does_not_validate_bounds T :
  upper_conversion_shortcut env (tProd na u0 u2 (tSort u0) (tSort u0)) reduct = true /\
  ~ upper_typing env [] (tProd na u0 u2 (tSort u0) (tSort u0)) T.
Proof. split; [vm_compute; reflexivity|exact (bound_rejects_too_small_product_annotation T)]. Qed.
End Tests.
