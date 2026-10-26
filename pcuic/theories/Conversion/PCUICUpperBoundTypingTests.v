(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICSigmaCalculus PCUICNormalCumulativity PCUICUpperBoundTyping
  PCUICCumulativeCoreTests.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition u3 := Sort.super u2.
Local Definition na : binder_annot name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition body := tProd na u2 u2 (tRel 0) (tRel 1).
Local Definition ps := Sort.sort_of_product u2 u2.
Local Definition maker := tLambda na u3 (Sort.super ps) (tSort u2) (tSort ps) body.
Local Definition redex := tApp na u3 (Sort.super ps) (tSort u2) (tSort ps) maker (tSort u0).
Local Definition reduct := subst10 (tSort u0) body.

(** Keep the positive regression tied to the exact raw terms in the retired
    core's counterexample, including every stored annotation. *)
Example bound_uses_the_original_counterexample :
  redex = PCUICCumulativeCoreTests.maker_application /\
  reduct = PCUICCumulativeCoreTests.maker_reduct.
Proof. split; reflexivity. Qed.

Section Tests.
Context {cf : checker_flags}.

Local Lemma wf0 : wf_sort env u0.
Proof. apply wf_sort_type0. Qed.
Local Lemma wf1 : wf_sort env u1.
Proof. apply wf_sort_super, wf0. Qed.
Local Lemma wf2 : wf_sort env u2.
Proof. apply wf_sort_super, wf1. Qed.
Local Lemma wfps : wf_sort env ps.
Proof. apply wf_sort_product; exact wf2. Qed.
Local Lemma variable : upper_typing env [vass na u3 (tSort u2)] (tRel 0) (tSort u2).
Proof. apply ut_rel. exact (ul_here [] na u3 (tSort u2)). Qed.

Example bound_argument_promotion Γ : upper_typing env Γ (tSort u0) (tSort u2).
Proof.
  eapply ut_promote; [apply ut_sort; exact wf0| |exact wf2].
  apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Example bound_body_before_substitution :
  upper_typing env [vass na u3 (tSort u2)] body (tSort ps).
Proof.
  apply ut_prod; [reflexivity|exact variable|].
  apply ut_rel. exact (ul_there _ na u2 (tRel 0) _ _ (ul_here [] na u3 (tSort u2))).
Qed.

Example bound_source_context : upper_wf_context env [vass na u3 (tSort u2)].
Proof. constructor; [constructor|reflexivity|apply ut_sort; exact wf2]. Qed.

Example bound_source_application : upper_typing env [] redex (tSort ps).
Proof.
  eapply ut_app; [reflexivity|apply ut_sort; exact wf2|apply ut_sort; exact wfps| |].
  - apply ut_lambda; [reflexivity|apply ut_sort; exact wf2|apply ut_sort; exact wfps|].
    exact bound_body_before_substitution.
  - apply bound_argument_promotion.
Qed.

(** This is the same raw reduct and the same stored levels as the formerly
    rejected product. No annotation rewriting or normalization is used. *)
Example bound_reduct_keeps_annotations : reduct = tProd na u2 u2 (tSort u0) (tSort u0).
Proof. reflexivity. Qed.

Example bound_reduct_accepted : upper_typing env [] reduct (tSort ps).
Proof. exact (upper_typing_beta bound_source_application). Qed.

Example bound_product_substitution : upper_typing env [] reduct (tSort ps).
Proof.
  exact (upper_sorting_substitution1 bound_body_before_substitution
    (bound_argument_promotion [])).
Qed.

Example bound_substituted_context : upper_wf_context env [vass na ps reduct].
Proof.
  eapply upper_context_extension_substitution; [constructor|apply bound_argument_promotion|reflexivity|].
  exact bound_body_before_substitution.
Qed.

Example bound_reduct_as_another_domain :
  upper_typing env [] (tProd na ps u2 reduct (tSort u0))
    (tSort (Sort.sort_of_product ps u2)).
Proof. apply ut_prod; [reflexivity|exact bound_reduct_accepted|apply bound_argument_promotion]. Qed.

(** Repeating product formation must not fall back to old exact typing. *)
Local Definition nested_body := tProd na ps u2 body (tRel 1).
Local Lemma nested_body_sorted : upper_typing env [vass na u3 (tSort u2)] nested_body
  (tSort (Sort.sort_of_product ps u2)).
Proof.
  apply ut_prod; [reflexivity|exact bound_body_before_substitution|].
  apply ut_rel. exact (ul_there _ na ps body _ _ (ul_here [] na u3 (tSort u2))).
Qed.

Example bound_nested_product_substitution :
  upper_typing env [] (subst10 (tSort u0) nested_body)
    (tSort (Sort.sort_of_product ps u2)).
Proof. exact (upper_sorting_substitution1 nested_body_sorted (bound_argument_promotion [])). Qed.

Example bound_rejects_lowering_the_argument Γ :
  ~ upper_typing env Γ (tSort u0) (tSort u0).
Proof.
  intro typed. destruct (upper_sort_bound typed) as [r [same ordered]].
  inversion same; subst. apply normal_sort_leqb_spec in ordered.
  vm_compute in ordered. discriminate.
Qed.

Example bound_rejects_too_small_product_annotation T :
  ~ upper_typing env [] (tProd na u0 u2 (tSort u0) (tSort u0)) T.
Proof. intro typed. exact (bound_rejects_lowering_the_argument [] (upper_product_domain typed)). Qed.

Example bound_application_result_is_sorted :
  exists s, upper_typing env [] (tSort ps) (tSort s).
Proof. apply (upper_typing_validity bound_source_application). constructor. Qed.

Example bound_variable_in_substituted_context :
  upper_typing env [vass na ps reduct] (tRel 0) reduct.[↑].
Proof. apply ut_rel. constructor. Qed.

Example bound_variable_type_is_sorted :
  exists s, upper_typing env [vass na ps reduct] reduct.[↑] (tSort s).
Proof. exact (upper_typing_validity bound_variable_in_substituted_context bound_substituted_context). Qed.

Example bound_weakened_reduct :
  upper_typing env [vass na ps reduct] reduct.[↑] (tSort ps).
Proof. exact (upper_typing_weaken na ps reduct bound_reduct_accepted). Qed.
End Tests.
