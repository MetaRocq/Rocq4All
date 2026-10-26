(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICSigmaCalculus PCUICNormalForms PCUICNormalCumulativity
  PCUICUpperBoundEquality PCUICUpperBoundModel PCUICUpperBoundInjectivity
  PCUICUpperBoundTyping PCUICUpperBoundConversion.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".
Local Definition env : global_env_ext := empty_ext empty_global_env.
Local Definition u0 := Sort.type0.
Local Definition u1 := Sort.super u0.
Local Definition u2 := Sort.super u1.
Local Definition u3 := Sort.super u2.
Local Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition ni : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

(** Unlike checking the premise of uc_sort alone, these exclude every
    derivation, including arbitrary symmetry, beta, and transitivity steps. *)
Example distinct_universes_never_convert : ~ upper_conversion env (tSort u0) (tSort u1).
Proof.
  intro equal. apply upper_conversion_sort_injectivity, normal_sort_eqb_spec in equal.
  vm_compute in equal. discriminate.
Qed.
Example sort_never_converts_to_product :
  ~ upper_conversion env (tSort u1) (tProd na u1 u1 (tSort u0) (tSort u0)).
Proof. apply upper_conversion_sort_product. Qed.
Example product_never_converts_to_sort :
  ~ upper_conversion env (tProd na u1 u1 (tSort u0) (tSort u0)) (tSort u1).
Proof. apply upper_conversion_product_sort. Qed.
Example distinct_product_domains_never_convert :
  ~ upper_conversion env (tProd na u1 u1 (tSort u0) (tSort u0))
    (tProd na u2 u1 (tSort u1) (tSort u0)).
Proof.
  intro equal. destruct (upper_conversion_product_injectivity
    (A := tSort u0) (B := tSort u0) (A' := tSort u1) (B' := tSort u0)
    ltac:(repeat constructor) ltac:(repeat constructor) equal) as [_ [domain _]].
  exact (distinct_universes_never_convert domain).
Qed.
Example distinct_product_codomains_never_convert :
  ~ upper_conversion env (tProd na u1 u1 (tSort u0) (tSort u0))
    (tProd na u1 u2 (tSort u0) (tSort u1)).
Proof.
  intro equal. destruct (upper_conversion_product_injectivity
    (A := tSort u0) (B := tSort u0) (A' := tSort u0) (B' := tSort u1)
    ltac:(repeat constructor) ltac:(repeat constructor) equal) as [_ [_ codomain]].
  exact (distinct_universes_never_convert codomain).
Qed.
Example distinct_binder_relevance_never_converts :
  ~ upper_conversion env (tProd na u1 u1 (tSort u0) (tSort u0))
    (tProd ni u1 u1 (tSort u0) (tSort u0)).
Proof.
  intro equal. destruct (um_join_products (upper_conversion_model equal)) as [relevance _].
  discriminate.
Qed.

(** An identity at Type1 and a beta alias for Type1. The application below
    annotates its domain and codomain with this alias, not the lambda's own
    Sort nodes, and uses larger universe bounds on top of that. *)
Local Definition identity := tLambda na u2 u2 (tSort u1) (tSort u1) (tRel 0).
Local Definition alias := tApp na u3 u3 (tSort u2) (tSort u2)
  (tLambda na u3 u3 (tSort u2) (tSort u2) (tRel 0)) (tSort u1).
Local Definition alias_product := tProd na u3 u3 alias alias.
Local Definition converted_application := tApp na u3 u3 alias alias identity (tSort u0).

Example alias_is_not_its_sort_syntactically : alias <> tSort u1.
Proof. discriminate. Qed.
Example alias_conversion : upper_conversion env alias (tSort u1).
Proof. apply uc_beta. Qed.
Example different_annotation_products_are_convertible :
  upper_conversion env (tProd na u2 u2 (tSort u1) (tSort u1)) alias_product.
Proof. apply uc_prod; [reflexivity|apply uc_sym, alias_conversion|apply uc_sym, alias_conversion]. Qed.

Section Typing.
Context {cf : checker_flags}.
Local Lemma wf0 : wf_sort env u0.
Proof. apply wf_sort_type0. Qed.
Local Lemma wf1 : wf_sort env u1.
Proof. apply wf_sort_super, wf0. Qed.
Local Lemma wf2 : wf_sort env u2.
Proof. apply wf_sort_super, wf1. Qed.
Local Lemma wf3 : wf_sort env u3.
Proof. apply wf_sort_super, wf2. Qed.
Local Lemma identity_typed Γ : upper_typing env Γ identity (tProd na u2 u2 (tSort u1) (tSort u1)).
Proof.
  apply ut_lambda; [reflexivity|apply ut_sort; exact wf1|apply ut_sort; exact wf1|].
  apply ut_rel. exact (ul_here Γ na u2 (tSort u1)).
Qed.
Local Lemma alias_sorted Γ : upper_typing env Γ alias (tSort u2).
Proof.
  eapply ut_app; [reflexivity|apply ut_sort; exact wf2|apply ut_sort; exact wf2| |apply ut_sort; exact wf1].
  apply ut_lambda; [reflexivity|apply ut_sort; exact wf2|apply ut_sort; exact wf2|].
  apply ut_rel. exact (ul_here Γ na u3 (tSort u2)).
Qed.
Local Lemma alias_sorted_high Γ : upper_typing env Γ alias (tSort u3).
Proof.
  eapply ut_promote; [apply alias_sorted| |exact wf3].
  apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
Local Lemma alias_product_sorted Γ : upper_typing env Γ alias_product (tSort (Sort.sort_of_product u3 u3)).
Proof. apply ut_prod; [reflexivity|apply alias_sorted_high|apply alias_sorted_high]. Qed.

Example function_checked_at_a_converted_product Γ : upper_typing env Γ identity alias_product.
Proof.
  eapply ut_convert; [exact (identity_typed Γ)|exact (alias_product_sorted Γ)|].
  exact different_annotation_products_are_convertible.
Qed.
Example sort_checked_at_a_beta_alias Γ : upper_typing env Γ (tSort u0) alias.
Proof.
  eapply ut_convert; [apply ut_sort; exact wf0|exact (alias_sorted Γ)|].
  apply uc_sym. exact alias_conversion.
Qed.
Example beta_application_with_different_annotations Γ : upper_typing env Γ converted_application alias.
Proof.
  eapply ut_app; [reflexivity|apply alias_sorted_high|apply alias_sorted_high| |].
  - exact (function_checked_at_a_converted_product Γ).
  - exact (sort_checked_at_a_beta_alias Γ).
Qed.
Example beta_preserves_the_converted_result_type Γ : upper_typing env Γ (tSort u0) alias.
Proof. exact (upper_typing_beta (beta_application_with_different_annotations Γ)). Qed.
Example converted_application_result_is_sorted : exists s, upper_typing env [] alias (tSort s).
Proof. eapply upper_typing_validity; [exact (beta_application_with_different_annotations [])|constructor]. Qed.
Example substitution_preserves_conversion_in_the_body : upper_typing env [] (tSort u0) alias.
Proof.
  assert (body : upper_typing env [vass na u2 (tSort u1)] (tRel 0) alias).
  { eapply ut_convert.
    - apply ut_rel. exact (ul_here [] na u2 (tSort u1)).
    - apply alias_sorted.
    - apply uc_sym. exact alias_conversion. }
  exact (upper_typing_substitution1 body (ut_sort env [] u0 wf0)).
Qed.
Example conversion_cannot_hide_universe_lowering Γ : ~ upper_typing env Γ (tSort u0) (tSort u0).
Proof.
  intro typed. pose proof (upper_sort_bound_sort typed) as bound.
  apply normal_sort_leqb_spec in bound. vm_compute in bound. discriminate.
Qed.
Example conversion_cannot_assign_a_product_type_to_a_sort Γ :
  ~ upper_typing env Γ (tSort u0) alias_product.
Proof.
  intro typed. destruct (upper_sort_bound typed) as [s [equal _]].
  exact (upper_conversion_product_sort equal).
Qed.
End Typing.
