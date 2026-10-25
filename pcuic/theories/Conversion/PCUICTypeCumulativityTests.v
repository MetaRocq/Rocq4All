(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalCumulativity PCUICTypeCumulativity PCUICTypeCumulativityTransport
  PCUICNormalForms PCUICNormalRenaming PCUICNormalSound PCUICCumulativitySpec
  PCUICComputationalNormalSound.
Import TypingCertificates.
Set Default Goal Selector "!".

Local Definition test_env : global_env_ext := empty_ext empty_global_env.
Local Definition type0 := Sort.type0.
Local Definition type1 := Sort.super type0.
Local Definition type2 := Sort.super type1.
Local Definition binder : binder_annot name := {| binder_name := nAnon; binder_relevance := Relevant |}.

Section Examples.
Context {cf : checker_flags} {gc : GuardChecker}.

Local Lemma sorted0 : wf_sort test_env type0.
Proof. apply wf_sort_type0. Qed.
Local Lemma sorted1 : wf_sort test_env type1.
Proof. apply wf_sort_super, sorted0. Qed.
Local Lemma sorted2 : wf_sort test_env type2.
Proof. apply wf_sort_super, sorted1. Qed.

Example typed_universe_promotion :
  type_cumul test_env [] (tSort type0) (tSort type1).
Proof.
  apply type_cumul_sort; [constructor|exact sorted0|exact sorted1|].
  apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

(** The term Type0 has exact type Type1 and checks against Type2. *)
Example outer_check_promotes_the_inferred_type :
  cumulative_check test_env [] (tSort type0) (tSort type2).
Proof.
  exists (tSort type1). split.
  - constructor. apply type_Sort; [constructor|exact sorted0].
  - apply type_cumul_sort; [constructor|exact sorted1|exact sorted2|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Context {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (wfΣ : wf test_env) (normalizes : DeepNormalizationIn test_env)
  (injective : Property1 test_env) (heads : DeclarativeComparisonInjectivity test_env).

Example typed_reverse_promotion_rejected :
  ~ type_cumul test_env [] (tSort type1) (tSort type0).
Proof.
  apply (proj1 (type_cumul_reject wfΣ normalizes injective
    (type_sort_certificate localenv_nil sorted1)
    (type_sort_certificate localenv_nil sorted0))).
  vm_compute. reflexivity.
Qed.

(** Type1 has exact type Type2, so it cannot check against Type1. *)
Example outer_check_rejects_a_smaller_expected_type :
  ~ cumulative_check test_env [] (tSort type1) (tSort type1).
Proof.
  apply (proj1 (cumulative_check_reject wfΣ normalizes injective heads
    (type_Sort test_env [] type1 localenv_nil sorted1)
    (type_sort_certificate localenv_nil sorted2)
    (type_sort_certificate localenv_nil sorted1))).
  vm_compute. reflexivity.
Qed.

Example typed_product_codomain_promotion :
  type_cumul test_env []
    (tProd binder type1 type1 (tSort type0) (tSort type0))
    (tProd binder type1 type2 (tSort type0) (tSort type1)).
Proof.
  assert (domain : lift_typing typing test_env [] (j_vass_s binder (tSort type0) type1)).
  { split; [exact tt|]. exists type1. split.
    - apply type_Sort; [constructor|exact sorted0].
    - split; reflexivity. }
  assert (local : wf_local test_env ([] ,, vass binder type1 (tSort type0))).
  { constructor; [constructor|exact domain]. }
  eapply type_cumul_prod; [exact wfΣ|exact normalizes|exact injective|exact domain| | | |].
  - apply type_Sort; [exact local|exact sorted0].
  - apply type_Sort; [exact local|exact sorted1].
  - apply normal_sort_leqb_spec. vm_compute. reflexivity.
  - apply type_cumul_sort; [exact local|exact sorted0|exact sorted1|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.
(** A domain with actual computation, not merely a changed binder name. *)
Local Definition alias0 :=
  tLetIn binder type2 (tSort type0) (tSort type1) (tRel 0) (tSort type1).

Local Lemma alias0_typing : typing test_env [] alias0 (tSort type1).
Proof.
  assert (decl : lift_typing typing test_env []
    (Judge (Some (tSort type0)) (tSort type1) (Some type2) (Some Relevant))).
  { split.
    - apply type_Sort; [constructor|exact sorted0].
    - exists type2. split.
      + apply type_Sort; [constructor|exact sorted1].
      + split; reflexivity. }
  assert (local : wf_local test_env ([] ,, vdef binder type2 (tSort type0) (tSort type1))).
  { constructor; [constructor|exact decl]. }
  unfold alias0. eapply type_LetIn.
  - exact decl.
  - apply type_Sort; [exact local|exact sorted1].
  - change (typing test_env ([] ,, vdef binder type2 (tSort type0) (tSort type1))
      (tRel 0) (lift0 1 (tSort type1))).
    exact (type_Rel test_env _ 0 (vdef binder type2 (tSort type0) (tSort type1)) local eq_refl).
Qed.

Local Lemma alias0_conversion :
  cumulSpec0 typing test_env [] Conv (tSort type0) alias0 (tSort type1).
Proof.
  apply cumul_Sym.
  exact (ComputationalSoundness.let_step_comparison_sound wfΣ alias0_typing).
Qed.

Local Lemma plain_domain : lift_typing typing test_env [] (j_vass_s binder (tSort type0) type1).
Proof.
  split; [exact tt|]. exists type1. split.
  - apply type_Sort; [constructor|exact sorted0].
  - split; reflexivity.
Qed.

Local Lemma alias_domain : lift_typing typing test_env [] (j_vass_s binder alias0 type1).
Proof.
  split; [exact tt|]. exists type1. split; [exact alias0_typing|split; reflexivity].
Qed.

Local Definition plain_context := [vass binder type1 (tSort type0)].
Local Definition alias_context := [vass binder type1 alias0].
Local Lemma plain_local : wf_local test_env plain_context.
Proof. constructor; [constructor|exact plain_domain]. Qed.
Local Lemma alias_local : wf_local test_env alias_context.
Proof. constructor; [constructor|exact alias_domain]. Qed.
Local Lemma alias_bridge : normal_ctx_bridge test_env plain_context alias_context.
Proof.
  eapply normal_ctx_bridge_vass.
  - exact wfΣ.
  - apply normal_ctx_bridge_refl. constructor.
  - exact plain_local.
  - exact alias_local.
  - reflexivity.
  - exact alias0_conversion.
  - apply normal_sort_eqb_refl.
Qed.

Example typed_product_promotion_under_converted_domains :
  type_cumul test_env []
    (tProd binder type1 type1 (tSort type0) (tSort type0))
    (tProd binder type1 type2 alias0 (tSort type1)).
Proof.
  eapply type_cumul_prod_congr.
  - exact wfΣ.
  - exact normalizes.
  - exact injective.
  - exact heads.
  - exact plain_domain.
  - exact alias_domain.
  - apply type_Sort; [exact plain_local|exact sorted0].
  - apply type_Sort; [exact alias_local|exact sorted1].
  - reflexivity.
  - exact alias0_conversion.
  - apply type_cumul_sort; [exact plain_local|exact sorted0|exact sorted1|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Example context_conversion_preserves_promoted_variable_check :
  cumulative_check test_env alias_context (tRel 0) (tSort type1).
Proof.
  apply (proj1 (cumulative_check_context_iff wfΣ normalizes injective heads alias_bridge alias_local)).
  exists (tSort type0). split.
  - constructor. change (typing test_env plain_context (tRel 0) (lift0 1 (tSort type0))).
    exact (type_Rel test_env _ 0 (vass binder type1 (tSort type0)) plain_local eq_refl).
  - apply type_cumul_sort; [exact plain_local|exact sorted0|exact sorted1|].
    apply normal_sort_leqb_spec. vm_compute. reflexivity.
Qed.

Example context_conversion_preserves_check_rejection :
  ~ cumulative_check test_env alias_context (tSort type1) (tSort type1).
Proof.
  intro checked.
  apply (proj2 (cumulative_check_context_iff wfΣ normalizes injective heads alias_bridge alias_local)) in checked.
  apply (proj1 (cumulative_check_reject wfΣ normalizes injective heads
    (type_Sort test_env plain_context type1 plain_local sorted1)
    (type_sort_certificate plain_local sorted2)
    (type_sort_certificate plain_local sorted1))) in checked.
  - exact checked.
  - vm_compute. reflexivity.
Qed.
End Examples.

Example variable_inequality_before_renaming :
  normal_form_leqb UnivConstraintSet.empty (nfRel 0) (nfRel 1) = false.
Proof. reflexivity. Qed.

(** The injectivity condition on rejection preservation cannot be omitted. *)
Example collapsing_variables_changes_rejection :
  normal_form_leqb UnivConstraintSet.empty
    (rename_nf (fun _ => 0) (nfRel 0)) (rename_nf (fun _ => 0) (nfRel 1)) = true.
Proof. reflexivity. Qed.

Example weakening_preserves_variable_rejection :
  normal_form_leqb UnivConstraintSet.empty
    (rename_nf S (nfRel 0)) (rename_nf S (nfRel 1)) = false.
Proof. reflexivity. Qed.
