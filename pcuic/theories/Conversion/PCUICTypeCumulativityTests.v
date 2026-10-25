(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalCumulativity PCUICTypeCumulativity.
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
End Examples.
