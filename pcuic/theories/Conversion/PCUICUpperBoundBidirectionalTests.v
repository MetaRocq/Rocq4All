(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICNormalCumulativity PCUICUpperBoundTyping PCUICUpperBoundEquality
  PCUICUpperBoundInjectivity PCUICUpperBoundSubtyping PCUICUpperBoundNarrowing
  PCUICUpperBoundPrincipality PCUICUpperBoundBidirectional
  PCUICUpperBoundSubtypingTests PCUICUpperBoundInjectivityTests PCUICUpperBoundTypingTests.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".
Module S := PCUICUpperBoundSubtypingTests.
Module I := PCUICUpperBoundInjectivityTests.
Module R := PCUICUpperBoundTypingTests.
Local Definition env := S.env.

Example reader_keeps_the_functions_own_product : upper_read_type [] S.identity = Some S.narrow.
Proof. reflexivity. Qed.
Example reader_uses_the_application_annotation : upper_read_type [] S.higher_app = Some (tSort S.u2).
Proof. reflexivity. Qed.
Example reader_does_not_normalize_aliases : upper_read_type [] I.converted_application = Some I.alias.
Proof. reflexivity. Qed.
Example lookup_lifts_a_dependent_declared_type :
  upper_read_type [vass S.na S.u1 (tRel 0); vass S.na S.u2 (tSort S.u1)] (tRel 0) = Some (tRel 1).
Proof. reflexivity. Qed.
Example definitions_are_outside_the_reader_fragment :
  upper_read_type [vdef S.na S.u2 (tSort S.u0) (tSort S.u1)] (tRel 0) = None.
Proof. reflexivity. Qed.

Section Tests.
Context {cf : checker_flags}.
Example inference_is_principal_after_function_subsumption : upper_infers env [] S.identity S.narrow.
Proof.
  eapply upper_infers_of_typing; [exact (S.function_subtyping_is_a_typing_rule [])|constructor|reflexivity].
Qed.
Example promoted_function_still_checks : upper_checks env [] S.identity S.wide.
Proof. apply upper_checks_complete; [exact (S.function_subtyping_is_a_typing_rule [])|constructor]. Qed.
Example inference_does_not_choose_the_wider_type : ~ upper_infers env [] S.identity S.wide.
Proof.
  intro inferred. pose proof (upper_infers_unique inference_is_principal_after_function_subsumption inferred) as same.
  vm_compute in same. discriminate.
Qed.
Example recursive_higher_order_inference : upper_infers env [] S.higher_app (tSort S.u2).
Proof. eapply upper_infers_of_typing; [exact S.higher_order_argument_uses_function_subtyping|constructor|reflexivity]. Qed.
Example inference_preserves_a_beta_alias : upper_infers env [] I.converted_application I.alias.
Proof. eapply upper_infers_of_typing; [exact (I.beta_application_with_different_annotations [])|constructor|reflexivity]. Qed.
Example original_counterexample_source_infers : upper_infers env [] R.redex (tSort R.ps).
Proof. eapply upper_infers_of_typing; [exact R.bound_source_application|constructor|reflexivity]. Qed.
Example original_counterexample_reduct_infers : upper_infers env [] R.reduct (tSort R.ps).
Proof. eapply upper_infers_of_typing; [exact R.bound_reduct_accepted|constructor|reflexivity]. Qed.
Example beta_can_strictly_lower_the_principal_type :
  upper_subtype env (tSort S.u1) (tSort S.u2) /\ ~ upper_subtype env (tSort S.u2) (tSort S.u1).
Proof.
  split.
  - eapply upper_principal_reduction; [exact S.higher_order_argument_uses_function_subtyping|constructor|
      exact S.higher_order_subtyping_beta_steps|reflexivity|reflexivity].
  - intro reverse. apply upper_subtype_sort_inv, normal_sort_leqb_spec in reverse.
    vm_compute in reverse. discriminate.
Qed.
Example reduct_checks_at_the_old_principal_type : upper_checks env [] (tSort S.u0) (tSort S.u2).
Proof. apply upper_checks_complete; [exact S.higher_order_beta_preserves_assigned_type|constructor]. Qed.
Example narrowing_lowers_the_variable_principal_type : upper_subtype env S.narrow S.wide.
Proof.
  eapply (upper_principal_narrowing (t := tRel 0)); [exact S.function_context_narrows| |reflexivity|reflexivity].
  apply ut_rel. exact (ul_here [] S.na S.wide_sort S.wide).
Qed.
Example missing_variable_is_untypable A : ~ upper_typing env [] (tRel 0) A.
Proof. intro typed. exact (upper_read_none_untypable (Σ := env) (Γ := []) (t := tRel 0) eq_refl A typed). Qed.

Local Definition bad_product := tProd S.na S.u0 S.u1 (tSort S.u0) (tSort S.u0).
Example reader_success_does_not_validate_bounds :
  upper_read_type [] bad_product = Some (tSort (Sort.sort_of_product S.u0 S.u1)) /\
  (forall A, ~ upper_infers env [] bad_product A).
Proof.
  split; [reflexivity|]. intros A inferred.
  pose proof (upper_product_domain (upper_infers_sound inferred)) as bad.
  exact (I.conversion_cannot_hide_universe_lowering [] bad).
Qed.
Local Definition bad_application := tApp S.na S.u2 S.u3 (tSort S.u1) (tSort S.u2) (tSort S.u0) (tSort S.u0).
Example reader_success_does_not_validate_the_function :
  upper_read_type [] bad_application = Some (tSort S.u2) /\
  (forall A, ~ upper_typing env [] bad_application A).
Proof.
  split; [reflexivity|]. intros A typed.
  destruct (upper_application_inputs typed) as [fn _].
  destruct (upper_sort_bound fn) as [s [same _]]. exact (upper_conversion_product_sort same).
Qed.
Example checking_cannot_lower_a_universe : ~ upper_checks env [] (tSort S.u0) (tSort S.u0).
Proof.
  intro checked. apply (I.conversion_cannot_hide_universe_lowering []).
  eapply upper_checks_sound; [exact checked|apply ut_sort; exact S.wf0].
Qed.
End Tests.
