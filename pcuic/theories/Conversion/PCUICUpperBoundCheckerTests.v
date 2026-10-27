(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICUpperBoundTyping PCUICUpperBoundPrincipality PCUICUpperBoundEvaluation
  PCUICUpperBoundChecker PCUICUpperBoundInjectivityTests
  PCUICUpperBoundSubtypingTests PCUICUpperBoundTypingTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Module I := PCUICUpperBoundInjectivityTests.
Module S := PCUICUpperBoundSubtypingTests.
Module R := PCUICUpperBoundTypingTests.
Local Definition env := S.env.
Local Instance flags : checker_flags := sprop_checker_flags.

Example executable_principal_inference : upper_infer_bounded env 0 [] S.identity = Some S.narrow.
Proof. vm_compute. reflexivity. Qed.
Example executable_higher_order_subsumption : upper_infer_bounded env 0 [] S.higher_app = Some (tSort S.u2).
Proof. vm_compute. reflexivity. Qed.
Example executable_alias_exposure_needs_comparison_budget :
  upper_infer_bounded env 1 [] I.converted_application = None /\
  upper_infer_bounded env 2 [] I.converted_application = Some I.alias.
Proof. vm_compute. split; reflexivity. Qed.
Example executable_original_counterexample : upper_infer_bounded env 0 [] R.redex = Some (tSort R.ps).
Proof. vm_compute. reflexivity. Qed.
Example executable_counterexample_reduct : upper_infer_bounded env 0 [] R.reduct = Some (tSort R.ps).
Proof. vm_compute. reflexivity. Qed.
Example executable_dependent_lookup :
  upper_infer_bounded env 0 [vass S.na S.u1 (tRel 0); vass S.na S.u2 (tSort S.u1)] (tRel 0) = Some (tRel 1).
Proof. vm_compute. reflexivity. Qed.
Example executable_sorted_expected_alias :
  upper_check_at env 2 [] S.identity I.alias_product (Sort.super S.u3) = true.
Proof. vm_compute. reflexivity. Qed.
Example executable_expected_function_promotion :
  upper_check_at env 0 [] S.identity S.wide (Sort.super S.u3) = true.
Proof. vm_compute. reflexivity. Qed.
Example executable_negative_bound_validation :
  upper_infer_bounded env 4 [] (tProd S.na S.u0 S.u1 (tSort S.u0) (tSort S.u0)) = None.
Proof. vm_compute. reflexivity. Qed.
Example executable_negative_function_validation :
  upper_infer_bounded env 4 [] (tApp S.na S.u2 S.u3 (tSort S.u1) (tSort S.u2) (tSort S.u0) (tSort S.u0)) = None.
Proof. vm_compute. reflexivity. Qed.
Example executable_negative_relevance_validation :
  upper_infer_bounded env 4 [] (tProd (mkBindAnn nAnon Irrelevant) S.u1 S.u1 (tSort S.u0) (tSort S.u0)) = None.
Proof. vm_compute. reflexivity. Qed.
Example executable_negative_variable_lookup : upper_infer_bounded env 4 [] (tRel 0) = None.
Proof. vm_compute. reflexivity. Qed.
Example executable_unsupported_constructor : upper_infer_bounded env 4 [] (tEvar 0 []) = None.
Proof. vm_compute. reflexivity. Qed.
Example executable_sort_flags_are_checked :
  @upper_infer_bounded sprop_checker_flags env 0 [] (tSort Sort.sProp) = None /\
  @upper_infer_bounded prop_checker_flags env 0 [] (tSort Sort.sProp) = Some (tSort (Sort.super Sort.sProp)).
Proof. vm_compute. split; reflexivity. Qed.
Example expected_types_cannot_hide_invalid_bounds :
  let bad := tProd S.na S.u0 S.u0 (tSort S.u1) (tSort S.u1) in
  upper_conversion_accept env 0 S.narrow bad = true /\
  upper_check_at env 4 [] S.identity bad (Sort.super S.u3) = false.
Proof. vm_compute. split; reflexivity. Qed.
Example inference_failure_does_not_disprove_typability :
  upper_infer_bounded env 1 [] I.converted_application = None /\
  upper_typing env [] I.converted_application I.alias.
Proof.
  split; [exact (proj1 executable_alias_exposure_needs_comparison_budget)|].
  exact (I.beta_application_with_different_annotations []).
Qed.
Example executable_success_supplies_typing : upper_typing env [] S.higher_app (tSort S.u2).
Proof. exact (upper_infer_bounded_typing _ _ _ _ executable_higher_order_subsumption). Qed.
Example expected_type_success_supplies_both_typings :
  upper_typing env [] I.alias_product (tSort (Sort.super S.u3)) /\ upper_typing env [] S.identity I.alias_product.
Proof. exact (upper_check_at_sound _ _ _ _ _ executable_sorted_expected_alias). Qed.
