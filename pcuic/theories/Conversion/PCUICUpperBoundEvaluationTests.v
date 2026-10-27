(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICUpperBoundEquality PCUICUpperBoundTyping PCUICUpperBoundReduction
  PCUICUpperBoundEvaluation PCUICUpperBoundInjectivityTests
  PCUICUpperBoundSubtypingTests PCUICUpperBoundTypingTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Module I := PCUICUpperBoundInjectivityTests.
Module S := PCUICUpperBoundSubtypingTests.
Module R := PCUICUpperBoundTypingTests.
Local Definition env := S.env.

Example normal_input_needs_no_beta_budget : upper_normalize 0 S.narrow = Some S.narrow.
Proof. vm_compute. reflexivity. Qed.
Example exhausted_alias_is_inconclusive : upper_normalize 0 I.alias = None.
Proof. vm_compute. reflexivity. Qed.
Example one_step_exposes_the_alias : upper_normalize 1 I.alias = Some (tSort S.u1).
Proof. vm_compute. reflexivity. Qed.
Example higher_order_application_needs_two_steps :
  upper_normalize 1 S.higher_app = None /\ upper_normalize 2 S.higher_app = Some (tSort S.u0).
Proof. vm_compute. split; reflexivity. Qed.
Example root_beta_discards_unused_annotation_redexes :
  upper_normalize 1 I.converted_application = Some (tSort S.u0).
Proof. vm_compute. reflexivity. Qed.
Example annotations_normalize_under_products :
  upper_normalize 2 I.alias_product = Some (tProd S.na S.u3 S.u3 (tSort S.u1) (tSort S.u1)).
Proof. vm_compute. reflexivity. Qed.
Example every_lambda_field_normalizes :
  upper_normalize 3 (tLambda S.na S.u3 S.u3 I.alias I.alias I.alias) =
  Some (tLambda S.na S.u3 S.u3 (tSort S.u1) (tSort S.u1) (tSort S.u1)).
Proof. vm_compute. reflexivity. Qed.
Example neutral_application_annotations_and_argument_normalize :
  upper_normalize 3 (tApp S.na S.u3 S.u3 I.alias I.alias (tRel 0) I.alias) =
  Some (tApp S.na S.u3 S.u3 (tSort S.u1) (tSort S.u1) (tRel 0) (tSort S.u1)).
Proof. vm_compute. reflexivity. Qed.
Example function_position_exposes_a_new_beta_redex :
  upper_normalize 2 (tApp S.na S.u2 S.u2 (tSort S.u1) (tSort S.u1)
    (tApp S.na S.narrow_sort S.narrow_sort S.narrow S.narrow
      (tLambda S.na S.narrow_sort S.narrow_sort S.narrow S.narrow (tRel 0)) S.identity)
    (tSort S.u0)) = Some (tSort S.u0).
Proof. vm_compute. reflexivity. Qed.
Example open_beta_avoids_variable_capture :
  upper_normalize 1 (tApp S.na S.u2 S.u2 (tSort S.u1) (tSort S.u1)
    (tLambda S.na S.u2 S.u2 (tSort S.u1) (tSort S.u1)
      (tLambda S.na S.u2 S.u2 (tSort S.u1) (tSort S.u1) (tRel 1))) (tRel 0)) =
  Some (tLambda S.na S.u2 S.u2 (tSort S.u1) (tSort S.u1) (tRel 1)).
Proof. vm_compute. reflexivity. Qed.
Example unsupported_endpoint_is_not_a_normal_form : upper_normalize 8 (tEvar 0 []) = None.
Proof. vm_compute. reflexivity. Qed.
Example original_counterexample_normalizes_without_reannotation : upper_normalize 1 R.redex = Some R.reduct.
Proof. vm_compute. reflexivity. Qed.
Example reducing_conversion_accepts_the_beta_alias : upper_conversion_accept env 1 I.alias (tSort S.u1) = true.
Proof. vm_compute. reflexivity. Qed.
Example reducing_function_conversion_ignores_checked_bounds : upper_conversion_accept env 2 I.alias_product S.narrow = true.
Proof. vm_compute. reflexivity. Qed.
Example reducing_subtyping_promotes_the_beta_alias : upper_subtyping_accept env 1 I.alias (tSort S.u2) = true.
Proof. vm_compute. reflexivity. Qed.
Example reverse_promotion_is_not_accepted : upper_subtyping_accept env 1 (tSort S.u2) I.alias = false.
Proof. vm_compute. reflexivity. Qed.
Example failed_acceptance_does_not_disprove_conversion :
  upper_conversion_accept env 0 I.alias (tSort S.u1) = false /\ upper_conversion env I.alias (tSort S.u1).
Proof. split; [vm_compute; reflexivity|exact I.alias_conversion]. Qed.

(** A self-reproducing raw beta redex, deliberately without a typing witness. *)
Local Definition delta := tLambda S.na S.u0 S.u0 (tSort S.u0) (tSort S.u0)
  (tApp S.na S.u0 S.u0 (tSort S.u0) (tSort S.u0) (tRel 0) (tRel 0)).
Local Definition omega := tApp S.na S.u0 S.u0 (tSort S.u0) (tSort S.u0) delta delta.
Lemma omega_step : upper_reduce_once omega = Some omega.
Proof. vm_compute. reflexivity. Qed.
Example looping_raw_input_never_reports_normality fuel : upper_normalize fuel omega = None.
Proof. induction fuel; cbn [upper_normalize]; rw omega_step; auto. Qed.
Example looping_input_does_not_produce_false_rejection fuel :
  upper_conversion_accept env fuel omega omega = false /\ upper_conversion env omega omega.
Proof.
  split; [unfold upper_conversion_accept; now rw looping_raw_input_never_reports_normality|apply uc_refl].
Qed.

Example discarded_loop_does_not_consume_the_budget :
  upper_normalize 1 (tApp S.na S.u1 S.u1 (tSort S.u0) (tSort S.u0)
    (tLambda S.na S.u1 S.u1 (tSort S.u0) (tSort S.u0) (tSort S.u0)) omega) = Some (tSort S.u0).
Proof. vm_compute. reflexivity. Qed.

Section Typed.
Context {cf : checker_flags}.
Example evaluation_retains_the_old_alias_type : upper_typing env [] (tSort S.u0) I.alias.
Proof.
  eapply upper_normalize_typing; [exact (I.beta_application_with_different_annotations [])|constructor|
    exact root_beta_discards_unused_annotation_redexes].
Qed.
Example evaluation_preserves_the_counterexample_type : upper_typing env [] R.reduct (tSort R.ps).
Proof.
  eapply upper_normalize_typing; [exact R.bound_source_application|constructor|
    exact original_counterexample_normalizes_without_reannotation].
Qed.
Example evaluation_preserves_the_promoted_higher_order_result : upper_typing env [] (tSort S.u0) (tSort S.u2).
Proof.
  eapply upper_normalize_typing; [exact S.higher_order_argument_uses_function_subtyping|constructor|].
  exact (proj2 higher_order_application_needs_two_steps).
Qed.
Example invalid_bounds_can_normalize_but_do_not_typecheck :
  let bad := tProd S.na S.u0 S.u1 (tSort S.u0) (tSort S.u0) in
  upper_normalize 0 bad = Some bad /\ forall A, ~ upper_typing env [] bad A.
Proof.
  split; [reflexivity|]. intros A typed.
  exact (I.conversion_cannot_hide_universe_lowering [] (upper_product_domain typed)).
Qed.
End Typed.
