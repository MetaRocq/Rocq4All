(* Distributed under the terms of the MIT license. *)
(** The real arithmetic driver must retain the recursive argument-first
    policy for requests its arithmetic selector does not recognize.

    This is deliberately an operational routing fixture: [nested_f] has
    a body naming an absent constant, so eager head evaluation fails. The
    independently checked pipeline examples cover well-typed environments.
    The finite public execution below therefore tests more than a driver
    preference flag. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversionBackend TemplateCertifiedStrategy
 TemplateNatWorkerBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedRecursiveTests UntypedNestedArgumentFixtures.
From Partial Require Import Util Partial PFix.
Import ListNotations.
Module R := NestedArgumentFixture.

Definition routing_arithmetic_driver :=
 arithmetic_worker_driver R.routing_environment template_exact_universes
   (fun _ => false) (fun _ _ => false).
Local Existing Instance routing_arithmetic_driver.

Example ordinary_arithmetic_driver_retains_recursive_policy :
 @template_backend_prefer_split R.routing_environment template_exact_universes
   routing_arithmetic_driver = false.
Proof. reflexivity. Qed.

Example arithmetic_selector_declines_unrecognized_function :
 arithmetic_all_terms_selected (R.inner R.value) (R.inner R.alias) = false.
Proof. vm_compute. reflexivity. Qed.

Example arithmetic_proposal_declines_below_lambda :
 @template_backend_conversion_probe R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.lambda R.value) (R.lambda R.alias) ↦ None.
Proof. apply hasdef_ret. Qed.

Example arithmetic_proposal_declines_shared_function_head :
 @template_backend_conversion_probe R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.inner R.value) (R.inner R.alias) ↦ None.
Proof. apply hasdef_ret. Qed.

(** An eager request for this head has no successful weak-head result. *)
Example arithmetic_driver_cannot_evaluate_blocked_function_head :
 @template_backend_run R.routing_environment template_exact_universes
   routing_arithmetic_driver (split_local (request_whnf [] R.f)) ↦ None.
Proof.
 unfold template_backend_run.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 solve_partial_graph.
Qed.

Example arithmetic_driver_finite_recursive_graph_below_lambda :
 graph (@UntypedRecursive.step R.routing_environment template_exact_universes
   routing_arithmetic_driver)
   (untyped_conv [] (R.lambda R.value) (R.lambda R.alias)) (Some true).
Proof.
 cbv [R.lambda R.inner R.value R.alias R.f R.constant R.kn R.na
   R.routing_environment R.environment R.declaration R.universe].
 recursive_graph.
Qed.

Example arithmetic_driver_public_recursive_argument_first :
 @untyped_conversion R.routing_environment template_exact_universes
   routing_arithmetic_driver [] (R.lambda R.value) (R.lambda R.alias) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 exact arithmetic_driver_finite_recursive_graph_below_lambda.
Qed.
