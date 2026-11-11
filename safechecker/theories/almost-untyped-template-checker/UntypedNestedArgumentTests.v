(* Distributed under the terms of the MIT license. *)
(** One additional independent oracle layer reaches lambdas in arguments.
    The deeper counterexample below records the remaining policy boundary. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionLazyHead
 TemplateConversionLazyHeadTestFixtures TemplateConversionTestFixtures
 TemplateDirectConversionModel TemplateConversionTwoContexts TemplateStaged.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedRecursiveTests UntypedNestedArgumentFixtures.
From Partial Require Import Util Partial PFix.
Import ListNotations.
Local Open Scope string_scope.
Module N := NestedArgumentFixture.
Ltac nested_base :=
 unfold untyped_recursive_base_conversion, untyped_recursive_conversion_with;
 apply untyped_recursive_graph_value_with; recursive_graph.
Ltac nested_public := apply untyped_recursive_graph_value; recursive_graph.

(** An eager fallback cannot read either function body in this fixture. *)
Example frontend_argument_loop_cannot_certify_lambda_argument :
 TemplateLazyHead.run N.routing_environment template_exact_universes
  (untyped_frontend_conversion N.routing_environment template_exact_universes) []
  (N.outer N.value) (N.outer N.alias) ↦ None.
Proof. paired_loop_exec recursive_leaf. Qed.

Example previous_recursive_policy_cannot_certify_lambda_argument :
 untyped_recursive_base_conversion N.routing_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ None.
Proof. nested_base. Qed.

Example recursive_argument_loop_accepts_without_either_function_body :
 TemplateLazyHead.run N.routing_environment template_exact_universes
  (untyped_recursive_base_conversion N.routing_environment template_exact_universes) []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. paired_loop_exec recursive_leaf. Qed.

Example public_lambda_inside_argument_uses_recursive_argument_policy :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. nested_public. Qed.

Example dependent_lambda_inside_argument :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.dependent N.dependent_value) (N.dependent N.dependent_alias) ↦ Some true.
Proof. nested_public. Qed.

Example matching_universe_instances_preserve_recursive_argument_probe :
 TemplateLazyHead.run N.polymorphic_environment template_exact_universes
  (untyped_recursive_base_conversion N.polymorphic_environment template_exact_universes) []
  (N.universe_outer N.instance0 N.value) (N.universe_outer N.instance0 N.alias) ↦ Some true.
Proof. paired_loop_exec recursive_leaf. Qed.

Example different_instances_require_head_fallback :
 TemplateLazyHead.arguments_only N.polymorphic_environment template_exact_universes
  (untyped_recursive_base_conversion N.polymorphic_environment template_exact_universes) []
  (N.universe_outer N.instance0 N.value) (N.universe_outer N.instance1 N.alias) ↦ None.
Proof. paired_loop_probe recursive_leaf. Qed.

(** The valid environment has ordinary typed constant bodies, checked in the
    separate source-test module. Both public and retained reference agree. *)
Example valid_lambda_argument_public :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. nested_public. Qed.
Example valid_lambda_argument_reference :
 untyped_reference_conversion N.valid_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. apply untyped_graph_value; solve_partial_graph. Qed.
Example valid_dependent_lambda_argument_public :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.dependent N.dependent_value) (N.dependent N.dependent_alias) ↦ Some true.
Proof. nested_public. Qed.
Example negative_arguments_preserve_public_rejection :
 untyped_conversion N.negative_environment template_exact_universes []
  (N.outer N.value) (N.outer N.different_value) ↦ Some false.
Proof. nested_public. Qed.
Example negative_arguments_preserve_reference_rejection :
 untyped_reference_conversion N.negative_environment template_exact_universes []
  (N.outer N.value) (N.outer N.different_value) ↦ Some false.
Proof. apply untyped_graph_value; solve_partial_graph. Qed.

(** Another argument boundary still reaches the old eager oracle. This is an
    operational limit, not an assertion about rejection of well-typed terms. *)
Example two_argument_boundaries_still_need_another_oracle_layer :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.deeper N.value) (N.deeper N.alias) ↦ None.
Proof. nested_public. Qed.
Example another_independent_layer_reaches_two_argument_boundaries :
 untyped_recursive_conversion_with N.routing_environment template_exact_universes
  (untyped_conversion N.routing_environment template_exact_universes) []
  (N.deeper N.value) (N.deeper N.alias) ↦ Some true.
Proof. unfold untyped_recursive_conversion_with.
 apply untyped_recursive_graph_value_with; recursive_graph. Qed.
Example deeper_valid_terms_still_agree :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.deeper N.value) (N.deeper N.alias) ↦ Some true.
Proof. nested_public. Qed.

Example completed_template_entry_uses_recursive_argument_policy :
 infer_template_backend_conversion N.routing_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. unfold infer_template_backend_conversion. nested_public. Qed.

Definition nested_pending_signature : template_mutual_signature :=
 {| signature_finite := Finite; signature_npars := 0; signature_npars_rec := 0;
    signature_params := []; signature_bodies :=
     [{| signature_name := "nested_pending"; signature_indices := [];
         signature_sort := Sort.type0; signature_type := tSort Sort.type0;
         signature_relevance := Relevant |}];
    signature_universes := Monomorphic_ctx; signature_variance := None |}.
Definition nested_pending_declarations :=
 ((MPfile [],"nested_pending"),template_pending nested_pending_signature) :: stage_completed N.routing_environment.
Definition nested_pending_environment := staged_completed_view nested_pending_declarations.
Section Pending.
Local Instance nested_pending_backend :
 template_split_backend nested_pending_environment template_exact_universes :=
 staged_split_backend nested_pending_declarations template_exact_universes.
Example pending_template_entry_uses_recursive_argument_policy :
 infer_template_backend_conversion nested_pending_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. unfold infer_template_backend_conversion. nested_public. Qed.
End Pending.
