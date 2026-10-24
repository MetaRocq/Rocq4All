(* Distributed under the terms of the MIT license. *)
(** Finite executions of the experimental direct singleton-guard runner. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedDirectConversion UntypedConversionTests.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTestFixtures PCUICComponentRefutationTests
 TemplateDirectCheckHeadTests TemplateDirectCheckProjectionTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From Partial Require Import Util Partial PFix.

Definition direct_test_run Γ t u := direct_conversion [] template_exact_universes Γ t u.
Ltac direct_execution := apply direct_graph_value; solve_partial_graph.

Example direct_distinct_variables : direct_test_run Γ_ab (tRel 0) (tRel 1) ↦ Some false.
Proof. direct_execution. Qed.
Example direct_proof_irrelevance : direct_test_run Γ_pq (tRel 0) (tRel 1) ↦ Some true.
Proof. direct_execution. Qed.
Example direct_beta : direct_test_run Γ_ab
 (tApp (tLambda anon (tRel 2) (tRel 0)) [tRel 1]) (tRel 1) ↦ Some true.
Proof. direct_execution. Qed.
Example direct_function_eta : direct_test_run Γ_f (tRel 0)
 (tLambda anon type0 (tApp (tRel 1) [tRel 0])) ↦ Some true.
Proof. direct_execution. Qed.

Example direct_sprop_types_distinct : direct_test_run
 [Ast.Env.vass anon (tSort sSProp); Ast.Env.vass anon (tSort sSProp)] (tRel 0) (tRel 1) ↦ Some false.
Proof. direct_execution. Qed.
Example direct_record_eta : direct_conversion projection_declarations template_exact_universes
 projection_context (tRel 0) (pack_mk (tRel 0)) ↦ Some true.
Proof. direct_execution. Qed.
Example direct_record_eta_symmetric : direct_conversion projection_declarations template_exact_universes
 projection_context (pack_mk (tRel 0)) (tRel 0) ↦ Some true.
Proof. direct_execution. Qed.
Example direct_fix_congruence : direct_conversion heads_declarations template_exact_universes []
 (id_fix (tLambda heads_name type0 (tRel 0)))
 (id_fix (tLambda heads_name type0 (tApp (tLambda heads_name type0 (tRel 0)) [tRel 0]))) ↦ Some true.
Proof. direct_execution. Qed.

Definition direct_singleton_declarations :=
 match trans_global component_singleton_extra_env with
 | Some (env, _) => env.(Ast.Env.declarations)
 | None => []
 end.
Definition direct_singleton_compare Γ t u := direct_conversion
 direct_singleton_declarations template_exact_universes (trans_local Γ) (trans t) (trans u).
Definition direct_singleton_head Γ t := direct_run
 direct_singleton_declarations template_exact_universes
 (direct_local (request_whnf (trans_local Γ) (trans t))).

Example direct_singleton_accept : direct_singleton_compare component_singleton_context
 (component_singleton_case component_function_type component_identity) component_identity ↦ Some true.
Proof. direct_execution. Qed.

(** Normalizing the outer guard's left operand encounters a second singleton
    match and recursively invokes this same comparator again. *)
Definition direct_nested_case :=
 component_singleton_case component_singleton_type_case component_identity.
Example direct_singleton_nested : direct_singleton_compare component_singleton_context
 direct_nested_case component_identity ↦ Some true.
Proof. direct_execution. Qed.
Example direct_singleton_nested_right : direct_singleton_compare component_singleton_context
 component_identity direct_nested_case ↦ Some true.
Proof. direct_execution. Qed.

Example direct_singleton_guard_rejects : direct_singleton_head component_failed_guard_context
 component_failed_guard_case ↦ Some (trans component_failed_guard_case).
Proof. direct_execution. Qed.
Example direct_singleton_stuck_congruence : direct_singleton_compare component_failed_guard_context
 component_failed_guard_case component_stuck_case_zeta ↦ Some true.
Proof. direct_execution. Qed.
Example direct_singleton_stuck_different : direct_singleton_compare component_failed_guard_two_values
 component_failed_guard_case (component_stuck_case (PCUICAst.tRel 2)) ↦ Some false.
Proof. direct_execution. Qed.
