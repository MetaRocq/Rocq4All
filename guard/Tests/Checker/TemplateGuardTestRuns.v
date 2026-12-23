(* Distributed under the terms of the MIT license. *)
(** Extraction entry points for environments without recursive term blocks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateDirectInductiveTests TemplateDirectKernelEnvironment
  TemplateNestedKernel TemplateNestedPositivityInstance.
From MetaRocq.PCUIC Require PCUICAlwaysRejectGuard.
From MetaRocq.SafeChecker.GuardChecker Require TemplateAlwaysRejectGuard.

(** Public entry points for extraction. The certificate remains a proof
    argument of the public checker; extraction erases it. These fixtures
    contain no recursive term blocks, so their Template guard rejects all
    such blocks. The sort flag selects ordinary Prop, used by the record
    fixture, rather than SProp. *)
Definition inductive_test_kernel_guard : GuardChecker :=
  PCUICAlwaysRejectGuard.always_reject_guard.
Definition inductive_test_template_guard : TemplateGuardChecker :=
  TemplateAlwaysRejectGuard.always_reject_template_guard.
Definition inductive_test_run_environment :=
  @check_template_kernel_environment inductive_test_kernel_guard
    inductive_test_template_guard false.
Definition inductive_test_run bodies :=
  inductive_test_run_environment (inductive_test_environment
    [(inductive_test_kn, Ast.Env.InductiveDecl (inductive_test_block bodies))]).

Definition nested_env_run := @run_template_nested_kernel_environment
  inductive_test_template_guard false.
Definition nested_env_sprop_run := @run_template_nested_kernel_environment
  inductive_test_template_guard true.

Definition uniform_direct_run := @run_template_kernel_environment inductive_test_template_guard false.

Definition uniform_nested_run := @run_template_nested_kernel_environment inductive_test_template_guard false.

(** Run the base nested positivity checker for comparison with the uniformity refinement. *)
Definition uniform_nested_core_run :=
  nested_kernel_environment false (template_recursive_guard (tgc := inductive_test_template_guard))
    TemplateNestedPositivityInstance.template_nested_positivity_check.

Definition uniform_direct_core_run :=
  @TemplateDirectKernelEnvironment.direct_base_kernel_environment
    false (template_recursive_guard (tgc := inductive_test_template_guard)).
