(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateNestedKernelEnvironment.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectUnguardedGuard.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import
  SyntacticElimGuardSafeChecker TemplateFixElimGuardTests.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  TemplateSyntacticPositivitySafeChecker.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import TemplateEliminators.
Import TemplateMonad.Core.

MetaRocq Quote Recursively Definition nat_environment := guard_nat.
MetaRocq Quote Recursively Definition list_environment := guard_list.
MetaRocq Quote Recursively Definition vector_environment := guard_vector.
MetaRocq Quote Recursively Definition forest_environment := guard_forest.
MetaRocq Quote Recursively Definition stream_environment := guard_stream.

Definition with_recursive_constant (env : Ast.Env.global_env) (univs : universes_decl) (body : Ast.term)
    : option Ast.Env.global_env :=
  let selected_definition :=
    match body with
    | Ast.tFix defs focus | Ast.tCoFix defs focus => nth_error defs focus
    | _ => None
    end in
  option_map (fun def =>
    let constant := {| Ast.Env.cst_type := def.(TemplateBasicAst.dtype);
      Ast.Env.cst_body := Some body;
      Ast.Env.cst_universes := univs;
      Ast.Env.cst_relevance := def.(TemplateBasicAst.dname).(binder_relevance);
      Ast.Env.cst_quot := None |} in
    let name := (MPfile ["SyntacticElimGuardSafeCheckerTests"], "test_constant") in
    Ast.Env.mk_global_env env.(Ast.Env.universes)
      ((name, Ast.Env.ConstantDecl constant) :: env.(Ast.Env.declarations))
      env.(Ast.Env.retroknowledge)) selected_definition.

Definition with_generated_eliminator env
    (quoted : inductive * Ast.Env.mutual_inductive_body) (target : sort) :=
  let univs := quoted.2.(Ast.Env.ind_universes) in
  let instance := Instance.of_level_instance (abstract_instance univs) in
  match gen_elim_term quoted.2 quoted.1 instance target with
  | Some body => with_recursive_constant env univs body
  | None => None
  end.

Definition generated_nat :=
  with_generated_eliminator nat_environment.1 guard_nat_quoted Sort.type0.
Definition generated_list :=
  with_generated_eliminator list_environment.1 guard_list_quoted sProp.
Definition generated_vector :=
  with_generated_eliminator vector_environment.1 guard_vector_quoted sProp.
Definition generated_forest :=
  with_generated_eliminator forest_environment.1 guard_forest_quoted sProp.

Polymorphic Inductive polymorphic_tree@{u} (A : Type@{u}) : Type@{u} :=
| polymorphic_leaf : A -> polymorphic_tree A
| polymorphic_node : polymorphic_tree A -> polymorphic_tree A.

MetaRocq Run (tmBind (quote_block "polymorphic_tree")
  (tmDefinition "polymorphic_tree_quoted")).
MetaRocq Quote Recursively Definition polymorphic_environment := @polymorphic_tree.
Definition generated_polymorphic :=
  with_generated_eliminator polymorphic_environment.1 polymorphic_tree_quoted sProp.

Definition ordinary_recursion :=
  with_recursive_constant nat_environment.1 Monomorphic_ctx addition.

MetaRocq Quote Definition nat_eliminator_with_let :=
  (fix recurse (P : guard_nat -> Prop) (P0 : P guard_zero)
    (PS : forall k, P k -> P (guard_succ k))
    (input : guard_nat) {struct input} : P input :=
      match input as selected return P selected with
      | guard_zero => let value : P guard_zero := P0 in value
      | guard_succ k => PS k (recurse P P0 PS k)
      end).

Definition altered_method :=
  with_recursive_constant nat_environment.1 Monomorphic_ctx nat_eliminator_with_let.
Check eq_refl : check_term (staged_block guard_nat_quoted) nat_eliminator_with_let = false.

Definition cofixpoint := with_recursive_constant stream_environment.1 Monomorphic_ctx zeros.

Inductive nested_guard_tree : Type :=
| nested_guard_node : guard_list nested_guard_tree -> nested_guard_tree.

MetaRocq Quote Recursively Definition nested_environment := nested_guard_tree.
Definition nested_inductive := Some nested_environment.1.

Definition syntactic_elim_guard_run := run_syntactic_elim_guard_checker false.

(** Keeping the same positivity check isolates the effect of replacing ElimGuard. *)
Definition syntactic_unguarded_run :=
  run_template_kernel_environment_with false
    (template_recursive_guard (tgc := direct_unguarded_template_guard))
    template_syntactic_positivity_check.
