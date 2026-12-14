(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Environment Universes UnivConstraintType.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.Template Require Import Loader Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateStagedEnvironment.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import TemplateFixElimGuard.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require PCUICFixElimGuard.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import TemplateEliminators.
Import TemplateMonad.Common TemplateMonad.Core MRMonadNotation.

Definition quote_block (name : qualid) : TemplateMonad (inductive * Ast.Env.mutual_inductive_body) :=
  reference <- tmLocate1 name ;;
  match reference with
  | IndRef ind =>
      body <- tmQuoteInductive ind.(inductive_mind) ;;
      tmReturn (ind, body)
  | _ => tmFail "Expected an inductive name"
  end.

Definition staged_block (quoted : inductive * Ast.Env.mutual_inductive_body) :=
  stage_completed [(quoted.1.(inductive_mind), Ast.Env.InductiveDecl quoted.2)].

Definition check_term ds (t : Ast.term) : bool :=
  match t with
  | tFix defs _ => check_fix ds [] defs
  | _ => false
  end.

Definition check_generated quoted (s : sort) : option bool :=
  option_map (check_term (staged_block quoted))
    (TemplateEliminators.gen_elim_term quoted.2 quoted.1 [] s).

Inductive guard_nat : Type :=
| guard_zero : guard_nat
| guard_succ : guard_nat -> guard_nat.

MetaRocq Run (tmBind (quote_block "guard_nat") (tmDefinition "guard_nat_quoted")).

Check eq_refl : check_generated guard_nat_quoted Sort.type0 = Some true.
Check eq_refl : check_generated guard_nat_quoted sProp = Some true.

(* A source eliminator with binder names that differ from generation. *)
MetaRocq Quote Definition renamed_nat_ind :=
  (fix recurse (M : guard_nat -> Prop) (at_zero : M guard_zero)
    (at_succ : forall predecessor, M predecessor -> M (guard_succ predecessor))
    (input : guard_nat) {struct input} : M input :=
      match input as selected return M selected with
      | guard_zero => at_zero
      | guard_succ predecessor => at_succ predecessor (recurse M at_zero at_succ predecessor)
      end).

Check eq_refl : check_term (staged_block guard_nat_quoted) renamed_nat_ind = true.

MetaRocq Quote Definition addition :=
  (fix add (left right : guard_nat) {struct left} : guard_nat :=
    match left with
    | guard_zero => right
    | guard_succ predecessor => guard_succ (add predecessor right)
    end).

Check eq_refl : check_term (staged_block guard_nat_quoted) addition = false.

Definition pending_nat :=
  [(guard_nat_quoted.1.(inductive_mind),
    template_pending (completed_mutual_signature guard_nat_quoted.2))].

Check eq_refl : check_term pending_nat renamed_nat_ind = false.

Definition replace_recursive_position (t : Ast.term) : Ast.term :=
  match t with
  | tFix defs focus =>
      tFix (map (fun d => {| dname := d.(dname); dtype := d.(dtype);
                            dbody := d.(dbody); rarg := 0 |}) defs) focus
  | _ => t
  end.

Check eq_refl : check_term (staged_block guard_nat_quoted)
  (replace_recursive_position renamed_nat_ind) = false.

Fixpoint change_zero_branch (body : Ast.term) : Ast.term :=
  match body with
  | tLambda binder domain tail => tLambda binder domain (change_zero_branch tail)
  | tCase info pred scrutinee (zero_branch :: successor_branches) =>
      tCase info pred scrutinee
        ({| bcontext := zero_branch.(bcontext); bbody := tRel 0 |} :: successor_branches)
  | _ => body
  end.

Definition replace_method_application (t : Ast.term) : Ast.term :=
  match t with
  | tFix defs focus => tFix (map (map_def id change_zero_branch) defs) focus
  | _ => t
  end.

Check eq_refl : check_term (staged_block guard_nat_quoted)
  (replace_method_application renamed_nat_ind) = false.

CoInductive guard_stream : Type :=
| guard_stream_cons : guard_nat -> guard_stream -> guard_stream.

MetaRocq Quote Definition zeros :=
  (cofix zeros := guard_stream_cons guard_zero zeros).

Definition check_cofix_block (t : Ast.term) : bool :=
  match t with
  | tCoFix defs _ =>
      @template_guard elim_guard_checker ContextSet.empty Monomorphic_ctx
        Retroknowledge.empty (staged_block guard_nat_quoted) true [] defs
  | _ => true
  end.

Check eq_refl : check_cofix_block zeros = false.

Inductive guard_list (A : Type) : Type :=
| guard_nil : guard_list A
| guard_cons : A -> guard_list A -> guard_list A.

MetaRocq Run (tmBind (quote_block "guard_list") (tmDefinition "guard_list_quoted")).

Check eq_refl : check_generated guard_list_quoted Sort.type0 = Some true.

Inductive guard_vector (A : Type) : guard_nat -> Type :=
| guard_empty : guard_vector A guard_zero
| guard_extend : forall n, A -> guard_vector A n -> guard_vector A (guard_succ n).

MetaRocq Run (tmBind (quote_block "guard_vector") (tmDefinition "guard_vector_quoted")).

Check eq_refl : check_generated guard_vector_quoted sProp = Some true.

Inductive guard_tree : Type :=
| guard_node : guard_forest -> guard_tree
with guard_forest : Type :=
| guard_no_trees : guard_forest
| guard_trees : guard_tree -> guard_forest -> guard_forest.

MetaRocq Run (tmBind (quote_block "guard_tree") (tmDefinition "guard_tree_quoted")).
MetaRocq Run (tmBind (quote_block "guard_forest") (tmDefinition "guard_forest_quoted")).

Check eq_refl : check_generated guard_tree_quoted sProp = Some true.
Check eq_refl : check_generated guard_forest_quoted sProp = Some true.

Inductive guard_changing_parameter (n : guard_nat) : Type :=
| guard_end : guard_changing_parameter n
| guard_next : guard_changing_parameter (guard_succ n) -> guard_changing_parameter n.

MetaRocq Run (tmBind (quote_block "guard_changing_parameter")
  (tmDefinition "guard_changing_parameter_quoted")).

Check eq_refl : check_generated guard_changing_parameter_quoted sProp = Some true.

Inductive guard_function_tree : Type :=
| guard_leaf : guard_function_tree
| guard_function_node : (guard_nat -> guard_function_tree) -> guard_function_tree.

MetaRocq Run (tmBind (quote_block "guard_function_tree") (tmDefinition "guard_function_tree_quoted")).

Check eq_refl : check_generated guard_function_tree_quoted sProp = Some true.

Module PCUICProductBounds.
Import PCUICAst.PCUICEnvironment.

Definition named_level := Level.level "elim_guard_named_level".
Definition named_universe := Universe.make (LevelExpr.make named_level).
Definition another_level := Level.level "elim_guard_another_level".
Definition another_universe := Universe.make (LevelExpr.make another_level).
Definition local_universe := Universe.make (LevelExpr.make (Level.lvar 0)).

Definition empty_global constraints : global_env :=
  {| universes := (LevelSetProp.of_list [named_level; another_level], constraints);
     declarations := []; retroknowledge := Retroknowledge.empty |}.

Definition compare_product_bounds (Σ : global_env_ext) (s s' : sort) : bool :=
  let product bound := PCUICFixElimGuard.model_sort_view
    (PCUICAst.tProd (mkBindAnn nAnon Relevant) sProp bound
      (PCUICAst.tRel 0) (PCUICAst.tRel 0)) in
  PCUICFixElimGuard.compare_model_views (PCUICFixElimGuard.equal_model_bound Σ)
    (product s) (product s').

Example bounds_equal_by_global_constraint :
  let global := empty_global
    (UnivConstraintSet.singleton (named_universe, ConstraintType.Eq, another_universe)) in
  compare_product_bounds (global, Monomorphic_ctx)
    (sType named_universe) (sType another_universe) = true.
Proof. vm_compute. reflexivity. Qed.

Example bounds_equal_by_local_constraint :
  let local := Polymorphic_ctx (AUContext.make [nNamed "u"]
    (UnivConstraintSet.singleton (named_universe, ConstraintType.Eq, local_universe))) in
  compare_product_bounds (empty_global UnivConstraintSet.empty, local)
    (sType named_universe) (sType local_universe) = true.
Proof. vm_compute. reflexivity. Qed.

Example unconstrained_bounds_disagree :
  compare_product_bounds (empty_global UnivConstraintSet.empty, Monomorphic_ctx)
    (sType named_universe) (sType another_universe) = false.
Proof. vm_compute. reflexivity. Qed.

Example propositional_and_informative_products_disagree :
  compare_product_bounds (empty_global UnivConstraintSet.empty, Monomorphic_ctx)
    sProp (sType named_universe) = false.
Proof. vm_compute. reflexivity. Qed.

End PCUICProductBounds.
