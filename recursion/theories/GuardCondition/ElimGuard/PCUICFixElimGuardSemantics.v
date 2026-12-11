(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory ModelFix.

Module PCUICFixElimGuardSemantics (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L PCUICEnvironment.

(** Uniform parameters, motives and methods are fixed during recursion.
    The component, non-uniform parameters and indices can change. *)
Record eliminator_input := {
  elim_component : nat;
  elim_parameters : list ZFSet;
  elim_indices : list ZFSet;
  elim_scrutinee : ZFSet
}.

(** Build a curried hypothesis under the local telescope of a recursive
    constructor argument. A let changes the environment without adding an
    argument to the function graph. *)
Fixpoint eliminator_hypothesis (g : genv) (v : valuation) (s : sort)
    (telescope : list context_decl) (E : nat -> ZFSet)
    (result : (nat -> ZFSet) -> ZFSet) : ZFSet :=
  match telescope with
  | [] => result E
  | decl :: telescope =>
    match decl.(decl_body) with
    | Some value =>
      eliminator_hypothesis g v s telescope (scons (interp g v E value) E) result
    | None =>
      if Sort.is_propositional s then ∅
      else lam (interp g v E decl.(decl_type))
        (fun value => eliminator_hypothesis g v s telescope (scons value E) result)
    end
  end.

(** A method receives ordinary arguments and recursive hypotheses.
    [source_position] indexes the constructor's declaration context before
    inserting induction hypotheses. The parameter, index, and scrutinee
    terms are scoped under the hypothesis's local telescope. *)
Inductive eliminator_argument : Type :=
| MethodArgument (argument : term)
| MethodHypothesis (source_position : nat) (telescope : context) (component : nat)
    (parameters indices : list term) (scrutinee : term).

(** A propositional application yields the erased value. Every later
    application to that value is erased as well. *)
Definition erases_application_spine (spine : list app_annot) : bool :=
  existsb (fun a => Sort.is_propositional a.(aa_scod)) spine.

Definition elim_input_at (g : genv) (v : valuation) (E : nat -> ZFSet)
    (component : nat) (parameters indices : list term) (scrutinee : term)
    : eliminator_input :=
  {| elim_component := component;
     elim_parameters := map (interp g v E) parameters;
     elim_indices := map (interp g v E) indices;
     elim_scrutinee := interp g v E scrutinee |}.

Definition interp_eliminator_argument (g : genv) (v : valuation) (s : sort)
    (E : nat -> ZFSet) (recur : eliminator_input -> ZFSet)
    (argument : eliminator_argument) : ZFSet :=
  match argument with
  | MethodArgument argument => interp g v E argument
  | MethodHypothesis _ telescope component parameters indices scrutinee =>
    eliminator_hypothesis g v s (List.rev telescope) E (fun E' =>
      recur (elim_input_at g v E' component parameters indices scrutinee))
  end.

(** Apply a constructor's method to the argument and hypothesis values. *)
Definition interp_eliminator_method (g : genv) (v : valuation) (s : sort)
    (E : nat -> ZFSet) (recur : eliminator_input -> ZFSet)
    (method : ZFSet) (arguments : list eliminator_argument) : ZFSet :=
  if Sort.is_propositional s then ∅
  else apps method (map (interp_eliminator_argument g v s E recur) arguments).

(** A branch supplies the method's local position and argument order.
    Its local environment is obtained from the model's constructor decoder. *)
Record eliminator_branch := {
  elim_branch_depth : nat;
  elim_method_position : nat;
  elim_method_arguments : list eliminator_argument
}.

Definition interp_eliminator_branch (g : genv) (v : valuation) (s : sort)
    (ind : inductive) (u : Instance.t) (parameters : list ZFSet)
    (E : nat -> ZFSet) (scrutinee : ZFSet) (recur : eliminator_input -> ZFSet)
    (k : nat) (branch : eliminator_branch) : ZFSet :=
  let fields := g.(g_branch) ind k u v parameters scrutinee in
  let branch_env := ctx_env branch.(elim_branch_depth) fields E in
  interp_eliminator_method g v s branch_env recur
    (branch_env branch.(elim_method_position)) branch.(elim_method_arguments).

Definition interp_eliminator_case (g : genv) (v : valuation) (s : sort)
    (ind : inductive) (u : Instance.t) (parameters : list ZFSet)
    (E : nat -> ZFSet) (scrutinee : ZFSet) (recur : eliminator_input -> ZFSet)
    (branches : list eliminator_branch) : ZFSet :=
  if Sort.is_propositional s then ∅
  else case_sel scrutinee
    (mapi (interp_eliminator_branch g v s ind u parameters E scrutinee recur) branches).

Section EliminatorGraph.
Context (g : genv) (v : valuation) (s : sort) (kn : kername)
  (u : Instance.t) (uniform : list ZFSet).
Context (case_environment : eliminator_input -> nat -> ZFSet)
  (component_branches : nat -> list eliminator_branch).
Context (valid_input : eliminator_input -> SProp)
  (child : eliminator_input -> eliminator_input -> SProp).

Definition eliminator_step (input : eliminator_input)
    (recur : eliminator_input -> ZFSet) : ZFSet :=
  interp_eliminator_case g v s (mkInd kn input.(elim_component)) u
    (uniform ++ input.(elim_parameters)) (case_environment input)
    input.(elim_scrutinee) recur (component_branches input.(elim_component)).

(** The graph is the least relation closed under the constructor step.
    Its value at a valid input is justified by well-founded recursion. *)
Definition interp_eliminator (input : eliminator_input) : ZFSet :=
  rval valid_input child eliminator_step input.

End EliminatorGraph.

End PCUICFixElimGuardSemantics.
