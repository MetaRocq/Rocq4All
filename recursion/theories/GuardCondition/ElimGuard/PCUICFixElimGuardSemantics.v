(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory ModelFix.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters.

Import PCUICEnvironment.

(** A method receives ordinary arguments and recursive hypotheses.
    [source_position] indexes the constructor's declaration context before
    inserting induction hypotheses. The parameter, index, and scrutinee
    terms are scoped under the hypothesis's local telescope. *)
Inductive eliminator_argument : Type :=
| MethodArgument (argument : term)
| MethodHypothesis (source_position : nat) (telescope : context) (component : nat)
    (parameters indices : list term) (scrutinee : term).

(** A branch supplies the method's local position and argument order.
    Its local environment is obtained from the model's constructor decoder. *)
Record eliminator_branch := {
  elim_branch_depth : nat;
  elim_method_position : nat;
  elim_method_arguments : list eliminator_argument
}.

Module PCUICFixElimGuardSemantics (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L PCUICEnvironment PCUICUniformParameters OptionMonadNotation.

(** Uniform parameters, motives and methods are fixed during recursion.
    The component, non-uniform parameters and indices can change. *)
Record eliminator_input := {
  elim_component : nat;
  elim_parameters : list ZFSet;
  elim_indices : list ZFSet;
  elim_scrutinee : ZFSet
}.

(** Evaluate the leading abstractions using the argument tuple of the type.
    Local definitions use their respective values on the type and body sides. *)
Fixpoint elim_body_at (g : genv) (v : valuation) (ty body : term)
    (E : nat -> ZFSet) (inputs : ZFSet) : ZFSet :=
  match ty, body with
  | tProd _ _ sB _ B, tLambda _ _ _ _ _ b =>
    if Sort.is_propositional sB then ∅
    else elim_body_at g v B b (scons (pfst inputs) E) (psnd inputs)
  | tLetIn _ _ _ _ B _, tLetIn _ _ value _ b _ =>
    elim_body_at g v B b (scons (interp g v E value) E) inputs
  | _, _ => unc ty (interp g v E body) inputs
  end.

Section FixSolution.
Context (g : genv) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint).

Definition eliminator_values (recur : nat -> ZFSet -> ZFSet) : list ZFSet :=
  map (fun k => cur g v (fdty mfix k) E (recur k)) (seq 0 #|mfix|).

(** Evaluate the accepted body with the curried candidate values in its
    fixpoint context. This keeps every annotation of the actual body. *)
Definition actual_eliminator_step (k : nat) (inputs : ZFSet)
    (recur : nat -> ZFSet -> ZFSet) : ZFSet :=
  let values := eliminator_values recur in
  let body_env := ctx_env #|mfix| (List.rev values) E in
  elim_body_at g v (fdty mfix k) (fdbody mfix k) body_env inputs.

End FixSolution.

(** Construct the smaller input using only the raw constructor declaration
    and its decoded field values. *)
Definition raw_field_input g v u kn mib ctor params fields q (field : context_decl) component head_args tuple :
    eliminator_input :=
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => field_values (S q + j) in
  let ty := field.(decl_type) in
  let args := map (interp g w (denv g w ty F tuple)) head_args in
  let varying := skipn (count_uniform_parameters kn mib) args in
  let nnonuniform := mib.(ind_npars) - count_uniform_parameters kn mib in
  {| elim_component := component;
     elim_parameters := firstn nnonuniform varying;
     elim_indices := skipn nnonuniform varying;
     elim_scrutinee := unc ty (field_values q) tuple |}.

(** A branch hypothesis uses the raw field's local types and lets.
    Its erasure is governed by the motive, which can differ from the
    sort of the field's output. *)
Fixpoint raw_hypothesis_curry g w (s : sort) ty E (leaf : ZFSet -> ZFSet) : ZFSet :=
  match ty with
  | tProd _ _ _ dom codom =>
      if Sort.is_propositional s then ∅
      else lam (interp g w E dom) (fun a =>
        raw_hypothesis_curry g w s codom (scons a E) (fun args => leaf ⟨ a ; args ⟩))
  | tLetIn _ _ value _ body _ =>
      raw_hypothesis_curry g w s body (scons (interp g w E value) E) leaf
  | _ => leaf ∅
  end.

Definition raw_field_hypothesis g v u kn mib ctor params fields q field component head_args s
    (recur : eliminator_input -> ZFSet) : ZFSet :=
  let w := subst_instance_valuation u v in
  let values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => values (S q + j) in
  raw_hypothesis_curry g w s field.(decl_type) F (fun tuple =>
    recur (raw_field_input g v u kn mib ctor params fields q field component head_args tuple)).

(** Retrieve the constructor argument and its inductive arguments from
    the position retained by the checked branch descriptor. *)
Definition raw_hypothesis_source (ctor : constructor_body) (source_position : nat)
    : option (context_decl * list term) :=
  let* arg := nth_error ctor.(cstr_args) source_position in
  match PCUICEliminators.decompose_prod_decls arg.(decl_type) arg.(decl_sort) with
  | (_, tInd _ _ head_args, _) => Some (arg, head_args)
  | _ => None
  end.

(** Ordinary method arguments use the decoded branch environment. Recursive
    arguments use the raw constructor telescope to build their hypotheses. *)
Definition raw_method_argument g v u kn mib ctor params fields s branch_environment
    (recur : eliminator_input -> ZFSet) (arg : eliminator_argument) : ZFSet :=
  match arg with
  | MethodArgument arg => interp g v branch_environment arg
  | MethodHypothesis source_position _ component _ _ _ =>
    match raw_hypothesis_source ctor source_position with
    | Some (field, head_args) =>
      raw_field_hypothesis g v u kn mib ctor params fields source_position field component head_args s recur
    | None => ∅
    end
  end.

(** Apply the constructor method to its arguments in interleaved order. *)
Definition raw_constructor_step g v u kn mib ctor params fields s branch_environment
    (descriptor : eliminator_branch) (recur : eliminator_input -> ZFSet) :=
  if Sort.is_propositional s then ∅
  else apps (branch_environment descriptor.(elim_method_position))
    (map (raw_method_argument g v u kn mib ctor params fields s branch_environment recur)
      descriptor.(elim_method_arguments)).

End PCUICFixElimGuardSemantics.
