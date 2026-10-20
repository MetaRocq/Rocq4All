(* Distributed under the terms of the MIT license. *)
(** * PROTOTYPE (lazy port, WP-B2): every row, and the drivers to compare

    Not part of any proof.  Three drivers over one problem:
    - [run_old]: the current driver, [TemplateConversion.template_compare];
    - [run_engine_old]: the engine-parameterised block
      ([TemplateConversionEngine.engine_compare]) with the old reducer;
    - [run_engine_lazy]: the same block with [LazyEngine.reduce].
    The harness (harness.ml) calls the extracted [engine_compare] with its
    own instrumented engine closures; these definitions are what it
    extracts and what the in-Rocq checks below run. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionEngine.
From MetaRocq.Lazy Require Import LazyEngine.
From MetaRocq.LazyBench Require Import BenchProblems BenchFamilies BenchRows.
Import ListNotations.

Definition lazy_engine (Σ : E.global_declarations) : nat -> E.context -> T.term -> option T.term :=
  fun n Γ t => LazyEngine.reduce n Σ Γ t.

Definition universes := template_exact_universes.

Definition run_old (p : problem) (fuel : nat) : option bool :=
  template_compare (pb_env p) universes fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_engine (engine : nat -> E.context -> T.term -> option T.term) (p : problem) (fuel : nat) : option bool :=
  engine_compare (pb_env p) universes engine fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_engine_old (p : problem) := run_engine (old_engine (pb_env p) universes) p.
Definition run_engine_lazy (p : problem) := run_engine (lazy_engine (pb_env p)) p.

(** A prototype knob, not part of the plan's design: answer a term whose
    shape is already weak-head normal (a constructor, inductive or sort
    head, an unapplied binder, an assumption head) without calling the
    engine.  The old reducer does this implicitly (it looks at the head
    only); the lazy engine translates the whole term first.  Harness side
    [elazyskip]. *)
Definition whnf_shape (Γ : E.context) (t : T.term) : bool :=
  let '(h, args) := AstUtils.decompose_app t in
  match h with
  | T.tConstruct _ _ _ | T.tInd _ _ | T.tSort _ => true
  | T.tProd _ _ _ | T.tLambda _ _ _ => match args with [] => true | _ => false end
  | T.tRel k => match nth_error Γ k with
    | Some d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end
    | None => false end
  | _ => false
  end.
Definition skip_engine (engine : nat -> E.context -> T.term -> option T.term) : nat -> E.context -> T.term -> option T.term :=
  fun n Γ t => if whnf_shape Γ t then Some t else engine n Γ t.

(** The undecided pairs: both drivers must answer [None]. *)
Definition var_pair : problem :=
  {| pb_env := pb_env row_mul30; pb_ctx := []; pb_type := pb_type row_mul30; pb_sort := Sort.type0;
     pb_left := T.tVar "x"%bs; pb_right := T.tVar "y"%bs; pb_expect := None; pb_fuel := None |}.
Definition fuel_exhausted : problem :=
  {| pb_env := pb_env row_mul100; pb_ctx := []; pb_type := pb_type row_mul100; pb_sort := Sort.type0;
     pb_left := pb_left row_mul100; pb_right := pb_right row_mul100; pb_expect := None; pb_fuel := Some 50 |}.

Definition all_rows : list (String.t * problem) :=
  family_rows ++ quoted_rows ++ [("undecided_var"%bs, var_pair); ("undecided_fuel"%bs, fuel_exhausted)].

(** In-Rocq sanity checks (small rows, [vm_compute], unary fuel). *)
Example beta_8_old : run_old (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example beta_8_engine_old : run_engine_old (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example beta_8_lazy : run_engine_lazy (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_lazy : run_engine_lazy row_mul30 5000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_neq_lazy : run_engine_lazy row_mul30_neq 5000 = Some false. Proof. vm_compute. reflexivity. Qed.
