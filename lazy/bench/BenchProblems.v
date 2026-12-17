(* Distributed under the terms of the MIT license. *)
(** * PROTOTYPE (lazy port, WP-B2): the shape of a benchmark row

    Not part of any proof.  A row is a conversion problem for the direct
    Template driver, [template_compare Σ universes fuel Γ A s t u]:
    declarations, context, type, sort, the two sides, the verdict Rocq
    gives (None: the driver is expected to answer None), and an optional
    fuel (default: the harness's). *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast.
Import ListNotations.
Module T := Ast.
Module E := Ast.Env.

Record problem := mkProblem {
  pb_env : E.global_declarations;
  pb_ctx : E.context;
  pb_type : T.term;
  pb_sort : sort;
  pb_left : T.term;
  pb_right : T.term;
  pb_expect : option bool;
  pb_fuel : option nat }.

(** Numerals built at run time instead of quoted as literals. *)
Definition bench_nat_ind : inductive :=
  {| inductive_mind := (MPfile ["Datatypes"%bs; "Init"%bs; "Corelib"%bs], "nat"%bs); inductive_ind := 0 |}.
Fixpoint quote_nat (n : nat) : T.term :=
  match n with
  | 0 => T.tConstruct bench_nat_ind 0 []
  | S n => T.tApp (T.tConstruct bench_nat_ind 1 []) [quote_nat n]
  end.
Definition quote_nat_N (n : N) : T.term := quote_nat (N.to_nat n).

(** [inst k t ks]: [t] is a quoted [fun k1 .. kk => body]; the body with
    [quote_nat] of [ks] substituted for [k1 .. kk]. *)
Fixpoint strip_lambdas (k : nat) (t : T.term) : T.term :=
  match k, t with
  | S k, T.tLambda _ _ b => strip_lambdas k b
  | _, _ => t
  end.
Definition inst (k : nat) (t : T.term) (ks : list N) : T.term :=
  T.subst (List.rev (List.map quote_nat_N ks)) 0 (strip_lambdas k t).

Definition quoted_problem (Σ : E.global_env) (l r A : T.term) (expect : option bool) : problem :=
  {| pb_env := E.declarations Σ; pb_ctx := []; pb_type := A; pb_sort := Sort.type0;
     pb_left := l; pb_right := r; pb_expect := expect; pb_fuel := None |}.
