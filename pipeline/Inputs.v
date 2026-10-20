(* Distributed under the terms of the MIT license. *)
(** * Test inputs of the extracted pipeline

    [export_tests] prints, with the extracted [print_env], the environments
    the test suites quote, two ill-typed environments, and a synthetic
    environment whose size is a parameter.  The test inputs thus come from
    the verified printer.  The extraction command for the executable is
    here too, so that [checker.exe] does not link the test data. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames Universes BasicAst.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateEtaSPropTests.
From MetaRocq.Export Require ExportEnv ExportTests.
From MetaRocq.Pipeline Require Import Driver.
Import ListNotations.
Local Open Scope bs_scope.

Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.

(** [nat]'s environment extended by one constant. *)
Definition nat_with (name : ident) (ty : Ast.term) (body : option Ast.term) :
    Ast.Env.global_env :=
  let Σ := ExportTests.quoted_nat.1 in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := ((MPfile ["Driver"], name),
       Ast.Env.ConstantDecl {| Ast.Env.cst_type := ty; Ast.Env.cst_body := body;
         Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |})
       :: Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

(** Negative controls: [O] applied to [O], and a type with a free variable. *)
Definition env_ill_typed : Ast.Env.global_env :=
  nat_with "ill_typed" (Ast.tInd nat_ind [])
    (Some (Ast.tApp (Ast.tConstruct nat_ind 0 []) [Ast.tConstruct nat_ind 0 []])).
Definition env_unbound : Ast.Env.global_env := nat_with "unbound" (Ast.tRel 0) None.

(** A larger environment: list and arithmetic lemmas with their closure. *)
MetaRocq Quote Recursively Definition quoted_stdlib :=
  (@List.app_assoc, @List.rev_involutive, @List.rev_app_distr, @List.length_app,
   @List.map_map, PeanoNat.Nat.add_comm, PeanoNat.Nat.add_assoc,
   PeanoNat.Nat.mul_comm, PeanoNat.Nat.le_trans).

(** A synthetic environment over [nat] and [Nat.add], for timing: [c n]
    adds its argument to the results of up to [width] earlier constants,
    through a [let]. *)
Definition add_kn : kername :=
  match ExportTests.quoted_add.2 with Ast.tConst kn _ => kn | _ => nat_kn end.
Definition synth_kn (i : nat) : kername := (MPfile ["Synthetic"], "c" ++ string_of_nat i).
Definition rel_name (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition tnat : Ast.term := Ast.tInd nat_ind [].
Definition tadd (a b : Ast.term) : Ast.term := Ast.tApp (Ast.tConst add_kn []) [a; b].

Definition synth_body (width i : nat) : Ast.term :=
  let calls := map (fun j => Ast.tApp (Ast.tConst (synth_kn (i - S j)) []) [Ast.tRel 0])
    (seq 0 (min width i)) in
  Ast.tLambda (rel_name "x") tnat
    (Ast.tLetIn (rel_name "y") (fold_right tadd (Ast.tRel 0) calls) tnat
      (tadd (Ast.tRel 0) (Ast.tApp (Ast.tConstruct nat_ind 1 []) [Ast.tRel 1]))).

Definition synthetic_env (width n : nat) : Ast.Env.global_env :=
  let Σ := ExportTests.quoted_add.1 in
  let decl i := (synth_kn i, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd (rel_name "x") tnat tnat;
       Ast.Env.cst_body := Some (synth_body width i);
       Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |}) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := List.app (rev_map decl (seq 0 n)) Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

Definition test_environments : list (string * Ast.Env.global_env) :=
  [("identity", TemplateQuoteCheck.quoted_identity.1);
   ("nat", TemplateQuoteCheck.quoted_nat.1);
   ("two", TemplateQuoteCheck.quoted_two.1);
   ("function_eta", quoted_function_eta.1);
   ("record_eta", quoted_record_eta.1);
   ("sprop_transport", quoted_sprop_transport.1);
   ("positivity_cache", quoted_positivity_cache.1);
   ("nested_positivity_cache", quoted_nested_positivity_cache.1);
   ("add", ExportTests.quoted_add.1);
   ("vector", ExportTests.quoted_vector.1);
   ("le_trans", ExportTests.quoted_le_n_S.1);
   ("point", ExportTests.quoted_point.1);
   ("universes", ExportTests.quoted_universes.1);
   ("mutual", ExportTests.quoted_mutual.1);
   ("cofix", ExportTests.quoted_cofix.1);
   ("inverted", ExportTests.quoted_inverted.1);
   ("stdlib", quoted_stdlib.1);
   ("synthetic_500", synthetic_env 8 500);
   ("synthetic_2000", synthetic_env 8 2000);
   ("bad_ill_typed", env_ill_typed);
   ("bad_unbound", env_unbound)].

Definition export_tests : list (string * string) :=
  map (fun '(name, Σ) => (name, ExportEnv.print_env Σ)) test_environments.

Set Extraction Output Directory "extracted".
(* [Driver.run_checker] is the executable's entry point. *)
Separate Extraction run_checker export_tests.
