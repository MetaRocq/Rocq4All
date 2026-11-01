(* Distributed under the terms of the MIT license. *)
(** A limitation of the current actual-argument opening rule. This file records
    acceptance, not soundness: checking a container at one nonuniform argument
    does not justify its recursive calls at different arguments. The container
    below is kernel checked and quoted; it is not a metadata-only fixture.

    The round-trip impossibility is an axiom-free diagonal argument. It rules
    out treating the accepted shape as an ordinary nested inductive with its
    constructor/case computation law. The host kernel rejects that declaration.
    A repaired opening rule must check the remaining parameters generically. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivityTests.
From MetaRocq.Template Require Import Loader Ast TemplateMonad.Common TemplateMonad.Core.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTests TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Bool.
Import MRMonadNotation.

Unset Implicit Arguments.
Module NonuniformContainer.
Inductive shifting (A : Type) (F : Type -> Type) : Type :=
 | stop : shifting A F
 | step : F A -> shifting A (fun X => X -> bool) -> shifting A F.
Fail Inductive bad : Type := wrap : shifting bad (fun X => X) -> bad.

Section NoRoundTrip.
Variable D : Type.
Variable roll : shifting D (fun X => X) -> D.
Variable unroll : D -> shifting D (fun X => X).
Hypothesis unroll_roll : forall x, unroll (roll x) = x.
Definition default := roll (stop _ _).
Definition encode (f : D -> bool) :=
 roll (step _ _ default (step _ _ f (stop _ _))).
Definition call (d x : D) := match unroll d with
 | @stop _ _ => false
 | @step _ _ _ inner => match inner with
   | @stop _ _ => false | @step _ _ f _ => f x end end.
Lemma call_encode f x : call (encode f) x = f x.
Proof. unfold call, encode. rewrite unroll_roll. reflexivity. Qed.
Theorem no_constructor_case_roundtrip : False.
Proof.
 pose (d := encode (fun x => negb (call x x))).
 pose proof (call_encode (fun x => negb (call x x)) d) as equal.
 change (call d d = negb (call d d)) in equal.
 destruct (call d d); discriminate.
Qed.
End NoRoundTrip.
End NonuniformContainer.
Set Implicit Arguments.

MetaRocq Run (p <- tmQuoteRecTransp NonuniformContainer.shifting false ;;
 tmDefinition "nnc_quoted" p).
Definition nnc_ind := match nnc_quoted.2 with
 | Ast.tInd ind _ => ind | _ => nested_test_ind "invalid" end.
Definition nnc_identity := Ast.tLambda nested_test_name (Ast.tSort Sort.type0) (Ast.tRel 0).
Example current_search_accepts_unsafe_nonuniform_specialization :
 nt_run nnc_quoted.1.(Ast.Env.declarations) 0
   (Ast.mkApps (Ast.tInd nnc_ind []) [nt_self;nnc_identity]) ↦ true.
Proof. nested_exec. Qed.
Example generic_nonuniform_parameter_exposes_obstruction :
 nt_run nnc_quoted.1.(Ast.Env.declarations) 1
   (Ast.mkApps (Ast.tInd nnc_ind []) [nt_self;Ast.tRel 0]) ↦ false.
Proof. nested_exec. Qed.
