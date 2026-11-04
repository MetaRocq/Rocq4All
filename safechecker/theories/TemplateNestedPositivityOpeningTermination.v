(* Distributed under the terms of the MIT license. *)
(** Separate computation within fields from repeated container opening.
    An opening frontier consists of any finite sequence of non-opening calls
    followed by one opening. The accessibility split is an equivalence for the
    existing inspection relation; it neither strengthens its obligations nor
    claims universal termination of well-typed inputs. Computation accessibility
    follows from the existing source-normalization results. The opening measure
    is the boundary bound each request carries: the checker opens a container
    only below the bound of the enclosing opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction TemplateNestedPositivityFresh TemplateNestedPositivityCandidateSearch TemplateNestedPositivityAbstractionCandidates PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityTotal TemplateNestedPositivityExhaustive PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality Relations Operators_Properties
 Wellfounded.Inclusion Wellfounded.Inverse_Image Wellfounded.Transitive_Closure.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_inspection_term q : Ast.term :=
 match q with
 | nt_argument _ _ _ _ t | nt_constructor _ _ _ _ _ _ _ t => t
 | _ => Ast.tRel 0 end.
Definition nested_opens_container child parent : bool :=
 match parent,child with
 | nt_argument _ _ _ _ _,nt_constructor _ _ _ _ _ _ _ _ => true
 | _,_ => false end.
Definition nested_computation_descent declarations kn child parent : Prop :=
 nested_inspection_descent declarations kn child parent /\
 nested_opens_container child parent=false.

Lemma nested_path_accessible {A}(R:A->A->Prop) x y :
 clos_refl_trans A R x y -> Acc R y -> Acc R x.
Proof.
 intro path. induction path;intro normal.
 - eapply Acc_inv; eassumption.
 - exact normal.
 - now apply IHpath1,IHpath2.
Qed.

(** The bound a request carries; requests outside inspection carry none. *)
Definition nested_request_bound q : nested_bound :=
 match q with
 | nt_argument _ bound _ _ _ | nt_constructor _ bound _ _ _ _ _ _ => bound
 | _ => None end.

