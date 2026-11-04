(* Distributed under the terms of the MIT license. *)
(** The computational descent visited by raw abstraction: head reduction and
    the children it inspects. Accessibility of this relation is a proof-only
    normalization premise; no bound is passed to the worker. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityUniform PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.

Inductive nested_abstraction_descent declarations : Ast.term -> Ast.term -> Prop :=
| nad_product_domain na A B : nested_abstraction_descent declarations A (Ast.tProd na A B)
| nad_product_body na A B : nested_abstraction_descent declarations B (Ast.tProd na A B)
| nad_lambda_domain na A B : nested_abstraction_descent declarations A (Ast.tLambda na A B)
| nad_lambda_body na A B : nested_abstraction_descent declarations B (Ast.tLambda na A B)
| nad_argument t ind u args arg : AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 In arg args -> nested_abstraction_descent declarations arg t
| nad_reduction t next : direct_positivity_reduct declarations t=Some next ->
 nested_abstraction_descent declarations next t.

Lemma nested_abstraction_reduction_accessible declarations t :
 Acc(nested_abstraction_descent declarations) t ->
 Acc(fun next source=>direct_positivity_reduct declarations source=Some next) t.
Proof.
 intro accessible. induction accessible as [t children ih].
 constructor. intros next step. apply ih. now constructor.
Qed.

(** Structural accessibility for the inspected source shapes. *)
Lemma nested_accessible_product declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tProd na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_lambda declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tLambda na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_inductive declarations ind u args
 (children:All(Acc(nested_abstraction_descent declarations)) args) :
 Acc(nested_abstraction_descent declarations)(Ast.mkApps(Ast.tInd ind u) args).
Proof.
 constructor. intros next edge. remember(Ast.mkApps(Ast.tInd ind u) args) as source eqn:form in edge.
 destruct edge as [na A B|na A B|na A B|na A B|t ind' u' args' arg shape member|t next step].
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - subst t. rw (AstUtils.decompose_app_mkApps (Ast.tInd ind u) args ltac:(reflexivity)) in shape.
   injection shape as <- <- <-. destruct(All_In _ _ _ member children) as [accessible]. exact accessible.
 - subst t. destruct args; discriminate step.
Qed.
