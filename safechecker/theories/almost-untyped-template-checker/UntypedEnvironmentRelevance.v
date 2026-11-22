(* Distributed under the terms of the MIT license. *)
(** Relevance depends on binder annotations, never on a captured binder's type.
    Inspecting it therefore need not reify the operand or its environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateEnvironmentClosure TemplateEnvironmentComparison.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentComparison.
Module UntypedEnvironmentRelevance.
Lemma relative_names (first second:Ast.Env.context) index:
 map TemplateBasicAst.decl_name first=map TemplateBasicAst.decl_name second->
 option_map(fun d=>d.(TemplateBasicAst.decl_name).(binder_relevance))(nth_error first index)=
 option_map(fun d=>d.(TemplateBasicAst.decl_name).(binder_relevance))(nth_error second index).
Proof.
 induction first as[|d first IH]in second,index|-*;destruct second as[|e second];cbn;try discriminate.
 - destruct index;reflexivity.
 - intro same;injection same as names rest;destruct index;cbn;[now rewrite names|now apply IH].
Qed.
Lemma context_names declarations t(first second:Ast.Env.context):
 map TemplateBasicAst.decl_name first=map TemplateBasicAst.decl_name second->
 Untyped.template_relevance declarations first t=Untyped.template_relevance declarations second t.
Proof.
 revert t first second;fix IH 1;intros t first second names;
 destruct t;cbn[Untyped.template_relevance];try reflexivity;
 try(apply IH;exact names);
 try(apply IH;cbn[map];now f_equal).
 apply relative_names;exact names.
Qed.
Lemma relevance_apps declarations context function arguments:
 Untyped.template_relevance declarations context(Ast.mkApps function arguments)=
 Untyped.template_relevance declarations context function.
Proof. destruct arguments;[reflexivity|];destruct function;reflexivity. Qed.
Fixpoint inspect declarations work context c:=match work with
 |0=>None
 |S work=>match view(S work)c with
   |Some(hrel index)=>option_map(fun d=>d.(TemplateBasicAst.decl_name).(binder_relevance))(nth_error context index)
   |Some(hlambda name _ body)|Some(hlet name _ _ body)=>
      inspect declarations work(Ast.Env.vass name(tSort sProp)::context)body
   |Some(hprod _ _ _)=>Some Relevant
   |Some(hcast value _ _)=>inspect declarations work context value
   |Some(happ function _)=>inspect declarations work context function
   |Some(hproj projection _)=>Untyped.template_relevance declarations context(tProj projection(tRel 0))
   |Some(boundary value)=>Untyped.template_relevance declarations context value
   |None=>None end end.
Theorem inspect_exact declarations work context c relevance:
 inspect declarations work context c=Some relevance->
 Untyped.template_relevance declarations context(readback c)=Some relevance.
Proof.
 induction work as[|work IH]in context,c,relevance|-*;[discriminate|].
 cbn[inspect];destruct(view(S work)c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(view_exact _ _ _ seen);destruct h;cbn[head_readback Untyped.template_relevance].
 - trivial.
 - intro found;pose proof(IH _ _ _ found)as equal.
   rewrite (context_names declarations(readback body)(Ast.Env.vass name(tSort sProp)::context)(Ast.Env.vass name(readback domain)::context)eq_refl)in equal;exact equal.
 - trivial.
 - intro found;pose proof(IH _ _ _ found)as equal.
   rewrite (context_names declarations(readback body)(Ast.Env.vass name(tSort sProp)::context)(Ast.Env.vdef name(readback value)(readback domain)::context)eq_refl)in equal;exact equal.
 - apply IH.
 - rewrite relevance_apps;apply IH.
 - trivial.
 - trivial.
Qed.
End UntypedEnvironmentRelevance.
