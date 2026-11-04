(* Distributed under the terms of the MIT license. *)
(** SProp uniformity boundary without a permissive guard or divergent term.
    Two variables of the same SProp type are convertible, but the selected
    reduction relation does not identify them. The executable helper and its
    recursive-head abstraction caller reject the nonuniform argument.
    Substituting proof-irrelevant conversion for uniformity would therefore
    change the current criterion. All typing results hold for any guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivityNormalization TemplateDirectPositivityReduction PCUICPositivityTypedReduction TemplateConversionFoundations TemplateConversionEnvironmentModel.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section ProofVariables.
Context {gc:GuardChecker}.
Let Σ:global_env_ext:=empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|}.
Definition proof_type_name:aname:={|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition proof_value_name:aname:={|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Definition proof_type_decl:=vass proof_type_name (Sort.super sSProp)(tSort sSProp).
Definition proof_first_decl:=vass proof_value_name sSProp(tRel 0).
Definition proof_second_decl:=vass proof_value_name sSProp(tRel 1).
Definition proof_variables_context:context:=[proof_second_decl;proof_first_decl;proof_type_decl].
Lemma proof_type_context:wf_local Σ[proof_type_decl].
Proof.
 constructor;[constructor|]. split;[exact tt|]. exists(Sort.super sSProp). split.
 - apply type_Sort;[constructor|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_first_context:wf_local Σ[proof_first_decl;proof_type_decl].
Proof.
 constructor;[exact proof_type_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_type_decl](tRel 0)(lift0 1(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_type_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_local:wf_local Σ proof_variables_context.
Proof.
 constructor;[exact proof_first_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_first_decl;proof_type_decl](tRel 1)(lift0 2(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_first_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_sorted:typing Σ proof_variables_context(tRel 2)(tSort sSProp).
Proof.
 change(typing Σ proof_variables_context(tRel 2)(lift0 3(tSort sSProp))).
 apply type_Rel with(decl:=proof_type_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_first:typing Σ proof_variables_context(tRel 1)(tRel 2).
Proof.
 change(typing Σ proof_variables_context(tRel 1)(lift0 2(tRel 0))).
 apply type_Rel with(decl:=proof_first_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_second:typing Σ proof_variables_context(tRel 0)(tRel 2).
Proof.
 change(typing Σ proof_variables_context(tRel 0)(lift0 1(tRel 1))).
 apply type_Rel with(decl:=proof_second_decl);[exact proof_variables_local|reflexivity].
Qed.
End ProofVariables.

