(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateClosureSyntax TemplateClosureComparison.
From Stdlib Require Import List.
Import ListNotations TemplateClosure.
Module TemplateClosureComparisonTests.
Local Definition anonymous := {|binder_name:=nAnon;binder_relevance:=Relevant|}.
Local Definition irrelevant := {|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Local Definition same := TemplateClosureComparison.same.
Example relative : same 1(raw(tRel 0))(raw(tRel 0))=true.
Proof. vm_compute;reflexivity. Qed.
Example different_relative : same 8(raw(tRel 0))(raw(tRel 1))=false.
Proof. vm_compute;reflexivity. Qed.
Example no_work : same 0(raw(tRel 0))(raw(tRel 0))=false.
Proof. vm_compute;reflexivity. Qed.
Example captured_binder : same 32
 (suspended[raw(tRel 5)]0(raw(tLambda anonymous(tRel 0)(tRel 1))))
 (raw(tLambda anonymous(tRel 5)(tRel 6)))=true.
Proof. vm_compute;reflexivity. Qed.
Example relevance_matters : same 32(raw(tLambda anonymous(tRel 0)(tRel 0)))
 (raw(tLambda irrelevant(tRel 0)(tRel 0)))=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_spine_is_exact : same 16(raw_applied(raw(tRel 0))[])(raw(tRel 0))=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_spine_is_exact : same 32(raw(tApp(tApp(tRel 0)[tRel 1])[tRel 2]))
 (raw(tApp(tRel 0)[tRel 1;tRel 2]))=false.
Proof. vm_compute;reflexivity. Qed.
Example flattened_application : same 32(applied(raw(tApp(tRel 0)[tRel 1]))[raw(tRel 2)])
 (raw(tApp(tRel 0)[tRel 1;tRel 2]))=true.
Proof. vm_compute;reflexivity. Qed.
Example syntax_comparison_does_not_reduce : same 32(raw(tApp(tLambda anonymous(tRel 0)(tRel 0))[tRel 2]))
 (raw(tRel 2))=false.
Proof. vm_compute;reflexivity. Qed.
Example global_work_budget : same 1(raw(tProd anonymous(tRel 0)(tRel 1)))
 (raw(tProd anonymous(tRel 0)(tRel 1)))=false.
Proof. vm_compute;reflexivity. Qed.
Example global_work_sufficient : same 3(raw(tProd anonymous(tRel 0)(tRel 1)))
 (raw(tProd anonymous(tRel 0)(tRel 1)))=true.
Proof. vm_compute;reflexivity. Qed.
End TemplateClosureComparisonTests.
