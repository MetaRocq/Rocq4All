(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateClosureTests
 TemplateClosureEnvironment TemplateEnvironmentClosure TemplateEnvironmentMachine.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentMachine.
Module TemplateEnvironmentTests.
Definition name:=closure_test_name.
Definition ty:=closure_test_type.
Definition lambda body:=tLambda name ty body.
Definition omega:=lambda(tApp(tRel 0)[tRel 0]).
Section Tests.
Variable universes:template_universe_comparison.
Definition run context term:=option_map process_readback(evaluate [] universes context(fun _ _=>false)64(fresh term)).
Example identity_beta:run [](tApp(lambda(tRel 0))[ty])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example two_binders:run [](tApp(lambda(lambda(tRel 1)))[ty;tApp omega[omega]])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example let_keeps_arbitrary_capture_lazy:
 run [](tLetIn name(tApp omega[omega])ty ty)=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example captured_function:
 run [](tApp(lambda(tApp(tRel 0)[ty]))[lambda(tRel 0)])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example nested_function:
 run [](tApp(tApp(lambda(lambda(tRel 1)))[ty])[tApp omega[omega]])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Definition context:Ast.Env.context:=[TemplateBasicAst.mkdecl name None ty;TemplateBasicAst.mkdecl name None ty].
Example neutral_spine:
 run context(tApp(tRel 1)[tApp omega[omega]])=Some(tApp(tRel 1)[tApp omega[omega]]).
Proof. vm_compute;reflexivity. Qed.
Example shifted_environment:
 readback(make(tRel 1)(under_binder(captured(fresh(tRel 4))(identity 0)) ))=tRel 5.
Proof. vm_compute;reflexivity. Qed.
Example capture_below_binder:
 run context(tApp(lambda(lambda(tRel 1)))[tRel 1])=Some(lambda(tRel 2)).
Proof. vm_compute;reflexivity. Qed.
Example zero_work_declines:evaluate [] universes [](fun _ _=>false)0(fresh(tApp(lambda(tRel 0))[ty]))=None.
Proof. reflexivity. Qed.
Example divergence_declines:run [](tApp omega[omega])=None.
Proof. vm_compute;reflexivity. Qed.
Example missing_variable_declines:run [](tRel 999)=None.
Proof. vm_compute;reflexivity. Qed.
Example full_normalization_of_flat_spine:
 run context(tApp(tApp(tRel 0)[ty])[ty])=Some(tApp(tRel 0)[ty;ty]).
Proof. vm_compute;reflexivity. Qed.
End Tests.
End TemplateEnvironmentTests.
