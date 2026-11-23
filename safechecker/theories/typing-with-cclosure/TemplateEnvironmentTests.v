(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateClosureTests
 TemplateClosureEnvironment TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentMemo TemplateEnvironmentMemoState TemplateEnvironmentResume TemplateEnvironmentSchedule.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentMemo TemplateEnvironmentMemoState.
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
Definition family:inductive:={|inductive_mind:=(MPfile [],"projection"%bs);inductive_ind:=0|}.
Definition field:projection:={|proj_ind:=family;proj_npars:=2;proj_arg:=1|}.
Definition constructor:=tConstruct family 0 [].
Example projection_offsets_and_lazy_fields:
 run [](tProj field(tApp constructor[tApp omega[omega];tRel 999;ty;ty]))=Some ty.
Proof. vm_compute;reflexivity. Qed.
Definition first_field:projection:={|proj_ind:=family;proj_npars:=0;proj_arg:=0|}.
Example projection_preserves_application_stack:
 run [](tApp(tProj first_field(tApp constructor[lambda(tRel 0)]))[ty])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example nested_projection_frames:
 run [](tProj first_field(tProj first_field(tApp constructor[tApp constructor[ty]])))=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example projection_missing_field_declines:
 run [](tProj field(tApp constructor[ty]))=None.
Proof. vm_compute;reflexivity. Qed.
Example projection_wrong_family_declines:
 run [](tProj first_field(tApp(tConstruct {|inductive_mind:=(MPfile [],"other"%bs);inductive_ind:=0|}0[])[ty]))=None.
Proof. vm_compute;reflexivity. Qed.
Definition fix_type:=tProd name ty ty.
Definition fixed body:=tFix[{|TemplateBasicAst.dname:=name;TemplateBasicAst.dtype:=fix_type;TemplateBasicAst.dbody:=lambda body;TemplateBasicAst.rarg:=0|}]0.
Definition memo_run term:=option_map(fun answer=>process_readback(proj1_sig answer))
 (fst(TemplateEnvironmentMemo.run [] universes [](fun _ _=>false)128(seeking(fresh term)[])
  (TemplateEnvironmentMemoState.empty [] universes []))).
Example closed_fix_constant:memo_run(tApp(fixed ty)[constructor])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example closed_fix_argument:memo_run(tApp(fixed(tRel 0))[constructor])=Some constructor.
Proof. vm_compute;reflexivity. Qed.
Example closed_fix_normalizes_demanded_argument:
 memo_run(tApp(fixed ty)[tApp(lambda(tRel 0))[constructor]])=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example closed_fix_missing_argument:memo_run(fixed ty)=Some(fixed ty).
Proof. vm_compute;reflexivity. Qed.
Example closed_fix_open_body_declines:memo_run(tApp(fixed(tRel 2))[constructor])=None.
Proof. vm_compute;reflexivity. Qed.
Example closed_fix_missing_relevance:
 memo_run(tApp(tFix[{|TemplateBasicAst.dname:=name;TemplateBasicAst.dtype:=ty;TemplateBasicAst.dbody:=lambda ty;TemplateBasicAst.rarg:=0|}]0)[constructor])=None.
Proof. vm_compute;reflexivity. Qed.
Fixpoint casts(n:nat):term:=match n with 0=>ty|S n=>tCast(casts n)Cast ty end.
Definition initial:=seeking(fresh(casts 12))[].
Example slice_preserves_residual:
 match fst(TemplateEnvironmentResume.slice [] universes [](fun _ _=>false)4 initial
  (TemplateEnvironmentMemoState.empty [] universes []))with
 |exist (TemplateEnvironmentResume.suspended residual) _=>configuration_readback residual=casts 8
 |_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example zero_slice_suspends_original:
 match fst(TemplateEnvironmentResume.slice [] universes [](fun _ _=>false)0 initial
  (TemplateEnvironmentMemoState.empty [] universes []))with
 |exist (TemplateEnvironmentResume.suspended residual) _=>residual=initial
 |_=>False end.
Proof. reflexivity. Qed.
Example final_slice_completes:
 match fst(TemplateEnvironmentResume.slice [] universes [](fun _ _=>false)32 initial
  (TemplateEnvironmentMemoState.empty [] universes []))with
 |exist (TemplateEnvironmentResume.finished result) _=>process_readback result=ty
 |_=>False end.
Proof. vm_compute;reflexivity. Qed.
Definition scheduled_run work rounds term:=
 match TemplateEnvironmentSchedule.resume [] universes [](fun _ _=>false)
  (o_ret tt:orec unit(fun _=>unit)unit)work rounds(seeking(fresh term)[])
  (TemplateEnvironmentMemoState.empty [] universes [])with
 |o_ret(Some answer,_)=>Some(process_readback(proj1_sig answer))|_=>None end.
Fixpoint constructor_casts(n:nat):term:=match n with 0=>constructor|S n=>tCast(constructor_casts n)Cast ty end.
Definition long_demand:=tApp(fixed ty)[constructor_casts 30].
Example nested_demand_single_slice_declines:scheduled_run 8 0 long_demand=None.
Proof. vm_compute;reflexivity. Qed.
Example nested_demand_resumes:
 scheduled_run 8 12(tApp(fixed ty)[tApp(fixed(tRel 0))[constructor_casts 30]] )=Some ty.
Proof. vm_compute;reflexivity. Qed.
Example scheduled_divergence_declines:scheduled_run 8 12(tApp omega[omega])=None.
Proof. vm_compute;reflexivity. Qed.
End Tests.
End TemplateEnvironmentTests.
