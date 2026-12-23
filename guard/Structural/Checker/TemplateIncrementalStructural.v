(* Distributed under the terms of the MIT license. *)
(** Structural instances of the generic incremental verdict theorems. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateDirectInductiveCorrectness TemplateExportPipeline TemplateSealedKernel
  TemplateLNSealedKernel TemplateIncrementalLeanSealed TemplateIncrementalLeanLN.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardBodyStable.

(** The structural guard discharges [GuardBodyStable]. *)
Corollary incremental_lean_sealed_verdict_structural {tgc : TemplateGuardChecker} sprop
 (certificate : @direct_kernel_environment_certificate structural_guard_checker tgc sprop) source payload :
 incremental_lean_sealed_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_sealed_kernel_environment sprop raw ↦ Some stored /\
   @kernel_checked structural_guard_checker stored /\ @kernel_checked structural_guard_checker checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 exact (incremental_lean_sealed_verdict_checked (gc:=structural_guard_checker)
   (fun cf => structural_guard_body_stable) sprop certificate source payload).
Qed.

(** The structural guard discharges [GuardBodyStable]. *)
Corollary incremental_lean_ln_verdict_structural {tgc : TemplateGuardChecker} sprop
 (certificate : @direct_kernel_environment_certificate structural_guard_checker tgc sprop) source payload :
 incremental_lean_ln_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_ln_sealed_kernel_environment sprop raw ↦ Some stored /\
   @kernel_checked structural_guard_checker stored /\ @kernel_checked structural_guard_checker checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 exact (incremental_lean_ln_verdict_checked (gc:=structural_guard_checker)
   (fun cf => structural_guard_body_stable) sprop certificate source payload).
Qed.
