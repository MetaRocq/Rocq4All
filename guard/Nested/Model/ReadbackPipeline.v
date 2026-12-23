(* Distributed under the terms of the MIT license. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import TemplateExportPipeline TemplateKernelView
  TemplateRocqRoundtrip TemplateLeanRoundtrip TemplateDirectInductiveCorrectness.
From MetaRocq.Export Require ImportUnified LeanTranslate LeanStream ExportJsonEnv.
From MetaRocq.SetModel Require Import ReadbackEnvironment NestedCertificate.
Import LeanTranslate(import_result(..)).
Import ImportUnified(import_env, import_env_ok_inv).
Set Default Goal Selector "!".

(** Use the same stream reader and printer as the ordinary pipeline.
    Both dialects pass through the annotated Nested guard. *)
Module ReadbackPipeline.
Section Pipeline.
Context {cf : checker_flags}.
Local Instance policy : GuardChecker := NestedCertificate.policy (fun _ _ => False).
Local Instance valid_policy : PCUICGuardSpecification.GuardCheckerCorrect :=
  @ReadbackEnvironment.laws cf (fun _ _ => False).
Definition run := @ReadbackEnvironment.run cf (fun _ _ => False).

Definition outcome s r : partial checker_outcome :=
  match r with
  | ImportOk raw => p_bind (run raw) (fun result => p_ret (
      match result with Some checked => export_checked s checked | None => CheckRejected end))
  | ImportParseError => p_ret CheckParseError
  | ImportDeclined m => p_ret (CheckDeclined m)
  | ImportRejected m => p_ret (CheckImportRejected m)
  end.

Definition main s := p_bind (LeanStream.import_env_stream s) (outcome s).

Theorem main_sound (kernel : direct_kernel_assumptions) s out :
  main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ run raw ↦ Some checked /\
    checked = kernel_env_view raw /\ exported_check s checked out.
Proof.
  unfold main. rewrite LeanStream.import_env_stream_spec. intro accepted.
  apply kernel_bind_inv in accepted as [r [imported exec]].
  destruct r as [raw| | |]; cbn [outcome] in exec;
    try (apply kernel_ret_inv in exec; discriminate).
  apply kernel_bind_inv in exec as [[checked|] [ok printed]];
    apply kernel_ret_inv in printed; [|discriminate].
  pose proof (@ReadbackEnvironment.run_view cf (fun _ _ => False) raw checked ok) as view.
  assert (valid : kernel_checked checked).
  { destruct (@ReadbackEnvironment.run_sound cf (fun _ _ => False) kernel _ _ ok)
      as [[Σ [[well [tr]] _]]].
    apply sq. exists cf, Σ. exact (well,tr). }
  exists raw,checked. split; [exact imported|]. split; [exact ok|].
  split; [exact (proj1 view)|].
  eapply export_checked_accepted_inv; [|exact valid|exact printed].
  destruct (import_env_ok_inv _ _ imported) as [parsed|[f [_ source]]].
  - exact (rocq_checked_exportable_of_view raw checked
      (ExportJsonEnv.parse_env_exportable s raw parsed) view).
  - eapply integrated_lean_exportable_of_view; [exact source|exact view|exact valid].
Qed.
End Pipeline.

Definition check (sprop : bool) :=
  @main (if sprop then sprop_checker_flags else prop_checker_flags).
End ReadbackPipeline.
