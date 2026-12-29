(* Distributed under the terms of the MIT license. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import TemplateNestedKernel TemplateExportPipeline TemplateKernelView
  TemplateRocqRoundtrip TemplateLeanRoundtrip TemplateDirectInductiveCorrectness.
From MetaRocq.Export Require ImportUnified LeanTranslate LeanStream ExportJsonEnv.
From MetaRocq.SetModel Require Import ReadbackEnvironment RecursorView ScopedDescent
  CandidateTyping.
Import LeanTranslate(import_result(..)).
Import ImportUnified(import_env, import_env_ok_inv).
Set Default Goal Selector "!".

(** Use the same stream reader and printer as the ordinary pipeline.
    Both dialects pass through the annotated Nested guard. *)
Module ReadbackPipeline.
Section Pipeline.
Context {cf : checker_flags}.
Local Instance policy : GuardChecker := RecursorView.checker.
Local Instance valid_policy : PCUICGuardSpecification.GuardCheckerCorrect :=
  RecursorView.correct cf.
Definition reconstructed := ReadbackEnvironment.run_with (gc:=policy) RecursorView.decision.

(** Retry an entire environment under one policy. In particular we never
    mix a prefix typed with one guard and declarations typed with another. *)
Definition run raw :=
  p_bind (reconstructed raw) (fun result =>
    match result with
    | Some _ => p_ret result
    | None => @ScopedDescent.run cf raw
    end).

Local Instance descent_correct : @PCUICGuardSpecification.GuardCheckerCorrect cf ScopedDescent.policy :=
  ScopedDescent.correct cf.
Definition descent_assumptions := direct_kernel_assumptions (gc:=ScopedDescent.policy)
  (pc:=@pcuic_positivity_criterion cf ScopedDescent.policy).

Definition outcome s r : partial checker_outcome :=
  match r with
  | ImportOk raw => p_bind (run raw) (fun result => p_ret (
      match result with Some checked => export_checked s checked | None => CheckRejected end))
  | ImportParseError => p_ret CheckParseError
  | ImportDeclined m => p_ret (CheckDeclined m)
  | ImportRejected m => p_ret (CheckImportRejected m)
  end.

Definition main s := p_bind (LeanStream.import_env_stream s) (outcome s).

Lemma printed_check_of_view {gc : GuardChecker} s raw checked out :
  import_env s ↦ ImportOk raw ->
  (checked = kernel_env_view raw /\ kernel_env_ok raw) ->
  @kernel_checked gc checked ->
  export_checked s checked = CheckAccepted out ->
  @exported_check gc s checked out.
Proof.
  intros imported view valid accepted.
  eapply export_checked_accepted_inv; [|exact valid|exact accepted].
  destruct (import_env_ok_inv _ _ imported) as [parsed|[f [_ source]]].
  - exact (rocq_checked_exportable_of_view raw checked
      (ExportJsonEnv.parse_env_exportable s raw parsed) view).
  - eapply (integrated_lean_exportable_of_view (gc:=gc)); [exact source|exact view|exact valid].
Qed.

Theorem main_sound (domains : CandidateTyping.domains_typed (gc:=policy) RecursorView.decision)
    (kernel : direct_kernel_assumptions)
    (descent : descent_assumptions) s out :
  main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ run raw ↦ Some checked /\
    checked = kernel_env_view raw /\
    (@exported_check policy s checked out \/ @exported_check ScopedDescent.policy s checked out).
Proof.
  unfold main. rewrite LeanStream.import_env_stream_spec. intro accepted.
  apply kernel_bind_inv in accepted as [r [imported exec]].
  destruct r as [raw| | |]; cbn [outcome] in exec;
    try (apply kernel_ret_inv in exec; discriminate).
  apply kernel_bind_inv in exec as [[checked|] [ok printed]];
    apply kernel_ret_inv in printed; [|discriminate].
  exists raw,checked. split; [exact imported|]. split; [exact ok|].
  unfold run in ok. apply kernel_bind_inv in ok as [[first|] [first_run next]].
  - apply kernel_ret_inv in next. injection next as ->.
    pose proof (ReadbackEnvironment.run_with_view (gc:=policy)
      RecursorView.decision raw checked first_run) as view.
    split; [exact (proj1 view)|]. left. eapply printed_check_of_view; [exact imported|exact view| |exact printed].
    destruct (ReadbackEnvironment.run_with_sound (gc:=policy) (gcc:=valid_policy)
      RecursorView.decision (fun _ _ _ h => h) domains kernel _ _ first_run)
      as [[Σ [[well [tr]] _]]].
    apply sq. exists cf, Σ. exact (well,tr).
  - pose proof (@run_template_nested_kernel_environment_view ScopedDescent.template
      use_sprop raw checked next) as view.
    split; [exact (proj1 view)|]. right.
    eapply printed_check_of_view; [exact imported|exact view| |exact printed].
    exact (@ScopedDescent.sound cf descent raw checked next).
Qed.
End Pipeline.

Definition check (sprop : bool) :=
  @main (if sprop then sprop_checker_flags else prop_checker_flags).
End ReadbackPipeline.
