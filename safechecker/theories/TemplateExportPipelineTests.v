(* Distributed under the terms of the MIT license. *)
(** * Import, check, print: a test

    [unified_main_bounded] on the printed environment of [nat]: the
    import is a [p_ret] (the [rocq4all] dialect), whose definedness
    [import_env_print] gives; the run accepts. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck
  TemplateUnboundedChecker TemplateUnboundedCheckerTests TemplateExportPipeline.
From MetaRocq.Export Require ExportJsonEnv ExportTests ImportUnified.
Set Default Goal Selector "!".

#[local] Existing Instance sprop_checker_flags.

Definition nat_file : string := ExportJsonEnv.print_env (fst ExportTests.quoted_nat).

Lemma nat_file_exportable : ExportJsonEnv.exportable_env (fst ExportTests.quoted_nat) = true.
Proof. vm_compute. reflexivity. Qed.

Definition nat_file_defined : defined (ImportUnified.import_env nat_file) :=
  proj1 (ImportUnified.import_env_print _ nat_file_exportable).

Definition nat_run : checker_outcome :=
  unified_main_bounded unbounded_quoted_resources 1000 nat_file nat_file_defined.

Example nat_run_accepted :
  match nat_run with CheckAccepted _ => true | _ => false end = true.
Proof. Timeout 120 vm_compute. reflexivity. Qed.

Print Assumptions unified_main_bounded_sound.
Print Assumptions unified_main_sound.
Print Assumptions unified_main_defined_bounded.
