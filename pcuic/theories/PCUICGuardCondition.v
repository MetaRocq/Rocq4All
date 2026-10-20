(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.
From MetaRocq.PCUIC Require PCUICGuardCorrectProofs.
From MetaRocq.PCUIC Require Import PCUICGuardSpec.

#[global] Existing Instance PCUICGuardCorrectProofs.GuardCorrect.guard_checking_correct.

Definition fix_guard_subst_instance `{checker_flags} := guard_subst_instance Fix.
Definition fix_guard_complete `{checker_flags} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.
Definition fix_guard_inst `{checker_flags} := guard_inst Fix.
Definition fix_guard_rename `{checker_flags} := guard_rename Fix.

Definition cofix_guard_subst_instance `{checker_flags} := guard_subst_instance CoFix.
Definition cofix_guard_complete `{checker_flags} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
Definition cofix_guard_inst `{checker_flags} := guard_inst CoFix.
Definition cofix_guard_rename `{checker_flags} := guard_rename CoFix.
