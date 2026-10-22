(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.
From MetaRocq.PCUIC Require PCUICGuardCorrectProofs.
From MetaRocq.PCUIC Require Import PCUICGuardSpec PCUICAst PCUICAstUtils
     PCUICTyping PCUICAnnotationSkeleton.

#[global] Existing Instance PCUICGuardCorrectProofs.GuardCorrect.guard_core_correct.

(** ** Invariance under annotation reconstruction

    The completeness proofs of the safechecker's annotation recovery take
    these two laws as a hypothesis.  Both guards of [PCUICGuardSpec.v]
    satisfy them.  The unguarded guard ([GuardNone]) accepts every block.
    The recursor-shaped guard ([GuardStructural]) runs its check on the annotation
    skeleton of the block and of the inductive block it looks up, which
    [skeleton_def] and [guard_declaration_skeleton] keep; the annotations it
    used to compare are compared by the obligations instead
    ([annotation_mismatch]).  [guard_checking_correct] below is proved for
    every [checker_flags], by case on [guard_mode]. *)
Class GuardCheckerCorrect `{checker_flags} :=
{
  (* Reconstructing typing annotations preserves guard acceptance. The term
     view retains saturation and computational syntax; the environment view
     retains the declaration data inspected by recursive-block checks. *)
  guard_term_reannotation b Σ Γ mfix out :
    map skeleton_def mfix = map skeleton_def out ->
    guard b Σ Γ mfix -> guard b Σ Γ out ;

  guard_environment_reannotation b (Σ Σ' : global_env_ext) Γ mfix :
    guard_annotation_lookup_agreement Σ.1 Σ'.1 ->
    guard b Σ Γ mfix -> guard b Σ' Γ mfix ;
}.

Lemma guard_checking_correct `{checker_flags} : GuardCheckerCorrect.
Proof.
  constructor.
  - exact PCUICGuardCorrectProofs.guard_term_reannotation_holds.
  - exact PCUICGuardCorrectProofs.guard_environment_reannotation_holds.
Qed.
#[global] Existing Instance guard_checking_correct.

Definition fix_guard_complete `{checker_flags} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.

Definition cofix_guard_complete `{checker_flags} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
