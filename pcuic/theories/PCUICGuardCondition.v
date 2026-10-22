(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.
From MetaRocq.PCUIC Require PCUICGuardCorrectProofs.
From MetaRocq.PCUIC Require Import PCUICGuardSpec PCUICAst PCUICAstUtils
     PCUICTyping PCUICAnnotationSkeleton.

#[global] Existing Instance PCUICGuardCorrectProofs.GuardCorrect.guard_core_correct.

Definition tFixCoFix (b:FixCoFix) := match b with Fix => tFix | CoFix => tCoFix end.

Definition nl_mfix (mfix : mfixpoint) := map (map_def_anon nl nl) mfix.

(** ** Invariance under annotation reconstruction

    The completeness proofs of the safechecker's annotation recovery take
    these two laws as a HYPOTHESIS (they are not an axiom here, and there is
    no global instance).  The recursor-shaped guard of [PCUICGuardSpec.v]
    does not satisfy them in general: it reads the sorts of the products of
    a fixpoint's type ([sorted_prods]) and compares annotated terms (the
    parameters and the index binders of its type, [indices_ok]), which
    [skeleton_def] and [guard_declaration_skeleton] erase.  The metatheory
    uses only [GuardCoreCorrect], which is proved. *)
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

Definition fix_guard_complete `{checker_flags} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.

Definition cofix_guard_complete `{checker_flags} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
