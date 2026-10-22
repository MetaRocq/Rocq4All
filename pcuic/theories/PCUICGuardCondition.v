(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.
From MetaRocq.PCUIC Require PCUICGuardCorrectProofs.
From MetaRocq.PCUIC Require Import PCUICGuardSpec PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus PCUICAnnotationSkeleton
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.
Import PCUICGuardCorrectProofs (answers_alike, answers_alike_agree, answers_alike_arities,
  answers_alike_arities_swap).

(* The correctness of the guard condition checker is a hypothesis of the
   theorems that use it: they take an instance [{gcc : GuardCheckerCorrect}]
   as a class argument, next to [{cf : checker_flags}] and
   [{gc : GuardChecker}].  The guard [guard_checking] the flag [guard_mode]
   selects satisfies it ([PCUICGuardCheckingCorrect.guard_checking_correct],
   by case on [guard_mode]). *)

Definition tFixCoFix (b:FixCoFix) := match b with Fix => tFix | CoFix => tCoFix end.

Definition nl_mfix (mfix : mfixpoint) := map (map_def_anon nl nl) mfix.

(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
   [weakening_env_red1] for the same reason.

   The laws a guard with obligations satisfies.  Stability of the fixpoint
   guard under universe instantiation, instantiation and renaming needs the
   inductive declarations a guarded block recurses on to be closed, so it is
   stated for well-formed environments; the obligations [type_Fix] asks to be
   typed move along with the block, except that a block whose annotations
   fail the recursor-shaped check has the untypable obligation
   [annotation_mismatch], whence the premise [P annotation_mismatch -> False].
   There is no law for alpha-equivalent blocks ([guard_eq_term]): nothing
   uses it. *)
Class GuardCheckerCorrect `{checker_flags} {gc : GuardChecker} :=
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

  (* Stability along LOOKUP AGREEMENT rather than along [extends].  A guard
     condition reads the environment only to look declarations up, so it is
     stable under any environment that answers those lookups the same way and
     declares at least as much; every concrete checker satisfies that.  The
     weaker relation is what the ARITIES environments satisfy, and a constructor's
     type, its arguments and its indices are typed there, so weakening an
     [on_global_decl] needs the hypothesis at this shape.  [extends] does not do: its
     declaration component compares whole [lookup_globals] lists, and putting the
     same declaration in front of both sides makes the target's list at that name
     gain an entry. *)
  guard_extends b (Σ Σ':global_env_ext) Γ mfix :
    lookup_agree Σ.1 Σ'.1 ->
    guard b Σ Γ mfix ->
    guard b Σ' Γ mfix ;

  (* Finishing a block replaces its non-eliminable arity view with the
     checked declaration. The checker must not rely on the absence of its
     constructors while checking terms in the arity environment. *)
  guard_complete b (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md ->
    guard b (arities_env Σ kn md) Γ mfix ->
    guard b Σ Γ mfix ;

  guard_context_cumulativity `{checker_flags} b Σ Γ Γ' mfix :
    All2_fold (cumul_decls (cumulSpec0 typing)
                (fun Σ => compare_sort Σ Conv) Σ) Γ' Γ ->
    guard b Σ Γ mfix ->
    guard b Σ Γ' mfix ;

  fix_guard_subst_instance (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    fix_guard Σ Γ mfix -> fix_guard (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  cofix_guard_subst_instance (Σ : global_env_ext) Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    cofix_guard Σ Γ mfix -> cofix_guard (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  fix_guard_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ -> fix_guard Σ Δ mfix -> fix_guard Σ Γ (inst_mfix mfix σ) ;

  cofix_guard_inst (Σ : global_env_ext) Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ -> cofix_guard Σ Δ mfix -> cofix_guard Σ Γ (inst_mfix mfix σ) ;

  fix_guard_rename P (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ mfix f :
    urenaming P Γ Δ f -> fix_guard Σ Γ mfix -> fix_guard Σ Δ (rename_mfix mfix f) ;

  cofix_guard_rename P (Σ : global_env_ext) Γ Δ mfix f :
    urenaming P Γ Δ f -> cofix_guard Σ Γ mfix -> cofix_guard Σ Δ (rename_mfix mfix f) ;

  (* A guarded block has the same obligations in an environment that answers
     the lookups of the blocks with an eliminator the same way. *)
  guard_obligations_lookups (Σ Σ' : global_env_ext) Γ mfix :
    answers_alike Σ.1 Σ'.1 FixShape.lookup_ind -> guard Fix Σ Γ mfix ->
    guard_obligations Σ' mfix = guard_obligations Σ mfix ;

  fix_obligations_All_si (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix u (univs : universes_decl)
    {P Q : fix_obligation -> Type} :
    fix_guard Σ Γ mfix ->
    All P (guard_obligations Σ mfix) ->
    (forall ob, P ob -> Q (si_ob u ob)) ->
    (P FixShape.annotation_mismatch -> False) ->
    All Q (guard_obligations ((Σ.1, univs) : global_env_ext) (subst_instance_mfix mfix u)) ;

  fix_obligations_All_inst (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix σ
    {P Q : fix_obligation -> Type} :
    fix_guard Σ Γ mfix ->
    All P (guard_obligations Σ mfix) ->
    (forall ob, P ob -> Q (inst_ob σ ob)) ->
    (P FixShape.annotation_mismatch -> False) ->
    All Q (guard_obligations Σ (inst_mfix mfix σ)) ;

  fix_obligations_All_rename (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix f
    {P Q : fix_obligation -> Type} :
    fix_guard Σ Γ mfix ->
    All P (guard_obligations Σ mfix) ->
    (forall ob, P ob -> Q (inst_ob (ren f) ob)) ->
    (P FixShape.annotation_mismatch -> False) ->
    All Q (guard_obligations Σ (rename_mfix mfix f)) ;
}.

Definition fix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity Fix.

Definition cofix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity CoFix.

(** ** Consequences for the obligations *)

Section Obligations.
Context `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

Lemma fix_obligation_list_agree (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> guard Fix Σ Γ mfix ->
  guard_obligations Σ' mfix = guard_obligations Σ mfix.
Proof. intros hag. apply guard_obligations_lookups, answers_alike_agree, hag. Qed.

(** A block guarded in the arities environment has the same obligations once
    the block is completed. *)
Lemma fix_obligations_All_arities {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md Γ mfix :
  guard Fix (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations Σ mfix).
Proof.
  intros h hall. rw (guard_obligations_lookups (arities_env Σ kn md) Σ Γ mfix) //.
  apply answers_alike_arities.
Qed.

Lemma fix_obligations_All_arities_swap {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md md' Γ mfix :
  guard Fix (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations (arities_env Σ kn md') mfix).
Proof.
  intros h hall. rw (guard_obligations_lookups (arities_env Σ kn md) (arities_env Σ kn md') Γ mfix) //.
  apply answers_alike_arities_swap.
Qed.

End Obligations.
