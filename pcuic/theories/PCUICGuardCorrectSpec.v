(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.

(** * Correctness of the guard condition

    REVIEW SURFACE: the properties of the guard of [PCUICGuardSpec.v] that the
    metatheory uses.  They are proved in [PCUICGuardCorrectProofs.v], which
    is only seen through [GuardCorrectSig]. *)

(* A definition's recorded sort moves under a universe instance, as it does in
   [subst_instance_constr] at [tFix], so this is [map_def_su]: the property below
   has to speak about the mfixpoint the instantiation of a [tFix] node actually
   contains. *)
Definition subst_instance_mfix (mfix : mfixpoint) u :=
  map (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u)) mfix.

Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (List.length mfix) σ))) mfix.

Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.

(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
   [weakening_env_red1] for the same reason. *)
Class GuardCheckerCorrect `{checker_flags} :=
{
  (* Stability along LOOKUP AGREEMENT rather than along [extends].  A guard
     condition reads the environment only to look declarations up, so it is
     stable under any environment that answers those lookups the same way and
     declares at least as much; every concrete checker satisfies that.  The
     weaker relation is what the ARITIES environments satisfy, and a constructor's
     type, its arguments and its indices are typed there, so weakening an
     [on_global_decl] needs the axiom at this shape.  [extends] does not do: its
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

  guard_subst_instance `{checker_flags} b Σ Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    guard b Σ Γ mfix ->
    guard b (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  guard_inst `{checker_flags} b Σ Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ ->
    guard b Σ Δ mfix ->
    guard b Σ Γ (inst_mfix mfix σ) ;

  guard_rename `{checker_flags} b P Σ Γ Δ mfix f :
    urenaming P Γ Δ f ->
    guard b Σ Γ mfix ->
    guard b Σ Δ (rename_mfix mfix f) ;

}.

Module Type GuardCorrectSig.
  Axiom guard_checking_correct : forall `{checker_flags}, GuardCheckerCorrect.
End GuardCorrectSig.
