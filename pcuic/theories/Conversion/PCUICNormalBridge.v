(* Distributed under the terms of the MIT license. *)
(** * The active and legacy weak-head presentations

    The weak head fragment of [PCUICNormal.normal_derivation] embeds into the
    legacy relations of PCUICNormalLegacy.v, with NO residue: every rule is
    matched by a legacy constructor, and [normal_derivation_legacy] is one
    induction whose sixty odd deep rules cost an [exact tt] each.

    The two embeddings that used to be explicit here are gone because the
    legacy rules now read relevance where the active ones read it, off the
    declaration rather than off a sorting of some chosen type.  [wh_iota] no
    longer carries the [is_relevant] certificate [dn_iota] never had, and
    [whne_tFix_irrel] reads [fix_relevance] instead of asking for a normal
    form and a typing of the recursive argument.  The three case embeddings
    that were explicit before that, successful deep-test iota at an arbitrary
    proof scrutinee, failed deep-test matches and empty irrelevant matches,
    had already been matched by [wh_iota_irrel], [whne_tCase_irrel] and
    [whne_tCase_empty].

    The converse inclusion is NOT claimed. Four active rules carry typing
    certificates for their subterms that the legacy ones do not
    ([dn_cofix_case], [dn_case], [dn_fix_arg]), so legacy to active holds
    only under a typing hypothesis on the subject. Nor is equivalence of the
    two notions of weak head NORMAL FORM claimed: legacy [whne] also admits
    free variables, [tVar], [tEvar] and undeclared constants, and legacy
    [whnf] also admits [tPrim].

    Neither an embedding of the normalization assumptions is claimed:
    [DeepNormalizationIn] supplies active typed normalization certificates,
    and the legacy accessibility assumption concerns a different relation.
    Nothing is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICNormalLegacy PCUICNormal.

Set Default Goal Selector "!".

(** The legacy reading of a judgment of the new presentation, on the weak head
    fragment, and the unit type elsewhere: the motive [normalization_boundary]
    of Conversion/PCUICNormal.v already uses. *)
Definition legacy_of {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => PCUICNormalLegacy.whred1 Σ Γ t u
  | nj_whne Γ t => PCUICNormalLegacy.whne Σ Γ t
  | nj_whnf Γ t => PCUICNormalLegacy.whnf Σ Γ t
  | _ => unit
  end.

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** ** Every rule embeds directly

    One induction over the whole of [normal_derivation], with the motive above
    returning [unit] outside the weak head fragment, so the sixty odd rules of
    the deep layers cost one [exact tt] each. *)
Theorem normal_derivation_legacy {j} :
  normal_derivation Σ j -> legacy_of Σ j.
Proof using Type.
  induction 1; cbn in *; try exact tt.
  all: solve [econstructor; eauto].
Qed.

(** The three projections, read off the motive. *)
Corollary whred1_legacy {Γ t u} :
  PCUICNormal.whred1 Σ Γ t u -> PCUICNormalLegacy.whred1 Σ Γ t u.
Proof using Type. exact (normal_derivation_legacy (j := nj_step Γ t u)). Qed.

Corollary whne_legacy {Γ t} :
  PCUICNormal.whne Σ Γ t -> PCUICNormalLegacy.whne Σ Γ t.
Proof using Type. exact (normal_derivation_legacy (j := nj_whne Γ t)). Qed.

Corollary whnf_legacy {Γ t} :
  PCUICNormal.whnf Σ Γ t -> PCUICNormalLegacy.whnf Σ Γ t.
Proof using Type. exact (normal_derivation_legacy (j := nj_whnf Γ t)). Qed.

End Bridge.
