(* Distributed under the terms of the MIT license. *)
(** * (O1) for the deterministic weak head reduction.

    [Conversion/PCUICWhnfProgress.v] states

      [whred1_subject_reduction :=
         forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
                         Σ ;;; Γ |- v : A]

    and assumes it in [red_typed_to_whnf], which is what symmetry (O5) of
    Conversion/PCUICAlgoConvSym.v consumes.  This file proves it. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICGlobalEnv PCUICSubstitution PCUICWeakeningTyp PCUICValidity
     PCUICCongrRight PCUICIotaTyping PCUICCumulTyping
     PCUICNormal PCUICAlgoConv PCUICAlgoConvSound PCUICSN PCUICWhnfProgress.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section FromNamedDebt.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma whred1_sr_from_named_debt
  (gaps : cumul_typing_gaps Σ)
  (hbeta : beta_obligation Σ)
  (hrel : relevance_indices_independent Σ) :
  whred1_subject_reduction (Σ := Σ).
Proof using wfΣ.
  intros Γ t v A ht r.
  exact (snd (cumulSpec0_typing Σ wfΣ gaps Γ Conv t v A
                (whred1_cumulSpec_gen Σ Γ t A ht wfΣ (gaps_validity gaps)
                   hbeta hrel v r))).
Qed.

End FromNamedDebt.
