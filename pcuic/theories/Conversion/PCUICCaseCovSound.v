(* Distributed under the terms of the MIT license. *)
(** * Soundness of the stuck match normal forms at covariant blocks
    (TO_REVIEW notes 190, 194 and 195)

    The two predicate contexts and the two branch contexts of stuck
    matches whose headers agree up to the variance of the block are
    related by identity substitutions; the comparison of the two matches
    then follows from the header move at the join instance.  Under
    [UpInjectivity], without the comparison injectivity assumption. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation.

From MetaRocq.Common Require Import uGraph.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICRenameConv.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPushCore.
From MetaRocq.PCUIC.Conversion Require PCUICWeakeningConv.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserverCore.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.

From MetaRocq.PCUIC.Conversion Require Import PCUICHeaderMoveCore PCUICUpInjectivityStatement PCUICUpInjectivity PCUICUpInjectivityPush PCUICUpInjectivityIrrPush PCUICUpInjectivityCasePush PCUICHeaderMoveUp.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePushCore PCUICUpNodesChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICErasureSimulation.

From MetaRocq.PCUIC Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Conversion Require Import PCUICArgsChainSym PCUICErasedFieldRetyping.

From MetaRocq.PCUIC.Conversion Require Import PCUICHeaderMoveJoin.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section CaseCovSound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hUp : UpInjectivity Σ).

(** ** The identity substitution under a context extension (B2 of note 195) *)

Lemma subst_rels_lift_context_id (Θ : context) q :
  subst_context (List.map tRel (seq 0 q)) 0 (lift_context q q Θ) = Θ.
Proof.
  induction Θ as [|d Θ IH]; [reflexivity|].
  change (d :: Θ) with (Θ ,, d).
  rewrite lift_context_snoc subst_context_snoc0 IH. f_equal.
  rewrite lift_context_length.
  destruct d as [na [b|] ty so]; unfold subst_decl, lift_decl, map_decl; cbn; f_equal.
  - f_equal. rewrite Nat.add_comm. apply PCUICErasureSimulation.subst_rels_lift_id.
  - rewrite Nat.add_comm. apply PCUICErasureSimulation.subst_rels_lift_id.
  - rewrite Nat.add_comm. apply PCUICErasureSimulation.subst_rels_lift_id.
Qed.

Lemma ids_move_typing_ext {Γ Φ Π Θ t T} :
  ids_sub (Σ := Σ) Γ Φ Π -> Σ ;;; Γ ,,, Φ ,,, Θ |- t : T -> Σ ;;; Γ ,,, Π ,,, Θ |- t : T.
Proof.
  intros [wfΠ [hl [_ [_ hsub]]]] ht.
  rewrite -app_context_assoc in ht.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ ,,, Θ) (Γ'' := Π) wfΠ ht) as tw.
  rewrite lift_context_app app_context_assoc Nat.add_0_r in tw.
  pose proof (substitution (Δ := lift_context #|Π| #|Φ| Θ) hsub tw) as ts.
  rewrite lift_context_length length_app hl in ts.
  rewrite subst_rels_lift_context_id in ts.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t #|Φ| #|Θ|) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id T #|Φ| #|Θ|) as e2.
  rewrite (Nat.add_comm #|Θ| #|Φ|) in ts.
  rewrite e1 e2 in ts. exact ts.
Qed.

Lemma ids_move_conv_ext {Γ Φ Π Θ t t' T} :
  ids_sub (Σ := Σ) Γ Φ Π -> convSpec0 typing Σ (Γ ,,, Φ ,,, Θ) t t' T -> convSpec0 typing Σ (Γ ,,, Π ,,, Θ) t t' T.
Proof.
  intros [wfΠ [hl [hcl [wf2 hsub]]]] ht.
  pose proof (wf_local_closed_context (typing_wf_local (conv_typing wfΣ _ _ _ _ ht).1)) as hcl'.
  rewrite -app_context_assoc in ht, hcl'.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ ,,, Θ) (Γ'' := Π) wfΠ hcl' ht) as tw.
  rewrite lift_context_app app_context_assoc Nat.add_0_r in tw.
  pose proof (typing_wf_local (conv_typing wfΣ _ _ _ _ tw).1) as wf3.
  pose proof (substitution_convSpec0 (Δ := lift_context #|Π| #|Φ| Θ) hsub wf3 tw) as ts.
  rewrite lift_context_length length_app hl in ts.
  rewrite subst_rels_lift_context_id in ts.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t #|Φ| #|Θ|) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t' #|Φ| #|Θ|) as e1'.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id T #|Φ| #|Θ|) as e2.
  rewrite (Nat.add_comm #|Θ| #|Φ|) in ts.
  rewrite e1 e1' e2 in ts. exact ts.
Qed.

Lemma ids_move_wf_ext {Γ Φ Π Θ} :
  ids_sub (Σ := Σ) Γ Φ Π -> wf_local Σ (Γ ,,, Φ ,,, Θ) -> wf_local Σ (Γ ,,, Π ,,, Θ).
Proof.
  intros hids. induction Θ as [|d Θ IH]; intros hw; [exact hids.1|].
  apply All_local_env_tip in hw as [hwΘ hj].
  apply All_local_env_snoc; [exact (IH hwΘ)|].
  eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (ids_move_typing_ext hids ht).
Qed.

(** An identity substitution is a transport in the sense of the soundness
    of normal forms. *)
Lemma ids_transport {Γ Φ Π} :
  ids_sub (Σ := Σ) Γ Φ Π -> PCUICNormalSound.normal_ctx_transport Σ (Γ ,,, Π) (Γ ,,, Φ).
Proof.
  intros hids. split; [|split]; intros *.
  - exact (ids_move_wf_ext hids).
  - exact (ids_move_typing_ext hids).
  - exact (ids_move_conv_ext hids).
Qed.

End CaseCovSound.
End AbstractPositivity.
