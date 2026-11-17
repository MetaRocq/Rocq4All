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
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.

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

(** ** The two nodes over a common index tail (B1 of note 195) *)
Lemma nodes_chain_over {Γ Δ i mdecl idecl v u u' pars idx pars' idx' s s'} (X : list term) :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u (pars ++ idx) : tSort s ->
  Σ ;;; Γ |- tInd i u' (pars' ++ idx') : tSort s' ->
  Chain Σ Γ (tInd i u (pars ++ idx)) (tInd i u' (pars' ++ idx')) ->
  wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) pars' ++ X) (List.rev (ind_telescope mdecl idecl u')) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) pars ++ X) (List.rev (ind_telescope mdecl idecl u))
  × Chain Σ (Γ ,,, Δ) (tInd i u' (List.map (lift0 #|Δ|) pars' ++ X))
      (tInd i u (List.map (lift0 #|Δ|) pars ++ X)).
Proof.
  intros hd hv hvar cmp hlp hlp' tL tR ch wfΔ hA.
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & cu & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd0 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hlpars' : #|pars'| = #|mdecl.(ind_params)|) by lia.
  clear hnl0 bp bi.
  set (J := join_instance u u').
  destruct (ind_up_args_typed_join_l wfΣ hNorm hInj hd hv cu' tL) as [s1 tJ1].
  destruct (ind_up_args_typed_join_r wfΣ hNorm hInj hd hv cu tR) as [s2 tJ2].
  fold J in tJ1, tJ2.
  pose proof (join_variance_l cmp) as cmp1.
  pose proof (join_variance_r cmp) as cmp2.
  fold J in cmp1, cmp2.
  pose proof (chain_trans (chain_sym (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp2 tR tJ2))
    (chain_trans (chain_sym ch) (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp1 tL tJ1))) as chΓ.
  (* weakening to the extension *)
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tJ1) as tJ1w.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tJ2) as tJ2w.
  pose proof (PCUICNormalSound.chain_weakening_0 wfΣ wfΔ chΓ) as chw.
  cbn [lift] in tJ1w, tJ2w, chw.
  assert (eL : forall w w' P I, #|P| = #|mdecl.(ind_params)| ->
     List.map (lift0 #|Δ|) (ind_up_args mdecl idecl w w' (P ++ I))
     = ind_up_args mdecl idecl w w' (List.map (lift0 #|Δ|) P ++ List.map (lift0 #|Δ|) I)).
  { intros w w' P I hP.
    rewrite (ind_up_args_app w w' _ I hv hP) map_app (lift_ind_up_pars wfΣ w w' #|Δ| P hd).
    symmetry. apply (ind_up_args_app w w' _ _ hv). rewrite length_map. exact hP. }
  assert (eR : forall w w' P I, #|P| = #|mdecl.(ind_params)| ->
     ind_up_args mdecl idecl w w' (List.map (lift0 #|Δ|) P ++ I)
     = List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl w w' P) ++ I).
  { intros w w' P I hP.
    rewrite (lift_ind_up_pars wfΣ w w' #|Δ| P hd).
    apply (ind_up_args_app w w' _ _ hv). rewrite length_map. exact hP. }
  rewrite (eL _ _ _ _ hlpars) in tJ1w, chw. rewrite (eL _ _ _ _ hlpars') in tJ2w, chw.
  rewrite (eR _ _ _ _ hlpars) in tJ1w, chw.
  assert (hup : #|ind_up_pars mdecl idecl u J pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  pose proof (ind_chain_replace_indices_up wfΣ hNorm hInj hUp (J := X) hd hv cu'
    (pars := List.map (lift0 #|Δ|) pars') (pps := List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl u J pars))
    ltac:(rewrite length_map; exact hlp') ltac:(rewrite length_map hup; exact hlp)
    wfΔ tJ2w tJ1w chw hA) as chX.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu' hA) as tA.
  destruct (ind_up_args_typed_join_r wfΣ hNorm hInj hd hv cu tA) as [s3 tAJ].
  fold J in tAJ.
  pose proof (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp2 tA tAJ) as ch1.
  destruct (PCUICArityRaise.chain_target_sorted_any wfΣ chX _ tAJ) as [s4 tB].
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as (md0 & id0 & _ & hd0 & cuJ & hB).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  destruct (up_node_down wfΣ hNorm hInj X hd hv hvar cmp1 cu cuJ hlp tL tJ1 wfΔ hB) as [hY ch2].
  split; [exact hY|].
  exact (chain_trans ch1 (chain_trans chX ch2)).
Qed.

End CaseCovSound.
End AbstractPositivity.
