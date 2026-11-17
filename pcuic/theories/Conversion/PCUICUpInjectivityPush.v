(* Distributed under the terms of the MIT license. *)
(** Twins, free of the comparison of normal forms, of the two node chains of
    the match push (TO_REVIEW note 189.3): [case_down_chain] and
    [ind_chain_replace_indices] of [PCUICCovariantCasePush], with their last
    step ([ind_args_chain_eqb] then [ind_nodes_chain_of_eqb]) replaced by
    [PCUICUpInjectivity.ind_nodes_chain_up].  The hypotheses are the
    assumptions on normal forms and [UpInjectivity]; the comparison
    injectivity of the completeness proof is not used.  The twin
    [upI_refl_typed_up] of [PCUICCovariantPush.upI_refl_typed] needs neither:
    its chain is [PCUICUpNodesChain.ind_up_nodes_chain]. *)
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
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICNormalComparisonSteps
  PCUICNormalSoundVariance PCUICRenameConv.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPush.
From MetaRocq.PCUIC.Conversion Require PCUICWeakeningConv.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePush PCUICUpInjectivityStatement PCUICUpInjectivity PCUICUpNodesChain.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section ReflUp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma upI_refl_typed_up {Γ i mdecl idecl v u u' args t T} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  typing Σ Γ (tUpI i u u' args t) T -> typing Σ Γ t T.
Proof.
  intros hd hv cmp h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s & hd0 & hc & cu & cu' & hcov & ht & hargs & htgt & hU).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  pose proof (typing_wf_local ht) as wfΓ.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hargs) as tA.
  pose proof (ind_up_nodes_chain wfΣ hNorm hInj hd hv cmp tA htgt) as ch.
  pose proof (chain_retype wfΣ ch ht) as ht'.
  pose proof (typing_unique wfΣ _ _ _ _ hU h) as chT.
  exact (chain_retype wfΣ chT ht').
Qed.

End ReflUp.

Section CasePushUp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hUp : UpInjectivity Σ).

Lemma case_down_chain_up
    {Γ Δ i mdecl idecl v u u' args pu pps idx' s1 s2} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|pps| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' args) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args)) (tInd i pu (pps ++ idx')) ->
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  #|Δ| = S m ->
  wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) Aargs (List.rev (ind_telescope mdecl idecl u)) ->
  Chain Σ (Γ ,,, Δ) (tInd i u' (ind_up_args mdecl idecl u u' Aargs))
    (tInd i pu (List.map (lift0 (S m)) pps ++ Rs)).
Proof.
  intros hd hv cu hlp tL tR ch m Rs Aargs hΔ wfΔ hA.
  assert (hm : m = #|idecl.(ind_indices)|) by reflexivity.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  assert (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|) by lia.
  clear hnl0 bp bi.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  assert (et : forall w, ind_telescope mdecl idecl w
            = subst_instance w mdecl.(ind_params) ,,, subst_instance w idecl.(ind_indices)).
  { intro w. unfold ind_telescope, app_context. apply subst_instance_ctx_app. }
  assert (etel : List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))
            = List.rev mdecl.(ind_params) ++ List.rev idecl.(ind_indices)).
  { unfold app_context. apply List.rev_app_distr. }
  assert (hRs : #|Rs| = m) by (unfold Rs; rewrite List.length_rev length_map length_seq; reflexivity).
  (* the left node at [Γ ,,, Δ] and its chain from [Aargs] *)
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv tL wfΔ hA) as [tT hUA].
  set (pars := firstn mdecl.(ind_npars) args) in *.
  pose proof (ctx_inst_length hA) as hlA.
  rewrite context_assumptions_rev et context_assumptions_app !context_assumptions_subst_instance in hlA.
  unfold Aargs in hlA. rewrite length_app length_map hRs in hlA.
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hlpps : #|pps| = #|mdecl.(ind_params)|) by lia.
  assert (hl1 : #|List.map (lift0 (S m)) pars| = #|mdecl.(ind_params)|)
    by (rewrite length_map; exact hlpars).
  assert (hl2 : #|List.map (lift0 (S m)) pps| = #|mdecl.(ind_params)|)
    by (rewrite length_map; exact hlpps).
  assert (eupA : ind_up_args mdecl idecl u u' Aargs
            = List.map (lift0 (S m)) (ind_up_pars mdecl idecl u u' pars) ++ Rs).
  { unfold Aargs. rewrite (ind_up_args_app u u' _ Rs hv hl1) (lift_ind_up_pars wfΣ u u' (S m) pars hd).
    reflexivity. }
  assert (eup : ind_up_args mdecl idecl u u' args
            = ind_up_pars mdecl idecl u u' pars ++ skipn mdecl.(ind_npars) args).
  { rewrite -{1}(firstn_skipn mdecl.(ind_npars) args). exact (ind_up_args_app u u' _ _ hv hlpars). }
  set (idx := skipn mdecl.(ind_npars) args) in *.
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  rewrite eup in tL ch.
  (* the chain, weakened, with the index arguments replaced by [Rs] *)
  assert (F : forall v2, ind_var i mdecl idecl = Some v2 -> forall Ξ,
     wf_local Σ (Γ ,,, Δ ,,, Ξ) ->
     ind_args_chain Σ (Γ ,,, Δ ,,, Ξ) mdecl idecl u' pu
       (List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' Aargs))
       (List.map (lift0 #|Ξ|) (List.map (lift0 (S m)) pps ++ Rs))).
  { intros v2 hv2 Ξ w.
    assert (w' : wf_local Σ (Γ ,,, (Δ ,,, Ξ))) by (rewrite app_context_assoc; exact w).
    pose proof (chain_weakening_0 wfΣ w' ch) as chw.
    pose proof (weakening Σ Γ (Δ ,,, Ξ) _ _ wfΣ w' tL) as tLw.
    pose proof (weakening Σ Γ (Δ ,,, Ξ) _ _ wfΣ w' tR) as tRw.
    cbn [lift] in chw, tLw, tRw.
    rewrite app_context_assoc in chw, tLw, tRw.
    rewrite app_context_length hΔ in chw, tLw, tRw.
    assert (hach : ind_args_chain Σ (Γ ,,, Δ ,,, Ξ) mdecl idecl u' pu
        (List.map (lift0 (#|Ξ| + S m)) (ind_up_pars mdecl idecl u u' pars ++ idx))
        (List.map (lift0 (#|Ξ| + S m)) (pps ++ idx'))).
    { destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chw)
        as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v3 & hd2 & _ & _ & _ & _ & ach)];
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
      - exact (ind_chain_of_ctx_inst wfΣ w hd hv2 cu1 cu2 eu cc).2.
      - exact ach. }
    unfold ind_args_chain in hach |- *. rewrite etel in hach |- *.
    rewrite !map_app in hach.
    assert (eL : List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' Aargs)
       = List.map (lift0 (#|Ξ| + S m)) (ind_up_pars mdecl idecl u u' pars) ++ List.map (lift0 #|Ξ|) Rs).
    { rewrite eupA List.map_app. f_equal. rewrite List.map_map. apply map_ext. intro t. apply simpl_lift; lia. }
    assert (eR : List.map (lift0 #|Ξ|) (List.map (lift0 (S m)) pps ++ Rs)
       = List.map (lift0 (#|Ξ| + S m)) pps ++ List.map (lift0 #|Ξ|) Rs).
    { rewrite List.map_app. f_equal. rewrite List.map_map. apply map_ext. intro t. apply simpl_lift; lia. }
    rewrite eL eR.
    refine (args_chain_replace_tail _ _ _ _ _ _ _ _ _ hach _ _ _ _).
    - rewrite length_map List.length_rev hup. exact hlpars.
    - rewrite length_map List.length_rev. exact hlpps.
    - rewrite forallb_rev. exact (ind_cov_indices_other hv).
    - rewrite length_map List.length_rev hRs. exact hm. }
  (* the chain at [Γ ,,, Δ] *)
  pose proof (chain_weakening_0 wfΣ wfΔ ch) as chΔ.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tL) as tLw.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tR) as tRw.
  cbn [lift] in chΔ, tLw, tRw. rewrite hΔ in chΔ, tLw, tRw.
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as (md1 & id1 & _ & hd1 & _ & hcT).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chΔ)
    as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v2 & hd2 & hv2 & cu1 & cu2 & cmp & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [ea0 ea1]; subst md id.
  - (* equal instances: the parameters convert, the indices are the same *)
    pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ cc) as hr.
    rewrite !map_app in hr.
    assert (hlr : #|List.map (lift0 (S m)) (ind_up_pars mdecl idecl u u' pars)| = #|List.map (lift0 (S m)) pps|)
      by (rewrite !length_map hup; lia).
    pose proof (All2_app_prefix _ _ _ _ hlr hr) as hpre.
    assert (hR : All2 (rconv (Σ := Σ) (Γ ,,, Δ)) (ind_up_args mdecl idecl u u' Aargs)
                   (List.map (lift0 (S m)) pps ++ Rs)).
    { rewrite eupA. apply All2_app.
      - eapply All2_impl; [exact hpre|]. intros x y h. exact h.
      - eapply All2_impl; [exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ ,,, Δ) Rs)|].
        intros x y h. exact h. }
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΔ hd cu1 cu2 eu (conv_ctx_inst_of_rconv hcT hR)) as cI.
    exact (chain_cons (existT _ _ cI) (chain_nil _ _ _)).
  - (* irrelevant positions: compare the normal forms of the arguments *)
    pose proof (F v2 hv2) as F'.
    pose proof (F' [] wfΔ) as ach0. cbn [length] in ach0. rewrite !map_lift0 in ach0.
    change (Γ ,,, Δ ,,, []) with (Γ ,,, Δ) in ach0.
    pose proof ach0 as ach1. unfold ind_args_chain in hUA, ach1.
    pose proof (args_chain_trans wfΣ u u' pu _ _ _ _ _ _ _ (wf_local_closed_context wfΔ) hUA ach1) as hch.
    destruct (PCUICAlphaAdmissible.inversion_tInd tRw) as (md2 & id2 & _ & hd3 & _ & hcR).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd3)) as [e0 e1]. subst md2 id2.
    rewrite et in hcR. unfold app_context in hcR. rewrite List.rev_app_distr map_app in hcR.
    destruct (ctx_inst_app_inv hcR) as [hp _].
    rewrite context_assumptions_rev context_assumptions_subst_instance hnp in hp.
    rewrite (firstn_app_exact _ _ _ (eq_sym hl2)) in hp.
    pose proof (ind_walk_retype wfΣ hNorm hInj wfΔ hd hnp cu cu2 hl1 hl2
      (node_sort_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu2 hY) as tY.
    exact (ind_nodes_chain_up wfΣ hNorm hInj hUp hd hv2 cmp tT tY ach0 (fun na so X w => F' [vass na so X] w)).
Qed.

Lemma ind_chain_replace_indices_up
    {Γ i mdecl idecl v u u' pars idx pu pps idx' J s1 s2} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|pars| = mdecl.(ind_npars) -> #|pps| = mdecl.(ind_npars) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx))) (tInd i pu (pps ++ idx')) ->
  ctx_inst (typing Σ) Γ (pars ++ J) (List.rev (ind_telescope mdecl idecl u)) ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ J))) (tInd i pu (pps ++ J)).
Proof.
  intros hd hv cu hlp0 hlpp0 wfΓ tL tR ch hA.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  assert (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|) by lia.
  clear hnl0 bp bi.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  assert (et : forall w, ind_telescope mdecl idecl w
            = subst_instance w mdecl.(ind_params) ,,, subst_instance w idecl.(ind_indices)).
  { intro w. unfold ind_telescope, app_context. apply subst_instance_ctx_app. }
  assert (etel : List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))
            = List.rev mdecl.(ind_params) ++ List.rev idecl.(ind_indices)).
  { unfold app_context. apply List.rev_app_distr. }
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv tL wfΓ hA) as [tT hUA].
  pose proof (ctx_inst_length hA) as hlA.
  rewrite context_assumptions_rev et context_assumptions_app !context_assumptions_subst_instance in hlA.
  rewrite length_app in hlA.
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hlpps : #|pps| = #|mdecl.(ind_params)|) by lia.
  assert (hJ : #|J| = #|idecl.(ind_indices)|) by lia.
  assert (eupA : ind_up_args mdecl idecl u u' (pars ++ J)
            = ind_up_pars mdecl idecl u u' pars ++ J)
    by exact (ind_up_args_app u u' _ J hv hlpars).
  assert (eup : ind_up_args mdecl idecl u u' (pars ++ idx)
            = ind_up_pars mdecl idecl u u' pars ++ idx)
    by exact (ind_up_args_app u u' _ _ hv hlpars).
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  rewrite eup in tL ch.
  assert (F : forall v2, ind_var i mdecl idecl = Some v2 -> forall Ξ,
     wf_local Σ (Γ ,,, Ξ) ->
     ind_args_chain Σ (Γ ,,, Ξ) mdecl idecl u' pu
       (List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' (pars ++ J)))
       (List.map (lift0 #|Ξ|) (pps ++ J))).
  { intros v2 hv2 Ξ w.
    pose proof (chain_weakening_0 wfΣ w ch) as chw.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ w tL) as tLw.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ w tR) as tRw.
    cbn [lift] in chw, tLw, tRw.
    assert (hach : ind_args_chain Σ (Γ ,,, Ξ) mdecl idecl u' pu
        (List.map (lift0 #|Ξ|) (ind_up_pars mdecl idecl u u' pars ++ idx))
        (List.map (lift0 #|Ξ|) (pps ++ idx'))).
    { destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chw)
        as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v3 & hd2 & _ & _ & _ & _ & ach)];
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
      - exact (ind_chain_of_ctx_inst wfΣ w hd hv2 cu1 cu2 eu cc).2.
      - exact ach. }
    unfold ind_args_chain in hach |- *. rewrite etel in hach |- *.
    rewrite !map_app in hach.
    rewrite eupA !List.map_app.
    refine (args_chain_replace_tail _ _ _ _ _ _ _ _ _ hach _ _ _ _).
    - rewrite length_map List.length_rev hup. exact hlpars.
    - rewrite length_map List.length_rev. exact hlpps.
    - rewrite forallb_rev. exact (ind_cov_indices_other hv).
    - rewrite length_map List.length_rev hJ. reflexivity. }
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as (md1 & id1 & _ & hd1 & _ & hcT).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tL tR ch)
    as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v2 & hd2 & hv2 & cu1 & cu2 & cmp & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [ea0 ea1]; subst md id.
  - pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ cc) as hr.
    assert (hlr : #|ind_up_pars mdecl idecl u u' pars| = #|pps|) by lia.
    pose proof (All2_app_prefix _ _ _ _ hlr hr) as hpre.
    assert (hR : All2 (rconv (Σ := Σ) Γ) (ind_up_args mdecl idecl u u' (pars ++ J)) (pps ++ J)).
    { rewrite eupA. apply All2_app.
      - eapply All2_impl; [exact hpre|]. intros x y h. exact h.
      - eapply All2_impl; [exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) J)|].
        intros x y h. exact h. }
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu1 cu2 eu (conv_ctx_inst_of_rconv hcT hR)) as cI.
    exact (chain_cons (existT _ _ cI) (chain_nil _ _ _)).
  - pose proof (F v2 hv2) as F'.
    pose proof (F' [] wfΓ) as ach0. cbn [length] in ach0. rewrite !map_lift0 in ach0.
    change (Γ ,,, []) with Γ in ach0.
    pose proof ach0 as ach1. unfold ind_args_chain in hUA, ach1.
    pose proof (args_chain_trans wfΣ u u' pu _ _ _ _ _ _ _ (wf_local_closed_context wfΓ) hUA ach1) as hch.
    destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md2 & id2 & _ & hd3 & _ & hcR).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd3)) as [e0 e1]. subst md2 id2.
    rewrite et in hcR. unfold app_context in hcR. rewrite List.rev_app_distr in hcR.
    destruct (ctx_inst_app_inv hcR) as [hp _].
    rewrite context_assumptions_rev context_assumptions_subst_instance hnp in hp.
    rewrite (firstn_app_exact _ _ _ (eq_sym hlpps)) in hp.
    pose proof (ind_walk_retype wfΣ hNorm hInj wfΓ hd hnp cu cu2 hlpars hlpps
      (node_sort_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu2 hY) as tY.
    exact (ind_nodes_chain_up wfΣ hNorm hInj hUp hd hv2 cmp tT tY ach0 (fun na so X w => F' [vass na so X] w)).
Qed.

End CasePushUp.
End AbstractPositivity.
