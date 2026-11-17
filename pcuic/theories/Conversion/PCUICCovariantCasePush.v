(* Distributed under the terms of the MIT license. *)
(** The match push of a covariant coercion: typing of the pushed match (TO_REVIEW
    note 179). *)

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

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".
From MetaRocq.PCUIC.Conversion Require Export PCUICCovariantCasePushCore.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section CasePush.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation ind_up_args_typed := (PCUICCovariantCasePushCore.ind_up_args_typed wfΣ hNorm hInj).
Local Notation case_down_return_typed := (PCUICCovariantCasePushCore.case_down_return_typed wfΣ hNorm hInj).
Local Notation lift_ind_up_pars := (PCUICCovariantCasePushCore.lift_ind_up_pars wfΣ).
Local Notation case_down_predicate_context_typed := (PCUICCovariantCasePushCore.case_down_predicate_context_typed wfΣ).
Local Notation ind_walk_retype := (PCUICCovariantCasePushCore.ind_walk_retype wfΣ hNorm hInj).

(** P3: the type at which the coerced variable is pushed chains to the type
    the predicate context expects. [Δ] stands for the predicate context of
    the pushed predicate (length [S m]); the chain at [Γ] is the one between
    the two types of the scrutinee, given by [typing_unique]. *)
Lemma case_down_chain
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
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
  destruct (ind_up_args_typed hd hv tL wfΔ hA) as [tT hUA].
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
  { unfold Aargs. rewrite (ind_up_args_app u u' _ Rs hv hl1) (lift_ind_up_pars u u' (S m) pars hd).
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
    pose proof (ind_walk_retype wfΔ hd hnp cu cu2 hl1 hl2
      (node_sort_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu2 hY) as tY.
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tT) as [n dn].
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tY) as [n' dm].
    refine (ind_nodes_chain_of_eqb wfΣ hNorm hInj hd hv2 tT tY cmp dn dm _).
    refine (ind_args_chain_eqb wfΣ hNorm hInj hComp wfΔ hv2 ach0 _ dn dm).
    intros na so X w. exact (F' [vass na so X] w).
Qed.

(** The return type of the pushed case is typed, from the typing of the
    coerced scrutinee alone: the context of the new predicate and its
    variable come from [case_down_predicate_context_typed], and the chain
    from the coerced node to the predicate's node from [case_down_chain]. *)
Lemma case_down_return_typed_full
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ ci p ps u u' args t idx' mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- tUpI ci.(ci_ind) u u' args t : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ idx') ->
  let pd := case_down_predicate ci mdecl u u' args p in
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- pd.(preturn) : tSort ps.
Proof.
  intros hd wpred cup hpc wfP tret hN pd.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hN) as (md0 & id0 & v & s0 & hd0 & hv & cu & cu' & cmp & _ & hargs & htgt & hN').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hN) as [s2 tR].
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md1 & id1 & wfΓ & _ & _ & _).
  pose proof (typing_unique wfΣ _ _ _ _ hN' hN) as ch.
  destruct (PCUICCovariantCasePushCore.case_down_predicate_context_typed wfΣ (u' := u') (p := p) hd hv wfΓ cu hargs hpc) as [wfU hrel].
  refine (case_down_return_typed hd hv wpred cup hpc wfP tret cu cu' cmp htgt wfU hrel _).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  refine (case_down_chain hComp hd hv cu (wf_predicate_length_pars wpred) htgt tR ch _ _ hA).
  - unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext pd case_down_predicate].
    rewrite map2_length; len; rewrite ?(All2_length hpc) ?ind_predicate_context_length //.
  - exact wfU.
Qed.

(** The chain between the coerced node and a match's node, with the index
    arguments replaced on both sides by any [J] the source telescope accepts
    after the parameters (index entries are [other_entry]). *)
Lemma ind_chain_replace_indices
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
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
  destruct (ind_up_args_typed hd hv tL wfΓ hA) as [tT hUA].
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
    pose proof (ind_walk_retype wfΓ hd hnp cu cu2 hlpars hlpps
      (node_sort_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu2 hY) as tY.
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tT) as [n dn].
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tY) as [n' dm].
    refine (ind_nodes_chain_of_eqb wfΣ hNorm hInj hd hv2 tT tY cmp dn dm _).
    refine (ind_args_chain_eqb wfΣ hNorm hInj hComp wfΓ hv2 ach0 _ dn dm).
    intros na so X w. exact (F' [vass na so X] w).
Qed.

(** A constructor node under the coercion, at the parameters [pars] of the
    source instance and any indices [J] the node is typed at, is typed at a
    match's node [tInd i pu (pps ++ J)] and converts there to the
    constructor at [pu] over [pps] applied to the coerced fields.  The
    indices of that constructor agree with [J]. *)
Lemma upI_ctor_to_match
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ i k mdecl idecl cdecl v u u' pars fields J pu pps idx idx' s1 s2} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  #|pars| = mdecl.(ind_npars) -> #|pps| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx))) (tInd i pu (pps ++ idx')) ->
  Σ ;;; Γ |- tConstruct i k u (pars ++ fields) : tInd i u (pars ++ J) ->
  let cfs := ctor_up_fields i mdecl cdecl u u' pars fields in
  let nidx := cstr_node_indices i mdecl cdecl pu (pps ++ cfs) in
  (Σ ;;; Γ |- tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields)) : tInd i pu (pps ++ J)) ×
  convSpec0 typing Σ Γ (tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields)))
    (tConstruct i k pu (pps ++ cfs)) (tInd i pu (pps ++ J)) ×
  (Σ ;;; Γ |- tConstruct i k pu (pps ++ cfs) : tInd i pu (pps ++ nidx)) ×
  All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) (pps ++ J) (pps ++ nidx).
Proof.
  intros hdc hv cu' cmp hlp hlpp tL tR ch hC cfs nidx.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local hC) as wfΓ.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hC) as [sC tC].
  destruct (PCUICAlphaAdmissible.inversion_tInd tC) as (md1 & id1 & _ & hd1 & cu & hJ).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (ind_up_args_typed hd hv tL wfΓ hJ) as [tT _].
  pose proof (ind_chain_replace_indices hComp hd hv cu hlp hlpp wfΓ tL tR ch hJ) as chJ.
  assert (hU : Σ ;;; Γ |- tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields))
                 : tInd i pu (pps ++ J)).
  { refine (chain_retype wfΣ chJ _).
    exact (type_UpI _ _ _ _ _ _ _ _ _ _ _ hd hv cu cu' cmp hC hJ tT). }
  pose proof (construct_push_typed wfΣ hNorm hInj hComp hdc hlp hU) as hP.
  assert (hn : #|pps| = context_assumptions mdecl.(ind_params)).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e.
    rewrite context_assumptions_rev context_assumptions_app length_app in e.
    pose proof (context_assumptions_length_bound mdecl.(ind_params)).
    pose proof (context_assumptions_length_bound idecl.(ind_indices)).
    pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1). lia. }
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = context_assumptions mdecl.(ind_params)).
  { unfold ind_up_pars, ind_up_args. rewrite up_tel_length. lia. }
  assert (hnargs : context_assumptions mdecl.(ind_params) <= #|ind_up_pars mdecl idecl u u' pars ++ cfs|)
    by (rewrite length_app; lia).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc hn hnargs hP) as [hal [hA2 ha2]].
  assert (es : skipn (context_assumptions mdecl.(ind_params)) (ind_up_pars mdecl idecl u u' pars ++ cfs) = cfs)
    by (rewrite skipn_app hup Nat.sub_diag skipn_all2 //; lia).
  rewrite es in hal hA2 ha2.
  refine (hU, (_, (hA2, ha2))).
  eapply conv_Trans; [exact (wf_local_closed_context wfΓ)| |exact hal].
  eapply conv_upI_construct; [exact hdc|exact hlp|exact hU|exact hP].
Qed.

End CasePush.

Section BranchPush.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation case_down_side_conditions := (PCUICCovariantCasePushCore.case_down_side_conditions wfΣ).

(** Branch typing for the right side of [conv_upI_case]: each pushed branch,
    whose field variables are replaced by their coercions, is typed in its
    branch context at the pushed predicate. *)
Lemma case_down_branch_typed
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ ci p u u' args c brs T mdecl idecl v k cdecl br} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p (tUpI ci.(ci_ind) u u' args c) brs : T ->
  nth_error brs k = Some br ->
  let pd := case_down_predicate ci mdecl u u' args p in
  let brd := case_down_branch ci mdecl u u' (firstn mdecl.(ind_npars) args) cdecl br in
  let brty := case_branch_type ci.(ci_ind) mdecl idecl pd brd
                (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd) k cdecl in
  wf_local Σ (Γ ,,, brty.1) ×
  (Σ ;;; Γ ,,, brty.1 |- brd.(bbody) : brty.2) ×
  (Σ ;;; Γ ,,, brty.1 |- brty.2 : tSort p.(psort)).
Proof.
  intros hdc hv hL hbr pd brd brty.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local hL) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hscr) as (md1 & id1 & v1 & s0 & hd1 & hv1 & cu & cu' & cmp & hc & hargs & htgt & hN').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  rewrite hv in hv1. injection hv1 as <-.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  destruct hbrs as [wfb hbt].
  destruct (All2i_nth_error hbt hdc.p2 hbr) as [alpha [wfBL [hbodyL hsortL]]].
  set (pars := firstn mdecl.(ind_npars) args) in *.
  set (J0 := skipn mdecl.(ind_npars) args).
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (hpars : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params)))).
  { pose proof hargs as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    replace pars with (firstn (context_assumptions (subst_instance u (List.rev (ind_params mdecl)))) args); [exact dom|].
    subst pars. rewrite hnp. f_equal. len. rewrite context_assumptions_rev. reflexivity. }
  assert (hlp : #|pars| = mdecl.(ind_npars)).
  { rewrite (ctx_inst_length hpars) context_assumptions_rev. len. }
  destruct (cov_facts hdc hv) as [_ [_ hca]].
  set (q := #|cdecl.(cstr_args)|) in *.
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  assert (eD : brty.1 = inst_case_context pars u br.(bcontext)).
  { exact (PCUICRenameTyp.case_branch_context_eq (p := pd) (br := brd) alpha). }
  assert (wfD : wf_local Σ (Γ ,,, brty.1)).
  { rewrite eD.
    refine (PCUICAlphaCase.wf_local_alpha_app (wfΣ := wfΣ) _
      (PCUICConstructorObserverCore.declared_observer_branch_context (wfΣ := wfΣ) wfΓ hdc cu hpars)).
    apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (hlD : #|brty.1| = q).
  { rewrite eD /inst_case_context. len. }
  pose proof (PCUICConstructorObserverCore.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu hpars) as tC0.
  assert (aD : eq_context_upto_names (inst_case_context pars u (cstr_branch_context ci mdecl cdecl)) brty.1).
  { rewrite eD. apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context pars u (cstr_branch_context ci mdecl cdecl)) (Γ ,,, brty.1))
    by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
  pose proof (PCUICProofSubstitution.typing_alpha_context aDD wfD tC0) as tC.
  clear tC0.
  pose proof (weakening Σ Γ brty.1 _ _ wfΣ wfD hL) as hLw.
  rewrite hlD in hLw. cbn [lift] in hLw.
  set (pL := map_predicate_k id (lift q) 0 p) in hLw.
  set (brsL := map_branches_k (lift q) id 0 brs) in hLw.
  destruct (PCUICAlphaCase.inversion_tCase hLw) as (md2 & id2 & idxL & psL & hd2 & hretL & hscrL & hsideL & hbrsL & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md2 id2.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hscrL) as (md3 & id3 & v3 & s3 & hd3 & _ & _ & _ & _ & _ & _ & htgtL & hNL).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd3)) as [e0 e1]. subst md3 id3.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hscrL) as [sR tR].
  pose proof (typing_unique wfΣ _ _ _ _ hNL hscrL) as chL.
  pose proof hsideL as [enpL wpredL cupL wfPL hpcL halL hrelL hinstL hcofL hnetaL hidxL hpsL].
  destruct hbrsL as [wfbL hbtL].
  assert (hbrL : nth_error brsL k = Some (map_branch_k (lift q) id 0 br)).
  { subst brsL. unfold map_branches_k. rewrite nth_error_map hbr. reflexivity. }
  destruct (All2i_nth_error hbtL hdc.p2 hbrL) as [alphaL [wfBLL [hbodyLL hsortLL]]].
  assert (eargs : List.map (lift0 q) args = List.map (lift0 q) pars ++ List.map (lift0 q) J0).
  { rewrite -List.map_app. f_equal. symmetry. apply firstn_skipn. }
  rewrite eargs in htgtL chL.
  change #|cstr_args cdecl| with q in tC.
  assert (hlpL : #|List.map (lift0 q) pars| = mdecl.(ind_npars)) by (rewrite List.length_map; exact hlp).
  pose proof (wf_predicate_length_pars wpredL) as hlppL.
  destruct (upI_ctor_to_match wfΣ hNorm hInj hComp hdc hv cu' cmp hlpL hlppL htgtL tR chL tC)
    as [hU [hconvU [hC' hall]]].
  set (cidx := List.map (subst (List.rev pars) q) (List.map (expand_lets_k (ind_params mdecl)@[u] q) (cstr_indices cdecl)@[u])) in *.
  set (tCt := tConstruct ci.(ci_ind) k u (List.map (lift0 q) pars ++ to_extended_list (cstr_args cdecl))) in *.
  set (W := tUpI ci.(ci_ind) u u' (List.map (lift0 q) pars ++ cidx) tCt) in *.
  set (cfs := ctor_up_fields ci.(ci_ind) mdecl cdecl u u' (List.map (lift0 q) pars) (to_extended_list (cstr_args cdecl))) in *.
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)) in *.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hC') as (md4 & id4 & cd4 & _ & hdc4 & _ & hi').
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc4)) as [e2 [e3 e4]].
  subst md4 id4 cd4.
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)) by exact (eq_trans hlppL hnp).
  assert (he : cstr_node_type ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)
               = tInd ci.(ci_ind) (puinst pL) (pparams pL ++ nidx)).
  { unfold cstr_node_type. rewrite (firstn_app_exact _ _ _ (eq_sym hparsL)). reflexivity. }
  destruct (PCUICBranchInstantiation.case_branch_substitution (wfΣ := wfΣ) hparsL alphaL hi' he wfBLL) as [sb [sp [hfull [hparams [hbs hsub]]]]].
  pose proof (PCUICBranchInstantiation.cstr_node_type_parameters hparsL hi' he) as [hfirst hidx2].
  pose proof (PCUICBranchInstantiation.case_branch_type_subst (id := idecl) (i := k) alphaL hfirst hidx2 hfull hparams hbs) as hres.
  pose proof (substitution (Δ := []) hsub hbodyLL) as hredty.
  change (Σ ;;; Γ ,,, brty.1 |- subst0 sb (bbody (map_branch_k (lift q) id 0 br)) :
    subst0 sb (case_branch_type ci.(ci_ind) mdecl idecl pL (map_branch_k (lift q) id 0 br)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL) k cdecl).2) in hredty.
  rewrite hres in hredty.
  assert (hassA : assumption_context (cstr_args cdecl)) by (apply PCUICFieldRetyping.no_let_assumption_context; exact hca).
  assert (eext : to_extended_list (cstr_args cdecl) = List.rev (List.map tRel (seq 0 q))).
  { rewrite -(List.rev_involutive (to_extended_list (cstr_args cdecl))).
    rewrite (PCUICConstructorObserverCore.observer_variables_idsn _ hassA). apply rev_idsn_seq. }
  assert (hlcfs : #|cfs| = q).
  { subst cfs. unfold ctor_up_fields. rewrite mapi_length eext List.length_rev List.length_map length_seq. reflexivity. }
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL)) in hbs.
  assert (hsb : sb = List.rev cfs).
  { pose proof (context_subst_length hbs) as l1.
    pose proof (context_subst_assumptions_length hbs) as l2.
    assert (hlD2 : #|case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext (map_branch_k (lift q) id 0 br))) cdecl| = q).
    { rewrite (PCUICRenameTyp.case_branch_context_eq alphaL) /inst_case_branch_context /inst_case_context. len. }
    assert (ha : assumption_context (case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext (map_branch_k (lift q) id 0 br))) cdecl)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite l2 hlD2. exact hlcfs. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD2 (eq_sym hlcfs))) as c1.
    exact (context_subst_fun hbs c1). }
  assert (ebody : brd.(bbody) = subst0 sb (bbody (map_branch_k (lift q) id 0 br))).
  { rewrite hsb. cbn [bbody brd case_down_branch map_branch_k]. rewrite eqb Nat.add_0_r.
    subst cfs. rewrite eext. reflexivity. }
  rewrite -ebody in hredty.
  pose proof (PCUICCovariantCasePushCore.case_down_side_conditions wfΣ (u' := u') hd hv wfΓ cu hargs hlp hside) as hsd.
  pose proof (case_down_return_typed_full wfΣ hNorm hInj hComp hd wpred cup hpc wfP hret hscr) as hretd.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hU) as [sU tU].
  destruct (PCUICAlphaAdmissible.inversion_tInd tU) as (md5 & id5 & _ & hd5 & _ & hcI).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e5 e6]. subst md5 id5.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hC') as [sN tN].
  destruct (PCUICAlphaAdmissible.inversion_tInd tN) as (md6 & id6 & _ & hd6 & _ & hcN).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd6)) as [e7 e8]. subst md6 id6.
  assert (lcidx : #|cidx| = #|ind_indices idecl|).
  { pose proof (ctx_inst_length hcI) as l. rewrite context_assumptions_rev in l. unfold ind_telescope in l.
    pose proof (PCUICCovariantPushCore.cov_tel_no_let _ _ _ _ hv) as l2. rewrite context_assumptions_rev in l2.
    pose proof (context_assumptions_length_bound (ind_params mdecl)).
    pose proof (context_assumptions_length_bound (ind_indices idecl)).
    len in l. len in l2. rewrite hparsL in l. rewrite /app_context context_assumptions_app in l l2. lia. }
  assert (hlpc : #|pcontext p| = S #|cidx|).
  { pose proof (Forall2_length (proj2 wpred)) as l3. unfold forget_types in l3.
    rewrite List.length_map in l3. cbn in l3. lia. }
  assert (epsL : psL = psort p) by (rewrite -hpsL; reflexivity).
  subst psL. subst ps. subst idxL.
  pose proof (wf_local_closed_context wfD) as hcl.
  (* The left match, read at the indices of the coerced node. *)
  pose proof (case_type_index_conv wfΣ (Γ := Γ ,,, brty.1) hd hretL hsideL hcI hcN hU hC' hall hconvU) as hX1.
  assert (hX2 : convSpec0 typing Σ (Γ ,,, brty.1)
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL cidx W)
      (subst0 (W :: List.rev cidx) (lift q #|pcontext p| (preturn p))) (tSort (psort p))).
  { pose proof (side_reindex hsideL hcI) as hs1.
    assert (hi : ctx_inst (typing Σ) (Γ ,,, brty.1) (cidx ++ [W])
                   (List.rev (case_predicate_context ci.(ci_ind) mdecl idecl pL))).
    { exact (predicate_ctx_inst (ci := ci) (p := pL) (c := W) (indices := cidx)
        wfD hd wpredL cupL wfPL hpcL hcI hU). }
    assert (hτ : context_subst (case_predicate_context ci.(ci_ind) mdecl idecl pL) (cidx ++ [W]) (W :: List.rev cidx)).
    { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
      assert (hlP : #|case_predicate_context ci.(ci_ind) mdecl idecl pL| = #|cidx ++ [W]|).
      { rewrite (case_predicate_context_length (ci := ci) wpredL) length_app. cbn. rewrite hlpc. lia. }
      assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl pL)).
      { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn -hlP. reflexivity. }
      pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
      rewrite List.rev_app_distr in c1. exact c1. }
    pose proof (case_type_beta (wfΣ := wfΣ) (Γ := Γ ,,, brty.1) (ci := ci) (p := pred_reindex pL cidx)
      (c := W) (indices := cidx) (ps := psort p) hd hretL hs1 hU hτ) as h.
    unfold pL in h. cbn [pred_reindex preturn map_predicate_k] in h. rewrite Nat.add_0_r in h.
    exact h. }
  (* The pushed side, read at the indices of the constructor's branch. *)
  assert (tC2 : Σ ;;; Γ ,,, brty.1 |- tCt : tInd ci.(ci_ind) u (List.map (lift0 #|brty.1|) pars ++ cidx))
    by (rewrite hlD; exact tC).
  pose proof (case_type_lift_beta wfΣ (Δ := brty.1) hd hsd hretd wfD hlpc tC2) as hY.
  rewrite hlD in hY.
  assert (ealg : subst0 (tCt :: List.rev cidx) (lift q #|pcontext p| (preturn (case_down_predicate ci mdecl u u' args p)))
                 = subst0 (W :: List.rev cidx) (lift q #|pcontext p| (preturn p))).
  { unfold case_down_predicate. cbn [preturn pcontext]. rewrite hlpc.
    pose proof (subst_push_lift (preturn p)
      (tUpI ci.(ci_ind) u u' (List.map (lift0 (S #|cidx|)) (firstn (ind_npars mdecl) args)
        ++ List.rev (List.map tRel (seq 1 #|cidx|))) (tRel 0)) tCt (List.rev cidx) q) as e.
    rewrite List.length_rev in e. rewrite e.
    rewrite (subst_coercion_var ci.(ci_ind) u u' (firstn (ind_npars mdecl) args) cidx tCt q).
    reflexivity. }
  rewrite ealg in hY.
  assert (ebr : brty.2 = mkApps (lift0 q (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl
                   (case_down_predicate ci mdecl u u' args p)) (case_down_predicate ci mdecl u u' args p)))
                 (app_spine (lift_context q 0 (case_predicate_context ci.(ci_ind) mdecl idecl
                   (case_down_predicate ci mdecl u u' args p))) (Sort.super (psort p)) (tSort (psort p)) (cidx ++ [tCt]))).
  { subst brty. unfold case_branch_type, case_branch_type_gen. reflexivity. }
  assert (hconv : convSpec0 typing Σ (Γ ,,, brty.1) brty.2
                    (case_type (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL nidx
                       (tConstruct ci.(ci_ind) k (puinst pL) (pparams pL ++ cfs))) (tSort (psort p))).
  { rewrite ebr. eapply conv_Trans; [exact hcl|exact hY|].
    eapply conv_Trans; [exact hcl|apply conv_Sym; exact hX2|]. exact hX1. }
  split; [exact wfD|]. split.
  - eapply type_Conv; [exact hredty| exact (conv_typing wfΣ _ _ _ _ hconv).1 |]. apply conv_Sym. exact hconv.
  - exact (conv_typing wfΣ _ _ _ _ hconv).1.
Qed.

End BranchPush.

Section CasePushFinal.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation upI_indices_conv := (PCUICCovariantCasePushCore.upI_indices_conv wfΣ hNorm hInj).

(** The right side of [conv_upI_case] is typed at the type of the left
    side. *)
Lemma case_push_typed
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ ci p u u' args c brs T mdecl idecl v} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p (tUpI ci.(ci_ind) u u' args c) brs : T ->
  Σ ;;; Γ |- tCase ci (case_down_predicate ci mdecl u u' args p) c
               (case_down_branches ci mdecl idecl u u' args brs) : T.
Proof.
  intros hd hv hL.
  pose proof (typing_wf_local hL) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  assert (tL0 : Σ ;;; Γ |- tCase ci p (tUpI ci.(ci_ind) u u' args c) brs
                  : case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p idx' (tUpI ci.(ci_ind) u u' args c)).
  { eapply type_Case; [exact hd|exact hret|exact hscr|exact hside|exact hbrs|exact hct]. }
  pose proof (typing_unique wfΣ _ _ _ _ tL0 hL) as chT.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hscr) as (md1 & id1 & v1 & s0 & hd1 & hv1 & cu & cu' & cmp & hc & hargs & htgt & hN').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  rewrite hv in hv1. injection hv1 as <-.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  subst idx' ps.
  set (pd := case_down_predicate ci mdecl u u' args p).
  set (pars := firstn mdecl.(ind_npars) args) in *.
  set (J0 := skipn mdecl.(ind_npars) args) in *.
  assert (eargs : args = pars ++ J0) by (symmetry; apply firstn_skipn).
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (hpars : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params)))).
  { pose proof hargs as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    replace pars with (firstn (context_assumptions (subst_instance u (List.rev (ind_params mdecl)))) args); [exact dom|].
    subst pars. rewrite hnp. f_equal. len. rewrite context_assumptions_rev. reflexivity. }
  assert (hlp : #|pars| = mdecl.(ind_npars)).
  { rewrite (ctx_inst_length hpars) context_assumptions_rev. len. }
  pose proof (wf_predicate_length_pars wpred) as hlpp.
  (* The pushed match is typed at its own type. *)
  pose proof (case_down_side_conditions wfΣ (u' := u') hd hv wfΓ cu hargs hlp hside) as hsd.
  pose proof (case_down_return_typed_full wfΣ hNorm hInj hComp hd wpred cup hpc wfP hret hscr) as hretd.
  assert (hcd : Σ ;;; Γ |- c : tInd ci.(ci_ind) pd.(puinst) (pd.(pparams) ++ pd.(pindices))).
  { cbn. rewrite -eargs. exact hc. }
  assert (hbd : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci pd (psort p) mdecl idecl
                  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd)
                  (case_down_branches ci mdecl idecl u u' args brs)).
  { destruct hbrs as [wfb hbt]. constructor.
    - unfold wf_branches, case_down_branches. eapply Forall2_map2_r; [exact wfb|].
      intros cd br h. exact h.
    - unfold case_down_branches. eapply All2i_map2_nth; [exact hbt|].
      intros k cd br hk hb [alpha _]. cbn [Nat.add] in *.
      assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hk]).
      destruct (case_down_branch_typed wfΣ hNorm hInj hComp hdc hv hL hb) as [w [tb ts]].
      split; [exact alpha|]. split; [exact w|]. split; [exact tb|exact ts]. }
  pose proof (case_type_sorting (wfΣ := wfΣ) hd hretd hsd hcd) as hctd.
  assert (tRd : Σ ;;; Γ |- tCase ci pd c (case_down_branches ci mdecl idecl u u' args brs)
                  : case_type (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd pd.(pindices) c).
  { eapply type_Case; [exact hd|exact hretd|exact hcd|exact hsd|exact hbd|exact hctd]. }
  (* The coerced scrutinee at the indices of the pushed match. *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hscr) as [sR tR].
  pose proof (typing_unique wfΣ _ _ _ _ hN' hscr) as chL.
  assert (htgt2 : Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ J0)) : tSort s0)
    by (rewrite -eargs; exact htgt).
  assert (chL2 : Chain Σ Γ (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ J0)))
                   (tInd ci.(ci_ind) (puinst p) (pparams p ++ pindices p)))
    by (rewrite -eargs; exact chL).
  assert (hN2 : Σ ;;; Γ |- tUpI ci.(ci_ind) u u' args c : tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ J0)))
    by (rewrite -eargs; exact hN').
  assert (hargs2 : ctx_inst (typing Σ) Γ (pars ++ J0) (List.rev (ind_telescope mdecl idecl u)))
    by (rewrite -eargs; exact hargs).
  pose proof (upI_indices_conv hd hv hlp hlpp htgt2 tR chL2) as hI.
  pose proof (ind_chain_replace_indices wfΣ hNorm hInj hComp hd hv cu hlp hlpp wfΓ htgt2 tR chL2 hargs2) as ch2.
  pose proof (chain_retype wfΣ ch2 hN2) as hW0.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hW0) as [sW tW].
  destruct (PCUICAlphaAdmissible.inversion_tInd tW) as (md5 & id5 & _ & hd5 & _ & hcJ).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e5 e6]. subst md5 id5.
  assert (lJ : #|J0| = #|ind_indices idecl|).
  { pose proof (ctx_inst_length hcJ) as l. rewrite context_assumptions_rev in l. unfold ind_telescope in l.
    pose proof (PCUICCovariantPushCore.cov_tel_no_let _ _ _ _ hv) as l2. rewrite context_assumptions_rev in l2.
    pose proof (context_assumptions_length_bound (ind_params mdecl)).
    pose proof (context_assumptions_length_bound (ind_indices idecl)).
    len in l. len in l2. rewrite (eq_trans hlpp hnp) in l.
    rewrite /app_context context_assumptions_app in l l2. lia. }
  assert (hlpc : #|pcontext p| = S #|J0|).
  { pose proof (Forall2_length (proj2 wpred)) as l3. unfold forget_types in l3.
    rewrite List.length_map in l3. cbn in l3. lia. }
  pose proof (wf_local_closed_context wfΓ) as hcl.
  assert (hall : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ)
                   (pparams p ++ J0) (pparams p ++ pindices p)).
  { apply All2_app; [exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) _)|].
    eapply All2_impl; [exact hI|]. intros x y h. exact h. }
  pose proof (case_type_index_conv wfΣ hd hret hside hcJ hinst hW0 hscr hall (conv_Refl _ _ _ _ _ hW0)) as hX1.
  assert (hX2 : convSpec0 typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p J0 (tUpI ci.(ci_ind) u u' args c))
      (subst0 (tUpI ci.(ci_ind) u u' args c :: List.rev J0) (preturn p)) (tSort (psort p))).
  { pose proof (side_reindex hside hcJ) as hs1.
    assert (hi : ctx_inst (typing Σ) Γ (J0 ++ [tUpI ci.(ci_ind) u u' args c])
                   (List.rev (case_predicate_context ci.(ci_ind) mdecl idecl p))).
    { exact (predicate_ctx_inst (ci := ci) (p := p) (indices := J0) wfΓ hd wpred cup wfP hpc hcJ hW0). }
    assert (hτ : context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
                   (J0 ++ [tUpI ci.(ci_ind) u u' args c]) (tUpI ci.(ci_ind) u u' args c :: List.rev J0)).
    { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
      assert (hlP : #|case_predicate_context ci.(ci_ind) mdecl idecl p| = #|J0 ++ [tUpI ci.(ci_ind) u u' args c]|).
      { rewrite (case_predicate_context_length (ci := ci) wpred) length_app. cbn. rewrite hlpc. lia. }
      assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p)).
      { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn -hlP. reflexivity. }
      pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
      rewrite List.rev_app_distr in c1. exact c1. }
    exact (case_type_beta (wfΣ := wfΣ) (Γ := Γ) (ci := ci) (p := pred_reindex p J0)
      (indices := J0) (ps := psort p) hd hret hs1 hW0 hτ). }
  assert (hcd0 : Σ ;;; Γ ,,, [] |- c : tInd ci.(ci_ind) (puinst pd) (List.map (lift0 #|@nil context_decl|) (pparams pd) ++ J0)).
  { cbn [length]. rewrite map_lift0. exact hcd. }
  pose proof (case_type_lift_beta wfΣ (Γ := Γ) (Δ := []) hd hsd hretd wfΓ hlpc hcd0) as hY.
  cbn [length] in hY. rewrite !lift0_id lift0_context in hY.
  assert (ealg : subst0 (c :: List.rev J0) (preturn pd)
                 = subst0 (tUpI ci.(ci_ind) u u' args c :: List.rev J0) (preturn p)).
  { unfold pd, case_down_predicate. cbn [preturn pcontext]. rewrite hlpc.
    pose proof (subst_push_lift (preturn p)
      (tUpI ci.(ci_ind) u u' (List.map (lift0 (S #|J0|)) pars
        ++ List.rev (List.map tRel (seq 1 #|J0|))) (tRel 0)) c (List.rev J0) 0) as e.
    rewrite List.length_rev !lift0_id in e. rewrite e.
    pose proof (subst_coercion_var ci.(ci_ind) u u' pars J0 c 0) as e2.
    rewrite lift0_id map_lift0 in e2. rewrite e2 -eargs. reflexivity. }
  rewrite ealg in hY.
  assert (hconv : convSpec0 typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd pd.(pindices) c)
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p (pindices p) (tUpI ci.(ci_ind) u u' args c))
      (tSort (psort p))).
  { eapply conv_Trans; [exact hcl|exact hY|].
    eapply conv_Trans; [exact hcl|apply conv_Sym; exact hX2|]. exact hX1. }
  refine (chain_retype wfΣ chT _).
  eapply type_Conv; [exact tRd|exact hct|exact hconv].
Qed.

End CasePushFinal.

End AbstractPositivity.
