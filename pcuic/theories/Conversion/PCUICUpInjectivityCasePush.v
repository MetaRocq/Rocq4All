(* Distributed under the terms of the MIT license. *)
(** * The match over a coerced scrutinee, under the injectivity of the
    universe lift (TO_REVIEW note 189.7)

    Twins of [PCUICCovariantCasePush.case_down_return_typed_full],
    [upI_ctor_to_match], [case_down_branch_typed] and [case_push_typed]
    that do not use the comparison injectivity assumption.  The proofs are
    those of the originals, with the three chain steps replaced by their
    twins ([case_down_chain_up], [ind_chain_replace_indices_up],
    [construct_push_typed_up]). *)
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

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePushCore PCUICUpInjectivityStatement PCUICUpInjectivity PCUICUpInjectivityPush PCUICUpInjectivityIrrPush.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section CasePushUp2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hUp : UpInjectivity Σ).

Lemma case_down_return_typed_full_up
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
  destruct (case_down_predicate_context_typed wfΣ (u' := u') (p := p) hd hv wfΓ cu hargs hpc) as [wfU hrel].
  refine (case_down_return_typed wfΣ hNorm hInj hd hv wpred cup hpc wfP tret cu cu' cmp htgt wfU hrel _).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  refine (case_down_chain_up wfΣ hNorm hInj hUp hd hv cu (wf_predicate_length_pars wpred) htgt tR ch _ _ hA).
  - unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext pd case_down_predicate].
    rewrite map2_length; len; rewrite ?(All2_length hpc) ?ind_predicate_context_length //.
  - exact wfU.
Qed.

Lemma upI_ctor_to_match_up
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
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv tL wfΓ hJ) as [tT _].
  pose proof (ind_chain_replace_indices_up wfΣ hNorm hInj hUp hd hv cu hlp hlpp wfΓ tL tR ch hJ) as chJ.
  assert (hU : Σ ;;; Γ |- tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields))
                 : tInd i pu (pps ++ J)).
  { refine (chain_retype wfΣ chJ _).
    exact (type_UpI _ _ _ _ _ _ _ _ _ _ _ hd hv cu cu' cmp hC hJ tT). }
  pose proof (construct_push_typed_up wfΣ hNorm hInj hUp hdc hlp hU) as hP.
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

(** The match's own indices are indices of the coerced scrutinee at the
    coercion's source instance (TO_REVIEW note 201.57): the pushed match of
    [conv_upI_case] keeps them. *)
Lemma case_down_indices_up {Γ ci p u u' args c brs T mdecl idecl v} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p (tUpI ci.(ci_ind) u u' args c) brs : T ->
  ctx_inst (typing Σ) Γ (firstn mdecl.(ind_npars) args ++ p.(pindices)) (List.rev (ind_telescope mdecl idecl u)) ×
  All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) args
    (firstn mdecl.(ind_npars) args ++ p.(pindices)) ×
  (Σ ;;; Γ |- c : tInd ci.(ci_ind) u (firstn mdecl.(ind_npars) args ++ p.(pindices))).
Proof.
  intros hd hv hL.
  pose proof (typing_wf_local hL) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hscr) as (md1 & id1 & v1 & s0 & hd1 & hv1 & cu & cu' & cmp & hc & hargs & htgt & hN').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  rewrite hv in hv1. injection hv1 as <-.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  subst idx' ps.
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
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hscr) as [sR tR].
  pose proof (typing_unique wfΣ _ _ _ _ hN' hscr) as chL.
  assert (htgt2 : Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ J0)) : tSort s0)
    by (rewrite -eargs; exact htgt).
  assert (chL2 : Chain Σ Γ (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ J0)))
                   (tInd ci.(ci_ind) (puinst p) (pparams p ++ pindices p)))
    by (rewrite -eargs; exact chL).
  pose proof (upI_indices_conv wfΣ hNorm hInj hd hv hlp hlpp htgt2 tR chL2) as hI.
  assert (hR : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) args (pars ++ pindices p)).
  { rewrite {1}eargs. apply All2_app.
    - exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) _).
    - eapply All2_impl; [exact hI|]. intros x y h. exact h. }
  pose proof (PCUICErasedFieldRetyping.conv_ctx_inst_of_rconv hargs hR) as hcc.
  assert (eu : cmp_universe_instance (eq_universe Σ) u u).
  { apply cmp_universe_instance_refl. intros x. reflexivity. }
  pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu cu eu hcc) as cI.
  pose proof (conv_typing wfΣ _ _ _ _ cI).2 as tI2.
  destruct (PCUICAlphaAdmissible.inversion_tInd tI2) as (md6 & id6 & _ & hd6 & _ & hinstP).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd6)) as [e6 e7]. subst md6 id6.
  split; [exact hinstP|]. split; [exact hR|].
  eapply type_Conv; [exact hc|exact tI2|exact cI].
Qed.

Lemma case_down_branch_typed_up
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
  destruct (upI_ctor_to_match_up hdc hv cu' cmp hlpL hlppL htgtL tR chL tC)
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
  destruct (case_down_indices_up hd hv hL) as [hinstP _].
  pose proof (case_down_side_conditions wfΣ (u' := u') hd hv wfΓ cu hargs hlp hinstP hside) as hsd.
  pose proof (case_down_return_typed_full_up hd wpred cup hpc wfP hret hscr) as hretd.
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

Lemma case_push_typed_up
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
  (* The pushed match is typed at its own type, at the match's own indices. *)
  destruct (case_down_indices_up hd hv hL) as [hinstP [hRa hcP]].
  pose proof (case_down_side_conditions wfΣ (u' := u') hd hv wfΓ cu hargs hlp hinstP hside) as hsd.
  pose proof (case_down_return_typed_full_up hd wpred cup hpc wfP hret hscr) as hretd.
  assert (hcd : Σ ;;; Γ |- c : tInd ci.(ci_ind) pd.(puinst) (pd.(pparams) ++ pd.(pindices))) by exact hcP.
  assert (hbd : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci pd (psort p) mdecl idecl
                  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd)
                  (case_down_branches ci mdecl idecl u u' args brs)).
  { destruct hbrs as [wfb hbt]. constructor.
    - unfold wf_branches, case_down_branches. eapply Forall2_map2_r; [exact wfb|].
      intros cd br h. exact h.
    - unfold case_down_branches. eapply All2i_map2_nth; [exact hbt|].
      intros k cd br hk hb [alpha _]. cbn [Nat.add] in *.
      assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hk]).
      destruct (case_down_branch_typed_up hdc hv hL hb) as [w [tb ts]].
      split; [exact alpha|]. split; [exact w|]. split; [exact tb|exact ts]. }
  pose proof (case_type_sorting (wfΣ := wfΣ) hd hretd hsd hcd) as hctd.
  assert (tRd : Σ ;;; Γ |- tCase ci pd c (case_down_branches ci mdecl idecl u u' args brs)
                  : case_type (case_predicate_context ci.(ci_ind) mdecl idecl pd) pd pd.(pindices) c).
  { eapply type_Case; [exact hd|exact hretd|exact hcd|exact hsd|exact hbd|exact hctd]. }
  (* The coercion of the scrutinee at the indices of the match. *)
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
  pose proof (ind_chain_replace_indices_up wfΣ hNorm hInj hUp hd hv cu hlp hlpp wfΓ htgt2 tR chL2 hargs2) as ch2.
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
  assert (lP : #|pindices p| = #|J0|).
  { pose proof (All2_length hRa) as l. rewrite length_app in l.
    change (firstn (ind_npars mdecl) args) with pars in l.
    pose proof (f_equal (@List.length term) eargs) as l2. rewrite length_app in l2. lia. }
  assert (hlpcP : #|pcontext p| = S #|pindices p|) by lia.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv htgt2 wfΓ hinstP) as [tTP _].
  assert (hWP0 : Σ ;;; Γ |- tUpI ci.(ci_ind) u u' (pars ++ pindices p) c
                   : tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (pars ++ pindices p))).
  { eapply type_UpI; [exact hd|exact hv|exact cu|exact cu'|exact cmp|exact hcP|exact hinstP|exact tTP]. }
  pose proof (ind_chain_replace_indices_up wfΣ hNorm hInj hUp hd hv cu hlp hlpp wfΓ htgt2 tR chL2 hinstP) as chP.
  pose proof (chain_retype wfΣ chP hWP0) as hWP.
  destruct (cmp_universe_instance_cov_length _ _ _ _ cmp) as [lu lu'].
  assert (vrefl : forall w, #|v| = #|w| -> cmp_universe_instance_variance (eq_universe Σ) v w w).
  { clear. intros w lw. unfold cmp_universe_instance_variance. induction v in w, lw |- *;
      destruct w; cbn in *; try discriminate; constructor; [|apply IHv; lia].
    destruct a; cbn; auto; reflexivity. }
  assert (hconvW : convSpec0 typing Σ Γ (tUpI ci.(ci_ind) u u' args c) (tUpI ci.(ci_ind) u u' (pars ++ pindices p) c)
                     (tInd ci.(ci_ind) (puinst p) (pparams p ++ pindices p))).
  { exact (conv_UpI typing Σ Γ _ u u' u u' args (pars ++ pindices p) c c _ mdecl idecl v hd hv hscr hWP
      (vrefl u lu) (vrefl u' lu') (PCUICErasedFieldRetyping.conv_ctx_inst_of_rconv hargs hRa) (conv_Refl typing Σ Γ _ _ hc)). }
  pose proof (case_type_index_conv wfΣ hd hret hside hinst hinst hWP hscr
    (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) _)
    ltac:(apply conv_Sym; exact hconvW)) as hX1.
  assert (hX2 : convSpec0 typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p (pindices p) (tUpI ci.(ci_ind) u u' (pars ++ pindices p) c))
      (subst0 (tUpI ci.(ci_ind) u u' (pars ++ pindices p) c :: List.rev (pindices p)) (preturn p)) (tSort (psort p))).
  { pose proof (side_reindex hside hinst) as hs1.
    assert (hi : ctx_inst (typing Σ) Γ (pindices p ++ [tUpI ci.(ci_ind) u u' (pars ++ pindices p) c])
                   (List.rev (case_predicate_context ci.(ci_ind) mdecl idecl p))).
    { exact (predicate_ctx_inst (ci := ci) (p := p) (indices := pindices p) wfΓ hd wpred cup wfP hpc hinst hWP). }
    assert (hτ : context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
                   (pindices p ++ [tUpI ci.(ci_ind) u u' (pars ++ pindices p) c])
                   (tUpI ci.(ci_ind) u u' (pars ++ pindices p) c :: List.rev (pindices p))).
    { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
      assert (hlP : #|case_predicate_context ci.(ci_ind) mdecl idecl p|
                    = #|pindices p ++ [tUpI ci.(ci_ind) u u' (pars ++ pindices p) c]|).
      { rewrite (case_predicate_context_length (ci := ci) wpred) length_app. cbn. rewrite hlpcP. lia. }
      assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p)).
      { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn -hlP. reflexivity. }
      pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
      rewrite List.rev_app_distr in c1. exact c1. }
    exact (case_type_beta (wfΣ := wfΣ) (Γ := Γ) (ci := ci) (p := pred_reindex p (pindices p))
      (indices := pindices p) (ps := psort p) hd hret hs1 hWP hτ). }
  assert (hcd0 : Σ ;;; Γ ,,, [] |- c : tInd ci.(ci_ind) (puinst pd) (List.map (lift0 #|@nil context_decl|) (pparams pd) ++ pindices p)).
  { cbn [length]. rewrite map_lift0. exact hcd. }
  pose proof (case_type_lift_beta wfΣ (Γ := Γ) (Δ := []) hd hsd hretd wfΓ hlpcP hcd0) as hY.
  cbn [length] in hY. rewrite !lift0_id lift0_context in hY.
  assert (ealg : subst0 (c :: List.rev (pindices p)) (preturn pd)
                 = subst0 (tUpI ci.(ci_ind) u u' (pars ++ pindices p) c :: List.rev (pindices p)) (preturn p)).
  { unfold pd, case_down_predicate. cbn [preturn pcontext]. rewrite hlpcP.
    pose proof (subst_push_lift (preturn p)
      (tUpI ci.(ci_ind) u u' (List.map (lift0 (S #|pindices p|)) pars
        ++ List.rev (List.map tRel (seq 1 #|pindices p|))) (tRel 0)) c (List.rev (pindices p)) 0) as e.
    rewrite List.length_rev !lift0_id in e. rewrite e.
    pose proof (subst_coercion_var ci.(ci_ind) u u' pars (pindices p) c 0) as e2.
    rewrite lift0_id map_lift0 in e2. rewrite e2. reflexivity. }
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

(** The push of a coercion into a constructor at any instance [u0], the
    reduct taking its parameters from the coercion node (TO_REVIEW notes
    201.18 and 201.20): the constructor is first aligned with the node
    ([ctor_node_align]), then pushed at the node's instance
    ([construct_push_typed_up]). *)
Lemma construct_push_typed_cov {Γ i k mdecl idecl cdecl u u0 u' args cargs T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  mdecl.(ind_npars) <= #|cargs| ->
  mdecl.(ind_npars) <= #|args| ->
  Σ ;;; Γ |- tUpI i u u' args (tConstruct i k u0 cargs) : T ->
  Σ ;;; Γ |- tConstruct i k u'
      (ind_up_pars mdecl idecl u u' (firstn mdecl.(ind_npars) args)
       ++ ctor_up_fields i mdecl cdecl u u' (firstn mdecl.(ind_npars) args)
            (skipn mdecl.(ind_npars) cargs)) : T.
Proof.
  intros hdc hl hla h.
  pose proof hdc.p1 as hd.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as enp.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & v & s & hd0 & hv & cu & cu' & hcov & hc & hcl & htgt & hU).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  assert (hn : #|firstn mdecl.(ind_npars) args| = context_assumptions mdecl.(ind_params))
    by (rewrite firstn_length; lia).
  assert (hnargs : context_assumptions mdecl.(ind_params) <= #|cargs|) by lia.
  pose proof hc as hc0.
  rewrite -(firstn_skipn mdecl.(ind_npars) args) in hc0.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc hn hnargs hc0) as [hal _].
  rewrite -enp firstn_skipn in hal.
  pose proof (conv_typing wfΣ _ _ _ _ hal).2 as hb.
  assert (hN : Σ ;;; Γ |- tUpI i u u' args
      (tConstruct i k u (firstn mdecl.(ind_npars) args ++ skipn mdecl.(ind_npars) cargs))
      : tInd i u' (ind_up_args mdecl idecl u u' args)).
  { eapply type_UpI; [exact hd|exact hv|exact cu|exact cu'|exact hcov|exact hb|exact hcl|exact htgt]. }
  pose proof (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU h) hN) as hN'.
  exact (construct_push_typed_up wfΣ hNorm hInj hUp hdc (firstn_length_le _ hla) hN').
Qed.

End CasePushUp2.
End AbstractPositivity.
