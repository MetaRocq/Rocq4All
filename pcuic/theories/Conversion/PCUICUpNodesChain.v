(* Distributed under the terms of the MIT license. *)
(** * The chain between an inductive node and its upward image, directly
    (TO_REVIEW note 188.10)

    At a block that carries its variance and is movable
    ([ind_var = Some v]), the node [tInd i u args] and the node
    [tInd i u' (ind_up_args mdecl idecl u u' args)] are related by a
    conversion chain as soon as both are typed and the instances agree by
    variance.  The proof does not go through normal forms: it raises both
    argument lists to the join instance, where a sort entry closes by
    [conv_up_up] and an arity entry by eta, [conv_upA_beta] and
    [conv_up_up] ([upA_upA_conv]), and then applies [conv_Ind_irr_upper].
    In particular it does not use the comparison injectivity assumption
    (only well-formedness, normalization and type constructor
    injectivity). *)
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
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPushCore.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Import TypingCertificates.
Local Open Scope type_scope.

Section DirectChain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Lemma upA_upA_conv {Γ na A1 sb DJ k K A1' sb' DJ' k' Tu a T T'} :
  Σ ;;; Γ |- tUpA (tProd na A1 sb DJ (tSort k)) K a : T ->
  Σ ;;; Γ |- tUpA (tProd na A1' sb' DJ' (tSort k')) K (tUpA Tu k' a) : T' ->
  convSpec0 typing Σ Γ (tUpA (tProd na A1 sb DJ (tSort k)) K a)
    (tUpA (tProd na A1' sb' DJ' (tSort k')) K (tUpA Tu k' a)) T.
Proof.
  intros hx hy.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hx)
    as (na1 & sA1 & sB1 & X1 & B1 & s1 & sT & sU & e & hg & hT & hc & ws & le & hU).
  injection e as <- <- <- <- <-. cbn in hc. injection hc as <-.
  pose proof (h2 := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT eq_refl
                      (PCUICTyping.typing_tUpA_relevant hx) ws le hU).
  cbn [PCUICAst.arity_up PCUICAst.arity_up_sort] in h2, hU.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hy)
    as (na1 & sA1 & sB1 & X1 & B1 & s1 & sT' & sU' & e & hg' & hT' & hc & _ & le' & hU').
  injection e as <- <- <- <- <-. cbn in hc. injection hc as <-.
  pose proof (h2' := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg' hT' eq_refl
                      (PCUICTyping.typing_tUpA_relevant hy) ws le' hU').
  cbn [PCUICAst.arity_up PCUICAst.arity_up_sort] in h2', hU'.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hg')
    as (n1 & a1 & b1 & X1 & B1 & s1 & sT1 & sU1 & e & ha & hT1 & hc1 & ws1 & le1 & hU1).
  subst Tu.
  pose proof (h2g := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ ha hT1 hc1
                      (PCUICTyping.typing_tUpA_relevant hg') ws1 le1 hU1).
  destruct (PCUICAlphaAdmissible.inversion_tProd hU) as [hjA hB].
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [_ hBk].
  destruct (PCUICAlphaAdmissible.inversion_tProd hT') as [hjA' hBk'].
  destruct (PCUICAlphaAdmissible.inversion_tProd hU') as [_ hB'].
  destruct (PCUICAlphaAdmissible.inversion_tProd hT1) as [hjX hB1].
  (* the three domains are related by chains *)
  pose proof (chP := typing_unique wfΣ _ _ _ _ ha hg).
  destruct (chain_product_collapse wfΣ hNorm hInj hT1 chP) as [chXD chB].
  pose proof (chG := typing_unique wfΣ _ _ _ _ hg' h2g).
  cbn [PCUICAst.arity_up] in chG.
  destruct (chain_product_collapse wfΣ hNorm hInj hT' chG) as [chD'X _].
  pose proof (chDD := chain_trans chD'X chXD).
  pose proof (hyQ := chain_retype wfΣ
    (prod_dom_chain_of wfΣ hNorm hInj ws chDD _ _ hjA' (vass_s_sorted hjA)) h2').
  pose proof (wfΓ1 := typing_wf_local hB).
  pose proof (hRel := type_Rel Σ _ 0 (vass na A1 DJ) wfΓ1 eq_refl). cbn in hRel.
  pose proof (hcl1 := typing_closed_context hRel).
  pose proof (hRel' := chain_retype wfΣ
     (chain_weakening_0 wfΣ (Γ' := [vass na A1 DJ]) wfΓ1 (chain_sym chDD)) hRel).
  pose proof (hRelX := chain_retype wfΣ
     (chain_weakening_0 wfΣ (Γ' := [vass na A1 DJ]) wfΓ1 (chain_sym chXD)) hRel).
  cbn in hRel', hRelX.
  pose proof (wT1 := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hT1). cbn in wT1.
  pose proof (chPw := chain_weakening_0 wfΣ (Γ' := [vass na A1 DJ]) wfΓ1 chP). cbn in chPw.
  destruct (chain_product_collapse wfΣ hNorm hInj wT1 chPw) as [_ chBw].
  pose proof (chBx := chBw _ hRelX).
  pose proof (wT := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hT). cbn in wT.
  pose proof (wT' := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hT'). cbn in wT'.
  pose proof (wU := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hU). cbn in wU.
  destruct (PCUICAlphaAdmissible.inversion_tProd wT) as [jL sJk].
  destruct (PCUICAlphaAdmissible.inversion_tProd wT') as [jL' sJk'].
  destruct (PCUICAlphaAdmissible.inversion_tProd wU) as [_ sJ].
  destruct (PCUICAlphaAdmissible.inversion_tProd wT1) as [jX sB1].
  pose proof (wk := sort_typing_wf_sort _ _ _ sJk).
  destruct B1; cbn in hc1; try discriminate hc1.
  2:{ exfalso. cbn in chBx.
      destruct (chain_target_sorted wfΣ (chain_sym chBx) _ (type_Sort Σ _ k wfΓ1 wk)) as [sp hsp].
      exact (chain_prod_sort_absurd wfΣ hNorm hInj hsp chBx). }
  injection hc1 as ->. cbn in chBx, sB1, wT1, h2g, hU1.
  eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
  eapply conv_η_fun; [exact hjA|exact hB|exact h2|exact hyQ|].
  pose proof (wx := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 h2). cbn in wx.
  pose proof (wy := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hyQ). cbn in wy.
  pose proof (wa := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hg). cbn in wa.
  pose proof (wa1 := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 ha). cbn in wa1.
  pose proof (wg := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hg'). cbn in wg.
  pose proof (happ1 := type_App _ _ _ _ _ _ _ _ _ jL sJk wa hRel). cbn in happ1.
  pose proof (happ3 := type_App _ _ _ _ _ _ _ _ _ jX sB1 wa1 hRelX). cbn in happ3.
  pose proof (happ2 := type_App _ _ _ _ _ _ _ _ _ jL' sJk' wg hRel'). cbn in happ2.
  pose proof (bL := conv_upA_beta typing Σ _ na A1 (Sort.super K) _ (tSort K) na A1 sb _ (tSort k) k K
                      _ (tRel 0) jL sJ hRel eq_refl wx (type_Up _ _ _ _ _ happ1 ws le)).
  pose proof (bR := conv_upA_beta typing Σ _ na A1 (Sort.super K) _ (tSort K) na A1' sb' _ (tSort k') k' K
                      _ (tRel 0) jL sJ hRel eq_refl wy (type_Up _ _ _ _ _ happ2 ws le')).
  pose proof (bI := conv_upA_beta typing Σ _ na A1' sb' _ (tSort k') n1 a1 b1 _ (tSort s1) s1 k'
                      _ (tRel 0) jL' sJk' hRel' eq_refl wg (type_Up _ _ _ _ _ happ3 ws1 le1)).
  cbn in bL, bR, bI |- *.
  pose proof (cU := conv_Up typing Σ _ _ _ k' K k' K ws1 ws ws1 ws
                      ltac:(reflexivity) ltac:(reflexivity) le' le' bI).
  pose proof (cUU := conv_up_up typing Σ _ _ s1 k' K happ3 ws1 ws le1 le').
  pose proof (happ3k := chain_retype wfΣ chBx happ3).
  pose proof (es := sort_of_type_compare wfΣ hNorm hInj happ3 happ3k).
  pose proof (cA := app_annotations_conv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ happ1 happ3k).
  pose proof (ws1' := typing_wf_sort wfΣ happ3).
  pose proof (cF := conv_Up typing Σ _ _ _ k K s1 K wk ws ws1' ws
                      ltac:(symmetry; exact es) ltac:(reflexivity) le
                      ltac:(etransitivity; [exact le1|exact le']) cA).
  eapply conv_Trans; [exact hcl1|exact bL|].
  eapply conv_Trans; [exact hcl1|exact cF|].
  apply conv_Sym.
  eapply conv_Trans; [exact hcl1|exact bR|].
  eapply conv_Trans; [exact hcl1|exact cU|exact cUU].
Qed.

Lemma up_walk_raise_conv {Γ u u' uJ} (tel : context) : forall pre s sJ sJ' args,
  movable_tel pre tel = true ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  All (fun y => ∑ T, Σ ;;; Γ |- y : T)
    (raise_args_from u' uJ sJ' tel (up_tel (subst_instance u tel) (subst_instance u' tel) s args)) ->
  All2 (fun x y => forall T, Σ ;;; Γ |- x : T -> convSpec0 typing Σ Γ x y T)
    (raise_args_from u uJ sJ tel args)
    (raise_args_from u' uJ sJ' tel (up_tel (subst_instance u tel) (subst_instance u' tel) s args)).
Proof.
  induction tel as [|d tel0 ih]; intros pre s sJ sJ' args hm hc hall.
  - cbn in hc |- *. depelim hc. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    rewrite !subst_instance_cons in hall |- *.
    rewrite subst_instance_cons subst_telescope_cons in hc.
    destruct args as [|i args]; [cbn in hc; depelim hc|].
    cbn in hc. depelim hc.
    match goal with h : _ ;;; _ |- i : _ |- _ =>
      assert (hi : Σ ;;; Γ |- i : subst s 0 ty@[u]) by exact h; clear h end.
    rewrite -(subst_app_telescope [i] s 0) in hc.
    destruct (annotated_typing_boundary hi) as [Su hTu].
    cbn [up_tel raise_args_from decl_type map_decl] in hall |- *.
    depelim hall.
    match goal with h : ∑ T, _ |- _ => destruct h as [Ty hy] end.
    constructor; [|exact (ih _ _ _ _ _ hm hc hall)].
    clear ih hall hc hm.
    intros T hx.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n [a [b [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      rewrite (up_entry_sort _ _ _ _ _ _ e) in hy |- *.
      rewrite !(raise_arg_sort _ _ _ _ _ _ ec) in hx, hy |- *.
      destruct (inversion_tUp hy) as (hin & wJ & le2).
      destruct (inversion_tUp hin) as (ha & w' & le1).
      eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
      apply conv_Sym.
      exact (conv_up_up typing Σ Γ _ _ _ _ ha w' wJ le1 le2).
    + pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      rewrite (up_entry_rel _ _ _ _ _ _ e).
      rewrite !(raise_arg_rel _ _ _ _ _ _ ec) in hx |- *.
      exact (conv_Refl typing Σ Γ _ _ hx).
    + destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      rewrite (up_entry_arity _ _ _ _ _ _ _ _ _ _ e) in hy |- *.
      rewrite !(raise_arg_arity _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in hx, hy |- *.
      exact (upA_upA_conv hx hy).
    + rewrite (up_entry_fo _ _ _ _ _ hfo).
      rewrite !(raise_arg_atom _ _ _ _ _ hfo) in hx |- *.
      exact (conv_Refl typing Σ Γ _ _ hx).
Qed.

Lemma ctx_inst_all_typed {Γ args Ξ} :
  ctx_inst (typing Σ) Γ args Ξ -> All (fun y => ∑ T, Σ ;;; Γ |- y : T) args.
Proof.
  induction 1; [constructor|constructor; [eexists; eassumption|assumption]|assumption].
Qed.

Theorem ind_up_nodes_chain {Γ i mdecl idecl v u u' args s s'} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' args) : tSort s' ->
  Chain Σ Γ (tInd i u args) (tInd i u' (ind_up_args mdecl idecl u u' args)).
Proof.
  intros hd hv cmp tL tR.
  destruct (ind_var_movable _ _ _ _ hv) as [hmov hvar].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tL) as tL0.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tR) as tR0.
  pose proof (typing_wf_local tL) as wfΓ.
  pose proof (typing_wf_sort wfΣ tL0) as wL. pose proof (typing_wf_sort wfΣ tR0) as wR.
  assert (upper : ∑ U, wf_sort Σ U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u idecl.(ind_sort)) U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u' idecl.(ind_sort)) U).
  { change (wf_sort Σ (subst_instance_sort u idecl.(ind_sort))) in wL.
    change (wf_sort Σ (subst_instance_sort u' idecl.(ind_sort))) in wR.
    destruct (ind_sort idecl) as [| |l]; cbn [subst_instance_sort] in *.
    - exists sSProp. split; [exact wL|split; reflexivity].
    - exists sProp. split; [exact wL|split; reflexivity].
    - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wL wR)|].
      split; [apply leq_sort_sup_l|apply leq_sort_sup_r]. }
  destruct upper as [U [wU [lU lU']]].
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & hu & ca).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd1 & hu' & ca').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md0 id0.
  pose proof (cmp_variance_length _ _ _ _ cmp) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca) as haJ.
  pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ _ mdecl idecl wfΓ hd hmov hleq' huJ ca') as haJ'.
  cbn zeta in haJ, haJ'.
  assert (cv : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] U (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] U (tInd i u' (ind_up_args mdecl idecl u u' args))) (tSort U)).
  { eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args _ mdecl idecl v U); try eassumption.
    eapply conv_ctx_inst_of_pairs_plain; [exact haJ|].
    pose proof (ctx_inst_all_typed haJ') as hall.
    unfold ind_up_args, raise_args, ind_telescope in hall, ca |- *.
    rewrite !rev_subst_instance in hall, ca |- *.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca.
    exact (up_walk_raise_conv _ _ _ _ _ _ (ind_movable_tel _ _ _ hmov) ca hall). }
  apply (chain_raise tL0 wU lU).
  apply (chain_cons (existT _ U cv)).
  apply (chain_lower tR0 wU lU').
  apply chain_nil.
Qed.

End DirectChain.
End AbstractPositivity.
