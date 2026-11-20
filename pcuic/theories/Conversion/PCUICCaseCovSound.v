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

(** A chain from a type ends at a type.  (This is
    [PCUICArityRaise.chain_target_sorted_any], restated here because that
    file comes after the soundness of the comparison, which uses this one.) *)
Lemma chain_target_sorted_any {Γ A B} (ch : Chain Σ Γ A B) :
  forall s, typing Σ Γ A (tSort s) -> ∑ s', typing Σ Γ B (tSort s').
Proof.
  induction ch as [A|A X B [r st] ch IH|A s0 s1 B h w l ch IH|A s0 s1 B h w l ch IH];
    intros s hA.
  - exists s. exact hA.
  - exact (IH r (conv_typing wfΣ _ _ _ _ st).2).
  - exact (IH s1 (type_Up _ _ _ _ _ h w l)).
  - exact (IH s0 h).
Qed.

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
  destruct (chain_target_sorted_any chX _ tAJ) as [s4 tB].
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as (md0 & id0 & _ & hd0 & cuJ & hB).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  destruct (up_node_down wfΣ hNorm hInj X hd hv hvar cmp1 cu cuJ hlp tL tJ1 wfΔ hB) as [hY ch2].
  split; [exact hY|].
  exact (chain_trans ch1 (chain_trans chX ch2)).
Qed.

(** What the two context bridges and the chain of the case types ask of
    two nodes: an index tail accepted by the one is accepted by the other,
    and the two nodes over this tail are chain related. *)
Definition nodes_over Γ i mdecl idecl u u' (pars pars' : list term) : Type :=
  forall Δ X, wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) pars' ++ X) (List.rev (ind_telescope mdecl idecl u')) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) pars ++ X) (List.rev (ind_telescope mdecl idecl u))
  × Chain Σ (Γ ,,, Δ) (tInd i u' (List.map (lift0 #|Δ|) pars' ++ X))
      (tInd i u (List.map (lift0 #|Δ|) pars ++ X)).

Lemma nodes_over_var {Γ i mdecl idecl v u u' pars idx pars' idx' s s'} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u (pars ++ idx) : tSort s ->
  Σ ;;; Γ |- tInd i u' (pars' ++ idx') : tSort s' ->
  Chain Σ Γ (tInd i u (pars ++ idx)) (tInd i u' (pars' ++ idx')) ->
  nodes_over Γ i mdecl idecl u u' pars pars'.
Proof.
  intros hd hv hvar cmp hlp hlp' tL tR ch Δ X wfΔ hA.
  exact (nodes_chain_over X hd hv hvar cmp hlp hlp' tL tR ch wfΔ hA).
Qed.

(** The same for equal instances and convertible parameters, with no
    hypothesis on the block: two steps of the congruence of the node. *)
Lemma nodes_over_eq {Γ i mdecl idecl u u' pars pars'} :
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  All2 (fun t' t => ∑ A, convSpec0 typing Σ Γ t' t A) pars' pars ->
  nodes_over Γ i mdecl idecl u u' pars pars'.
Proof.
  intros hd cu cu' eu hpp Δ X wfΔ hA.
  pose proof (All_local_env_app_inv wfΔ).1 as wfΓ.
  pose proof (wf_local_closed_context wfΓ) as hcl.
  assert (eu' : cmp_universe_instance (eq_universe Σ) u' u) by (symmetry; exact eu).
  pose proof (conv_Ind typing Σ (Γ ,,, Δ) i u' u _ _ mdecl idecl wfΔ hd cu' cu eu'
    (conv_ctx_inst_refl hA)) as c1.
  destruct (conv_typing wfΣ _ _ _ _ c1) as [_ t1].
  destruct (PCUICAlphaAdmissible.inversion_tInd t1) as (md0 & id0 & _ & hd0 & _ & hB).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  assert (hall : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ (Γ ,,, Δ))
            (List.map (lift0 #|Δ|) pars' ++ X) (List.map (lift0 #|Δ|) pars ++ X)).
  { apply All2_app; [|apply PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl].
    apply All2_map. eapply All2_impl; [exact hpp|].
    intros t' t [A c] B hB'.
    pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ' := []) wfΔ hcl c) as cw.
    exact (PCUICNormalSound.conversion_retype wfΣ cw hB'). }
  assert (euu : cmp_universe_instance (eq_universe Σ) u u) by reflexivity.
  pose proof (conv_Ind typing Σ (Γ ,,, Δ) i u u _ _ mdecl idecl wfΔ hd cu cu euu
    (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_of_All2 hB hall)) as c2.
  destruct (conv_typing wfΣ _ _ _ _ c2) as [_ t2].
  destruct (PCUICAlphaAdmissible.inversion_tInd t2) as (md0 & id0 & _ & hd0 & _ & hC).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  split; [exact hC|].
  exact (chain_trans (chain_of_conv c1) (chain_of_conv c2)).
Qed.

(** ** The two branch contexts (B3 of note 195) *)

(** The variables of a context that are typed at the fields of a
    constructor move a judgment of the branch context into it. *)
Lemma branch_ctx_ids {Γ ci k mdecl idecl cdecl p br Φ} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  let q := #|cdecl.(cstr_args)| in
  #|Φ| = q ->
  wf_local Σ (Γ ,,, Φ) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  ctx_inst (typing Σ) (Γ ,,, Φ) (List.map (lift0 q) p.(pparams) ++ List.rev (List.map tRel (seq 0 q)))
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  ids_sub (Σ := Σ) Γ (inst_case_branch_context p br) Φ.
Proof.
  intros hdc alpha hlp q hlD wfD wfB hi'.
  set (cfs := List.rev (List.map tRel (seq 0 q))) in *.
  assert (hlcfs : #|cfs| = q) by (subst cfs; rewrite List.length_rev List.length_map length_seq; reflexivity).
  pose proof hdc.p1 as hd.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  set (pL := map_predicate_k id (lift q) 0 p).
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)).
  { subst pL. cbn [pparams map_predicate_k]. rewrite List.length_map. exact (eq_trans hlp hnp). }
  assert (eΔ : inst_case_branch_context pL br = lift_context q 0 (inst_case_branch_context p br)).
  { unfold inst_case_branch_context. subst pL. cbn [pparams puinst map_predicate_k]. symmetry.
    apply PCUICConstructorObserverCore.observer_lift_inst_case_context.
    rewrite hlp (PCUICClosedConv.closedn_ctx_alpha alpha).
    exact (PCUICClosedTyp.closed_cstr_branch_context_npars hdc). }
  assert (hlB : #|inst_case_branch_context p br| = q) by (rewrite inst_case_branch_context_length; exact eqb).
  assert (wfBL : wf_local Σ (Γ ,,, Φ ,,, case_branch_context ci.(ci_ind) mdecl pL (forget_types br.(bcontext)) cdecl)).
  { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) eΔ -hlD. exact (weakening_wf_local (wfΣ := wfΣ) wfB wfD). }
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)).
  assert (he : cstr_node_type ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)
               = tInd ci.(ci_ind) (puinst pL) (pparams pL ++ nidx)).
  { unfold cstr_node_type. rewrite (firstn_app_exact _ _ _ (eq_sym hparsL)). reflexivity. }
  change (ctx_inst (typing Σ) (Γ ,,, Φ) (pparams pL ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl (puinst pL)))) in hi'.
  destruct (PCUICBranchInstantiation.case_branch_substitution (wfΣ := wfΣ) hparsL alpha hi' he wfBL)
    as [sb [sp [hfull [hparams [hbs hsub]]]]].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL)) in hbs.
  assert (hsb : sb = List.rev cfs).
  { pose proof (context_subst_length hbs) as l1.
    pose proof (context_subst_assumptions_length hbs) as l2.
    assert (hlD2 : #|case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl| = q).
    { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) /inst_case_branch_context /inst_case_context. len. }
    assert (ha : assumption_context (case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite l2 hlD2. exact hlcfs. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD2 (eq_sym hlcfs))) as c1.
    exact (context_subst_fun hbs c1). }
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha) eΔ in wfBL, hsub.
  rewrite hsb in hsub. subst cfs. rewrite List.rev_involutive in hsub.
  split; [exact wfD|]. split; [rewrite hlD hlB; reflexivity|].
  split; [exact (wf_local_closed_context wfB)|].
  rewrite hlD hlB. split; [exact wfBL|exact hsub].
Qed.

(** Two matches on a covariant block whose instances agree by the
    variance and whose nodes are related: a judgment of a branch context
    of the one holds in the branch context of the other. *)
Lemma branch_ctx_ids_cov {Γ ci k mdecl idecl cdecl v p p' br br' idx idx' s s'} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  #|p.(pparams)| = mdecl.(ind_npars) -> #|p'.(pparams)| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ idx) : tSort s ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ idx') : tSort s' ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p' br') ->
  ids_sub (Σ := Σ) Γ (inst_case_branch_context p br) (inst_case_branch_context p' br').
Proof.
  intros hdc hv hno hlp hlp' tL tR alpha alpha' wfB wfD.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local tL) as wfΓ.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  set (u := p.(puinst)) in *. set (u' := p'.(puinst)) in *.
  set (pars := p.(pparams)) in *. set (pars' := p'.(pparams)) in *.
  set (q := #|cdecl.(cstr_args)|).
  set (Φ' := inst_case_branch_context p' br') in *.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd0 & cu' & hinst').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  assert (hpars' : ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params)))).
  { pose proof hinst' as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    rewrite context_assumptions_subst_instance context_assumptions_rev -hnp in dom.
    rewrite (firstn_app_exact _ _ _ (eq_sym hlp')) in dom. exact dom. }
  destruct (cov_facts hdc hv) as [_ [_ hca]].
  assert (eqb' : #|br'.(bcontext)| = q).
  { rewrite (All2_length alpha'). apply cstr_branch_context_length. }
  assert (hlD : #|Φ'| = q) by (subst Φ'; rewrite inst_case_branch_context_length; exact eqb').
  pose proof (PCUICConstructorObserverCore.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu' hpars') as tC0.
  assert (aD : eq_context_upto_names (inst_case_context pars' u' (cstr_branch_context ci mdecl cdecl)) Φ').
  { apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context pars' u' (cstr_branch_context ci mdecl cdecl)) (Γ ,,, Φ'))
    by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
  pose proof (PCUICProofSubstitution.typing_alpha_context aDD wfD tC0) as tC.
  clear tC0.
  change #|cstr_args cdecl| with q in tC.
  set (cidx := List.map (subst (List.rev pars') q) (List.map (expand_lets_k (ind_params mdecl)@[u'] q) (cstr_indices cdecl)@[u'])) in *.
  set (cfs := to_extended_list (cstr_args cdecl)) in *.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tC) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md5 & id5 & _ & hd5 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e5 e6]. subst md5 id5.
  pose proof (hno Φ' cidx wfD) as hnd.
  rewrite hlD in hnd.
  destruct (hnd hA) as [hcI ch2]. clear hnd.
  pose proof (chain_retype wfΣ ch2 tC) as hU.
  assert (hparsL : #|List.map (lift0 q) pars| = context_assumptions mdecl.(ind_params))
    by (rewrite length_map hlp; exact hnp).
  assert (hparsL3 : #|List.map (lift0 q) pars'| = context_assumptions mdecl.(ind_params))
    by (rewrite length_map hlp'; exact hnp).
  assert (hle : context_assumptions mdecl.(ind_params) <= #|List.map (lift0 q) pars' ++ cfs|)
    by (rewrite length_app; lia).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc
    (pars' := List.map (lift0 q) pars) (idx' := cidx) hparsL hle hU) as [hconvU [hC' hall]].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL3)) in hconvU, hC', hall.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hC') as (md4 & id4 & cd4 & _ & hdc4 & _ & hi').
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc4)) as [e2 [e3 e4]].
  subst md4 id4 cd4.
  assert (hassA : assumption_context (cstr_args cdecl)) by (apply PCUICFieldRetyping.no_let_assumption_context; exact hca).
  assert (eext : cfs = List.rev (List.map tRel (seq 0 q))).
  { unfold cfs. rewrite -(List.rev_involutive (to_extended_list (cstr_args cdecl))).
    rewrite (PCUICConstructorObserverCore.observer_variables_idsn _ hassA). apply rev_idsn_seq. }
  rewrite eext in hi'.
  exact (branch_ctx_ids (p := p) (br := br) hdc alpha hlp hlD wfD wfB hi').
Qed.


(** ** The two predicate contexts *)
Lemma pred_ctx_ids_cov {Γ ci mdecl idecl v p p' s s'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  wf_predicate mdecl idecl p -> wf_predicate mdecl idecl p' ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) : tSort s ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) : tSort s' ->
  ids_sub (Σ := Σ) Γ (case_predicate_context ci.(ci_ind) mdecl idecl p)
    (case_predicate_context ci.(ci_ind) mdecl idecl p').
Proof.
  intros hd hv hno wpred wpred' hpc hpc' wfP tL tR.
  pose proof (typing_wf_local tL) as wfΓ.
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (wf_predicate_length_pars wpred') as hlp'.
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & cu & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd0 & cu' & hci').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
  destruct (case_down_predicate_context_typed wfΣ (u' := p'.(puinst)) (p := p') hd hv wfΓ cu' hci' hpc') as [wfU hrel3].
  assert (efn : firstn mdecl.(ind_npars) (p'.(pparams) ++ p'.(pindices)) = p'.(pparams)).
  { apply firstn_app_exact. symmetry. exact hlp'. }
  assert (eP : case_predicate_context ci.(ci_ind) mdecl idecl
                 (case_down_predicate ci mdecl p'.(puinst) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) p')
             = case_predicate_context ci.(ci_ind) mdecl idecl p').
  { unfold case_predicate_context, case_down_predicate.
    cbn [pparams puinst pcontext]. rewrite efn. reflexivity. }
  rewrite eP in wfU, hrel3. rewrite efn in hrel3.
  assert (hlU : #|case_predicate_context ci.(ci_ind) mdecl idecl p'| = S #|idecl.(ind_indices)|).
  { unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rewrite map2_length; len; rewrite ?(All2_length hpc') ?ind_predicate_context_length //. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel3) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  rewrite -hlU in hA, hrel3 |- *.
  destruct (hno _ _ wfU hA) as [_ ch2].
  pose proof (chain_retype wfΣ ch2 hrel3) as hrel1.
  rewrite hlU in hrel1.
  exact (pred_ctx_ids wfΣ hd wpred cu hpc wfP wfU hlU hrel1).
Qed.


(** ** One type for the two matches *)

(** The predicate [p] returning [ret] at the sort [ps]. *)
Definition pred_return (p : predicate term) (ps : sort) (ret : term) : predicate term :=
  {| pparams := p.(pparams); pindices := p.(pindices); psort := ps;
     puinst := p.(puinst); pcontext := p.(pcontext); preturn := ret |}.

Lemma case_types_chain {Γ ci mdecl idecl v p p' c c' U} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort p.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices) predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort p'.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl p'.(pindices) predctx' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) p.(pindices) p'.(pindices) ->
  convSpec0 typing Σ Γ c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  wf_sort Σ U -> leq_sort Σ p.(psort) U -> leq_sort Σ p'.(psort) U ->
  convSpec0 typing Σ (Γ ,,, predctx) (tUp p.(psort) U p.(preturn)) (tUp p'.(psort) U p'.(preturn)) (tSort U) ->
  Chain Σ Γ (case_type predctx p p.(pindices) c) (case_type predctx' p' p'.(pindices) c').
Proof.
  intros predctx predctx' hd hv hno hno' hret hside hc hret' hside' hc' hidx cscrut wU leL leR cret.
  pose proof (typing_wf_local hc) as wfΓ.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (wf_predicate_length_pars wpred') as hlp'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sR tR].
  (* the right return type in the left predicate context *)
  pose proof (pred_ctx_ids_cov hd hv hno' wpred' wpred hpc' hpc wfP' tR tL) as hids.
  pose proof (ids_move_typing wfΣ hids hret') as hretQ.
  (* the right indices and scrutinee at the left node *)
  destruct (hno [] p'.(pindices) wfΓ
    ltac:(cbn; rewrite map_lift0; exact hinst')) as [hI' chI].
  cbn in hI', chI. rewrite !map_lift0 in hI', chI.
  pose proof (chain_retype wfΣ chI hc') as hcQ.
  set (q := pred_return p p'.(psort) p'.(preturn)).
  assert (hsideQ : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci q p'.(psort) mdecl idecl
            p.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl q)).
  { constructor; try assumption; reflexivity. }
  (* the substitution of the left indices and scrutinee *)
  pose proof (case_type_beta_std wfΣ hd hv hret hside hc) as b1.
  pose proof (case_type_beta_std wfΣ (p := q) hd hv hretQ hsideQ hc) as b2.
  pose proof (case_type_beta_std wfΣ hd hv hret' hside' hc') as b4.
  pose proof (PCUICCovariantCasePushCore.side_reindex (J := p'.(pindices)) hsideQ hI') as hsideQ2.
  pose proof (case_type_beta_std wfΣ (p := PCUICCovariantCasePushCore.pred_reindex q p'.(pindices))
    hd hv hretQ hsideQ2 hcQ) as b3.
  assert (hall : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ)
            (p.(pparams) ++ p.(pindices)) (p.(pparams) ++ p'.(pindices))).
  { apply All2_app; [|exact hidx].
    apply All2_same. intros x A h. exact (conv_Refl typing Σ Γ _ _ h). }
  pose proof (PCUICCovariantCasePushCore.case_type_index_conv wfΣ (p := q) hd hretQ hsideQ hinst hI' hc hcQ hall cscrut) as b23.
  (* the substituted comparison of the returns *)
  assert (hi : ctx_inst (typing Σ) Γ (p.(pindices) ++ [c]) (List.rev predctx)).
  { exact (PCUICCaseInstantiation.predicate_ctx_inst (ci := ci) (p := p) (c := c) (indices := p.(pindices))
      wfΓ hd wpred cup wfP hpc hinst hc). }
  pose proof (PCUICCtxInst.ctx_inst_subslet wfP hi) as hsub.
  assert (eσ : ctx_inst_sub hi = c :: List.rev p.(pindices)).
  { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
    assert (hlpc : #|pcontext p| = S #|ind_indices idecl|).
    { rewrite (All2_length hpc) ind_predicate_context_length. reflexivity. }
    assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    assert (lcidx : #|p.(pindices)| = #|ind_indices idecl|).
    { pose proof (ctx_inst_length hinst) as l. rewrite context_assumptions_rev in l. unfold ind_telescope in l.
      pose proof (PCUICCovariantPushCore.cov_tel_no_let _ _ _ _ hv) as l2. rewrite context_assumptions_rev in l2.
      pose proof (context_assumptions_length_bound (ind_params mdecl)).
      pose proof (context_assumptions_length_bound (ind_indices idecl)).
      len in l. len in l2. rewrite hlp hnp in l. rewrite /app_context context_assumptions_app in l l2. lia. }
    assert (hlP : #|predctx| = #|p.(pindices) ++ [c]|).
    { unfold predctx. rewrite (case_predicate_context_length (ci := ci) wpred) length_app. cbn. rewrite hlpc. lia. }
    assert (ha : assumption_context predctx).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn hlP. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
    rewrite List.rev_app_distr in c1.
    exact (context_subst_fun (ctx_inst_context_subst hi) c1). }
  pose proof (substitution_convSpec0 (Δ := []) hsub wfP cret) as cσ. cbn in cσ.
  rewrite eσ in cσ.
  destruct (conv_typing wfΣ _ _ _ _ b1) as [_ tA].
  destruct (conv_typing wfΣ _ _ _ _ b2) as [_ tA'].
  pose proof (chain_raise tA wU leL
    (chain_cons (existT _ U cσ) (chain_sym (chain_raise tA' wU leR (chain_nil _ _ _))))) as chA.
  refine (chain_trans (chain_of_conv b1) (chain_trans chA _)).
  refine (chain_trans (chain_sym (chain_of_conv b2)) (chain_trans (chain_of_conv b23) _)).
  exact (chain_trans (chain_of_conv b3) (chain_sym (chain_of_conv b4))).
Qed.


(** ** The congruence of two matches on a covariant block

    The two matches are typed in one context, each at its own case type.
    The scrutinees convert, the returns convert once raised to a common
    sort, and the branches convert; the instances of the two predicates
    agree up to the variance of the block.  Both predicates are raised to
    the common sort, the right match is retyped at the left case type
    along [case_types_chain], and [header_move_scrutinee] relates the
    two raised matches. *)
Lemma case_cov_conv {Γ ci mdecl idecl v p p' c c' brs brs' U typs} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ->
  (forall v', ind_var ci.(ci_ind) mdecl idecl = Some v' ->
     cmp_universe_instance_variance (eq_universe Σ) v' p.(puinst) p'.(puinst)) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort p.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices) predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl
    (case_motive predctx p) brs ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort p'.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl p'.(pindices) predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) p.(pindices) p'.(pindices) ->
  convSpec0 typing Σ Γ c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  wf_sort Σ U -> leq_sort Σ p.(psort) U -> leq_sort Σ p'.(psort) U ->
  is_allowed_ind_elimination idecl.(ind_kelim) U ->
  convSpec0 typing Σ (Γ ,,, predctx) (tUp p.(psort) U p.(preturn)) (tUp p'.(psort) U p'.(preturn)) (tSort U) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') (case_type predctx p p.(pindices) c).
Proof.
  intros predctx predctx' hd hv hno hno' hcmp hret hside hbrt hc hret' hside' hbrt' hc' hidx cscrut wU leL leR hal cret hbrs.
  pose proof (case_types_chain hd hv hno hno' hret hside hc hret' hside' hc' hidx cscrut wU leL leR cret) as chT.
  pose proof hside as [enp wpred cup wfP hpc hal0 hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (hTL := PCUICNormalSound.raised_case_typing Σ wfΣ hd hret hc hside hbrt wU leL hal).
  pose proof (hTR := PCUICNormalSound.raised_case_typing Σ wfΣ hd hret' hc' hside' hbrt' wU leR hal).
  pose proof (hTR' := chain_retype wfΣ (chain_sym chT) hTR).
  assert (eU : eq_sort Σ U U) by (cbn; reflexivity).
  assert (hctx : eq_context_upto_names p.(pcontext) p'.(pcontext)).
  { etransitivity; [exact hpc|]. symmetry. exact hpc'. }
  assert (cret' : convSpec0 typing Σ (Γ ,,, inst_case_predicate_context (lift_predicate p U))
            (lift_predicate p U).(preturn) (lift_predicate p' U).(preturn) (tSort (lift_predicate p U).(psort))).
  { rewrite -(PCUICRenameTyp.case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := mdecl) (idecl := idecl)
      (p := lift_predicate p U) hpc). exact cret. }
  pose proof (cstep := header_move_any_scrutinee wfΣ hNorm hInj hUp (typs := typs)
    (p := lift_predicate p U) (p' := lift_predicate p' U) hd
    (fun v' e => (PCUICCovariantPushCore.ind_var_cov_at _ _ _ _ _ hv e, hcmp v' e)) hTL hTR'
    (fun A h => PCUICNormalSound.conversion_retype wfΣ cscrut h) eU hctx cret' hbrs).
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ mdecl idecl hd hret hc hside hbrt
    (case_type_sorting (wfΣ := wfΣ) hd hret hside hc)).
  pose proof (hcaseR := type_Case Σ Γ _ p' c' brs' _ _ mdecl idecl hd hret' hc' hside' hbrt'
    (case_type_sorting (wfΣ := wfΣ) hd hret' hside' hc')).
  pose proof (c1 := conv_case_up typing Σ Γ _ p c brs U _ wU leL hTL hcaseL).
  pose proof (c3 := conv_case_up typing Σ Γ _ p' c' brs' U _ wU leR hTR hcaseR).
  pose proof (c3' := PCUICNormalSound.conversion_retype wfΣ c3 hTR').
  pose proof (hcl := typing_closed_context hcaseL).
  exact (conv_Trans typing Σ Γ _ _ _ _ hcl (conv_Sym typing Σ Γ _ _ _ c1)
    (conv_Trans typing Σ Γ _ _ _ _ hcl cstep c3')).
Qed.


(** ** The soundness case of two stuck matches on a covariant block *)

(** Convertible scrutinees give the agreement of the two nodes: a chain
    between them, instances related by the variance, and convertible
    indices. *)
Lemma case_nodes_agree {Γ i mdecl idecl v u u' pars pars' idx idx' c c'} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- c : tInd i u (pars ++ idx) ->
  Σ ;;; Γ |- c' : tInd i u' (pars' ++ idx') ->
  convSpec0 typing Σ Γ c c' (tInd i u (pars ++ idx)) ->
  (forall v', ind_var i mdecl idecl = Some v' ->
     cmp_universe_instance_variance (eq_universe Σ) v' u u')
  × All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) idx idx'
  × nodes_over Γ i mdecl idecl u u' pars pars'
  × nodes_over Γ i mdecl idecl u' u pars' pars.
Proof.
  intros hd hv hlp hlp' hc hc' cscrut.
  destruct (conv_typing wfΣ _ _ _ _ cscrut) as [_ hc'L].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sR tR].
  pose proof (typing_unique wfΣ _ _ _ _ hc'L hc') as ch.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hl : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hl' : #|pars'| = #|mdecl.(ind_params)|) by lia.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tL tR ch)
    as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v2 & hd2 & hv2 & cu1 & cu2 & cmp & ach)].
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md id.
    pose proof (PCUICCovariantCasePushCore.All2_app_prefix pars idx pars' idx' ltac:(lia)
      (conv_ctx_inst_All2 cc)) as hpp.
    assert (eu' : cmp_universe_instance (eq_universe Σ) u' u) by (symmetry; exact eu).
    split; [|split; [|split]].
    + intros v' hvar.
      apply PCUICChainCollapse.cmp_variance_of_eq; [|exact eu].
      refine (PCUICIndMovable.declared_variance_length i u v' mdecl idecl hd _ cu1).
      unfold ind_var in hvar. destruct (ind_movable i mdecl idecl); [exact hvar|discriminate].
    + refine (PCUICCovariantCasePushCore.All2_app_suffix pars idx pars' idx' _
        (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ cc)). lia.
    + refine (nodes_over_eq hd cu1 cu2 eu _).
      apply All2_sym. eapply All2_impl; [exact hpp|].
      intros x y [A h]. exists A.
      exact (conv_Sym typing Σ Γ _ _ _ h).
    + exact (nodes_over_eq hd cu2 cu1 eu' hpp).
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md id.
    pose proof (PCUICCovariantPushCore.ind_var_cov_at _ _ _ _ _ hv hv2) as hv3.
    assert (v2 = v) by congruence. subst v2.
    split; [|split; [|split]].
    + intros v' hvar. assert (v' = v) by congruence. subst v'. exact cmp.
    + unfold ind_args_chain in ach.
      exact (node_indices_conv hl hl' ach (PCUICCovariantCasePushCore.ind_cov_indices_other hv)).
    + exact (nodes_over_var hd hv hv2 cmp hlp hlp' tL tR ch).
    + exact (nodes_over_var hd hv hv2 (cmp_variance_sym _ _ _ cmp) hlp' hlp tR tL (chain_sym ch)).
Qed.

(** The case of the comparison of two stuck matches on a covariant block,
    on what the soundness induction provides: the two matches are typed
    in one context, the scrutinees convert, the returns are comparable
    once the two predicate contexts are bridged, and the branches
    convert once the two nodes are known to agree. *)
Theorem case_cov_comparison_sound {Γ ci mdecl idecl v p p' c c' brs brs' typs} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort p.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices) predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl
    (case_motive predctx p) brs ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort p'.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl p'.(pindices) predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  convSpec0 typing Σ Γ c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  (PCUICNormalSound.normal_ctx_transport Σ (Γ ,,, predctx) (Γ ,,, predctx') ->
   PCUICNormalSound.normal_ctx_transport Σ (Γ ,,, predctx') (Γ ,,, predctx) ->
   (∑ cm, leq_sort Σ cm p.(psort) × leq_sort Σ cm p'.(psort))
   × (forall U, wf_sort Σ U -> leq_sort Σ p.(psort) U -> leq_sort Σ p'.(psort) U ->
      convSpec0 typing Σ (Γ ,,, predctx) (tUp p.(psort) U p.(preturn)) (tUp p'.(psort) U p'.(preturn)) (tSort U))) ->
  (nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
   nodes_over Γ ci.(ci_ind) mdecl idecl p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ->
   conv_branches (convSpec0 typing Σ) Γ p brs brs' typs) ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') (case_type predctx p p.(pindices) c).
Proof.
  intros predctx predctx' hd hv hret hside hbrt hc hret' hside' hbrt' hc' cscrut hretS hbrsS.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (wf_predicate_length_pars wpred') as hlp'.
  destruct (case_nodes_agree hd hv hlp hlp' hc hc' cscrut) as [hcmp [hidx [hno hno']]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sR tR].
  pose proof (pred_ctx_ids_cov hd hv hno wpred wpred' hpc hpc' wfP tL tR) as hidsL.
  pose proof (pred_ctx_ids_cov hd hv hno' wpred' wpred hpc' hpc wfP' tR tL) as hidsR.
  destruct (hretS (ids_transport hidsR) (ids_transport hidsL)) as [[cm [lcL lcR]] hupper].
  set (U := Sort.sup p.(psort) p'.(psort)).
  assert (wU : wf_sort Σ U).
  { exact (wf_sort_sup (typing_wf_sort wfΣ hret) (typing_wf_sort wfΣ hret')). }
  destruct (PCUICNormalSound.leq_sort_sup_of_common _ cm p.(psort) p'.(psort) lcL lcR) as [hleL hleR].
  pose proof (PCUICNormalSound.is_allowed_ind_elimination_sup _ _ _ hal hal') as hallowed.
  exact (case_cov_conv hd hv hno hno' hcmp hret hside hbrt hc hret' hside' hbrt' hc' hidx cscrut
    wU hleL hleR hallowed (hupper U wU hleL hleR) (hbrsS hno hno')).
Qed.


(** The predicate [p] under [n] more variables, at the indices [I]. *)
Definition lift_pred (n : nat) (p : predicate term) (I : list term) : predicate term :=
  pred_reindex (rename_predicate (lift_renaming n 0) p) I.

Lemma lift_pred_facts {Γ Δ ci p md id I c} :
  declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
    (case_predicate_context ci.(ci_ind) md id p) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p |- p.(preturn) : tSort p.(psort) ->
  wf_local Σ (Γ ,,, Δ) ->
  Σ ;;; Γ ,,, Δ |- c : tInd ci.(ci_ind) p.(puinst) (List.map (lift0 #|Δ|) p.(pparams) ++ I) ->
  let p1 := lift_pred #|Δ| p I in
  (pparams p1 = List.map (lift0 #|Δ|) p.(pparams))
  × (case_predicate_context ci.(ci_ind) md id p1
     = lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p))
  × (preturn p1 = lift #|Δ| #|case_predicate_context ci.(ci_ind) md id p| p.(preturn))
  × (case_motive (case_predicate_context ci.(ci_ind) md id p1) p1
     = lift0 #|Δ| (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
  × (Σ ;;; Γ ,,, Δ ,,, case_predicate_context ci.(ci_ind) md id p1 |- p1.(preturn) : tSort p1.(psort))
  × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, Δ) ci p1 p1.(psort) md id I
      (case_predicate_context ci.(ci_ind) md id p1).
Proof.
  intros hd hs hret wfΔ hc p1.
  pose proof hs as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  set (f := lift_renaming #|Δ| 0) in *.
  assert (eP1 : case_predicate_context ci.(ci_ind) md id p1
                = lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p)).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry.
    exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (epar : pparams p1 = List.map (lift0 #|Δ|) p.(pparams)).
  { cbn. apply List.map_ext. intros x. now rewrite lift_rename. }
  assert (hlP : #|case_predicate_context ci.(ci_ind) md id p| = #|p.(pcontext)|)
    by exact (case_predicate_context_length (ci := ci) wpred).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sc tc].
  destruct (PCUICAlphaAdmissible.inversion_tInd tc) as (md1 & id1 & _ & hd1 & _ & hJ).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  assert (wf1 : wf_local Σ (Γ ,,, Δ ,,, case_predicate_context ci.(ci_ind) md id p1)).
  { rewrite eP1. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfΔ). }
  assert (er : preturn p1 = lift #|Δ| #|case_predicate_context ci.(ci_ind) md id p| p.(preturn)).
  { rewrite hlP. cbn. rewrite lift_rename. apply rename_ext. intros k. subst f.
    rewrite shiftn_lift_renaming Nat.add_0_r. reflexivity. }
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := case_predicate_context ci.(ci_ind) md id p)
    (Γ'' := Δ) wfΔ hret) as tw.
  rewrite -eP1 -er in tw. cbn [lift] in tw.
  split; [exact epar|]. split; [exact eP1|]. split; [exact er|].
  split.
  { symmetry. rewrite lift_rename. exact (PCUICRenameTyp.rename_case_motive (wfΣ := wfΣ) f hd wpred). }
  split; [exact tw|].
  constructor; try assumption; try reflexivity.
  - exact (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred).
  - rewrite epar. exact hJ.
Qed.

(** ** The chain of the two branch types (TO_REVIEW note 199.3)

    Two matches on a covariant block whose nodes are related in the two
    directions and whose returns convert once raised to a common sort:
    the types of the two branches of one constructor are related by a
    chain in the left branch context.  The right constructor application
    is moved to the left branch context, retyped at the left node over
    the same variables and realigned; the two applications are then
    convertible scrutinees for the chain of the two case types on the
    lifted predicates. *)
Lemma branch_types_chain {Γ ci k mdecl idecl cdecl v p p' br br' c c' U} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let bt := case_branch_type ci.(ci_ind) mdecl idecl p br (case_motive predctx p) k cdecl in
  let bt' := case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_motive predctx' p') k cdecl in
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  nodes_over Γ ci.(ci_ind) mdecl idecl p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort p.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices) predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort p'.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) mdecl idecl p'.(pindices) predctx' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  wf_local Σ (Γ ,,, bt.1) -> wf_local Σ (Γ ,,, bt'.1) ->
  wf_sort Σ U -> leq_sort Σ p.(psort) U -> leq_sort Σ p'.(psort) U ->
  convSpec0 typing Σ (Γ ,,, predctx) (tUp p.(psort) U p.(preturn)) (tUp p'.(psort) U p'.(preturn)) (tSort U) ->
  Chain Σ (Γ ,,, bt.1) bt.2 bt'.2.
Proof.
  intros predctx predctx' bt bt' hdc hv hno hno' hret hside hc hret' hside' hc' alpha alpha' wfB wfB'
    wU leL leR cret.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local hc) as wfΓ.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hix hps].
  pose proof hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hix' hps'].
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (wf_predicate_length_pars wpred') as hlp'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sR tR].
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  set (q := #|cdecl.(cstr_args)|).
  subst bt bt'. unfold case_branch_type, case_branch_type_gen in *. cbn [fst snd] in *.
  change (case_branch_context_gen ci mdecl (pparams p) (puinst p) (forget_types (bcontext br)) cdecl)
    with (case_branch_context ci mdecl p (forget_types (bcontext br)) cdecl) in *.
  change (case_branch_context_gen ci mdecl (pparams p') (puinst p') (forget_types (bcontext br')) cdecl)
    with (case_branch_context ci mdecl p' (forget_types (bcontext br')) cdecl) in *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha) in wfB |- *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha') in wfB'.
  set (Θ := inst_case_branch_context p br) in *.
  set (Θ' := inst_case_branch_context p' br') in *.
  pose proof (branch_ctx_ids_cov hdc hv hno' hlp' hlp tR tL alpha' alpha wfB' wfB) as hids.
  assert (hlΘ : #|Θ| = q).
  { subst Θ. rewrite inst_case_branch_context_length (All2_length alpha). apply cstr_branch_context_length. }
  (* the two constructor applications in the left branch context *)
  assert (hpars : forall (p0 : predicate term) idx s0, #|p0.(pparams)| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- tInd ci.(ci_ind) p0.(puinst) (p0.(pparams) ++ idx) : tSort s0 ->
    consistent_instance_ext Σ mdecl.(ind_universes) p0.(puinst)
    × ctx_inst (typing Σ) Γ p0.(pparams) (List.rev (subst_instance p0.(puinst) mdecl.(ind_params)))).
  { intros p0 idx s0 hl0 t0.
    destruct (PCUICAlphaAdmissible.inversion_tInd t0) as (md0 & id0 & _ & hd0 & cu0 & hinst0).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0. clear hd0.
    split; [exact cu0|].
    pose proof hinst0 as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    rewrite context_assumptions_subst_instance context_assumptions_rev -hnp in dom.
    rewrite (firstn_app_exact _ _ _ (eq_sym hl0)) in dom. exact dom. }
  assert (hctor : forall (p0 : predicate term) (br0 : branch term) idx s0, #|p0.(pparams)| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- tInd ci.(ci_ind) p0.(puinst) (p0.(pparams) ++ idx) : tSort s0 ->
    eq_context_upto_names br0.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    wf_local Σ (Γ ,,, inst_case_branch_context p0 br0) ->
    Σ ;;; Γ ,,, inst_case_branch_context p0 br0 |-
      tConstruct ci.(ci_ind) k p0.(puinst) (List.map (lift0 q) p0.(pparams) ++ to_extended_list cdecl.(cstr_args))
      : tInd ci.(ci_ind) p0.(puinst) (List.map (lift0 q) p0.(pparams) ++
          List.map (subst (List.rev p0.(pparams)) q)
            (List.map (expand_lets_k (ind_params mdecl)@[p0.(puinst)] q) (cstr_indices cdecl)@[p0.(puinst)]))).
  { intros p0 br0 idx s0 hl0 t0 al0 wf0.
    destruct (hpars p0 idx s0 hl0 t0) as [cu0 hp0].
    pose proof (PCUICConstructorObserverCore.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu0 hp0) as tC0.
    assert (aD : eq_context_upto_names (inst_case_context p0.(pparams) p0.(puinst) (cstr_branch_context ci mdecl cdecl))
                   (inst_case_branch_context p0 br0)).
    { apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
    assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context p0.(pparams) p0.(puinst) (cstr_branch_context ci mdecl cdecl))
                    (Γ ,,, inst_case_branch_context p0 br0))
      by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
    exact (PCUICProofSubstitution.typing_alpha_context aDD wf0 tC0). }
  pose proof (hctor p br _ _ hlp tL alpha wfB) as tC.
  pose proof (ids_move_typing wfΣ hids (hctor p' br' _ _ hlp' tR alpha' wfB')) as tC'.
  fold Θ in tC.
  set (cfs := to_extended_list (cstr_args cdecl)) in *.
  set (cidx := List.map (subst (List.rev (pparams p)) q)
    (List.map (expand_lets_k (ind_params mdecl)@[puinst p] q) (cstr_indices cdecl)@[puinst p])) in *.
  set (cidx' := List.map (subst (List.rev (pparams p')) q)
    (List.map (expand_lets_k (ind_params mdecl)@[puinst p'] q) (cstr_indices cdecl)@[puinst p'])) in *.
  (* the right application at the left node, realigned *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tC') as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md5 & id5 & _ & hd5 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e5 e6]. subst md5 id5. clear hd5.
  pose proof (hno Θ cidx' wfB) as hnd. rewrite hlΘ in hnd.
  destruct (hnd hA) as [hcI ch2]. clear hnd.
  pose proof (chain_retype wfΣ ch2 tC') as hU.
  assert (hparsL : #|List.map (lift0 q) (pparams p)| = context_assumptions mdecl.(ind_params))
    by (rewrite length_map hlp; exact hnp).
  assert (hparsL' : #|List.map (lift0 q) (pparams p')| = context_assumptions mdecl.(ind_params))
    by (rewrite length_map hlp'; exact hnp).
  assert (hle : context_assumptions mdecl.(ind_params) <= #|List.map (lift0 q) (pparams p') ++ cfs|)
    by (rewrite length_app; lia).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc
    (pars' := List.map (lift0 q) (pparams p)) (idx' := cidx') hparsL hle hU) as [hconvU _].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL')) in hconvU.
  pose proof (PCUICNormalSound.conversion_retype wfΣ (conv_Sym _ _ _ _ _ _ hconvU) tC) as cscr.
  assert (hl1 : #|List.map (lift0 q) (pparams p)| = mdecl.(ind_npars)) by (rewrite length_map; exact hlp).
  assert (hl1' : #|List.map (lift0 q) (pparams p')| = mdecl.(ind_npars)) by (rewrite length_map; exact hlp').
  destruct (case_nodes_agree hd hv hl1 hl1' tC tC' cscr) as [_ [hidx [hnoL hnoL']]].
  (* the lifted predicates *)
  rewrite -hlΘ in tC, tC', cscr, hidx, hnoL, hnoL' |- *.
  destruct (lift_pred_facts (I := cidx) hd hside hret wfB tC) as [epar [eP [er [em [hret1 hside1]]]]].
  destruct (lift_pred_facts (I := cidx') hd hside' hret' wfB tC') as [epar' [eP' [er' [em' [hret1' hside1']]]]].
  set (p1 := lift_pred #|Θ| p cidx) in *. set (p1' := lift_pred #|Θ| p' cidx') in *.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ' := predctx) (Γ'' := Θ) wfB (wf_local_closed_context wfP) cret) as cw.
  cbn [lift] in cw.
  assert (hlPP : #|predctx| = #|predctx'|).
  { subst predctx predctx'. rewrite (case_predicate_context_length (ci := ci) wpred)
      (case_predicate_context_length (ci := ci) wpred'). 
    rewrite (wf_predicate_length_pcontext wpred) (wf_predicate_length_pcontext wpred'). reflexivity. }
  rewrite {2}hlPP in cw. fold predctx in er, eP. fold predctx' in er', eP'.
  rewrite -er -er' -eP in cw.
  rewrite -epar in tC, cscr, hnoL, hnoL'. rewrite -epar' in tC', cscr, hnoL, hnoL'.
  pose proof (case_types_chain (p := p1) (p' := p1') (U := U) hd hv hnoL hnoL' hret1 hside1 tC hret1' hside1' tC'
    hidx cscr wU leL leR cw) as ch.
  unfold case_type in ch. rewrite em em' eP eP' in ch.
  rewrite epar epar' hlΘ in ch. subst q cidx cidx' cfs. cbn [psort lift_pred pred_reindex map_predicate_shift pindices] in ch. exact ch.
Qed.

End CaseCovSound.
End AbstractPositivity.
