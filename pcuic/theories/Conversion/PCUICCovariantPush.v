(* Distributed under the terms of the MIT license. *)
(** The constructor push of a covariant coercion is typed (TO_REVIEW notes
    167.6 and 175.6). *)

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
From MetaRocq.PCUIC.Conversion Require Export PCUICCovariantPushCore.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section CovariantPushWalk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation cov_pars_walk := (PCUICCovariantPushCore.cov_pars_walk wfΣ hNorm hInj).
Local Notation construct_push_node_typed := (PCUICCovariantPushCore.construct_push_node_typed wfΣ hNorm hInj).
Local Notation cstr_indices_shape_cov := (PCUICCovariantPushCore.cstr_indices_shape_cov wfΣ hNorm hInj).
Local Notation indices_agree_cov := (PCUICCovariantPushCore.indices_agree_cov wfΣ hNorm hInj).
Local Notation up_args_conv := (PCUICCovariantPushCore.up_args_conv wfΣ).
Local Notation upI_refl_typed_eq := (PCUICCovariantPushCore.upI_refl_typed_eq wfΣ hNorm hInj).
Local Notation ind_up_args_walk := (PCUICCovariantPushCore.ind_up_args_walk wfΣ hNorm hInj).
Local Notation lift_ind_up_args := (PCUICCovariantPushCore.lift_ind_up_args wfΣ).
Local Notation ind_args_chain_of_chain := (PCUICCovariantPushCore.ind_args_chain_of_chain wfΣ hNorm hInj).
Local Notation weaken_tInd := (PCUICCovariantPushCore.weaken_tInd wfΣ).

Section IrrPush.
Context (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).

Lemma ind_args_chain_eqb {Γ i u u' args args' md id v n m} :
  wf_local Σ Γ -> ind_var i md id = Some v ->
  ind_args_chain Σ Γ md id u u' args args' ->
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     ind_args_chain Σ (Γ ,, vass na so X) md id u u'
       (map (lift0 1) args) (map (lift0 1) args')) ->
  deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ->
  deep_args Σ Γ args' (List.rev (ind_telescope md id u')) m ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope md id) n)
    (el_args u' (ind_declared_telescope md id) m) = true.
Proof.
  intros wfΓ hv ach hlift hn hm.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) wfΓ) as bridge.
  destruct (PCUICNormalSound.ind_var_some _ _ _ _ hv) as [hmov _].
  destruct (PCUICNormalComparisonInduction.joint_comparison_induction wfΣ hNorm hInj hComp
    (S (PCUICNormalRenaming.nf_size (el_args u (ind_declared_telescope md id) n))))
    as [types [terms _]].
  pose proof (PCUICNormalComparisonInduction.el_comparison_below_of_type wfΣ hNorm hInj _ types terms) as els.
  refine (PCUICNormalComparisonSteps.indV_args_comparison wfΣ hNorm hInj u u'
      (ind_declared_telescope md id) els terms
      [] [] [] Γ Γ args args' n m bridge (ind_movable_tel _ _ _ hmov) _
      ach hlift _ _ _).
  - intros j l e. destruct j; discriminate e.
  - unfold ind_telescope in hn. rewrite PCUICUnivSubst.rev_subst_instance in hn.
    rewrite <- (subst_telescope_empty 0 (subst_instance u _)) in hn. exact hn.
  - unfold ind_telescope in hm. rewrite PCUICUnivSubst.rev_subst_instance in hm.
    rewrite <- (subst_telescope_empty 0 (subst_instance u' _)) in hm. exact hm.
  - lia.
Qed.

Lemma ind_nodes_chain_of_eqb {Γ i u u' args args' md id v s s' n m} :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) -> typing Σ Γ (tInd i u' args') (tSort s') ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ->
  deep_args Σ Γ args' (List.rev (ind_telescope md id u')) m ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope md id) n)
    (el_args u' (ind_declared_telescope md id) m) = true ->
  Chain Σ Γ (tInd i u args) (tInd i u' args').
Proof.
  intros hd hv tL tR cmp hn hm eargs.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tL) as tL0.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tR) as tR0.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) (typing_wf_local tL)) as bridge.
  pose proof (PCUICNormalSoundVariance.normal_derivation_comparison_sound_full wfΣ hNorm hInj _ hn) as full.
  cbn [PCUICNormalSoundVariance.normal_comparison_full_property] in full.
  pose proof (certified_argsV _ hn) as hV. cbn [argsV_of_property] in hV.
  specialize (hV u (ind_declared_telescope md id) full.1 full.2).
  pose proof (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ cmp) as masks.
  pose proof (typing_wf_sort wfΣ tL0) as wL. pose proof (typing_wf_sort wfΣ tR0) as wR.
  assert (upper : ∑ U, wf_sort Σ U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u id.(ind_sort)) U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u' id.(ind_sort)) U).
  { change (wf_sort Σ (subst_instance_sort u id.(ind_sort))) in wL.
    change (wf_sort Σ (subst_instance_sort u' id.(ind_sort))) in wR.
    destruct (ind_sort id) as [| |l]; cbn [subst_instance_sort] in *.
    - exists sSProp. split; [exact wL|split; reflexivity].
    - exists sProp. split; [exact wL|split; reflexivity].
    - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wL wR)|].
      split; [apply leq_sort_sup_l|apply leq_sort_sup_r]. }
  destruct upper as [U [wU [lU lU']]].
  pose proof (PCUICNormalSoundVariance.indV_upper wfΣ hNorm hInj Γ Γ i u u' args args' md id v n m _ _ U bridge hd hv tL tR
    hn hm masks eargs hV wU lU lU') as cv.
  apply (chain_raise tL0 wU lU).
  apply (chain_cons (existT _ U cv)).
  apply (chain_lower tR0 wU lU').
  apply chain_nil.
Qed.

Lemma ind_up_irr_chain
    {Γ i mdecl idecl v vc u u' A P s1 s2 s3 s4} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  ind_cov i mdecl idecl = Some vc ->
  typing Σ Γ (tInd i u A) (tSort s1) -> typing Σ Γ (tInd i u P) (tSort s2) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' A)) (tSort s3) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' P)) (tSort s4) ->
  Chain Σ Γ (tInd i u A) (tInd i u P) ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' P)) (tInd i u' (ind_up_args mdecl idecl u u' A)).
Proof.
  intros hd hv hc tA tP tA' tP' ch.
  pose proof (typing_wf_local tA) as wfΓ.
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP) as [nP dP].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA') as [mA dA'].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP') as [mP dP'].
  assert (wk : forall B s s' (X Y : normal_form),
      typing Σ Γ (tInd i u B) (tSort s) ->
      typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' B)) (tSort s') ->
      deep_args Σ Γ B (List.rev (ind_telescope mdecl idecl u)) X ->
      deep_args Σ Γ (ind_up_args mdecl idecl u u' B) (List.rev (ind_telescope mdecl idecl u')) Y ->
      normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) X)
        (el_args u' (ind_declared_telescope mdecl idecl) Y) = true).
  { intros B s s' X Y t t' dX dY.
    refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc t t') _ dX dY).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w t') as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w t) t1). }
  pose proof (wk _ _ _ _ _ tA tA' dA dA') as e3.
  pose proof (wk _ _ _ _ _ tP tP' dP dP') as e1.
  assert (e2 : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                 (el_args u (ind_declared_telescope mdecl idecl) nP) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_args_chain_of_chain hd hv tA tP ch) _ dA dP).
    intros na so Z w.
    pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w ch) as ch'. cbn in ch'.
    exact (ind_args_chain_of_chain hd hv (weaken_tInd w tA) (weaken_tInd w tP) ch'). }
  pose proof (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ e1)
                (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ e2) e3)) as e.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA') as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [ea eb]. subst md1 id1.
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u' u').
  { destruct (ind_var_movable _ _ _ _ hv) as [_ hvar].
    apply cmp_variance_of_eq; [exact (declared_variance_length _ _ _ _ _ hd hvar cu')|reflexivity]. }
  exact (ind_nodes_chain_of_eqb hd hv tP' tA' cmp dP' dA' e).
Qed.

Lemma construct_push_typed {Γ i k mdecl idecl cdecl u u' args pars fields T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  #|pars| = mdecl.(ind_npars) ->
  typing Σ Γ (tUpI i u u' args (tConstruct i k u (pars ++ fields))) T ->
  typing Σ Γ
    (tConstruct i k u' (ind_up_pars mdecl idecl u u' pars ++ ctor_up_fields i mdecl cdecl u u' pars fields)) T.
Proof.
  intros hdc hl h.
  pose proof (construct_push_node_typed hdc hl h) as hN.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (mdecl0 & idecl0 & v & s & hd0 & hv & cu & cu' & hcov & hc & hcl & htgt & hU).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdc.p1) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst mdecl0 idecl0.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hc)
    as (mdecl1 & idecl1 & cdecl1 & wfΓ & hdc1 & _ & hp).
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc1)) as [e2 [e3 e4]].
  subst mdecl1 idecl1 cdecl1.
  pose proof hdc.p1 as hd.
  destruct (cov_facts hdc hv) as [hoth [hio hna]].
  assert (hnlP : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. unfold app_context in e.
    rewrite context_assumptions_rev context_assumptions_app length_app in e.
    pose proof (context_assumptions_length_bound mdecl.(ind_params)).
    pose proof (context_assumptions_length_bound idecl.(ind_indices)). lia. }
  assert (hlP : #|pars| = #|mdecl.(ind_params)|).
  { rewrite hl -hnlP. pose proof (on_declared_inductive hd) as [oi _].
    exact (eq_sym (onNpars oi)). }
  set (pars' := ind_up_pars mdecl idecl u u' pars) in *.
  set (fields' := ctor_up_fields i mdecl cdecl u u' pars fields) in *.
  assert (hlP' : #|pars'| = #|mdecl.(ind_params)|).
  { subst pars'. unfold ind_up_pars, ind_up_args. rewrite up_tel_length. exact hlP. }
  assert (hfl : #|fields| = #|cdecl.(cstr_args)|).
  { pose proof (ctx_inst_length hp) as e.
    rewrite context_assumptions_rev in e. unfold cstr_telescope in e.
    rewrite context_assumptions_app !context_assumptions_subst_instance length_app in e. lia. }
  assert (hfl' : #|fields'| = #|fields|).
  { subst fields'. unfold ctor_up_fields. now rewrite mapi_length. }
  pose proof (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu hp) as hnat.
  unfold cstr_node_type in hnat, hN.
  rewrite hnlP -hlP firstn_app_left in hnat; [reflexivity|].
  rewrite hnlP -hlP' firstn_app_left in hN; [reflexivity|].
  rewrite (cstr_node_indices_no_let i mdecl cdecl u pars fields hnlP hna) in hnat.
  rewrite (cstr_node_indices_no_let i mdecl cdecl u' pars' fields' hnlP hna) in hN.
  set (cidx := map (fun t => subst0 (List.rev fields ++ List.rev pars) t@[u]) cdecl.(cstr_indices)) in *.
  set (nidx := map (fun t => subst0 (List.rev fields' ++ List.rev pars') t@[u']) cdecl.(cstr_indices)) in *.
  assert (hci : ctx_inst (typing Σ) Γ (pars ++ cidx) (List.rev (ind_telescope mdecl idecl u))).
  { destruct (annotated_typing_boundary hnat) as [S0 hS].
    destruct (PCUICAlphaAdmissible.inversion_tInd hS) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  assert (hcon : ctx_inst (typing Σ) Γ (pars' ++ nidx) (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (annotated_typing_boundary hN) as [S0 hS].
    destruct (PCUICAlphaAdmissible.inversion_tInd hS) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  assert (hupB : ctx_inst (typing Σ) Γ (ind_up_args mdecl idecl u u' args)
                   (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hci) as hIA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hcl) as hIB.
  pose proof (typing_unique wfΣ _ _ _ _ hnat hc) as ch1.
  pose proof (all_ty := ctx_inst_typed hci).
  pose proof (All_app all_ty).2 as htyc.
  assert (hshp : All (fun t => (forall j, ea t = tRel j ->
                   nth_error (List.rev fields) j = nth_error (List.rev fields') j) ×
     (upI_base t = ea t) ×
     ((is_upI t = false) +
      ∑ J c, typing Σ Γ (subst0 (List.rev fields ++ List.rev pars) t@[u]) (tInd J c []) ×
             typing Σ Γ (subst0 (List.rev fields' ++ List.rev pars') t@[u']) (tInd J c [])))
     cdecl.(cstr_indices)).
  { apply all_of_nth. intros q t hq.
    destruct (cstr_indices_shape_cov wfΓ hdc cu hv q t hq) as [[hb hs] hnf].
    split; [|split; [exact hb|]].
    - intros j hj. destruct (nth_error (cstr_args cdecl) j) as [d|] eqn:hdj.
      + destruct (hnf j d hj hdj) as [hs1 ho1].
        exact (ctor_up_fields_rev_nth _ _ _ _ _ _ _ _ _ hfl hdj hs1 ho1).
      + apply nth_error_None in hdj.
        transitivity (@None term).
        * apply nth_error_None. rewrite List.length_rev. lia.
        * symmetry. apply nth_error_None. rewrite List.length_rev. lia.
    - destruct hs as [nu|(d & J & c & hd' & eJ & hcl')]; [left; exact nu|right; exists J, c].
      pose proof (movable_tel_no_let _ _ (ind_cov_movable_tel hv)) as nl.
      assert (etel : List.rev (ind_params mdecl ,,, ind_indices idecl)
                     = List.rev (ind_params mdecl) ++ List.rev (ind_indices idecl)).
      { unfold app_context. now rewrite rev_app_distr. }
      assert (hmtel : nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl))
                        (#|ind_params mdecl| + q) = Some d).
      { rewrite etel nth_error_app_ge; [rewrite List.length_rev; lia|].
        rewrite List.length_rev. replace (#|ind_params mdecl| + q - #|ind_params mdecl|) with q by lia.
        exact hd'. }
      assert (wc : forall w (ps0 xs : list term), #|ps0| = #|ind_params mdecl| ->
          ctx_inst (typing Σ) Γ (ps0 ++ xs) (List.rev (ind_telescope mdecl idecl w)) ->
          forall a, nth_error xs q = Some a -> typing Σ Γ a (tInd J c [])).
      { intros w ps0 xs hl0 hc0 a ha.
        unfold ind_telescope in hc0. rewrite rev_subst_instance in hc0.
        rewrite -(subst_telescope_empty 0
          (subst_instance w (List.rev (ind_params mdecl ,,, ind_indices idecl)))) in hc0.
        refine (walk_closed wfΣ hNorm hInj _ _ _ nl hc0 _ _ _ _ _ hmtel _ eJ hcl').
        rewrite nth_error_app_ge; [lia|].
        replace (#|ind_params mdecl| + q - #|ps0|) with q by lia. exact ha. }
      split.
      + refine (wc u pars _ hlP hci _ _). unfold cidx. rewrite nth_error_map hq. reflexivity.
      + refine (wc u' pars' _ hlP' hcon _ _). unfold nidx. rewrite nth_error_map hq. reflexivity. }
  assert (hpar : forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))).
  { intros m d hn ho A hA.
    destruct (rev_params_nth _ pars m d hlP hn) as [hn' e1].
    destruct (rev_params_nth _ pars' m d hlP' hn) as [_ e2].
    assert (e3 : nth (#|mdecl.(ind_params)| - S m) pars' (tRel 0)
                 = nth (#|mdecl.(ind_params)| - S m) pars (tRel 0)).
    { unfold pars'. rewrite (ind_up_pars_params _ _ _ _ _ hlP).
      exact (up_tel_nth_other _ u u' [] pars _ _ hn' ho). }
    rewrite e2 e3 -e1. exact (conv_Refl typing Σ Γ _ _ hA). }
  assert (hio' : forallb (index_ok mdecl #|List.rev fields|) cdecl.(cstr_indices) = true).
  { rewrite List.length_rev hfl. exact hio. }
  assert (hrefl : All2 (rconv (Σ := Σ) Γ) cidx cidx).
  { apply All2_refl. intros a A hA. exact (conv_Refl typing Σ Γ _ _ hA). }
  assert (l1 : #|List.rev pars| = #|mdecl.(ind_params)|) by (rewrite List.length_rev; exact hlP).
  assert (l2 : #|List.rev pars'| = #|mdecl.(ind_params)|) by (rewrite List.length_rev; exact hlP').
  assert (l3 : #|List.rev fields'| = #|List.rev fields|) by (rewrite !List.length_rev; exact hfl').
  pose proof (PCUICCovariantPushCore.indices_agree_cov wfΣ hNorm hInj (Γ := Γ) (mdecl := mdecl) (u := u) (u' := u')
                (ps := List.rev pars) (ps' := List.rev pars')
                (fs := List.rev fields) (fs' := List.rev fields')
                l1 l2 l3 hpar _ _ hshp hio' hrefl htyc) as hidx.
  fold nidx in hidx.
  assert (hflip : All2 (rconv (Σ := Σ) Γ) nidx cidx).
  { apply All2_swap. pose proof (All2_All_mix_left htyc hidx) as hm.
    eapply All2_impl; [exact hm|]. intros x y [[T0 hT] r]. exact (rconv_sym wfΣ r hT). }
  assert (hR1 : All2 (rconv (Σ := Σ) Γ) (pars' ++ nidx) (pars' ++ cidx)).
  { apply All2_app; [|exact hflip]. apply All2_refl. intros a A hA. exact (conv_Refl typing Σ Γ _ _ hA). }
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_typed_of_All2 wfΣ hcon hR1) as hcc1.
  destruct (conv_ctx_inst_subslet (Δ := ind_telescope mdecl idecl u')
              (conv_boundary_ind_telescope wfΓ hd cu').1 hcc1) as [hA' _].
  assert (eup : ind_up_args mdecl idecl u u' (pars ++ cidx) = pars' ++ cidx).
  { unfold pars', ind_up_args. rewrite (ind_up_pars_params _ _ _ _ _ hlP) !rev_ind_telescope.
    rewrite up_tel_app; [now len|len; exact hlP|].
    f_equal. apply up_tel_other. rewrite forallb_rev. exact hoth. }
  assert (eu' : cmp_universe_instance (eq_universe Σ) u' u') by reflexivity.
  rewrite -eup in hA'.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj hIA hIB ch1)
    as [(md & id & hd2 & _ & _ & eu & cc)|(md & id & v2 & hd2 & hvar & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6];
    subst md id.
  2:{ (* irrelevant variance: compare the coerced nodes through normal forms *)
    pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu' hA') as hP'.
    pose proof (ind_up_irr_chain hd hvar hv hIB hIA htgt hP' (typing_unique wfΣ _ _ _ _ hc hnat)) as chI.
    rewrite eup in chI.
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' (conv_ctx_inst_of_rconv hcon hR1)) as cI.
    exact (chain_retype wfΣ (chain_trans (chain_of_conv cI)
             (chain_trans chI (typing_unique wfΣ _ _ _ _ hU h))) hN). }
  pose proof (up_args_conv wfΓ hd hv cu cu' eu eu' hci cc hA' hupB) as ccu.
  rewrite eup in ccu.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ ccu) as hR2.
  assert (hR : All2 (rconv (Σ := Σ) Γ) (pars' ++ nidx) (ind_up_args mdecl idecl u u' args)).
  { refine (All2_trans _ _ _ _ _ hR1 hR2). intros x y z h1 h2. exact (rconv_trans wfΣ h1 h2). }
  pose proof (conv_ctx_inst_of_rconv hcon hR) as ccT.
  pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' ccT) as cI.
  exact (chain_retype wfΣ (chain_trans (chain_of_conv cI) (typing_unique wfΣ _ _ _ _ hU h)) hN).
Qed.

(** The identity step of a coercion (note 181, item 1 open part): at a
    movable block, a coercion whose two instances agree at the compared
    positions has the type of its body, so the body has every type of the
    node. *)
Lemma upI_refl_typed {Γ i mdecl idecl v u u' args t T} :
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
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt) as [mA dA'].
  assert (e : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                (el_args u' (ind_declared_telescope mdecl idecl) mA) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA htgt) _ dA dA').
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  pose proof (ind_nodes_chain_of_eqb hd hv tA htgt cmp dA dA' e) as ch.
  pose proof (chain_retype wfΣ ch ht) as ht'.
  pose proof (typing_unique wfΣ _ _ _ _ hU h) as chT.
  exact (chain_retype wfΣ chT ht').
Qed.

(** The composition step of two coercions (note 181, item 2): at a movable
    block, the outer coercion over the inner one has every type of the
    composed coercion from the inner source to the outer target.  The
    composed target is typed by the walk from the source instance, whose
    universe facts are those of the two walks put end to end, and its
    arguments agree with the outer target's arguments at the normal forms. *)
Lemma upI_upI_typed {Γ i mdecl idecl v u u' u'' args args' t T} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tUpI i u' u'' args' (tUpI i u u' args t)) T ->
  typing Σ Γ (tUpI i u u'' args t) T.
Proof.
  intros hd hv h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s2 & hd0 & hc & cu' & cu'' & hcov2 & hin & hargs' & htgt2 & hU2).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hin)
    as (md1 & id1 & vc1 & s1 & hd1 & hc1 & cu & _ & hcov1 & ht & hargs & htgt1 & hU1).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e2 e3].
  subst md1 id1.
  rewrite hc in hc1. injection hc1 as <-.
  assert (evc : v = vc).
  { pose proof (ind_cov_variance _ _ _ _ hc) as ev. unfold ind_var in hv.
    destruct (ind_movable i mdecl idecl); [|discriminate]. congruence. }
  subst vc.
  pose proof (typing_wf_local ht) as wfΓ.
  assert (hcov : cmp_universe_instance_cov Σ v u u'').
  { clear -hcov1 hcov2. unfold cmp_universe_instance_cov in *.
    revert u'' hcov2. induction hcov1; intros u'' h2; depelim h2; constructor; [|now apply IHhcov1].
    match goal with |- cmp_universe_variance_cov _ _ ?x _ _ => destruct x end;
      cbn in *; try exact I; etransitivity; eassumption. }
  (* The composed target, typed by the walk from the source instance. *)
  assert (tC : typing Σ Γ (tInd i u'' (ind_up_args mdecl idecl u u'' args)) (tSort (idecl.(ind_sort)@[u'']))).
  { destruct (PCUICAlphaAdmissible.inversion_tInd htgt1) as (mdA & idA & _ & hdA & _ & hci1).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdA)) as [eA eA'].
    subst mdA idA.
    destruct (PCUICAlphaAdmissible.inversion_tInd htgt2) as (mdB & idB & _ & hdB & _ & hci2).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdB)) as [eB eB'].
    subst mdB idB.
    set (A := List.rev mdecl.(ind_params)).
    set (B := List.rev idecl.(ind_indices)).
    assert (eT : List.rev (ind_params mdecl ,,, ind_indices idecl) = A ++ B).
    { subst A B. unfold app_context. now rewrite List.rev_app_distr. }
    assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
    { pose proof (cov_tel_no_let _ _ _ _ hc) as e. rewrite eT in e. rewrite e -eT List.length_rev. reflexivity. }
    unfold ind_up_args in hci1, hci2 |- *. rewrite !rev_ind_telescope -!subst_instance_ctx_app in hci1, hci2 |- *.
    pose proof (up_tel_ent_ok (u := u) (u' := u') (A ++ B) [] [] args hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci1 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok1.
    pose proof (up_tel_ent_ok (u := u') (u' := u'') (A ++ B) [] [] args' hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci2 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok2.
    pose proof (ind_cov_movable_tel hc) as hm. rewrite eT in hm.
    pose proof (conv_boundary_ind_telescope wfΓ hd cu'').1 as hwf.
    assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance u'' (A ++ B))))).
    { rewrite subst_telescope_empty -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
    assert (hp' : ctx_inst (typing Σ) Γ args (subst_telescope [] 0 (subst_instance u (A ++ B)))).
    { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hargs. }
    unshelve epose proof (PCUICCovariantPushCore.cov_pars_walk wfΣ hNorm hInj (u := u) (u' := u'') (A ++ B) [] [] [] args hm _ hwf' ltac:(constructor) hp') as [hcC _].
    { eapply All_impl; [exact (All_mix ok1 ok2)|]. cbn. intros d [o1 o2].
      destruct o1 as [o1s o1a], o2 as [o2s o2a]. split.
      - intros l e. destruct (o1s l e) as [_ l1], (o2s l e) as [w2 l2].
        split; [exact w2|etransitivity; eassumption].
      - intros n a b j l e.
        destruct (o1a n a b j l e) as [_ l1].
        destruct (o2a n a b j l e) as [w2 l2].
        split; [exact w2|etransitivity; eassumption]. }
    apply (type_Ind _ _ _ _ _ mdecl idecl wfΓ hd cu'').
    rewrite rev_ind_telescope -subst_instance_ctx_app.
    rewrite subst_telescope_empty in hcC. exact hcC. }
  assert (hN : typing Σ Γ (tUpI i u u'' args t) (tInd i u'' (ind_up_args mdecl idecl u u'' args))).
  { eapply type_UpI; [exact hd|exact hc|exact cu|exact cu''|exact hcov|exact ht|exact hargs|exact tC]. }
  (* The composed target and the outer target agree at the normal forms. *)
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hargs) as tA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu' hargs') as tP.
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt1) as [nB dB].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP) as [nP dP].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt2) as [nD dD].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tC) as [nC dC].
  assert (eAC : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                  (el_args u'' (ind_declared_telescope mdecl idecl) nC) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA tC) _ dA dC).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w tC) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  assert (eAB : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                  (el_args u' (ind_declared_telescope mdecl idecl) nB) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA htgt1) _ dA dB).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt1) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  assert (ePD : normal_form_eqb Σ (el_args u' (ind_declared_telescope mdecl idecl) nP)
                  (el_args u'' (ind_declared_telescope mdecl idecl) nD) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tP htgt2) _ dP dD).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt2) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tP) t1). }
  pose proof (typing_unique wfΣ _ _ _ _ hU1 hin) as chB.
  assert (eBP : normal_form_eqb Σ (el_args u' (ind_declared_telescope mdecl idecl) nB)
                  (el_args u' (ind_declared_telescope mdecl idecl) nP) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_args_chain_of_chain hd hv htgt1 tP chB) _ dB dP).
    intros na so Z w.
    pose proof (PCUICNormalSound.chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w chB) as c'.
    exact (ind_args_chain_of_chain hd hv (weaken_tInd w htgt1) (weaken_tInd w tP) c'). }
  assert (e : normal_form_eqb Σ (el_args u'' (ind_declared_telescope mdecl idecl) nC)
                (el_args u'' (ind_declared_telescope mdecl idecl) nD) = true).
  { refine (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ eAC) _).
    refine (normal_form_eqb_trans _ _ _ _ eAB _).
    exact (normal_form_eqb_trans _ _ _ _ eBP ePD). }
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u'' u'').
  { apply (cov_instance_variance_r Σ v u' u'' u'' hcov2).
    unfold cmp_universe_instance. apply Forall2_same. intros x. reflexivity. }
  pose proof (ind_nodes_chain_of_eqb hd hv tC htgt2 cmp dC dD e) as ch.
  pose proof (chain_retype wfΣ ch hN) as hN'.
  exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU2 h) hN').
Qed.

(** The identity coercion of [dn_upI_refl], at any covariant block: with a
    movable variance by [upI_refl_typed], otherwise the instances are equal
    and [upI_refl_typed_eq] applies (TO_REVIEW note 184). *)
Lemma upI_refl_typed_iota {Γ i mdecl idecl u u' args t T} :
  declared_inductive Σ i mdecl idecl ->
  iota_instance_eqb Σ i mdecl idecl u u' = true ->
  typing Σ Γ (tUpI i u u' args t) T -> typing Σ Γ t T.
Proof.
  intros hd e h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s & hd0 & hc & _ & _ & hcov & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (ind_var i mdecl idecl) as [v|] eqn:hv.
  - assert (evc : v = vc).
    { pose proof (ind_cov_variance _ _ _ _ hc) as ev. unfold ind_var in hv.
      destruct (ind_movable i mdecl idecl); [|discriminate]. congruence. }
    subst vc.
    pose proof (hl := proj1 (cmp_universe_instance_cov_length _ _ _ _ hcov)).
    exact (upI_refl_typed hd hv
      (PCUICComputationalNormalSound.ComputationalSoundness.iota_instance_eqb_variance hc hl e) h).
  - unfold iota_instance_eqb in e. rewrite hv in e.
    exact (upI_refl_typed_eq (proj1 (normal_instance_eqb_spec _ _ _) e) h).
Qed.

End IrrPush.

End CovariantPushWalk.
End AbstractPositivity.
