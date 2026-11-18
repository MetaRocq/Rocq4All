(* Distributed under the terms of the MIT license. *)
(** * The irrelevance and composition steps of the coercion, under the
    injectivity of the universe lift (TO_REVIEW note 189.7)

    Twins of [PCUICCovariantPush.ind_up_irr_chain], [upI_upI_typed] and
    [construct_push_typed] that do not use the comparison injectivity
    assumption: the comparison of argument lists through normal forms is
    replaced by the symmetry and transitivity of [ind_args_chain]
    ([PCUICArgsChainSym.ind_args_chain_sym]) followed by
    [PCUICUpInjectivity.ind_nodes_chain_up]. *)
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

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPushCore PCUICUpInjectivityStatement PCUICUpInjectivity PCUICArgsChainSym PCUICUpNodesChain.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section IrrPushUp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hUp : UpInjectivity Σ).

Lemma ind_up_irr_args
    {Γ i mdecl idecl v vc u u' A P s1 s2 s3 s4} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  ind_cov i mdecl idecl = Some vc ->
  typing Σ Γ (tInd i u A) (tSort s1) -> typing Σ Γ (tInd i u P) (tSort s2) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' A)) (tSort s3) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' P)) (tSort s4) ->
  Chain Σ Γ (tInd i u A) (tInd i u P) ->
  ind_args_chain Σ Γ mdecl idecl u' u'
    (ind_up_args mdecl idecl u u' P) (ind_up_args mdecl idecl u u' A).
Proof.
  intros hd hv hc tA tP tA' tP' ch.
  pose proof (hcl := wf_local_closed_context (typing_wf_local tA)).
  pose proof (ind_args_chain_sym wfΣ hNorm hInj hd hv tP
    (ind_up_args_walk wfΣ hNorm hInj hd hc tP tP')) as c1.
  pose proof (ind_args_chain_of_chain wfΣ hNorm hInj hd hv tP tA (chain_sym ch)) as c2.
  pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc tA tA') as c3.
  unfold ind_args_chain in *.
  exact (args_chain_trans wfΣ u' u u' _ _ _ _ _ _ _ hcl c1
    (args_chain_trans wfΣ u u u' _ _ _ _ _ _ _ hcl c2 c3)).
Qed.

Lemma ind_up_irr_chain_up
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
  destruct (PCUICAlphaAdmissible.inversion_tInd tA') as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [ea eb]. subst md1 id1.
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u' u').
  { destruct (ind_var_movable _ _ _ _ hv) as [_ hvar].
    apply cmp_variance_of_eq; [exact (declared_variance_length _ _ _ _ _ hd hvar cu')|reflexivity]. }
  refine (ind_nodes_chain_up wfΣ hNorm hInj hUp hd hv cmp tP' tA'
    (ind_up_irr_args hd hv hc tA tP tA' tP' ch) _).
  intros na so Z w. rewrite !(lift_ind_up_args wfΣ hd).
  pose proof (weaken_tInd wfΣ w tA') as t1. rewrite (lift_ind_up_args wfΣ hd) in t1.
  pose proof (weaken_tInd wfΣ w tP') as t2. rewrite (lift_ind_up_args wfΣ hd) in t2.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w ch) as ch'. cbn in ch'.
  exact (ind_up_irr_args hd hv hc (weaken_tInd wfΣ w tA) (weaken_tInd wfΣ w tP) t1 t2 ch').
Qed.

Lemma upI_upI_typed_up {Γ i mdecl idecl v u u' u'' args args' t T} :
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
    unshelve epose proof (cov_pars_walk wfΣ hNorm hInj (u := u) (u' := u'') (A ++ B) [] [] [] args hm _ hwf' ltac:(constructor) hp') as [hcC _].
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
  pose proof (typing_unique wfΣ _ _ _ _ hU1 hin) as chB.
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u'' u'').
  { apply (cov_instance_variance_r Σ v u' u'' u'' hcov2).
    unfold cmp_universe_instance. apply Forall2_same. intros x. reflexivity. }
  assert (key : forall Δ aa aa' sA sB sP sC sD,
    typing Σ Δ (tInd i u aa) (tSort sA) ->
    typing Σ Δ (tInd i u' (ind_up_args mdecl idecl u u' aa)) (tSort sB) ->
    typing Σ Δ (tInd i u' aa') (tSort sP) ->
    typing Σ Δ (tInd i u'' (ind_up_args mdecl idecl u u'' aa)) (tSort sC) ->
    typing Σ Δ (tInd i u'' (ind_up_args mdecl idecl u' u'' aa')) (tSort sD) ->
    Chain Σ Δ (tInd i u' (ind_up_args mdecl idecl u u' aa)) (tInd i u' aa') ->
    ind_args_chain Σ Δ mdecl idecl u'' u''
      (ind_up_args mdecl idecl u u'' aa) (ind_up_args mdecl idecl u' u'' aa')).
  { intros Δ aa aa' sA sB sP sC sD xA xB xP xC xD xch.
    pose proof (hcl := wf_local_closed_context (typing_wf_local xA)).
    pose proof (ind_args_chain_sym wfΣ hNorm hInj hd hv xA
      (ind_up_args_walk wfΣ hNorm hInj hd hc xA xC)) as c1.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xA xB) as c2.
    pose proof (ind_args_chain_of_chain wfΣ hNorm hInj hd hv xB xP xch) as c3.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xP xD) as c4.
    unfold ind_args_chain in *.
    exact (args_chain_trans wfΣ u'' u u'' _ _ _ _ _ _ _ hcl c1
      (args_chain_trans wfΣ u u' u'' _ _ _ _ _ _ _ hcl c2
        (args_chain_trans wfΣ u' u' u'' _ _ _ _ _ _ _ hcl c3 c4))). }
  assert (ch : Chain Σ Γ (tInd i u'' (ind_up_args mdecl idecl u u'' args))
                 (tInd i u'' (ind_up_args mdecl idecl u' u'' args'))).
  { refine (ind_nodes_chain_up wfΣ hNorm hInj hUp hd hv cmp tC htgt2
      (key _ _ _ _ _ _ _ _ tA htgt1 tP tC htgt2 chB) _).
    intros na so Z w. rewrite !(lift_ind_up_args wfΣ hd).
    pose proof (weaken_tInd wfΣ w htgt1) as t1. rewrite (lift_ind_up_args wfΣ hd) in t1.
    pose proof (weaken_tInd wfΣ w tC) as t2. rewrite (lift_ind_up_args wfΣ hd) in t2.
    pose proof (weaken_tInd wfΣ w htgt2) as t3. rewrite (lift_ind_up_args wfΣ hd) in t3.
    pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w chB) as c'. cbn in c'.
    rewrite (lift_ind_up_args wfΣ hd) in c'.
    exact (key _ _ _ _ _ _ _ _ (weaken_tInd wfΣ w tA) t1 (weaken_tInd wfΣ w tP) t2 t3 c'). }
  pose proof (chain_retype wfΣ ch hN) as hN'.
  exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU2 h) hN').
Qed.

(** ** The composition at every covariant block (TO_REVIEW note 201.20)

    The twins below do not ask [ind_var]: the two target nodes of a stacked
    coercion live at ONE instance, so no lift moves the node and
    [conv_Ind] compares them, once the reflexive raises of
    [args_chain_raise_conv] are removed. *)
Local Notation convAllP Γ :=
  (fun x y : term => forall T, Σ ;;; Γ |- x : T -> convSpec0 typing Σ Γ x y T).

Lemma raise_arg_refl_conv {Γ u sJ ty a X} :
  Σ ;;; Γ |- raise_arg u u sJ ty a : X ->
  convSpec0 typing Σ Γ (raise_arg u u sJ ty a) a X.
Proof.
  unfold raise_arg. intros hx.
  destruct (up_core ty).
  all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
  - destruct (inversion_tUp hx) as (hA & ws' & le).
    eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
    exact (conv_up_refl typing Σ Γ _ _ _ hA ws' ltac:(reflexivity)).
  - match goal with |- context [match up_core ?D with _ => _ end] => destruct (up_core D) end.
    all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
    match goal with |- context [match up_core ?D with _ => _ end] => destruct (up_core D) end.
    all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
    eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
    exact (upA_refl_conv wfΣ hNorm hInj hx ltac:(reflexivity)).
Qed.

Lemma raise_args_refl_conv {Γ u} tel : forall sJ args,
  #|args| = #|tel| ->
  All2 (convAllP Γ) (raise_args_from u u sJ tel args) args.
Proof.
  induction tel as [|d tel ih]; intros sJ [|a args] hl; cbn in hl; try discriminate.
  - constructor.
  - cbn. constructor.
    + intros T hT. exact (raise_arg_refl_conv hT).
    + apply ih. lia.
Qed.

Lemma rconv_strip_all {Γ R R' args args'} :
  All (fun y => ∑ T, Σ ;;; Γ |- y : T) R ->
  All2 (convAllP Γ) R args -> All2 (convAllP Γ) R R' -> All2 (convAllP Γ) R' args' ->
  All2 (convAllP Γ) args args'.
Proof.
  intros hall h1 h2. revert args args' h1 hall.
  induction h2 as [|r r' R R' hr h2 ih]; intros args args' h1 hall h3;
    depelim h1; depelim hall; depelim h3; constructor; [|eapply ih; eassumption].
  match goal with
  | a : ∑ T, _ ;;; _ |- r : T,
    b : forall T, _ ;;; _ |- r : T -> convSpec0 _ _ _ r ?x T,
    d : forall T, _ ;;; _ |- r' : T -> convSpec0 _ _ _ r' ?y T |- _ =>
      destruct a as [T0 hT0];
      exact (rconv_trans wfΣ (rconv_sym wfΣ b hT0) (rconv_trans wfΣ hr d))
  end.
Qed.

Lemma cov_args_chain_sym {Γ i mdecl idecl vc u u' args args' s} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some vc ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  ind_args_chain Σ Γ mdecl idecl u u' args args' ->
  ind_args_chain Σ Γ mdecl idecl u' u args' args.
Proof.
  intros hd hc tL ach.
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & _ & ca).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  unfold ind_telescope in ca. rewrite !rev_subst_instance in ca.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca.
  unfold ind_args_chain in ach |- *.
  exact (args_chain_sym wfΣ hNorm hInj _ _ _ _ _ _ (ind_cov_movable_tel hc) ca (sort_links_nil Γ) ach).
Qed.

Lemma cov_args_chain_of_chain {Γ i mdecl idecl vc u A P s s'} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some vc ->
  typing Σ Γ (tInd i u A) (tSort s) -> typing Σ Γ (tInd i u P) (tSort s') ->
  Chain Σ Γ (tInd i u A) (tInd i u P) ->
  ind_args_chain Σ Γ mdecl idecl u u A P.
Proof.
  intros hd hc tA tP ch.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tA tP ch)
    as [(md & id & hd2 & cu & _ & eu & cc)|(md & id & v2 & hd2 & _ & _ & _ & _ & ach)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
  - unfold ind_args_chain.
    refine (args_chain_of_conv wfΣ u u _ _ _ [] [] _ _ _ _ _).
    + intro l. reflexivity.
    + intros l hl. exact hl.
    + exact (movable_tel_no_let _ _ (ind_cov_movable_tel hc)).
    + constructor.
    + unfold ind_telescope in cc.
      rewrite PCUICUnivSubst.rev_subst_instance in cc.
      rewrite subst_telescope_empty. exact cc.
  - exact ach.
Qed.

Lemma cov_nodes_chain_same {Γ i mdecl idecl vc u args args' s s'} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some vc ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  Σ ;;; Γ |- tInd i u args' : tSort s' ->
  ind_args_chain Σ Γ mdecl idecl u u args args' ->
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     ind_args_chain Σ (Γ ,, vass na so X) mdecl idecl u u
       (map (lift0 1) args) (map (lift0 1) args')) ->
  Chain Σ Γ (tInd i u args) (tInd i u args').
Proof.
  intros hd hc tL tR ach hlift.
  pose proof (typing_wf_local tL) as wfΓ.
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & hu & ca0).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd1 & _ & ca0').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md0 id0.
  pose proof (ind_cov_movable_tel hc) as hm.
  pose proof (conv_boundary_ind_telescope wfΓ hd hu).1 as hwf.
  pose proof ca0 as ca. pose proof ca0' as ca'.
  unfold ind_telescope in ca, ca', hwf.
  rewrite !rev_subst_instance in ca, ca'.
  rewrite -(List.rev_involutive (ind_params mdecl ,,, ind_indices idecl)@[u]) in hwf.
  rewrite rev_subst_instance in hwf.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca'.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in hwf.
  pose proof (movable_ctx_inst wfΣ hNorm hInj u u (fun l => ltac:(reflexivity)) Γ _ [] [] [] args hm hwf
    (raise_inv_nil u u Γ) ca) as haJ.
  pose proof (movable_ctx_inst wfΣ hNorm hInj u u (fun l => ltac:(reflexivity)) Γ _ [] [] [] args' hm hwf
    (raise_inv_nil u u Γ) ca') as haJ'.
  pose proof (ctx_inst_all_typed haJ) as hall.
  pose proof (ctx_inst_all_typed haJ') as hall'.
  unfold ind_args_chain in ach.
  destruct (args_chain_length _ _ _ _ _ ach) as [l1 l2].
  assert (cR : All2 (convAllP Γ)
    (raise_args_from u u [] (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
    (raise_args_from u u [] (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')).
  { refine (args_chain_raise_conv wfΣ hNorm hInj hUp _ _ _ _ _ _ _ _ hm ca hall hall'
      All2_nil ach _).
    intros nb so X wfX. exists [], []. split; [|exact (hlift nb so X wfX)].
    pose proof (PCUICCovariantPushCore.weaken_tInd wfΣ wfX tL) as tLw.
    destruct (PCUICAlphaAdmissible.inversion_tInd tLw) as (md0 & id0 & _ & hd2 & _ & caw).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md0 id0.
    unfold ind_telescope in caw. rewrite !rev_subst_instance in caw.
    rewrite subst_telescope_empty. exact caw. }
  pose proof (rconv_strip_all hall (raise_args_refl_conv _ [] args l1) cR
    (raise_args_refl_conv _ [] args' l2)) as hp.
  pose proof (conv_Ind typing Σ Γ i u u args args' mdecl idecl wfΓ hd hu hu
    ltac:(apply Forall2_same; intros x; reflexivity)
    (conv_ctx_inst_of_pairs_plain _ _ _ _ ca0 hp)) as cv.
  exact (chain_cons (existT _ _ cv) (chain_nil _ _ _)).
Qed.

Lemma upI_upI_typed_cov {Γ i mdecl idecl u u' u'' args args' t T} :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (tUpI i u' u'' args' (tUpI i u u' args t)) T ->
  typing Σ Γ (tUpI i u u'' args t) T.
Proof.
  intros hd h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & v & s2 & hd0 & hc & cu' & cu'' & hcov2 & hin & hargs' & htgt2 & hU2).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hin)
    as (md1 & id1 & vc1 & s1 & hd1 & hc1 & cu & _ & hcov1 & ht & hargs & htgt1 & hU1).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e2 e3].
  subst md1 id1.
  rewrite hc in hc1. injection hc1 as <-.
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
    unshelve epose proof (cov_pars_walk wfΣ hNorm hInj (u := u) (u' := u'') (A ++ B) [] [] [] args hm _ hwf' ltac:(constructor) hp') as [hcC _].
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
  pose proof (typing_unique wfΣ _ _ _ _ hU1 hin) as chB.
  assert (key : forall Δ aa aa' sA sB sP sC sD,
    typing Σ Δ (tInd i u aa) (tSort sA) ->
    typing Σ Δ (tInd i u' (ind_up_args mdecl idecl u u' aa)) (tSort sB) ->
    typing Σ Δ (tInd i u' aa') (tSort sP) ->
    typing Σ Δ (tInd i u'' (ind_up_args mdecl idecl u u'' aa)) (tSort sC) ->
    typing Σ Δ (tInd i u'' (ind_up_args mdecl idecl u' u'' aa')) (tSort sD) ->
    Chain Σ Δ (tInd i u' (ind_up_args mdecl idecl u u' aa)) (tInd i u' aa') ->
    ind_args_chain Σ Δ mdecl idecl u'' u''
      (ind_up_args mdecl idecl u u'' aa) (ind_up_args mdecl idecl u' u'' aa')).
  { intros Δ aa aa' sA sB sP sC sD xA xB xP xC xD xch.
    pose proof (hcl := wf_local_closed_context (typing_wf_local xA)).
    pose proof (cov_args_chain_sym hd hc xA
      (ind_up_args_walk wfΣ hNorm hInj hd hc xA xC)) as c1.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xA xB) as c2.
    pose proof (cov_args_chain_of_chain hd hc xB xP xch) as c3.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xP xD) as c4.
    unfold ind_args_chain in *.
    exact (args_chain_trans wfΣ u'' u u'' _ _ _ _ _ _ _ hcl c1
      (args_chain_trans wfΣ u u' u'' _ _ _ _ _ _ _ hcl c2
        (args_chain_trans wfΣ u' u' u'' _ _ _ _ _ _ _ hcl c3 c4))). }
  assert (ch : Chain Σ Γ (tInd i u'' (ind_up_args mdecl idecl u u'' args))
                 (tInd i u'' (ind_up_args mdecl idecl u' u'' args'))).
  { refine (cov_nodes_chain_same hd hc tC htgt2
      (key _ _ _ _ _ _ _ _ tA htgt1 tP tC htgt2 chB) _).
    intros na so Z w. rewrite !(lift_ind_up_args wfΣ hd).
    pose proof (weaken_tInd wfΣ w htgt1) as t1. rewrite (lift_ind_up_args wfΣ hd) in t1.
    pose proof (weaken_tInd wfΣ w tC) as t2. rewrite (lift_ind_up_args wfΣ hd) in t2.
    pose proof (weaken_tInd wfΣ w htgt2) as t3. rewrite (lift_ind_up_args wfΣ hd) in t3.
    pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w chB) as c'. cbn in c'.
    rewrite (lift_ind_up_args wfΣ hd) in c'.
    exact (key _ _ _ _ _ _ _ _ (weaken_tInd wfΣ w tA) t1 (weaken_tInd wfΣ w tP) t2 t3 c'). }
  pose proof (chain_retype wfΣ ch hN) as hN'.
  exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU2 h) hN').
Qed.

(** ** The composition with free middle instances (TO_REVIEW notes 201.24
    and 201.25)

    The middle instances [u1'] and [u1] of a typed redex agree up to the
    variance: they are equal at a block that does not move, and they may
    differ at the Irrelevant positions of a movable one. The composed node
    targets [upI_upI_target]: the outer target [u2] where the variance
    compares, and the supremum of [u0] and [u2] at the Irrelevant
    positions. *)
Lemma upI_upI_typed_max {Γ i mdecl idecl u0 u1' u1 u2 a0 a1 t T} :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (tUpI i u1 u2 a1 (tUpI i u0 u1' a0 t)) T ->
  typing Σ Γ (tUpI i u0 (upI_upI_target (ind_var i mdecl idecl) u0 u2) a0 t) T.
Proof.
  intros hd h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & v & s2 & hd0 & hc & cu1 & cu2 & hcov2 & hin & hargs1 & htgt2 & hU2).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hin)
    as (md1 & id1 & vc1 & s1 & hd1 & hc1 & cu0 & cu1' & hcov1 & ht & hargs0 & htgt1 & hU1).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e2 e3].
  subst md1 id1.
  rewrite hc in hc1. injection hc1 as <-.
  pose proof (typing_wf_local ht) as wfΓ.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu0 hargs0) as tA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu1 hargs1) as tP.
  pose proof (typing_unique wfΣ _ _ _ _ hU1 hin) as chB.
  (* The middle instances agree up to the variance. *)
  assert (mid : forall Δ X Y sX sY,
    typing Σ Δ (tInd i u1' X) (tSort sX) -> typing Σ Δ (tInd i u1 Y) (tSort sY) ->
    Chain Σ Δ (tInd i u1' X) (tInd i u1 Y) ->
    (cmp_universe_instance (eq_universe Σ) u1' u1 +
      ∑ v', (ind_var i mdecl idecl = Some v') × cmp_universe_instance_variance (eq_universe Σ) v' u1' u1) ×
    ind_args_chain Σ Δ mdecl idecl u1' u1 X Y).
  { intros Δ X Y sX sY xX xY xch.
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj xX xY xch)
      as [(md & id & hd2 & _ & cu & eu & cc)|(md & id & v2 & hd2 & hv2 & _ & _ & cmp2 & ach)];
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
    - split; [left; exact eu|].
      unfold ind_args_chain.
      refine (args_chain_of_conv wfΣ u1' u1 _ _ _ [] [] _ _ _ _ _).
      + intro l. exact (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _ l u1' u1 eu).
      + intros l hl. eapply wf_sort_instance_transport; [|exact hl].
        eapply PCUICWfUniverses.consistent_instance_ext_wf; exact cu.
      + exact (movable_tel_no_let _ _ (ind_cov_movable_tel hc)).
      + constructor.
      + unfold ind_telescope in cc.
        rewrite PCUICUnivSubst.rev_subst_instance in cc.
        rewrite subst_telescope_empty. exact cc.
    - split; [right; exists v2; split; assumption|exact ach]. }
  destruct (mid _ _ _ _ _ htgt1 tP chB) as [hmid _].
  assert (hvar : cmp_universe_instance_variance (eq_universe Σ) v u1' u1).
  { destruct hmid as [eu|(v2 & hv2 & cmp2)].
    - apply cmp_variance_of_eq; [|exact eu].
      exact (declared_variance_length _ _ _ _ _ hd (ind_cov_variance _ _ _ _ hc) cu1').
    - destruct (ind_var_movable _ _ _ _ hv2) as [_ e].
      rewrite (ind_cov_variance _ _ _ _ hc) in e. injection e as ->. exact cmp2. }
  pose proof (cmp_cov_trans_mid Σ v u0 u1' u1 u2 hcov1 hvar hcov2) as hcov02.
  set (w := upI_upI_target (ind_var i mdecl idecl) u0 u2).
  (* What the composed target needs of [w]. *)
  assert (W : consistent_instance_ext Σ (ind_universes mdecl) w ×
    cmp_universe_instance_cov Σ v u0 w ×
    (forall l, wf_sort Σ (subst_instance_sort u2 l) ->
       leq_sort Σ (subst_instance_sort u0 l) (subst_instance_sort u1' l) ->
       leq_sort Σ (subst_instance_sort u1 l) (subst_instance_sort u2 l) ->
       wf_sort Σ (subst_instance_sort w l) × leq_sort Σ (subst_instance_sort u0 l) (subst_instance_sort w l)) ×
    ((w = u2) + (∑ v', (ind_var i mdecl idecl = Some v') ×
       cmp_universe_instance_variance (eq_universe Σ) v' w u2))).
  { subst w. destruct (ind_var i mdecl idecl) as [v'|] eqn:hv; cbn [upI_upI_target].
    - destruct (ind_var_movable _ _ _ _ hv) as [_ e].
      rewrite (ind_cov_variance _ _ _ _ hc) in e. injection e as <-.
      pose proof (consistent_instance_ext_cov_join Σ _ v u0 u2 cu0 cu2 hcov02) as cuw.
      split; [exact cuw|split; [exact (cmp_cov_cov_join Σ v u0 u2 hcov02)|split]].
      + intros l w2 _ _. split.
        * eapply wf_sort_instance_transport; [|exact w2].
          eapply PCUICWfUniverses.consistent_instance_ext_wf; exact cuw.
        * exact (leq_sort_cov_join_l Σ l v u0 u2 hcov02).
      + right. exists v. split; [reflexivity|exact (cmp_variance_cov_join_r Σ v u0 u2 hcov02)].
    - destruct hmid as [eu|(v2 & hv2 & _)]; [|congruence].
      split; [exact cu2|split; [exact hcov02|split; [|left; reflexivity]]].
      intros l w2 l1 l2. split; [exact w2|].
      etransitivity; [exact l1|]. etransitivity; [|exact l2].
      apply eq_leq_sort. exact (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _ l u1' u1 eu). }
  destruct W as (cuw & hcovw & hent & hw).
  clearbody w.
  (* The composed target, typed by the walk from the source instance. *)
  assert (tC : typing Σ Γ (tInd i w (ind_up_args mdecl idecl u0 w a0)) (tSort (idecl.(ind_sort)@[w]))).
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
    pose proof (up_tel_ent_ok (u := u0) (u' := u1') (A ++ B) [] [] a0 hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci1 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok1.
    pose proof (up_tel_ent_ok (u := u1) (u' := u2) (A ++ B) [] [] a1 hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci2 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok2.
    pose proof (ind_cov_movable_tel hc) as hm. rewrite eT in hm.
    pose proof (conv_boundary_ind_telescope wfΓ hd cuw).1 as hwf.
    assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance w (A ++ B))))).
    { rewrite subst_telescope_empty -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
    assert (hp' : ctx_inst (typing Σ) Γ a0 (subst_telescope [] 0 (subst_instance u0 (A ++ B)))).
    { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hargs0. }
    unshelve epose proof (cov_pars_walk wfΣ hNorm hInj (u := u0) (u' := w) (A ++ B) [] [] [] a0 hm _ hwf' ltac:(constructor) hp') as [hcC _].
    { eapply All_impl; [exact (All_mix ok1 ok2)|]. cbn. intros d [o1 o2].
      destruct o1 as [o1s o1a], o2 as [o2s o2a]. split.
      - intros l e. destruct (o1s l e) as [_ l1], (o2s l e) as [w2 l2].
        exact (hent l w2 l1 l2).
      - intros n a b j l e.
        destruct (o1a n a b j l e) as [_ l1].
        destruct (o2a n a b j l e) as [w2 l2].
        exact (hent l w2 l1 l2). }
    apply (type_Ind _ _ _ _ _ mdecl idecl wfΓ hd cuw).
    rewrite rev_ind_telescope -subst_instance_ctx_app.
    rewrite subst_telescope_empty in hcC. exact hcC. }
  assert (hN : typing Σ Γ (tUpI i u0 w a0 t) (tInd i w (ind_up_args mdecl idecl u0 w a0))).
  { eapply type_UpI; [exact hd|exact hc|exact cu0|exact cuw|exact hcovw|exact ht|exact hargs0|exact tC]. }
  (* The composed target and the outer target agree at the normal forms. *)
  assert (key : forall Δ aa aa' sA sB sP sC sD,
    typing Σ Δ (tInd i u0 aa) (tSort sA) ->
    typing Σ Δ (tInd i u1' (ind_up_args mdecl idecl u0 u1' aa)) (tSort sB) ->
    typing Σ Δ (tInd i u1 aa') (tSort sP) ->
    typing Σ Δ (tInd i w (ind_up_args mdecl idecl u0 w aa)) (tSort sC) ->
    typing Σ Δ (tInd i u2 (ind_up_args mdecl idecl u1 u2 aa')) (tSort sD) ->
    Chain Σ Δ (tInd i u1' (ind_up_args mdecl idecl u0 u1' aa)) (tInd i u1 aa') ->
    ind_args_chain Σ Δ mdecl idecl w u2
      (ind_up_args mdecl idecl u0 w aa) (ind_up_args mdecl idecl u1 u2 aa')).
  { intros Δ aa aa' sA sB sP sC sD xA xB xP xC xD xch.
    pose proof (hcl := wf_local_closed_context (typing_wf_local xA)).
    pose proof (cov_args_chain_sym hd hc xA
      (ind_up_args_walk wfΣ hNorm hInj hd hc xA xC)) as c1.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xA xB) as c2.
    pose proof (snd (mid _ _ _ _ _ xB xP xch)) as c3.
    pose proof (ind_up_args_walk wfΣ hNorm hInj hd hc xP xD) as c4.
    unfold ind_args_chain in *.
    exact (args_chain_trans wfΣ w u0 u2 _ _ _ _ _ _ _ hcl c1
      (args_chain_trans wfΣ u0 u1' u2 _ _ _ _ _ _ _ hcl c2
        (args_chain_trans wfΣ u1' u1 u2 _ _ _ _ _ _ _ hcl c3 c4))). }
  assert (hlift : forall na so Z, wf_local Σ (Γ ,, vass na so Z) ->
     ind_args_chain Σ (Γ ,, vass na so Z) mdecl idecl w u2
       (map (lift0 1) (ind_up_args mdecl idecl u0 w a0))
       (map (lift0 1) (ind_up_args mdecl idecl u1 u2 a1))).
  { intros na so Z wz. rewrite !(lift_ind_up_args wfΣ hd).
    pose proof (weaken_tInd wfΣ wz htgt1) as t1. rewrite (lift_ind_up_args wfΣ hd) in t1.
    pose proof (weaken_tInd wfΣ wz tC) as t2. rewrite (lift_ind_up_args wfΣ hd) in t2.
    pose proof (weaken_tInd wfΣ wz htgt2) as t3. rewrite (lift_ind_up_args wfΣ hd) in t3.
    pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) wz chB) as c'. cbn in c'.
    rewrite (lift_ind_up_args wfΣ hd) in c'.
    exact (key _ _ _ _ _ _ _ _ (weaken_tInd wfΣ wz tA) t1 (weaken_tInd wfΣ wz tP) t2 t3 c'). }
  pose proof (key _ _ _ _ _ _ _ _ tA htgt1 tP tC htgt2 chB) as ach.
  assert (ch : Chain Σ Γ (tInd i w (ind_up_args mdecl idecl u0 w a0))
                 (tInd i u2 (ind_up_args mdecl idecl u1 u2 a1))).
  { destruct hw as [->|(v' & hv & cmp)].
    - exact (cov_nodes_chain_same hd hc tC htgt2 ach hlift).
    - exact (ind_nodes_chain_up wfΣ hNorm hInj hUp hd hv cmp tC htgt2 ach hlift). }
  pose proof (chain_retype wfΣ ch hN) as hN'.
  exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU2 h) hN').
Qed.

(** The composition of coercions with syntactically equal middle instances
    and target the outer one (the text of [conv_upI_upI] before TO_REVIEW
    note 201.26) is derivable: the rule reaches the merged target, which
    agrees with the outer target at the compared positions ([conv_UpI]). *)
Lemma conv_upI_upI_same_middle {Γ i u u' u'' args args' t T} :
  typing Σ Γ (tUpI i u' u'' args' (tUpI i u u' args t)) T ->
  typing Σ Γ (tUpI i u u'' args t) T ->
  convSpec0 typing Σ Γ (tUpI i u' u'' args' (tUpI i u u' args t)) (tUpI i u u'' args t) T.
Proof.
  intros hX hR.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hR)
    as (md & id & v & s & hd & hcov & _ & _ & hcb & ht & hargs & _).
  pose proof (upI_upI_typed_max hd hX) as hW.
  pose proof (conv_upI_upI typing Σ Γ i u u' u' u'' args args' t md id T v hd hcov hX hW) as c1.
  refine (conv_Trans typing Σ Γ _ _ _ _ (typing_closed_context hX) c1 _).
  revert hW. unfold upI_upI_target, ind_var.
  destruct (ind_movable i md id); intro hW; [|exact (conv_Refl typing Σ Γ _ _ hR)].
  rewrite (ind_cov_variance _ _ _ _ hcov) in hW |- *.
  destruct (cmp_universe_instance_cov_length _ _ _ _ hcb) as [lu _].
  assert (refl : cmp_universe_instance_variance (eq_universe Σ) v u u).
  { clear -lu. unfold cmp_universe_instance_variance. induction v in u, lu |- *;
      destruct u; cbn in *; try discriminate; constructor; [|apply IHv; lia].
    destruct a; cbn; auto; reflexivity. }
  exact (conv_UpI typing Σ Γ i u _ u u'' args args t t T md id v hd hcov hW hR
    refl (cmp_variance_cov_join_r Σ v u u'' hcb) (conv_ctx_inst_refl hargs)
    (conv_Refl typing Σ Γ _ _ ht)).
Qed.

Lemma construct_push_typed_up {Γ i k mdecl idecl cdecl u u' args pars fields T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  #|pars| = mdecl.(ind_npars) ->
  typing Σ Γ (tUpI i u u' args (tConstruct i k u (pars ++ fields))) T ->
  typing Σ Γ
    (tConstruct i k u' (ind_up_pars mdecl idecl u u' pars ++ ctor_up_fields i mdecl cdecl u u' pars fields)) T.
Proof.
  intros hdc hl h.
  pose proof (construct_push_node_typed wfΣ hNorm hInj hdc hl h) as hN.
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
    destruct (cstr_indices_shape_cov wfΣ hNorm hInj wfΓ hdc cu hv q t hq) as [[hb hs] hnf].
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
  pose proof (indices_agree_cov wfΣ hNorm hInj (Γ := Γ) (mdecl := mdecl) (u := u) (u' := u')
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
    pose proof (ind_up_irr_chain_up hd hvar hv hIB hIA htgt hP' (typing_unique wfΣ _ _ _ _ hc hnat)) as chI.
    rewrite eup in chI.
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' (conv_ctx_inst_of_rconv hcon hR1)) as cI.
    exact (chain_retype wfΣ (chain_trans (chain_of_conv cI)
             (chain_trans chI (typing_unique wfΣ _ _ _ _ hU h))) hN). }
  pose proof (up_args_conv wfΣ wfΓ hd hv cu cu' eu eu' hci cc hA' hupB) as ccu.
  rewrite eup in ccu.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ ccu) as hR2.
  assert (hR : All2 (rconv (Σ := Σ) Γ) (pars' ++ nidx) (ind_up_args mdecl idecl u u' args)).
  { refine (All2_trans _ _ _ _ _ hR1 hR2). intros x y z h1 h2. exact (rconv_trans wfΣ h1 h2). }
  pose proof (conv_ctx_inst_of_rconv hcon hR) as ccT.
  pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' ccT) as cI.
  exact (chain_retype wfΣ (chain_trans (chain_of_conv cI) (typing_unique wfΣ _ _ _ _ hU h)) hN).
Qed.

End IrrPushUp.
End AbstractPositivity.
