(* Distributed under the terms of the MIT license. *)
(** * Deep comparison soundness: the nodes of cumulative blocks

    The second part of the soundness of the comparison of normal forms.  The
    comparison of two nodes of a movable block raises their arguments along
    the declared telescope, and the typing of the raised arguments reads the
    ERASED declaration (TO_REVIEW notes 150, 151.3 and 158): it needs the two
    open assumptions, so this part and its two conclusions
    [normal_derivation_comparison_sound] and [deep_normal_comparison_sound]
    take them as hypotheses.  The first part, [PCUICNormalSound], uses
    neither. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICConversionBoundary PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus
  PCUICWeakeningTyp PCUICCtxInst PCUICAnnotatedProjection
  PCUICProjectionConversion PCUICRenameDef PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation PCUICIrrelevantIota
  PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardObligations PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.PCUIC.Conversion Require Import PCUICIndCommutation PCUICIndMovable.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICChainCollapse
  PCUICErasedRaise PCUICTowerNormal.
From MetaRocq.PCUIC.Conversion Require Import PCUICUpInjectivityStatement
  PCUICHeaderMoveJoin PCUICCaseCovSound.
From MetaRocq.PCUIC Require Import PCUICCases PCUICAnnotatedTypingBoundary.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Ltac peel_absurd :=
  match goal with hu : is_up (tUp _ _ _) = false |- _ => discriminate hu end.

Ltac neutral_intro_absurd :=
  match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end.

Section VarianceForms.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** The comparison the induction is sound for is [nf_eqb_gen cvs].  The
    selection [cvs] may only select blocks with [ind_cov = Some v]; there the
    stuck match forms are already masked (TO_REVIEW notes 194, 197), so the
    relaxed and the exact comparison are both sound.  The stuck matches of
    these blocks use [UpInjectivity] through [case_cov_comparison_sound]. *)
Context {cvs : CovSelect} (hUp : UpInjectivity Σ)
  (hcvCov : forall i md id, cvs i = true -> declared_inductive Σ i md id ->
     ∑ v, ind_cov i md id = Some v).

(** ** The stuck matches of the covariant blocks (TO_REVIEW notes 194, 197)

    At a block with [ind_cov = Some v] the form of a stuck match keeps the
    return, the bodies of the branches and the scrutinee.  The comparison of
    the two matches is [case_cov_comparison_sound]; what is proved here is the
    plumbing from the normalization derivations to its hypotheses. *)

Lemma normal_ctx_transport_app {Δ0 Γ0} (P : context) :
  normal_ctx_transport Σ Δ0 Γ0 -> normal_ctx_transport Σ (Δ0 ,,, P) (Γ0 ,,, P).
Proof.
  intros [h1 [h2 h3]].
  split; [|split]; intros Θ; rewrite -!app_context_assoc;
    first [apply h1|apply h2|apply h3].
Qed.

(** A bridge composes with a transport pair between two extensions of its
    left context. *)
Lemma normal_ctx_bridge_ext {Γ Δ} (P P2 : context) :
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_transport Σ (Γ ,,, P) (Γ ,,, P2) ->
  normal_ctx_transport Σ (Γ ,,, P2) (Γ ,,, P) ->
  wf_local Σ (Γ ,,, P) -> wf_local Σ (Δ ,,, P2) -> normal_ctx_shape P P2 ->
  normal_ctx_bridge Σ (Γ ,,, P) (Δ ,,, P2).
Proof.
  intros [Ξ [[t1 [t2 [w sh]]] [he wΞ]]] tr1 tr2 w1 w2 shP.
  exists (Ξ ,,, P2). split; [|split].
  - refine (_, (_, (w1, _))).
    + eapply normal_ctx_transport_trans; [exact tr1|].
      apply normal_ctx_transport_app. exact t1.
    + eapply normal_ctx_transport_trans; [|exact tr2].
      apply normal_ctx_transport_app. exact t2.
    + apply All2_app; [exact shP|exact sh].
  - apply All2_app; [exact normal_ctx_data_eq_refl|exact he].
  - exact (wf_local_data_eq_app wfΣ P2 he wΞ w2).
Qed.

(** Two instantiations of alpha-equal contexts have their definitions at the
    same positions. *)
Lemma inst_case_context_shape pars u pars' u' (c c' : context) :
  eq_context_upto_names c c' ->
  normal_ctx_shape (inst_case_context pars u c) (inst_case_context pars' u' c').
Proof.
  intros h. unfold inst_case_context, normal_ctx_shape.
  induction h as [|d d' c c' hd h ih]; [constructor|].
  cbn. rewrite !subst_context_snoc. constructor; [|exact ih].
  destruct hd; cbn; split; intro; congruence.
Qed.

Fixpoint branches_bodies_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfBranch _ _ nb) tail =>
      DeepNormalContextComparisonAt (cvs := cvs) Σ nb × branches_bodies_sound tail
  | _ => Empty_set
  end.

Lemma branches_bodies_sound_no_ctx n :
  branches_comparison_sound (cvs := cvs) Σ n ->
  branches_bodies_sound (branches_no_ctx n).
Proof.
  induction n;
    cbn [branches_comparison_sound branches_no_ctx branches_bodies_sound];
    try (intros h; exact h).
  destruct n1;
    cbn [branches_comparison_sound branches_no_ctx branches_bodies_sound];
    try (intros []; fail).
  intros [_ [hb ht]]. split; [exact hb|].
  match goal with H : _ -> branches_bodies_sound (branches_no_ctx ?t)
    |- branches_bodies_sound (branches_no_ctx ?t) => apply H end.
  exact ht.
Qed.

Lemma branches_el_gen_nc eqf phi sx x : forall sy y,
  branches_el_gen eqf phi sx x sy y = true ->
  branches_el_nc eqf phi sx x sy y = true.
Proof.
  induction x; intros sy y; destruct y;
    cbn [branches_el_gen branches_el_nc]; try (intro h; exact h).
  intros h. apply andb_true_iff in h as [h1 h2].
  apply andb_true_iff; split; [|eauto].
  destruct x1, y1; try exact h1.
  apply andb_true_iff in h1 as [h1 h3].
  apply andb_true_iff in h1 as [_ h1].
  apply andb_true_iff; split; assumption.
Qed.

Lemma nfCase_eqb_cov_parts {i n r s u a ctx pr bs c ts i' n' r' s' u' a' ctx' pr' bs' c' ts'} :
  nf_eqb_gen cvs Σ (nfCase i n r s u a ctx pr bs c ts)
    (nfCase i' n' r' s' u' a' ctx' pr' bs' c' ts') = true ->
  (i = i' × n = n' × r = r') ×
  el_gen (nf_eqb_gen cvs Σ) Σ s pr s' pr' = true ×
  branches_el_nc (nf_eqb_gen cvs Σ) Σ s bs s' bs' = true ×
  nf_eqb_gen cvs Σ c c' = true ×
  list_el_gen (nf_eqb_gen cvs Σ) Σ s ts s' ts' = true.
Proof.
  cbn [nf_eqb_gen]. destruct (cvs i); intro e.
  - apply andb_true_iff in e as [e0 eTests].
    apply andb_true_iff in e0 as [e1 eScrut].
    apply andb_true_iff in e1 as [e2 eBrs].
    apply andb_true_iff in e2 as [e3 eRet].
    apply andb_true_iff in e3 as [e7 eSort].
    apply andb_true_iff in e7 as [e8 eRel].
    apply andb_true_iff in e8 as [eInd eNpar].
    apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
    exact ((eInd, (eNpar, eRel)), (eRet, (eBrs, (eScrut, eTests)))).
  - apply andb_true_iff in e as [e0 eTests].
    apply andb_true_iff in e0 as [e1 eScrut].
    apply andb_true_iff in e1 as [e2 eBrs].
    apply andb_true_iff in e2 as [e3 eRet].
    apply andb_true_iff in e3 as [e4 eCtx].
    apply andb_true_iff in e4 as [e5 eParams].
    apply andb_true_iff in e5 as [e6 eInst].
    apply andb_true_iff in e6 as [e7 eSort].
    apply andb_true_iff in e7 as [e8 eRel].
    apply andb_true_iff in e8 as [eInd eNpar].
    apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
    exact ((eInd, (eNpar, eRel)),
      (eRet, (branches_el_gen_nc _ _ _ _ _ _ eBrs, (eScrut, eTests)))).
Qed.

Lemma all_nth_error_self {A} (l : list A) :
  All (fun x => ∑ k, nth_error l k = Some x) l.
Proof.
  induction l as [|a l ih]; constructor; [exists 0; reflexivity|].
  eapply All_impl; [exact ih|]. intros x [k hk]. exists (S k). exact hk.
Qed.

(** The branches of two matches on a covariant block: each pair of bodies is
    compared over the bridge that the two branch contexts get from
    [branch_ctx_ids_cov]. *)
Theorem deep_branches_cov_comparison Γ Δ ci md id v p p' idx idx' s0 s0' :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  ind_cov ci.(ci_ind) md id = Some v ->
  nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) ->
  nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p'.(puinst) p.(puinst) p'.(pparams) p.(pparams) ->
  #|p.(pparams)| = md.(ind_npars) -> #|p'.(pparams)| = md.(ind_npars) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ idx) : tSort s0 ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ idx') : tSort s0' ->
  forall ctors k brs brs' nbs nbs' sx sy,
  All (fun cdecl => ∑ j, declared_constructor Σ (ci.(ci_ind), j) md id cdecl) ctors ->
  deep_branches Σ Γ ci md id p k ctors brs nbs ->
  deep_branches Σ Δ ci md id p' k ctors brs' nbs' ->
  branches_el_nc (nf_eqb_gen cvs Σ) Σ sx (branches_no_ctx nbs) sy (branches_no_ctx nbs') = true ->
  branches_bodies_sound (branches_no_ctx nbs) ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs' ->
  conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A)
    Γ p brs brs'
    (case_branch_types ci md id p (case_predicate_term ci md id p) k ctors brs).
Proof.
  intros hm hwΓ hv hno hno' hlp hlp' tL tR.
  induction ctors as [|cdecl ctors ih];
    intros k brs brs' nbs nbs' sx sy hdc hL hR e hsound halphaL halphaR.
  - destruct ((normal_derivation_branches_inv Σ _ hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_branches_inv Σ _ hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_branches_inv Σ _ hL).2 cdecl ctors eq_refl)
      as [br [brs0 [s [nctx [nty [nb [nbs0
        [-> [-> [hctx [hty [hbody hrest]]]]]]]]]]]].
    destruct ((normal_derivation_branches_inv Σ _ hR).2 cdecl ctors eq_refl)
      as [br' [brs0' [s' [nctx' [nty' [nb' [nbs0'
        [-> [-> [hctx' [hty' [hbody' hrest']]]]]]]]]]]].
    cbn [branches_no_ctx branches_el_nc] in e.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [eType eBody].
    cbn [branches_no_ctx branches_bodies_sound] in hsound.
    destruct hsound as [hBodySound hrestSound].
    depelim halphaL. depelim halphaR. depelim hdc.
    match goal with H : ∑ j, declared_constructor _ _ _ _ _ |- _ =>
      destruct H as [j hj] end.
    match goal with H : eq_context_upto_names (bcontext br) _ |- _ =>
      rename H into aL end.
    match goal with H : eq_context_upto_names (bcontext br') _ |- _ =>
      rename H into aR end.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty)) as hwL.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty')) as hwR.
    rw case_branch_type_fst (case_branch_context_eq aL) in hwL.
    rw case_branch_type_fst (case_branch_context_eq aR) in hwR.
    pose proof (normal_ctx_bridge_wf_local_app wfΣ _ hm hwΓ hwR) as hwR'.
    assert (ids1 : ids_sub (Σ := Σ) Γ (inst_case_branch_context p br)
      (inst_case_branch_context p' br')).
    { eapply branch_ctx_ids_cov; eassumption. }
    assert (ids2 : ids_sub (Σ := Σ) Γ (inst_case_branch_context p' br')
      (inst_case_branch_context p br)).
    { eapply branch_ctx_ids_cov; eassumption. }
    assert (hmBody : normal_ctx_bridge Σ (Γ ,,, inst_case_branch_context p br)
      (Δ ,,, inst_case_branch_context p' br')).
    { apply normal_ctx_bridge_ext;
        [exact hm|eapply ids_transport; eassumption
        |eapply ids_transport; eassumption|exact hwL|exact hwR|].
      apply inst_case_context_shape.
      transitivity (cstr_branch_context ci md cdecl); [exact aL|now symmetry]. }
    rw -(case_branch_context_eq aL) -(case_branch_context_eq aR) in hmBody.
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' _ _
      _ hmBody hbody hbody' eBody
      (normal_derivation_typing Σ _ hbody)) as cBody.
    cbn [case_branch_types]. constructor.
    + split.
      * transitivity (cstr_branch_context ci md cdecl); [exact aL|now symmetry].
      * rw (case_branch_context_eq aL) in cBody.
        exact cBody.
    + exact (ih (S k) brs0 brs0' nbs0 nbs0' sx sy hdc hrest hrest' eTail hrestSound
        halphaL halphaR).
Qed.

(** The comparison of two matches on a covariant block from the comparison
    of their returns, of their scrutinees and of their branches.  The right
    match lives in [Δ] and is first moved to [Γ] along the bridge. *)
Lemma case_cov_core {Γ Δ ci md id v p p2 c c2 brs brs2 nret nret2 typs A} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id -> ind_cov ci.(ci_ind) md id = Some v ->
  deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) nret p.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id (case_predicate_term ci md id p) brs ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  deep_type Σ (Δ ,,, case_predicate_context ci.(ci_ind) md id p2) p2.(preturn) nret2 p2.(psort) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p2 p2.(psort)
    md id p2.(pindices) (case_predicate_context ci.(ci_ind) md id p2) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p2 p2.(psort)
    md id (case_predicate_term ci md id p2) brs2 ->
  typing Σ Δ c2 (tInd ci.(ci_ind) p2.(puinst) (p2.(pparams) ++ p2.(pindices))) ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  el_gen (nf_eqb_gen cvs Σ) Σ p.(psort) nret p2.(psort) nret2 = true ->
  convSpec0 typing Σ Γ c c2
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  (forall s0 s0',
     Σ ;;; Γ |- tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) : tSort s0 ->
     Σ ;;; Γ |- tInd ci.(ci_ind) p2.(puinst) (p2.(pparams) ++ p2.(pindices)) : tSort s0' ->
     nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p.(puinst) p2.(puinst) p.(pparams) p2.(pparams) ->
     nodes_over (Σ := Σ) Γ ci.(ci_ind) md id p2.(puinst) p.(puinst) p2.(pparams) p.(pparams) ->
     conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0 t u A) Γ p brs brs2 typs) ->
  typing Σ Γ (tCase ci p c brs) A ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p2 c2 brs2) A.
Proof.
  intros hm hd hv hretL hsideL hbrtL htcL hretR hsideR hbrtR htcR hretS eRet cscrut hbrs hT.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ pcL _ _ _ _ _ _ _].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ pcR _ _ _ _ _ _ _].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) htcL) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) htcR') as [sR tR].
  refine (conversion_retype wfΣ _ hT).
  eapply (case_cov_comparison_sound wfΣ hNorm hInj hUp hd hv hretTL hsideL hbrtL htcL
    hretTR' hsideR' hbrtR' htcR' cscrut).
  - intros tr1 tr2.
    refine (hretS.2 _ _ _ _ nret2 _ _ _ hretL hretR eRet).
    apply normal_ctx_bridge_ext;
      [exact hm|exact tr1|exact tr2|exact hwLp|exact hwRp|].
    rewrite (case_predicate_context_eq pcL) (case_predicate_context_eq pcR).
    apply inst_case_context_shape.
    transitivity (ind_predicate_context ci md id); [exact pcL|now symmetry].
  - intros n1 n2. exact (hbrs _ _ tL tR n1 n2).
Qed.

Lemma ind_cov_none_all ind md id :
  declared_inductive Σ ind md id -> ind_cov ind md id = None ->
  (cvs ind = false) ×
  (forall md0 id0, declared_inductive Σ ind md0 id0 -> ind_cov ind md0 id0 = None).
Proof.
  intros hd hn. split.
  - destruct (cvs ind) eqn:E; [|reflexivity].
    destruct (hcvCov _ _ _ E hd) as [v hv]. congruence.
  - intros md0 id0 hd0.
    pose proof hd as h1. pose proof hd0 as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h1 h2) as [<- <-]. exact hn.
Qed.

Lemma ind_cov_declared_eq ind md id md0 id0 v :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md0 id0 ->
  ind_cov ind md id = Some v -> ind_cov ind md0 id0 = Some v.
Proof.
  intros hd hd0 hv.
  pose proof hd as h1. pose proof hd0 as h2.
  unshelve eapply declared_inductive_to_gen in h1; tea.
  unshelve eapply declared_inductive_to_gen in h2; tea.
  destruct (declared_inductive_inj h1 h2) as [<- <-]. exact hv.
Qed.

(** The relevant stuck match on a covariant block. *)
Theorem deep_neutral_case_cov_context_comparison ind npar rel pso ui
    nparams nctx nret nbs nc md id v :
  declared_inductive Σ ind md id -> ind_cov ind md id = Some v ->
  id.(ind_relevance) = Relevant ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  branches_comparison_sound (cvs := cvs) Σ nbs ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       (case_branches_form ind md id nbs) nc nfNil).
Proof.
  intros hd hv hrel hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  destruct (nfCase_eqb_cov_parts e) as [[eInd [eNpar eRel]] [eRet [eBrs [eScrut eTests]]]].
  subst ind2 npar2 rel2.
  cbn [list_el_gen] in eTests.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel ht) as
    [ci [p [c [brs [mdL [idL [siL [sIL [nIL [TcL [nTcL [sCL [npL [ncxL [nbL hLL]]]]]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [eparL [ectxL [ebrL [hdL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL [hcL [hIL [hTcL [eNIL _]]]]]]]]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [sIR [nIR [TcR [nTcR [sCR [npR [ncxR [nbR hRR]]]]]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [eparR [ectxR [ebrR [hdR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR [hcR [hIR [hTcR [eNIR _]]]]]]]]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  cbn [ci_ind] in *.
  pose proof (ind_cov_declared_eq _ _ _ _ _ _ hd hdL hv) as hvL.
  pose proof (ind_cov_declared_eq _ _ _ _ _ _ hd hdR hv) as hvR.
  unfold case_branches_form in ebrL, ebrR, eBrs.
  rewrite hv in ebrL, eBrs. rewrite hvL in ebrL. rewrite hvR in ebrR.
  pose proof (branches_bodies_sound_no_ctx _ hbrsS) as hbS.
  rewrite ebrL in hbS, eBrs. subst nbs2.
  clear euL eparL ectxL euR eparR ectxR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  subst mdR idR.
  subst pso pso2.
  pose proof hsideL as hsL. destruct hsL as [_ wpL _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ wpR _ _ _ _ _ _ _ _ _ esR].
  subst sCL sCR.
  pose proof (hwΓ := typing_wf_local htcL).
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind mdL cdecl)) idL.(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind mdL cdecl)) idL.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cscrut0 := hscrutS Γ Δ c c2 TcL TcR siL siR nc2
    hm hcL hcR eScrut).
  pose proof (cscrut := conversion_retype wfΣ cscrut0 htcL).
  eapply (case_cov_core (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := rel |}) hm hdL hvL hretL hsideL hbrtL htcL hretR hsideR hbrtR htcR
    hretS eRet cscrut); [|exact (normal_derivation_typing Σ _ ht)].
  intros s0 s0' tL tR n1 n2.
  eapply (deep_branches_cov_comparison Γ Δ {| ci_ind := ind; ci_npar := npar; ci_relevance := rel |} _ _ _ p p2 _ _ _ _ hm hwΓ hvL n1 n2
    (wf_predicate_length_pars wpL) (wf_predicate_length_pars wpR) tL tR
    _ 0 brs brs2 nbL nbR _ _ _ hbrsL hbrsR eBrs hbS hbcL hbcR).
  Unshelve.
  eapply All_impl; [exact (all_nth_error_self _)|].
  intros cd [j hj]. exists j. split; [exact hdL|exact hj].
Qed.

(** The stuck match on a covariant block without constructors. *)
Theorem deep_neutral_case_empty_cov_context_comparison ind npar rel pso ui
    nparams nctx nret nc md id v :
  declared_inductive Σ ind md id -> ind_cov ind md id = Some v ->
  id.(ind_relevance) = Irrelevant ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  DeepNormalContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       nfNil nc nfNil).
Proof.
  intros hd hv hrel hretS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  destruct (nfCase_eqb_cov_parts e) as [[eInd [eNpar eRel]] [eRet [eBrs [eScrut eTests]]]].
  subst ind2 npar2 rel2.
  cbn [list_el_gen] in eTests.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  cbn [branches_el_nc] in eBrs.
  pose proof (nfNil_eqb_shape (Σ := Σ) eBrs) as ->.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel ht) as
    [ci [p [c [mdL [idL [nIL [sL [npL [ncxL hLL]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [eparL [ectxL [hdL [ectL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL hcL]]]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [mdR [idR [nIR [sR [npR [ncxR hRR]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [eparR [ectxR [hdR [ectR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR hcR]]]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  cbn [ci_ind] in *.
  pose proof (ind_cov_declared_eq _ _ _ _ _ _ hd hdL hv) as hvL.
  clear euL eparL ectxL euR eparR ectxR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  subst mdR idR.
  subst pso pso2.
  pose proof hsideL as hsL. destruct hsL as [_ wpL _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ wpR _ _ _ _ _ _ _ _ _ esR].
  subst sL sR.
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sSProp sSProp _
    hm hcL hcR eScrut htcL).
  eapply (case_cov_core (typs := []) (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := rel |}) hm hdL hvL hretL hsideL hbrtL htcL hretR hsideR hbrtR htcR
    hretS eRet cscrut); [|exact (normal_derivation_typing Σ _ ht)].
  intros. constructor.
Qed.

(** The irrelevant singleton stuck match on a covariant block. *)
Theorem deep_neutral_case_irrel_cov_context_comparison ind npar rel pso ui
    nparams nctx nret nbs nc nl nr md id v :
  declared_inductive Σ ind md id -> ind_cov ind md id = Some v ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  branches_comparison_sound (cvs := cvs) Σ nbs ->
  DeepNormalContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       (case_branches_form ind md id nbs) nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hd hv hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  destruct (nfCase_eqb_cov_parts e) as [[eInd [eNpar eRel]] [eRet [eBrs [eScrut eTests]]]].
  subst ind2 npar2 rel2.
  destruct nts2; cbn [list_el_gen] in eTests; try discriminate.
  apply andb_true_iff in eTests as [eL eTests2].
  destruct nts2_2; cbn [list_el_gen] in eTests2; try discriminate.
  apply andb_true_iff in eTests2 as [eR eNil].
  destruct nts2_2_2; try discriminate eNil. clear eNil.
  destruct (normal_derivation_neutral_case_irrel_inv ht) as
    [ci [p [c [brs [dL [nIL [sIL [npL [ncxL [nbL hLL]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [eparL [ectxL [ebrL [hlL [hrL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL hcL]]]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_irrel_inv hw) as
    [ci2 [p2 [c2 [brs2 [dR [nIR [sIR [npR [ncxR [nbR hRR]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [eparR [ectxR [ebrR [hlR [hrR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR hcR]]]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  cbn [ci_ind] in *.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  cbn [ci_ind] in hdL, hdR.
  pose proof (ind_cov_declared_eq _ _ _ _ _ _ hd hdL hv) as hvL.
  pose proof (ind_cov_declared_eq _ _ _ _ _ _ hd hdR hv) as hvR.
  unfold case_branches_form in ebrL, ebrR, eBrs.
  rewrite hv in ebrL, eBrs. rewrite hvL in ebrL. rewrite hvR in ebrR.
  pose proof (branches_bodies_sound_no_ctx _ hbrsS) as hbS.
  rewrite ebrL in hbS, eBrs. subst nbs2.
  clear euL eparL ectxL euR eparR ectxR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  rw eId in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  subst pso pso2.
  pose proof hsideL as hsL. destruct hsL as [_ wpL _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ wpR _ _ _ _ _ _ _ _ _ esR].
  subst sIL sIR.
  pose proof dL.(ic_one_constructor) as eCtorsL.
  pose proof dR.(ic_one_constructor) as eCtorsR.
  rw eId eCtorsL in eCtorsR. injection eCtorsR as eCd.
  rw -eCd in hbrsR.
  pose proof dL.(ic_one_branch) as eBrL.
  pose proof dR.(ic_one_branch) as eBrR.
  rw -eBrL in hbrsL. rw -eBrR in hbrsR.
  pose proof dL.(ic_scrutinee) as htcL.
  pose proof dR.(ic_scrutinee) as htcR.
  pose proof (hwΓ := typing_wf_local htcL).
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl)) [dL.(ic_cdecl)] brs).
  { destruct hbrtL as [_ hall]. rewrite eCtorsL in hall.
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl)) [dL.(ic_cdecl)] brs2).
  { destruct hbrtR as [_ hall]. rewrite eCtorsL in hall.
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sSProp sSProp _
    hm hcL hcR eScrut htcL).
  eapply (case_cov_core (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := rel |}) hm hdL hvL hretL hsideL hbrtL htcL hretR hsideR hbrtR htcR
    hretS eRet cscrut); [|exact (normal_derivation_typing Σ _ ht)].
  intros s0 s0' tL tR n1 n2.
  eapply (deep_branches_cov_comparison Γ Δ {| ci_ind := ind; ci_npar := npar; ci_relevance := rel |} _ _ _ p p2 _ _ _ _ hm hwΓ hvL n1 n2
    (wf_predicate_length_pars wpL) (wf_predicate_length_pars wpR) tL tR
    _ 0 brs brs2 nbL nbR _ _ _ hbrsL hbrsR eBrs hbS hbcL hbcR).
  Unshelve.
  constructor; [|constructor].
  exists 0. split; [exact hdL|]. rewrite eCtorsL. reflexivity.
Qed.

(** Every block: the exact forms where [ind_cov] is [None], the masked ones
    elsewhere. *)
Theorem deep_neutral_case_all ind npar rel pso ui nparams nctx nret nbs nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  args_comparison_sound (cvs := cvs) Σ nparams ->
  context_comparison_sound (cvs := cvs) Σ nctx ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  branches_comparison_sound (cvs := cvs) Σ nbs ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       (case_branches_form ind md id nbs) nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS.
  destruct (ind_cov ind md id) as [v|] eqn:Ecov.
  - eapply deep_neutral_case_cov_context_comparison; eassumption.
  - destruct (ind_cov_none_all _ _ _ hd Ecov) as [hcv hnone].
    unfold case_header_form, case_dropped, case_ctx_form, case_branches_form.
    rewrite Ecov.
    eapply (deep_neutral_case_context_comparison wfΣ); eassumption.
Qed.

Theorem deep_neutral_case_empty_all ind npar rel pso ui nparams nctx nret nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  args_comparison_sound (cvs := cvs) Σ nparams ->
  context_comparison_sound (cvs := cvs) Σ nctx ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  DeepNormalContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hscrutS.
  destruct (ind_cov ind md id) as [v|] eqn:Ecov.
  - eapply deep_neutral_case_empty_cov_context_comparison; eassumption.
  - destruct (ind_cov_none_all _ _ _ hd Ecov) as [hcv hnone].
    unfold case_header_form, case_dropped, case_ctx_form.
    rewrite Ecov.
    eapply (deep_neutral_case_empty_context_comparison wfΣ); eassumption.
Qed.

Theorem deep_neutral_case_irrel_all ind npar rel pso ui nparams nctx nret nbs nc nl nr md id :
  declared_inductive Σ ind md id ->
  args_comparison_sound (cvs := cvs) Σ nparams ->
  context_comparison_sound (cvs := cvs) Σ nctx ->
  DeepTypeBothAt (cvs := cvs) Σ nret ->
  branches_comparison_sound (cvs := cvs) Σ nbs ->
  DeepNormalContextComparisonAt (cvs := cvs) Σ nc ->
  DeepNeutralContextComparisonAt (cvs := cvs) Σ
    (nfCase ind npar rel pso (case_header_form ind md id ui)
       (case_dropped ind md id nparams) (case_ctx_form ind md id nctx) nret
       (case_branches_form ind md id nbs) nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hd hparS hctxS hretS hbrsS hscrutS.
  destruct (ind_cov ind md id) as [v|] eqn:Ecov.
  - eapply deep_neutral_case_irrel_cov_context_comparison; eassumption.
  - destruct (ind_cov_none_all _ _ _ hd Ecov) as [hcv hnone].
    unfold case_header_form, case_dropped, case_ctx_form, case_branches_form.
    rewrite Ecov.
    eapply (deep_neutral_case_irrel_context_comparison wfΣ); eassumption.
Qed.

(** The properties of the first part, at the environment of this section. *)
Local Notation certified_neutral_whne_property := (PCUICNormalSound.certified_neutral_whne_property (Σ := Σ)).
Local Notation argsV_sound := (PCUICNormalSound.argsV_sound (Σ := Σ)).
Local Notation lam_body_sound := (PCUICNormalSound.lam_body_sound (Σ := Σ)).
Local Notation args_el_sound := (PCUICNormalSound.args_el_sound (Σ := Σ)).
Local Notation argsV_of_property := (PCUICNormalSound.argsV_of_property (Σ := Σ)).
Local Notation indV_inv_property := (PCUICNormalSound.indV_inv_property (Σ := Σ)).
Local Notation sort_inst_common_lower := (PCUICNormalSound.sort_inst_common_lower (Σ := Σ)).

(** Two nodes with equal forms, under a common lift. *)
(** The typing level core of the comparison of two nodes: it mentions no
    normalization derivation, so both soundness proofs use it. *)
Lemma indV_upper_core Γ i u u' args args' mdecl idecl v sl sl' U :
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Γ (tInd i u' args') (tSort sl') ->
  nf_eqb_gen cvs Σ (masked_instance v u) (masked_instance v u') = true ->
  (forall uJ,
    (forall l : sort, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l)) ->
    (forall l : sort, leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l)) ->
    ctx_inst (typing Σ) Γ
      (raise_args u uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
      (List.rev (ind_telescope mdecl idecl uJ)) ->
    ctx_inst (typing Σ) Γ
      (raise_args u' uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')
      (List.rev (ind_telescope mdecl idecl uJ)) ->
    All2 (fun x y => forall T, typing Σ Γ x T -> convSpec0 typing Σ Γ x y T)
      (raise_args u uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
      (raise_args u' uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hd hv tI tI' em hwalk wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  assert (ca : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u))).
  { destruct (typing_ind_args tI i u args eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  assert (ca' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (typing_ind_args tI' i u' args' eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - exact (hwalk uJ hleq hleq'
      (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca)
      (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ args' mdecl idecl wfΓ hd hmov hleq' huJ ca')).
Qed.

(** The typing level core of reading a node under a lift. *)
Lemma indV_side_core Γ A i u args mdecl idecl sl S0 :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ A (tSort S0) ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  eq_sort Σ sl (subst_instance_sort u idecl.(ind_sort)) ->
  wf_sort Σ S0 ->
  leq_sort Σ sl S0 ->
  convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0) ->
  forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
    convSpec0 typing Σ Γ (tUp S0 U A)
      (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U).
Proof.
  intros hd tA tI esl wS lsl cAI U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_upper Γ Δ i u u' args args' mdecl idecl v nargs nargs' sl sl' U :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Δ (tInd i u' args') (tSort sl') ->
  deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ->
  deep_args Σ Δ args' (List.rev (ind_telescope mdecl idecl u')) nargs' ->
  nf_eqb_gen cvs Σ (masked_instance v u) (masked_instance v u') = true ->
  nf_eqb_gen cvs Σ (el_args u (ind_declared_telescope mdecl idecl) nargs)
    (el_args u' (ind_declared_telescope mdecl idecl) nargs') = true ->
  argsV_sound (el_args u (ind_declared_telescope mdecl idecl) nargs) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hbr hd hv tI tI' ha ha' em ea hV wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  pose proof (normal_derivation_typing Σ _ ha) as ca.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hbr (normal_derivation_typing Σ _ ha')) as ca'.
  eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - unfold ind_telescope in ha, ha'. rewrite PCUICUnivSubst.rev_subst_instance in ha.
    rewrite PCUICUnivSubst.rev_subst_instance in ha'.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
    rewrite -(subst_telescope_empty 0 (subst_instance u' _)) in ha'.
    pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca) as hcJ.
    pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ args' mdecl idecl wfΓ hd hmov hleq' huJ ca') as hcJ'.
    unfold ind_telescope in hcJ, hcJ'.
    rewrite PCUICUnivSubst.rev_subst_instance in hcJ.
    rewrite PCUICUnivSubst.rev_subst_instance in hcJ'.
    rewrite -(subst_telescope_empty 0 (subst_instance uJ _)) in hcJ.
    rewrite -(subst_telescope_empty 0 (subst_instance uJ _)) in hcJ'.
    exact (indV_args_walk wfΣ hNorm hInj u u' uJ hleq hleq' _ [] [] [] [] [] Γ Δ args args' nargs nargs'
      hbr (ind_movable_tel _ _ _ hmov) (walk_inv_nil u u' uJ Γ Δ) hcJ hcJ' ha ha' ea hV).
Qed.

(** One node form, read under any lift. *)
Lemma deep_type_indV_side Γ A i s m a S0 :
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  ∑ u args mdecl idecl v nargs sl,
    declared_inductive Σ i mdecl idecl ×
    (ind_var i mdecl idecl = Some v) ×
    (m = masked_instance v u) ×
    (a = el_args u (ind_declared_telescope mdecl idecl) nargs) ×
    deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ×
    typing Σ Γ (tInd i u args) (tSort sl) ×
    eq_sort Σ S0 s ×
    wf_sort Σ S0 ×
    leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) S0 ×
    (forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
      convSpec0 typing Σ Γ (tUp S0 U A)
        (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U)).
Proof.
  intro hA.
  destruct (deep_type_reduction_certificate Σ Γ A _ S0 hA) as [A' [hRed hw]].
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [tA cA].
  destruct (certified_indV_inv wfΣ _ hw i s m a eq_refl)
    as (u & args & mdecl & idecl & v & nargs & sl & hd & hv & em & ea & hargs & tI
        & esl & wS & lsl & es & c).
  exists u, args, mdecl, idecl, v, nargs, sl.
  split; [exact hd|]. split; [exact hv|]. split; [exact em|]. split; [exact ea|].
  split; [exact hargs|]. split; [exact tI|]. split; [exact es|]. split; [exact wS|].
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  split; [exact lI|].
  intros U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent wfΣ _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (cAI : convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0))
    by (eapply conv_Trans; [exact hcl|exact cA|exact c]).
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_two_sides Γ Δ A B i s s' m m' a a' S0 S1 U :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  deep_type Σ Δ B (nfIndV i s' m' a') S1 ->
  nf_eqb_gen cvs Σ m m' = true ->
  nf_eqb_gen cvs Σ a a' = true ->
  argsV_sound a ->
  (∑ c, leq_sort Σ c S0 × leq_sort Σ c S1) ×
  (wf_sort Σ U -> leq_sort Σ S0 U -> leq_sort Σ S1 U ->
   convSpec0 typing Σ Γ (tUp S0 U A) (tUp S1 U B) (tSort U)).
Proof.
  intros hbr hA hB em ea hV.
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
    as (u & args & md & id & v & nargs & sl & hd & hv & -> & -> & hargs & tI
        & es & wS & lI & cU).
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
    as (u' & args' & md' & id' & v' & nargs' & sl' & hd' & hv' & -> & -> & hargs' & tI'
        & es' & wS' & lI' & cU').
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
  assert (v' = v) as -> by congruence.
  split.
  - destruct (sort_inst_common_lower (ind_sort id) u u') as [c [l1 l2]].
    exists c. split; [transitivity (subst_instance_sort u (ind_sort id))|
      transitivity (subst_instance_sort u' (ind_sort id))]; assumption.
  - intros wU lU lU'.
    pose proof (typing_closed_context tI) as hcl.
    eapply conv_Trans; [exact hcl|exact (cU U wU lU)|].
    eapply conv_Trans; [exact hcl|
      |apply conv_Sym; exact (normal_ctx_bridge_conv wfΣ hbr (cU' U wU lU'))].
    eapply (indV_upper Γ Δ); try eassumption.
    + transitivity S0; assumption.
    + transitivity S1; assumption.
Qed.

Definition up_core_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      forall i s m a, nf_strip_up n = nfIndV i s m a -> n = nfIndV i s m a
  | _ => unit
  end.

(** No type form is a stuck lift over a node of a variance block: the lift
    is absorbed by the node form. *)
Lemma certified_up_core j (h : certified_derivation Σ j) : up_core_property j.
Proof.
  induction h; cbn [up_core_property] in *; try exact tt; try assumption;
    intros iX sX mX aX eX; try (cbn in eX; discriminate eX); try exact eX.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property] in hf. destruct nA; cbn in hf, eX |- *; congruence.
  - destruct nA; cbn in eX |- *; try discriminate eX; try exact eX.
    pose proof (IHh _ _ _ _ eX) as hh. discriminate hh.
Qed.

Theorem deep_type_indV_both i s m a :
  argsV_sound a -> DeepTypeBothAt Σ (nfIndV i s m a).
Proof.
  intro hV. split.
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct m'; cbn [nf_eqb_gen] in e; try discriminate e.
    apply andb_true_iff in e as [e ea]. apply andb_true_iff in e as [e em].
    apply andb_true_iff in e as [ei es].
    apply eqb_eq in ei. subst.
    pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
    pose proof (normal_ctx_bridge_typing wfΣ hbr (deep_type_has_type Σ _ _ _ _ hB)) as tB.
    pose proof (typing_wf_sort wfΣ tA) as wS.
    assert (eS : eq_sort Σ S1 S0).
    { destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e0 & _).
      destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e1 & _).
      apply normal_sort_eqb_spec in es.
      etransitivity; [exact e1|]. etransitivity; [symmetry; exact es|].
      symmetry. exact e0. }
    destruct (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV) as [_ c].
    specialize (c wS ltac:(reflexivity) ltac:(apply eq_leq_sort; exact eS)).
    pose proof (typing_closed_context tA) as hcl.
    eapply conv_Trans; [exact hcl|
      apply conv_Sym; exact (conv_up_refl typing Σ Γ A S0 S0 tA wS ltac:(reflexivity))|].
    eapply conv_Trans; [exact hcl|exact c|].
    exact (conv_up_refl typing Σ Γ B S1 S0 tB wS eS).
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ e) as (s2 & m2 & a2 & est & em & ea).
    pose proof (certified_up_core _ hB _ _ _ _ est) as ->.
    split.
    + exact (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV).1.
    + intros U wU lU lU'.
      exact ((indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 U hbr hA hB em ea hV).2 wU lU lU').
Qed.

(** *** The node as a term *)

Lemma deep_normal_whnf_indV_shape Γ t A nA S0 i s m a :
  deep_normal_whnf Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ S1 U,
    raises Σ Γ (tSort S1) A ×
    deep_normal_whnf Σ Γ t (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  all: do 2 eexists; split; [eassumption|exact hw].
Qed.

Lemma deep_normal_indV_reduction_certificate Γ t A nA S0 i s m a :
  deep_normal Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ t' A' S1 U,
    deep_red_type Σ Γ A A' S0 ×
    deep_red_term Σ Γ t t' A' S0 ×
    whnf Σ Γ t' ×
    raises Σ Γ (tSort S1) A' ×
    deep_normal_whnf Σ Γ t' (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  assert (hwt : whnf Σ Γ t').
  { clear -h2. unfold deep_red_term in h2. depelim h2. assumption. }
  destruct (deep_normal_whnf_indV_shape Γ t' A' nA S0 i s m a h3)
    as [S1 [U [hr hw]]].
  exists t', A', S1, U.
  repeat split; assumption.
Qed.

Theorem deep_normal_indV_context_comparison i s m a :
  argsV_sound a -> DeepNormalContextComparisonAt Σ (nfIndV i s m a).
Proof.
  intros hV Γ Δ t w A B m' nA mA s0 s0' T hm ht hw e hT.
  pose proof (deep_type_indV_both i s m a hV).1 as hUpV.
  destruct m'; cbn [nf_eqb_gen] in e; try discriminate.
  destruct (deep_normal_indV_reduction_certificate Γ t A nA s0 _ _ _ _ ht)
    as [t' [TL [S0 [U [hrA [hrT [hwt [hrS hW]]]]]]]].
  destruct (deep_normal_indV_reduction_certificate Δ w B mA s0' _ _ _ _ hw)
    as [w' [TR [S1 [U' [hrB [hrW [hww [hrS' hW']]]]]]]].
  pose proof (deep_type_whnf_to_type Σ Γ _ _ S0 hwt (sort_typed_whnf_is_type hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ _ _ S1 hww (sort_typed_whnf_is_type hW')) as hB.
  pose proof (hUpV Γ Δ _ _ _ S0 S1 hm hA hB e) as cUp.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ TL TR T s0 s0'
    hm hrT hrW (raises_conv hrS cUp) hT).
Qed.



(** *** The comparison theorem, with the type reading of sort typed terms *)

Lemma both_el n : DeepTypeBothAt Σ n -> DeepTypeElUpperAt Σ n.
Proof. exact snd. Qed.

Definition indV_args_sound (n : normal_form) : Type :=
  match n with
  | nfIndV _ _ _ a => argsV_sound a
  | _ => unit
  end.

Definition normal_comparison_full_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt Σ n × indV_args_sound n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt Σ n × (DeepTypeElUpperAt Σ n × lam_body_sound n)
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt Σ n
  | nj_args _ _ _ n => args_comparison_sound Σ n × args_el_sound n
  | nj_prims _ _ _ _ _ n => args_comparison_sound Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound Σ n
  | nj_context _ _ n => context_comparison_sound Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound Σ n
  | _ => unit
  end.

Ltac argsV_from_args :=
  match goal with
  | H : certified_derivation _ (nj_args _ _ _ ?n) |- argsV_sound (el_args _ _ ?n) =>
      let hh := fresh "hh" in
      pose proof (certified_argsV _ H) as hh; cbn [argsV_of_property] in hh;
      apply hh; assumption
  end.

(** A constructor of a cumulative block (TO_REVIEW note 132).  Its form holds
    the tagged masked instance, the form of its node type compared up to
    lifts, and the forms of its fields. *)
Lemma args_comparison_sound_skipn k n :
  args_comparison_sound Σ n -> args_comparison_sound Σ (nf_skipn k n).
Proof.
  induction k in n |- *; cbn [nf_skipn]; [exact id|].
  destruct n; try exact id.
  cbn [args_comparison_sound]. intros [_ h]. exact (IHk _ h).
Qed.

Lemma deep_args_skipn Γ k : forall args Ξ n,
  deep_args Σ Γ args Ξ n ->
  ∑ Ξ', deep_args Σ Γ (skipn k args) Ξ' (nf_skipn k n).
Proof.
  induction k; intros args Ξ n h.
  - exists Ξ. exact h.
  - destruct args as [|a rest].
    + pose proof (deep_args_nil_form Σ Γ Ξ n h) as ->. exists Ξ. exact h.
    + destruct (deep_args_cons_inv Σ Γ a rest Ξ n h)
        as [na [nrest [A [nA [sa [Θ [-> [_ [_ hrest]]]]]]]]].
      cbn [nf_skipn skipn]. exact (IHk _ _ _ hrest).
Qed.

Lemma nf_eqb_nil_shape phi y : nf_eqb_gen cvs phi nfNil y = true -> y = nfNil.
Proof. destruct y; try discriminate; reflexivity. Qed.

Lemma nf_eqb_cons_nil_shape phi X m :
  nf_eqb_gen cvs phi (nfCons nfNil X) m = true ->
  ∑ X', (m = nfCons nfNil X') × (nf_eqb_gen cvs phi X X' = true).
Proof.
  destruct m; try discriminate. cbn [nf_eqb_gen]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct m1; try discriminate h1. eexists; split; [reflexivity|exact h2].
Qed.

Lemma nf_eqb_el_shape phi s n y :
  nf_eqb_gen cvs phi (nfEl s n) y = true ->
  ∑ s' n', (y = nfEl s' n') × (el_gen (nf_eqb_gen cvs phi) phi s n s' n' = true).
Proof.
  destruct y; try discriminate. cbn [nf_eqb_gen]. intro h.
  do 2 eexists; split; [reflexivity|exact h].
Qed.

Lemma nf_eqb_cons_el_shape phi s n f m :
  nf_eqb_gen cvs phi (nfCons (nfEl s n) f) m = true ->
  ∑ s' n' f', (m = nfCons (nfEl s' n') f') ×
    (el_gen (nf_eqb_gen cvs phi) phi s n s' n' = true) × (nf_eqb_gen cvs phi f f' = true).
Proof.
  destruct m; try discriminate. cbn [nf_eqb_gen]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct (nf_eqb_el_shape _ _ _ _ h1) as [s' [n' [-> h1']]].
  do 3 eexists; split; [reflexivity|split; assumption].
Qed.

Lemma deep_normal_whnf_constructV_shape Γ t A nA s i k X Y :
  deep_normal_whnf Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT,
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try neutral_intro_absurd.
  all: try (exfalso; match goal with
    | H : nfConstruct _ _ (normal_instance ?u) _ = _ |- _ => destruct u; discriminate H
    | H : _ = nfConstruct _ _ (normal_instance ?u) _ |- _ => destruct u; discriminate H
    end).
  unfold ctor_mask in *.
  match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
    injection H; intros; subst end.
  do 9 eexists.
  refine (eq_refl, (_, (_, (eq_refl, (eq_refl, (_, _)))))); eassumption.
Qed.

Lemma deep_normal_constructV_certificate Γ t A nA s i k X Y :
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    typing Σ Γ (tConstruct i k u args) T ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_constructV_shape Γ t' A' nA s i k X Y h3)
    as (u & args & md & id & cd & vr & nargs & nT & sT & et & hd & hv & eX & eY & ha & hN).
  subst t'. exists u, args, md, id, cd, vr, nargs, nT, sT, A'.
  exact (h2, (normal_derivation_typing Σ _ h3, (hd, (hv, (eX, (eY, (ha, hN))))))).
Qed.

Lemma constructor_args_npars Γ i k u args md id cd :
  declared_constructor Σ (i, k) md id cd ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  md.(ind_npars) <= #|args|.
Proof.
  intros hd ca.
  pose proof (ctx_inst_length ca) as hl.
  rewrite context_assumptions_rev in hl. unfold cstr_telescope in hl.
  rewrite context_assumptions_app !context_assumptions_subst_instance in hl.
  destruct hd as [[hdm _] _].
  pose proof (onNpars (PCUICWeakeningEnvTyp.on_declared_minductive wfΣ hdm)) as hn.
  lia.
Qed.

Theorem deep_normal_constructV_context_comparison i k X sT nT nf :
  DeepTypeElUpperAt Σ nT ->
  args_comparison_sound Σ nf ->
  DeepNormalContextComparisonAt Σ
    (nfConstruct i k (nfCons nfNil X) (nfCons (nfEl sT nT) nf)).
Proof.
  intros hEl hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [nf_eqb_gen] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (nf_eqb_cons_nil_shape _ _ _ eInst) as [X' [-> eMask]].
  destruct (nf_eqb_cons_el_shape _ _ _ _ _ eArgs) as [sT' [nT' [nf' [-> [eEl eF]]]]].
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ ht)
    as (u & args & md & id & cd & vr & nargs & nT0 & sT0 & TL & hrT & htL & hd & hv
        & eX & eY & ha & hN).
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ hw)
    as (u' & args' & md' & id' & cd' & vr' & nargs' & nT0' & sT0' & TR & hrW & htR & hd' & hv'
        & eX' & eY' & hb & hN').
  injection eY as eY1 eY2 eY3. injection eY' as eY1' eY2' eY3'.
  subst sT0 nT0 nf sT0' nT0' nf' X X'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'. clear hdg hdg'.
  assert (vr' = vr) as -> by congruence.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  destruct (typing_construct_origin htL i k u args eq_refl) as [md1 [id1 [cd1 [hd1 cu]]]].
  destruct (typing_construct_origin htR i k u' args' eq_refl) as [md2 [id2 [cd2 [hd2 cu']]]].
  pose proof hd as hdg. pose proof hd1 as hdg1. pose proof hd2 as hdg2.
  unshelve eapply declared_constructor_to_gen in hdg, hdg1, hdg2; tea.
  destruct (declared_constructor_inj hdg hdg1) as [eMd [eId eCd]]. subst md1 id1 cd1.
  destruct (declared_constructor_inj hdg hdg2) as [eMd [eId eCd]]. subst md2 id2 cd2.
  clear hdg hdg1 hdg2.
  pose proof (declared_variance_length i u vr md id (proj1 hd) hvar cu) as hlv.
  pose proof (masked_instance_eqb_cmp vr u u' hlv eMask) as hc.
  pose proof (deep_type_el_upper_chain wfΣ nT hEl Γ Δ _ _ nT' sT sT' hm hN hN' eEl) as ch.
  pose proof (normal_derivation_typing Σ _ ha) as ca. cbn in ca.
  pose proof (normal_derivation_typing Σ _ hb) as cb0. cbn in cb0.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm cb0) as cb.
  pose proof (typing_wf_local htL) as wfΓ.
  pose proof (type_Construct Σ Γ i k u args md id cd wfΓ hd cu ca) as tL.
  pose proof (type_Construct Σ Γ i k u' args' md id cd wfΓ hd cu' cb) as tR.
  pose proof (type_chain_with_sortings ch (chain_target_sortings_of wfΣ ch) _ tL) as tLR.
  destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ ha) as [Ξ1 ha1].
  destruct (deep_args_skipn Δ md.(ind_npars) _ _ _ hb) as [Ξ2 hb1].
  pose proof (deep_args_sound_pairwise Σ Γ Δ _ _ _ _ _ _ ha1 hb1 eF hat) as hp.
  assert (hp' : All2 (fun a b => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a b T)
    (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')).
  { eapply All2_impl; [exact hp|].
    intros a b p T0 h. exact (normal_sound_arg_pair_sound Γ Δ a b T0 hm p h). }
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd ca) as hlen.
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd cb) as hlen'.
  assert (hc0 : convSpec0 typing Σ Γ (tConstruct i k u args) (tConstruct i k u' args')
    (cstr_node_type i md cd u' args')).
  { clear -wfΣ wfΓ hd hvar cu cu' hc tLR tR ca hp' hlen hlen'.
    revert tLR tR. generalize (cstr_node_type i md cd u' args') as N. intros N tLR tR.
    pose proof (firstn_skipn md.(ind_npars) args) as ea.
    pose proof (firstn_skipn md.(ind_npars) args') as ea'.
    assert (hl : #|firstn md.(ind_npars) args| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen|reflexivity]).
    assert (hl' : #|firstn md.(ind_npars) args'| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen'|reflexivity]).
    revert hp' hl hl' ea ea'.
    generalize (firstn md.(ind_npars) args) as pars, (skipn md.(ind_npars) args) as fields,
      (firstn md.(ind_npars) args') as pars', (skipn md.(ind_npars) args') as fields'.
    intros pars fields pars' fields' hp' hl hl' ea ea'. subst args args'.
    eapply conv_Construct_irr;
      [exact wfΓ|exact hd|exact hvar|exact cu|exact cu'|exact hc|exact hl|exact hl'
      |exact tLR|exact tR|].
    eapply conv_ctx_inst_of_pairs_plain; [exact ca|].
    apply All2_app; [|exact hp'].
    apply All2_same. intros x T0 h. exact (conv_Refl typing Σ Γ x T0 h). }
  pose proof (conversion_along_conv_path Γ _ _ _ TL
    (typing_unique_path wfΣ Γ _ _ TL tLR htL) hc0) as hcL.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k u' args') TL TR T s s'
    hm hrT hrW hcL hT).
Qed.

Ltac full_extra :=
  first
  [ exact tt
  | assumption
  | cbn [indV_args_sound args_el_sound]; exact tt
  | cbn [indV_args_sound]; argsV_from_args
  | cbn [args_el_sound]; refine ((_, _), _); assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- indV_args_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- indV_args_sound (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; first [exact tt|assumption]
    end
  | apply el_upper_not_type; reflexivity
  | match goal with
    | |- DeepTypeElUpperAt _ (nfSort ?s) =>
        exact (snd (snd (snd (sound_form_context_sound wfΣ (nfSort s)
          (@sf_atom cvs cf gc Σ (nfSort s) (tSort s) eq_refl))) eq_refl))
    end
  | apply both_el; eapply deep_type_indV_both; argsV_from_args
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- DeepTypeElUpperAt _ ?n =>
        apply both_el; eapply (deep_type_of_neutral_both wfΣ);
          [exact (normal_derivation_neutral_nf Σ _ H)|assumption]
    end
  | match goal with
    | |- DeepTypeElUpperAt _ (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; apply both_el;
        first [eapply deep_type_indV_both; assumption
              |eapply (deep_type_up_both wfΣ); assumption]
    end
  | apply both_el;
    solve [eauto 7 using deep_type_product_both, deep_type_ind_args_both] ].

Ltac lam_extra :=
  first
  [ assumption
  | exact tt
  | cbn [lam_body_sound]; exact tt
  | cbn [lam_body_sound]; split; assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- lam_body_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- lam_body_sound (nf_up _ _ ?n) => destruct n; exact tt
    end
  | idtac ].

Lemma normal_derivation_comparison_sound_full_gen j
    (h : certified_derivation Σ j) : normal_comparison_full_property j.
Proof.
  induction h; cbn [normal_comparison_full_property] in *; try exact tt; try assumption.
  all: repeat match goal with
    | H : DeepTypeBothAt _ _ × indV_args_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    | H : DeepNormalContextComparisonAt _ _ × (DeepTypeElUpperAt _ _ × lam_body_sound _) |- _ =>
        let E := fresh "E" in let L := fresh "L" in destruct H as [H [E L]]
    | H : args_comparison_sound _ _ × args_el_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    end.
  all: try solve [cbn [mfix_comparison_sound]; refine (_, (_, _)); assumption].
  all: try solve [first [eapply deep_neutral_case_all
    | eapply deep_neutral_case_empty_all]; eassumption].
  all: try solve [match goal with
    | d : TypingCertificates.irrelevant_case_data _ _ _ _ _ _ |- _ =>
        eapply deep_neutral_case_irrel_all;
          [exact (TypingCertificates.ic_declared d)|eassumption..]
    end].
  all: repeat match goal with H : DeepTypeBothAt _ _ |- _ => destruct H end.
  all: try match goal with
    | |- DeepTypeBothAt _ _ × _ => split; [|full_extra]
    | |- DeepNormalContextComparisonAt _ _ × _ => split; [|split; [full_extra|lam_extra]]
    | |- args_comparison_sound _ _ × _ => split; [|full_extra]
    end.
  all: try solve [eapply deep_type_indV_both; argsV_from_args].
  all: try solve [eapply deep_normal_indV_context_comparison; argsV_from_args].
  all: try solve [unfold ctor_mask; eapply deep_normal_constructV_context_comparison;
    [assumption|apply args_comparison_sound_skipn; assumption]].
  all: try match goal with
    | |- DeepTypeBothAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_type_indV_both; assumption
                |eapply (deep_type_up_both wfΣ); assumption]]
    | |- DeepNormalContextComparisonAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_normal_indV_context_comparison; assumption
                |eapply (deep_normal_up_context_comparison wfΣ); assumption]]
    end.
  all: try solve [eauto 7 using
    deep_type_product_both,
    deep_type_ind_args_both,
    deep_type_of_neutral_both,
    deep_normal_proof_context_comparison,
    deep_normal_product_context_comparison,
    deep_normal_lambda_context_comparison_step,
    deep_normal_ind_args_context_comparison,
    deep_normal_construct_nonrecord_context_comparison,
    deep_normal_record_context_comparison,
    deep_normal_cofix_context_comparison,
    deep_normal_prim_scalar_context_comparison,
    deep_normal_prim_array_context_comparison,
    deep_normal_of_neutral_context_sound,
    deep_neutral_rel_context_comparison,
    deep_neutral_const_context_comparison,
    deep_neutral_app_context_comparison_step,
    deep_neutral_proj_context_comparison,
    deep_neutral_fix_context_comparison].
  all: try solve [cbn [spine_comparison_sound args_comparison_sound
      context_comparison_sound branches_comparison_sound mfix_comparison_sound];
    repeat split; assumption].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cvs cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (snd (snd hs) eq_refl).
  - eapply (deep_type_of_neutral_both wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cvs cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (fst (snd hs)).
  - eapply (deep_normal_of_neutral_context_sound wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - cbn [spine_comparison_sound].
    refine (_, (_, (IHh3, IHh7))); first [assumption | split; assumption].
Qed.

End VarianceForms.

(** The exact instance of [normal_derivation_comparison_sound_full_gen]. *)
Lemma normal_derivation_comparison_sound_full
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hUp : UpInjectivity Σ) j
    (h : certified_derivation Σ j) :
  normal_comparison_full_property (cvs := cov_select_none) (Σ := Σ) j.
Proof.
  apply (normal_derivation_comparison_sound_full_gen wfΣ hNorm hInj
    (cvs := cov_select_none) hUp); [intros until 1; discriminate|exact h].
Qed.
(* END-VARIANCE-BLOCK *)
Definition normal_comparison_property {cf : checker_flags} {gc : GuardChecker}
    {cvs : CovSelect}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt (cvs := cvs) Σ n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt (cvs := cvs) Σ n
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt (cvs := cvs) Σ n
  | nj_args _ _ _ n => args_comparison_sound (cvs := cvs) Σ n
  | nj_prims _ _ _ _ _ n => args_comparison_sound (cvs := cvs) Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound (cvs := cvs) Σ n
  | nj_context _ _ n => context_comparison_sound (cvs := cvs) Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound (cvs := cvs) Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound (cvs := cvs) Σ n
  | _ => unit
  end.

(** Soundness of the comparison [nf_eqb_gen cvs], given the relaxed match
    comparison on the blocks [cvs] selects (TO_REVIEW note 186.16). *)
Lemma normal_derivation_comparison_sound_gen {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {cvs : CovSelect}
    (hUp : UpInjectivity Σ)
    (hcvCov : forall i md id, cvs i = true -> declared_inductive Σ i md id ->
       ∑ v, ind_cov i md id = Some v)
    j (h : certified_derivation Σ j) : normal_comparison_property (cvs := cvs) Σ j.
Proof.
  pose proof (normal_derivation_comparison_sound_full_gen wfΣ hNorm hInj hUp hcvCov j h) as hf.
  destruct j; cbn [normal_comparison_property normal_comparison_full_property] in *;
    try exact tt; try exact hf; exact (fst hf).
Qed.

Lemma normal_derivation_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hUp : UpInjectivity Σ) j
    (h : certified_derivation Σ j) :
  normal_comparison_property (cvs := fun _ => false) Σ j.
Proof.
  refine (normal_derivation_comparison_sound_gen wfΣ hNorm hInj hUp _ j h);
    intros until 1; discriminate.
Qed.

(** Deep comparison soundness for [nf_eqb_gen cvs]. *)
Theorem deep_normal_comparison_sound_gen
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {cvs : CovSelect}
    (hUp : UpInjectivity Σ)
    (hcvCov : forall i md id, cvs i = true -> declared_inductive Σ i md id ->
       ∑ v, ind_cov i md id = Some v)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  nf_eqb_gen cvs Σ n m = true ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  intros ht hu e.
  pose proof (normal_derivation_comparison_sound_gen wfΣ hNorm hInj hUp hcvCov _ ht) as hs.
  pose proof (normal_derivation_typing Σ _ ht) as hT.
  exact (hs Γ Γ t u A A m nA mA s s' A
    (normal_ctx_bridge_refl (typing_wf_local hT)) ht hu e hT).
Qed.

(** Deep comparison soundness, unrestricted: both terms normalized at the
    same assigned type, and the finite comparison of their forms is enough
    for declarative conversion. *)
Theorem deep_normal_comparison_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hUp : UpInjectivity Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  apply (deep_normal_comparison_sound_gen wfΣ hNorm hInj (cvs := fun _ => false) hUp);
    intros until 1; discriminate.
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
