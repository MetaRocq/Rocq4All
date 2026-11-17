(* Distributed under the terms of the MIT license. *)
(** * The header move of a stuck match (TO_REVIEW note 188, O1)

    Two typed matches on the same scrutinee, at a block that carries its
    universe variance ([ind_cov = Some v]), whose headers differ by the
    instance at irrelevant positions and by lifts in the parameters, are
    convertible as soon as their return types and branches are convertible
    in the LEFT contexts.  The route is the bridge of note 186.23:
    [conv_upI_refl] on the scrutinee, [conv_upI_case] to push the coercion
    into the right match, then [conv_Case] against the pushed match, whose
    return type and branches collapse onto the right ones in the left
    contexts.  The typing premise of [conv_upI_case] is [case_push_typed],
    which uses the comparison injectivity assumption. *)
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

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePush PCUICUpNodesChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICErasureSimulation.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section HeaderMove.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).

(** The coercion of the last variable between instances that agree by
    variance is the identity under any term: the collapse of the [as]
    binder of a pushed return type. *)
Lemma upI_rel0_collapse {Δ na sX X i mdecl idecl v u u' A s0 r S} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v -> ind_var i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Δ ,, vass na sX X |- tRel 0 : tInd i u A ->
  Σ ;;; Δ ,, vass na sX X |- tInd i u' (ind_up_args mdecl idecl u u' A) : tSort s0 ->
  Σ ;;; Δ ,, vass na sX X |- r : S ->
  convSpec0 typing Σ (Δ ,, vass na sX X) r (subst [tUpI i u u' A (tRel 0)] 0 (lift 1 1 r)) S.
Proof.
  intros hd hv hvar cu' cov cmp hrel htgt hr.
  set (Δ1 := Δ ,, vass na sX X) in *.
  pose proof (typing_wf_local hr) as wf1.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & cu & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  set (N := tUpI i u u' A (tRel 0)).
  pose proof (type_UpI _ _ _ _ _ _ _ mdecl idecl v _ hd hv cu cu' cov hrel hA htgt) as tN.
  pose proof (upI_refl_typed wfΣ hNorm hInj hComp hd hvar cmp tN) as hr0.
  assert (hrel0 : Σ ;;; Δ1 |- tRel 0 : lift0 1 X).
  { exact (type_Rel Σ Δ1 0 (vass na sX X) wf1 eq_refl). }
  pose proof (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hr0 hrel0) tN) as tN'.
  assert (cs : PCUICSubstCongr.conv_subslet (Σ := Σ) Δ1 [tRel 0] [N] ([] ,, vass na sX (lift0 1 X))).
  { refine (PCUICSubstCongr.conv_subslet_ass Δ1 [] [] [] na sX (lift0 1 X) (tRel 0) N
              (PCUICSubstCongr.conv_subslet_nil Δ1) _ _ _); rewrite subst_empty.
    - exact hrel0.
    - exact tN'.
    - apply conv_Sym. exact (conv_upI_refl typing Σ Δ1 _ _ _ _ _ mdecl idecl _ v hd hv cmp tN' hrel0). }
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Δ) (Γ' := [vass na sX X]) (Γ'' := [vass na sX X]) wf1 hr) as tw.
  pose proof (PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) wf1 cs tw) as cc.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id r 1 0) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id S 1 0) as e2.
  cbn in e1, e2. cbn in cc. rewrite e1 e2 in cc. exact cc.
Qed.

Lemma header_move_up_core {Γ ci p p' c brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in let u' := p'.(puinst) in
  let args := p.(pparams) ++ p.(pindices) in
  cmp_universe_instance_cov Σ v u u' ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  let pd := case_down_predicate ci mdecl u u' args p' in
  let brsd := case_down_branches ci mdecl idecl u u' args brs' in
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) pd.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brsd typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' u u' args cov cmp htgt es pd brsd hctx hret hbrs.
  pose proof (typing_wf_local hM) as wfΓ.
  pose proof (wf_local_closed_context wfΓ) as hcl.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  assert (eidx : p.(pindices) = idx) by (destruct hside; assumption). subst idx.
  assert (eps : p.(psort) = ps) by (destruct hside; assumption).
  assert (cu : consistent_instance_ext Σ mdecl.(ind_universes) u) by (destruct hside; assumption).
  assert (hargs : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u))) by (destruct hside; assumption).
  destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  (* the coerced scrutinee has every type of the scrutinee *)
  pose proof (type_UpI _ _ _ _ _ _ _ mdecl idecl v _ hd hv cu cu' cov hc hargs htgt) as tU.
  pose proof (upI_refl_typed wfΣ hNorm hInj hComp hd hvar cmp tU) as hcU.
  assert (hUall : forall A, Σ ;;; Γ |- c : A -> Σ ;;; Γ |- tUpI ci.(ci_ind) u u' args c : A).
  { intros A hA. exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hcU hA) tU). }
  (* step 1: the right match on the coerced scrutinee *)
  assert (c1 : convSpec0 typing Σ Γ (tCase ci p' c brs') (tCase ci p' (tUpI ci.(ci_ind) u u' args c) brs') T).
  { refine (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ hM' _).
    intros A hA. apply conv_Sym.
    exact (conv_upI_refl typing Σ Γ _ _ _ _ _ mdecl idecl A v hd hv cmp (hUall A hA) hA). }
  pose proof (conv_typing wfΣ _ _ _ _ c1).2 as hM2.
  (* step 2: the push *)
  pose proof (case_push_typed wfΣ hNorm hInj hComp hd hv hM2) as hMd.
  pose proof (conv_upI_case typing Σ Γ ci p' c brs' u u' args mdecl idecl T v hd hv hM2 hMd) as c2.
  (* step 3: the left match and the pushed one have the same header *)
  destruct (PCUICAlphaCase.inversion_tCase hMd) as (md2 & id2 & idxd & psd & hd2 & hprd & hcd & hsided & hbd & hctd).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md2 id2.
  assert (epsd : p'.(psort) = psd) by (destruct hsided; assumption).
  pose proof (type_Case _ _ _ _ _ _ _ _ _ _ hd hpr hc hside hb hct) as hM0.
  pose proof (typing_unique wfΣ _ _ _ _ hM hM0) as chT.
  assert (c3 : convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci pd c brsd) T).
  { eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact hM].
    eapply conv_Case;
      [exact hd| |exact hpr|exact hside|exact hb|exact hct
      |exact hprd|exact hsided|exact hbd| |exact (conv_Refl typing Σ _ _ _ hc)|exact hbrs
      |exact (chain_retype wfΣ chT hMd)].
    - rewrite -eps -epsd. exact es.
    - unfold conv_predicate. repeat split.
      + cbn [pparams pindices pd case_down_predicate]. unfold pd, case_down_predicate; cbn [pparams pindices].
        rewrite firstn_skipn. exact (PCUICCtxInst.conv_ctx_inst_refl hargs).
      + change (puinst pd) with (puinst p). apply Forall2_same. intros x. reflexivity.
      + exact hctx.
      + rewrite -eps. exact hret. }
  eapply conv_Trans; [exact hcl|exact c3|].
  eapply conv_Trans; [exact hcl|exact (conv_Sym typing Σ Γ _ _ _ c2)|].
  exact (conv_Sym typing Σ Γ _ _ _ c1).
Qed.

(** The return type of the pushed match collapses, in the LEFT predicate
    context, onto the return type it was pushed from. *)
Lemma ret_collapse {Γ ci p p' mdecl idecl v u' s Ty} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  wf_local Σ Γ ->
  wf_predicate mdecl idecl p ->
  let u := p.(puinst) in
  let args := p.(pparams) ++ p.(pindices) in
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  cmp_universe_instance_cov Σ v u u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  Σ ;;; Γ ,,, inst_case_predicate_context p |- p'.(preturn) : Ty ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p'.(preturn)
    (case_down_predicate ci mdecl u u' args p').(preturn) Ty.
Proof.
  intros hd hv hvar wfΓ wp u args cu hargs hpc hctx cov cmp htgt hr.
  destruct (case_down_predicate_context_typed wfΣ (u' := u') (p := p) hd hv wfΓ cu hargs hpc) as [wfU hrel].
  cbn zeta in wfU, hrel.
  assert (efn : firstn mdecl.(ind_npars) args = p.(pparams)).
  { subst args. apply firstn_app_exact. destruct wp as [e _]. now rewrite e. }
  assert (ectx : case_predicate_context ci.(ci_ind) mdecl idecl (case_down_predicate ci mdecl u u' args p)
                 = inst_case_predicate_context p).
  { rewrite (PCUICRenameTyp.case_predicate_context_eq (p := case_down_predicate ci mdecl u u' args p) hpc).
    unfold inst_case_predicate_context, case_down_predicate. cbn [pparams puinst pcontext].
    rewrite efn. reflexivity. }
  rewrite ectx efn in wfU, hrel.
  destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv htgt wfU hA) as [tT _].
  assert (hpl : #|p'.(pcontext)| = S #|idecl.(ind_indices)|).
  { rewrite -(All2_length hctx) (All2_length hpc) ind_predicate_context_length. reflexivity. }
  assert (er : preturn (case_down_predicate ci mdecl u u' args p')
     = subst [tUpI ci.(ci_ind) u u' (List.map (lift0 (S #|idecl.(ind_indices)|)) p.(pparams)
               ++ List.rev (List.map tRel (seq 1 #|idecl.(ind_indices)|))) (tRel 0)] 0 (lift 1 1 (preturn p'))).
  { unfold case_down_predicate. cbn [preturn]. rewrite hpl efn. reflexivity. }
  rewrite er.
  pose proof (PCUICRenameTyp.inst_case_context_alpha p.(pparams) u _ _ hpc) as alpha.
  rewrite inst_case_ind_predicate_context in alpha.
  destruct (eq_context_upto_names_cons_r alpha) as (D & Δ0 & eD & hD & _).
  unfold inst_case_predicate_context in *. fold u in eD. rewrite eD in wfU, hrel, tT, hr |- *.
  destruct D as [na [b|] X sX]; [exfalso; depelim hD|].
  exact (upI_rel0_collapse (Δ := Γ ,,, Δ0) (na := na) (sX := sX) (X := X) hd hv hvar cu' cov cmp hrel tT hr).
Qed.

(** Variables of an assumption context, as a substitution into a lifted
    copy of that context. *)
Lemma subst_rels_lift_shift (a m : nat) (t : term) :
  subst (List.map tRel (seq a m)) 0 (lift (Nat.add m a) m t) = lift0 a t.
Proof.
  rewrite -{2}(PCUICErasureSimulation.subst_rels_lift_id t m 0).
  rewrite distr_lift_subst. rewrite List.length_map length_seq Nat.add_0_r.
  rewrite simpl_lift; [lia|lia|].
  rewrite List.map_map. cbn [lift]. rewrite (Nat.add_comm a m). f_equal.
  transitivity (List.map (fun x => tRel (Nat.add a x)) (seq 0 m)); [|apply map_ext; intros x; reflexivity].
  assert (H : forall b, List.map tRel (seq (Nat.add a b) m) = List.map (fun x => tRel (Nat.add a x)) (seq b m)).
  { clear. induction m as [|m ih]; intros b; cbn [seq List.map]; [reflexivity|].
    f_equal. rewrite -(ih (S b)). replace (Nat.add a (S b)) with (S (Nat.add a b)) by lia. reflexivity. }
  rewrite -(H 0) Nat.add_0_r. reflexivity.
Qed.

Lemma assumption_nth {Φ : context} {j d} :
  assumption_context Φ -> nth_error Φ j = Some d -> decl_body d = None.
Proof.
  intros h; induction h in j |- *; destruct j; cbn; try discriminate; intros e;
    [injection e as <-; reflexivity|eauto].
Qed.

Lemma subslet_rels_gen {Γ Φ} :
  wf_local Σ (Γ ,,, Φ) -> assumption_context Φ ->
  forall j, j <= #|Φ| ->
  subslet Σ (Γ ,,, Φ) (List.map tRel (seq j (#|Φ| - j))) (lift_context #|Φ| 0 (skipn j Φ)).
Proof.
  intros wf ha j. remember (#|Φ| - j) as m eqn:em. revert j em.
  induction m as [|m ih]; intros j em hj.
  - assert (j = #|Φ|) by lia. subst j. rewrite skipn_all. cbn. constructor.
  - destruct (nth_error Φ j) as [d|] eqn:hn; [|apply nth_error_None in hn; lia].
    pose proof (skipn_nth_error Φ j) as es. rewrite hn in es.
    pose proof (assumption_nth ha hn) as eb.
    assert (hn' : nth_error (Γ ,,, Φ) j = Some d).
    { unfold app_context. rewrite nth_error_app_lt; [lia|exact hn]. }
    pose proof (type_Rel Σ (Γ ,,, Φ) j d wf hn') as tr.
    rewrite es lift_context_snoc0.
    assert (el : #|skipn (S j) Φ| = m) by (rewrite length_skipn; lia).
    rewrite el Nat.add_0_r.
    destruct d as [na b T sT]. cbn in eb. subst b.
    refine (cons_let_ass Σ (Γ ,,, Φ) _ _ na _ (tRel j) (lift #|Φ| m T) (ih (S j) ltac:(lia) ltac:(lia)) _).
    replace #|Φ| with (m + S j)%nat by lia.
    rewrite subst_rels_lift_shift. exact tr.
Qed.

Lemma conv_subslet_pointwise {Γ s Δ} :
  subslet Σ Γ s Δ -> assumption_context Δ -> wf_local Σ (Γ ,,, Δ) ->
  forall s', All2 (fun a a' => forall A, Σ ;;; Γ |- a : A -> convSpec0 typing Σ Γ a a' A) s s' ->
  PCUICSubstCongr.conv_subslet (Σ := Σ) Γ s s' Δ.
Proof.
  induction 1 as [|Δ s0 na sT t T h ih hty|Δ s0 na sT t T h ih hty]; intros ha wf s' h2.
  - depelim h2. constructor.
  - depelim h2. depelim wf. destruct l as [_ [s1 [hs _]]]. cbn in hs.
    assert (ha' : assumption_context Δ) by (depelim ha; assumption).
    pose proof (ih ha' wf _ h2) as cs.
    pose proof (PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) (typing_wf_local hty) cs hs) as cT.
    cbn [subst] in cT.
    pose proof (c _ hty) as c0.
    pose proof (conv_typing wfΣ _ _ _ _ c0).2 as hy.
    pose proof (type_Conv _ _ _ _ _ _ hy (conv_typing wfΣ _ _ _ _ cT).2 cT) as hy'.
    exact (PCUICSubstCongr.conv_subslet_ass Γ Δ s0 l' na sT T t y cs hty hy' c0).
  - exfalso. depelim ha.
Qed.

(** The identity substitution of a branch context against pointwise
    convertible terms: the substituted lifted body is convertible to the
    body. *)
Lemma rels_subst_collapse {Γ Φ : context} {cs : list term} {b ty} :
  wf_local Σ (Γ ,,, Φ) -> assumption_context Φ ->
  All2 (fun a a' => forall A, Σ ;;; Γ ,,, Φ |- a : A -> convSpec0 typing Σ (Γ ,,, Φ) a a' A)
    (List.map tRel (seq 0 #|Φ|)) cs ->
  Σ ;;; Γ ,,, Φ |- b : ty ->
  convSpec0 typing Σ (Γ ,,, Φ) b (subst cs 0 (lift #|Φ| #|Φ| b)) ty.
Proof.
  intros wf ha h2 hb.
  pose proof (subslet_rels_gen wf ha 0 ltac:(lia)) as hs.
  rewrite Nat.sub_0_r skipn_0 in hs.
  assert (wf2 : wf_local Σ (Γ ,,, Φ ,,, lift_context #|Φ| 0 Φ)).
  { exact (weakening_wf_local (wfΣ := wfΣ) wf wf). }
  assert (ha2 : assumption_context (lift_context #|Φ| 0 Φ)).
  { exact (PCUICConstructorObserver.observer_assumption_context_lift _ _ _ ha). }
  pose proof (conv_subslet_pointwise hs ha2 wf2 _ h2) as cs0.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ) (Γ'' := Φ) wf hb) as tw.
  pose proof (PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) wf cs0 tw) as cc.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id b #|Φ| 0) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id ty #|Φ| 0) as e2.
  rewrite Nat.add_0_r in e1, e2. rewrite e1 e2 in cc.
  exact cc.
Qed.

(** Instances that agree by variance (irrelevant positions ignored) are
    related by the coercion order in both directions. *)
Lemma cmp_var_cov {v u u'} :
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  cmp_universe_instance_cov Σ v u u' × cmp_universe_instance_cov Σ v u' u.
Proof.
  intros h. split; induction h as [|x y z v0 u0 u0' hx h ih]; constructor; try assumption;
    destruct x; cbn in *; try exact I;
    first [exact hx | symmetry; exact hx | apply eq_universe_leq_universe; exact hx
          | apply eq_universe_leq_universe; symmetry; exact hx].
Qed.

(** One coerced field collapses onto the field, at every type of the field. *)
Lemma cov_coerce_collapse {Γ i mdecl idecl v u u' pars k ty x T A} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  (forall l, ea ty = tSort l -> leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort u l)) ->
  Σ ;;; Γ |- cov_coerce i mdecl u u' pars k ty x : T ->
  Σ ;;; Γ |- x : A ->
  convSpec0 typing Σ Γ x (cov_coerce i mdecl u u' pars k ty x) A.
Proof.
  intros hd hv hvar cmp hl hT hA. unfold cov_coerce in *.
  assert (own : Σ ;;; Γ |- tUpI i u u' pars x : T -> convSpec0 typing Σ Γ x (tUpI i u u' pars x) A).
  { intros hU. pose proof (upI_refl_typed wfΣ hNorm hInj hComp hd hvar cmp hU) as hx.
    eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact hA].
    apply conv_Sym. exact (conv_upI_refl typing Σ Γ _ _ _ _ _ mdecl idecl T v hd hv cmp hU hx). }
  destruct (ea ty) eqn:E;
    try (destruct (own_occurrence i mdecl k _); [exact (own hT)|exact (conv_Refl typing Σ _ _ _ hA)]).
  destruct (PCUICConversionBoundary.inversion_tUp hT) as [hx [wfs le]].
  eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact hA].
  apply conv_Sym. apply conv_up_refl; [exact hx|exact wfs|].
  apply leq_sort_antisym; [exact le|exact (hl _ eq_refl)].
Qed.

(** The header move with the return types compared in the LEFT predicate
    context; the branches are still compared with the pushed branches. *)
Lemma header_move_up_ret {Γ ci p p' c brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in
  let u' := p'.(puinst) in
  let args := p.(pparams) ++ p.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  let brsd := case_down_branches ci mdecl idecl u u' args brs' in
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brsd typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' u u' args cmp htgt es brsd hctx hret hbrs.
  destruct (cmp_var_cov cmp) as [cov _].
  refine (header_move_up_core hd hv hvar hM hM' cov cmp htgt es hctx _ hbrs).
  pose proof (typing_wf_local hM) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps]. subst idx.
  destruct (conv_typing wfΣ _ _ _ _ hret) as [h1 h2].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local h1))|exact hret|].
  exact (ret_collapse hd hv hvar wfΓ wpred cup hinst hpc hctx cov cmp htgt h2).
Qed.

Lemma mapi_rec_pointwise {A B} (R : A -> B -> Type) (P : B -> Type) (f : nat -> A -> B) :
  forall l n, (forall k x, P (f k x) -> R x (f k x)) -> All P (mapi_rec f l n) -> All2 R l (mapi_rec f l n).
Proof.
  induction l as [|a l ih]; intros n hf h; cbn in *; [constructor|].
  depelim h. constructor; [apply hf; assumption|apply ih; assumption].
Qed.

Lemma alpha_assumption_context {Φ Ψ : context} :
  eq_context_upto_names Φ Ψ -> assumption_context Ψ -> assumption_context Φ.
Proof.
  induction 1; intro h; [constructor|].
  destruct r; depelim h. constructor. apply IHX. assumption.
Qed.

(** The coerced field variables of a branch are typed in the branch context
    of the source instance. *)
Lemma coerced_fields_typed {Γ ci k mdecl idecl cdecl v u u' args bctx s} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  cmp_universe_instance_cov Σ v u u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_context_upto_names bctx (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  let pars := firstn mdecl.(ind_npars) args in
  let q := #|cdecl.(cstr_args)| in
  let Φ := inst_case_context pars u bctx in
  wf_local Σ (Γ ,,, Φ) × assumption_context Φ × (#|Φ| = q) ×
  All (fun a => ∑ T, Σ ;;; Γ ,,, Φ |- a : T)
    (ctor_up_fields ci.(ci_ind) mdecl cdecl u u' (List.map (lift0 q) pars) (List.rev (List.map tRel (seq 0 q)))).
Proof.
  intros hdc hv wfΓ cu cov hargs htgt alpha pars q Φ.
  pose proof hdc.p1 as hd.
  destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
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
  assert (hassA : assumption_context (cstr_args cdecl)) by (apply PCUICFieldRetyping.no_let_assumption_context; exact hca).
  assert (wfD : wf_local Σ (Γ ,,, Φ)).
  { refine (PCUICAlphaCase.wf_local_alpha_app (wfΣ := wfΣ) _
      (PCUICConstructorObserver.declared_observer_branch_context (wfΣ := wfΣ) wfΓ hdc cu hpars)).
    apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (hlD : #|Φ| = q).
  { subst Φ. rewrite /inst_case_context. len. rewrite (All2_length alpha). apply cstr_branch_context_length. }
  pose proof (PCUICConstructorObserver.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu hpars) as tC0.
  assert (aD : eq_context_upto_names (inst_case_context pars u (cstr_branch_context ci.(ci_ind) mdecl cdecl)) Φ).
  { apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context pars u (cstr_branch_context ci.(ci_ind) mdecl cdecl)) (Γ ,,, Φ))
    by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
  pose proof (PCUICProofSubstitution.typing_alpha_context aDD wfD tC0) as tC.
  clear tC0.
  change #|cstr_args cdecl| with q in tC.
  set (cidx := List.map (subst (List.rev pars) q) (List.map (expand_lets_k (ind_params mdecl)@[u] q) (cstr_indices cdecl)@[u])) in *.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tC) as [sN tN].
  destruct (PCUICAlphaAdmissible.inversion_tInd tN) as (md5 & id5 & _ & hd5 & _ & hiN).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e0 e1]. subst md5 id5.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv htgt wfD hiN) as [tT _].
  assert (hlpL : #|List.map (lift0 q) pars| = mdecl.(ind_npars)) by (rewrite List.length_map; exact hlp).
  assert (hlpars : #|List.map (lift0 q) pars| = #|mdecl.(ind_params)|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as h.
    rewrite context_assumptions_rev context_assumptions_app in h. rewrite length_app in h.
    pose proof (context_assumptions_length_bound (ind_params mdecl)).
    pose proof (context_assumptions_length_bound (ind_indices idecl)).
    rewrite hlpL hnp. lia. }
  pose proof tT as tT2.
  rewrite (ind_up_args_app u u' _ cidx hv hlpars) in tT2.
  assert (hup : #|ind_up_pars mdecl idecl u u' (List.map (lift0 q) pars)| = mdecl.(ind_npars)).
  { rewrite -hlpL. unfold ind_up_pars, ind_up_args. apply up_tel_length. }
  assert (ch : Chain Σ (Γ ,,, Φ) (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' (List.map (lift0 q) pars ++ cidx)))
     (tInd ci.(ci_ind) u' (ind_up_pars mdecl idecl u u' (List.map (lift0 q) pars) ++ cidx))).
  { rewrite (ind_up_args_app u u' _ cidx hv hlpars). apply chain_nil. }
  destruct (upI_ctor_to_match wfΣ hNorm hInj hComp hdc hv cu' cov hlpL hup tT tT2 ch tC)
    as [_ [_ [hC' _]]].
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hC') as (md4 & id4 & cd4 & _ & hdc4 & _ & hi').
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc4)) as [e2 [e3 e4]].
  subst md4 id4 cd4.
  assert (eext : to_extended_list (cstr_args cdecl) = List.rev (List.map tRel (seq 0 q))).
  { rewrite -(List.rev_involutive (to_extended_list (cstr_args cdecl))).
    rewrite (PCUICConstructorObserver.observer_variables_idsn _ hassA). apply rev_idsn_seq. }
  rewrite eext in hi'.
  split; [exact wfD|]. split.
  { refine (alpha_assumption_context (Ψ := inst_case_context pars u (cstr_branch_context ci.(ci_ind) mdecl cdecl)) _ _).
    - apply PCUICRenameTyp.inst_case_context_alpha. exact alpha.
    - apply PCUICFieldRetyping.no_let_assumption_context.
      rewrite /inst_case_context /cstr_branch_context. len. }
  split; [exact hlD|].
  exact (All_app (ctx_inst_typed hi')).2.
Qed.

(** A branch body is convertible, in the branch context of the source
    instance, to its pushed form: every coerced field variable collapses. *)
Lemma branch_collapse {Γ ci k mdecl idecl cdecl v u u' args bctx br' ty s} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_context_upto_names bctx (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|br'.(bcontext)| = #|bctx| ->
  let pars := firstn mdecl.(ind_npars) args in
  let Φ := inst_case_context pars u bctx in
  Σ ;;; Γ ,,, Φ |- br'.(bbody) : ty ->
  convSpec0 typing Σ (Γ ,,, Φ) br'.(bbody) (case_down_branch ci mdecl u u' pars cdecl br').(bbody) ty.
Proof.
  intros hdc hv hvar wfΓ cu cmp hargs htgt alpha hlen pars Φ hb.
  pose proof hdc.p1 as hd.
  destruct (cmp_var_cov cmp) as [cov cov'].
  destruct (coerced_fields_typed hdc hv wfΓ cu cov hargs htgt alpha) as [wfD [hass [hlD hall]]].
  fold pars in wfD, hass, hlD, hall. fold Φ in wfD, hass, hlD.
  assert (eq : #|br'.(bcontext)| = #|Φ|).
  { rewrite hlen hlD (All2_length alpha). apply cstr_branch_context_length. }
  cbn [bbody case_down_branch]. rewrite eq.
  refine (rels_subst_collapse wfD hass _ hb).
  rewrite hlD.
  set (q := #|cstr_args cdecl|) in *.
  rewrite -{1}(List.rev_involutive (List.map tRel (seq 0 q))).
  apply All2_rev. unfold ctor_up_fields, mapi in *.
  refine (mapi_rec_pointwise _ (fun a => ∑ T, Σ ;;; Γ ,,, Φ |- a : T) _ _ _ _ hall).
  intros j x [T hT] A hA.
  refine (cov_coerce_collapse hd hv hvar cmp _ hT hA).
  intros l hl. unfold ctor_field_type in hl.
  pose proof (ctor_fields_leq wfΣ hdc hv cov') as hleq.
  destruct (nth_error (List.rev (cstr_args cdecl)) j) as [d|] eqn:hn.
  - eapply All_nth_error in hleq; [|exact hn]. exact (hleq l hl).
  - cbn in hl. discriminate.
Qed.

Lemma All2i_nth_full {A B} (Q : nat -> A -> B -> Type) (full : list A) :
  forall l l' n, All2i Q n l l' ->
  (forall j x, nth_error l j = Some x -> nth_error full (Nat.add n j) = Some x) ->
  All2i (fun k a b => (nth_error full k = Some a) × Q k a b) n l l'.
Proof.
  induction 1; intro h; constructor.
  - split; [|assumption]. rewrite -(Nat.add_0_r n). apply (h 0). reflexivity.
  - apply IHX. intros j z hj. pose proof (h (S j) z hj) as h'. rewrite Nat.add_succ_r in h'. exact h'.
Qed.

Lemma All3_map2_right {A B D} (Q : nat -> A -> B -> Type) (R R' : B -> B -> D -> Type) (f : A -> B -> B) :
  forall ctors brs n, All2i Q n ctors brs ->
  forall brs' typs, All3 R brs brs' typs ->
  (forall k cd br br' ty, Q k cd br -> R br br' ty -> R' br (f cd br') ty) ->
  All3 R' brs (map2 f ctors brs') typs.
Proof.
  induction 1; intros brs' typs h3 hf; depelim h3; cbn; constructor.
  - eapply hf; eassumption.
  - apply IHX; assumption.
Qed.

(** O1, the header move, upward form: the two matches are compared in the
    contexts of the LEFT match. *)
Theorem header_move_up {Γ ci p p' c brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in
  let u' := p'.(puinst) in
  let args := p.(pparams) ++ p.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' u u' args cmp htgt es hctx hret hbrs.
  refine (header_move_up_ret hd hv hvar hM hM' cmp htgt es hctx hret _).
  pose proof (typing_wf_local hM) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps]. subst idx.
  destruct hb as [wfb hbt].
  assert (efn : firstn mdecl.(ind_npars) args = p.(pparams)).
  { subst args. apply firstn_app_exact. symmetry. exact (wf_predicate_length_pars wpred). }
  unfold case_down_branches. rewrite efn.
  pose proof (All2i_nth_full _ idecl.(ind_ctors) _ _ _ hbt (fun j x h => h)) as hbt2.
  refine (All3_map2_right _ _ _ _ _ _ _ hbt2 _ _ hbrs _).
  intros k cd br br' ty [hn [alpha _]] [hbc hbody].
  assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hn]).
  split; [exact hbc|].
  destruct (conv_typing wfΣ _ _ _ _ hbody) as [h1 h2].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local h1))|exact hbody|].
  pose proof (branch_collapse (br' := br') (ty := ty) hdc hv hvar wfΓ cup cmp hinst htgt alpha (eq_sym (All2_length hbc))) as h.
  cbv zeta in h. fold args in h. rewrite efn in h. exact (h h2).
Qed.

(** The header move through a third header.  When neither header coerces to
    the other (two irrelevant positions moving in opposite directions), both
    matches move up to a match [tCase ci p'' c brs''] at a common upper
    header.  Each move is stated in the contexts of its own source match, so
    the third match is a datum of the statement: building it from the two
    given matches is the telescope swap (note 188, O2). *)
Corollary header_move_via {Γ ci p p' p'' c brs brs' brs'' T mdecl idecl v s s' typs typs'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  Σ ;;; Γ |- tCase ci p'' c brs'' : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) p''.(puinst) ->
  cmp_universe_instance_variance (eq_universe Σ) v p'.(puinst) p''.(puinst) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p''.(puinst)
    (ind_up_args mdecl idecl p.(puinst) p''.(puinst) (p.(pparams) ++ p.(pindices))) : tSort s ->
  Σ ;;; Γ |- tInd ci.(ci_ind) p''.(puinst)
    (ind_up_args mdecl idecl p'.(puinst) p''.(puinst) (p'.(pparams) ++ p'.(pindices))) : tSort s' ->
  eq_sort Σ p.(psort) p''.(psort) ->
  eq_sort Σ p'.(psort) p''.(psort) ->
  eq_context_upto_names p.(pcontext) p''.(pcontext) ->
  eq_context_upto_names p'.(pcontext) p''.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p''.(preturn) (tSort p.(psort)) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p') p'.(preturn) p''.(preturn) (tSort p'.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs'' typs ->
  conv_branches (convSpec0 typing Σ) Γ p' brs' brs'' typs' ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' hM'' cmp cmp' htgt htgt' es es' hctx hctx' hret hret' hbrs hbrs'.
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))| |].
  - exact (header_move_up hd hv hvar hM hM'' cmp htgt es hctx hret hbrs).
  - apply conv_Sym.
    exact (header_move_up hd hv hvar hM' hM'' cmp' htgt' es' hctx' hret' hbrs').
Qed.


(** The block is not movable: the two headers agree, plain [conv_Case]. *)
Theorem header_move_eq {Γ ci p p' c brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_var ci.(ci_ind) mdecl idecl = None ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hvar hM hM' es hctx hret hbrs.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  assert (eidx : p.(pindices) = idx) by (destruct hside; assumption). subst idx.
  assert (eps : p.(psort) = ps) by (destruct hside; assumption).
  destruct (PCUICAlphaCase.inversion_tCase hM') as (md0 & id0 & idx' & ps' & hd0' & hpr' & hc' & hside' & hb' & hct').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0')) as [e0 e1]. subst md0 id0.
  assert (eidx : p'.(pindices) = idx') by (destruct hside'; assumption). subst idx'.
  assert (eps' : p'.(psort) = ps') by (destruct hside'; assumption).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s ts].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s' ts'].
  pose proof (typing_unique wfΣ _ _ _ _ hc hc') as ch.
  pose proof (type_Case _ _ _ _ _ _ _ _ _ _ hd hpr hc hside hb hct) as hM0.
  pose proof (typing_unique wfΣ _ _ _ _ hM hM0) as chT.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj ts ts' ch) as [heq|hirr].
  - destruct heq as (md1 & id1 & hd1 & cu & cu' & cmpu & cargs).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
    eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact hM].
    eapply conv_Case;
      [exact hd| |exact hpr|exact hside|exact hb|exact hct
      |exact hpr'|exact hside'|exact hb'| |exact (conv_Refl typing Σ _ _ _ hc)|exact hbrs
      |exact (chain_retype wfΣ chT hM')].
    + rewrite -eps -eps'. exact es.
    + unfold conv_predicate. repeat split.
      * exact cargs.
      * exact cmpu.
      * exact hctx.
      * rewrite -eps. exact hret.
  - destruct hirr as (md1 & id1 & v1 & hd1 & hv1 & _).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
    rewrite hvar in hv1. discriminate hv1.
Qed.

(** The two header moves with convertible scrutinees: the scrutinee of the
    left match is first replaced, by the congruence of the scrutinee. *)
Lemma case_scrutinee_swap {Γ ci p c c' brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p c' brs) T × (Σ ;;; Γ |- tCase ci p c' brs : T).
Proof.
  intros hM hc.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ hM hc) as cv.
  split; [exact cv|exact (conv_typing wfΣ _ _ _ _ cv).2].
Qed.

Theorem header_move_up_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  let u := p.(puinst) in
  let u' := p'.(puinst) in
  let args := p.(pparams) ++ p.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hv hvar hM hM' hc u u' args cmp htgt es hctx hret hbrs.
  destruct (case_scrutinee_swap hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move_up hd hv hvar hM1 hM' cmp htgt es hctx hret hbrs).
Qed.

Theorem header_move_eq_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_var ci.(ci_ind) mdecl idecl = None ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hvar hM hM' hc es hctx hret hbrs.
  destruct (case_scrutinee_swap hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move_eq hd hvar hM1 hM' es hctx hret hbrs).
Qed.

(** The coercion substitution of [case_down_predicate] transports a
    conversion from the predicate context of the upper header to the
    predicate context of the lower header. *)
Lemma case_down_return_conv {Γ ci p ps u u' args mdecl idecl v s0 r r'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) r r' (tSort ps) ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s0 ->
  let pd := case_down_predicate ci mdecl u u' args p in
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- tRel 0 : tInd ci.(ci_ind) u Aargs ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd)
    (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs))
    (tInd ci.(ci_ind) p.(puinst) (List.map (lift0 (S m)) p.(pparams) ++ Rs)) ->
  convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd)
    (subst [tUpI ci.(ci_ind) u u' Aargs (tRel 0)] 0 (lift 1 1 r))
    (subst [tUpI ci.(ci_ind) u u' Aargs (tRel 0)] 0 (lift 1 1 r')) (tSort ps).
Proof.
  intros hd hv wpred cup hpc wfP tret cu cu' cmp htgt pd m Rs Aargs wfU hrel ch.
  set (PiU := case_predicate_context ci.(ci_ind) mdecl idecl pd) in *.
  set (PiP := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpl : #|p.(pcontext)| = S m) by (rewrite (All2_length hpc) ind_predicate_context_length; reflexivity).
  assert (hlP : #|PiP| = S m).
  { subst PiP. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  assert (hlU : #|PiU| = S m).
  { subst PiU pd. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext case_down_predicate].
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv htgt wfU hA) as [tT _].
  set (N := tUpI ci.(ci_ind) u u' Aargs (tRel 0)).
  assert (tN : Σ ;;; Γ ,,, PiU |- N : tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs)).
  { exact (type_UpI _ _ _ _ _ _ _ mdecl idecl v _ hd hv cu cu' cmp hrel hA tT). }
  pose proof (chain_retype wfΣ ch tN) as tN'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tN') as [sX tX].
  destruct (PCUICAlphaAdmissible.inversion_tInd tX) as (md1 & id1 & _ & hd1 & _ & hX).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  set (p1 := rename_predicate (lift_renaming (S m) 0) p).
  assert (eP1 : case_predicate_context ci.(ci_ind) mdecl idecl p1 = lift_context (S m) 0 PiP).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry. exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (wf1 : wf_local Σ (Γ ,,, PiU ,,, case_predicate_context ci.(ci_ind) mdecl idecl p1)).
  { rewrite eP1 -hlU. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfU). }
  assert (epar : pparams p1 = List.map (lift0 (S m)) p.(pparams)).
  { subst p1. cbn. apply map_ext. intros x. now rewrite lift_rename. }
  rewrite -epar in hX tN'.
  pose proof (predicate_ctx_inst (ci := ci) (p := p1) (c := N) (indices := Rs) wfU hd
    (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred) cup wf1 hpc hX tN') as hci.
  pose proof (ctx_inst_subslet wf1 hci) as hsub.
  assert (es : ctx_inst_sub hci = N :: List.map tRel (seq 1 m)).
  { pose proof (ctx_inst_length hci) as hn. rewrite context_assumptions_rev in hn.
    assert (hlD : #|case_predicate_context ci.(ci_ind) mdecl idecl p1| = S m).
    { rewrite eP1. len. }
    assert (hlR : #|Rs ++ [N]| = S m).
    { subst Rs. rewrite length_app List.length_rev length_map length_seq. cbn. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p1)).
    { apply no_let_assumption_context. rewrite -hn hlR hlD. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD (eq_sym hlR))) as c1.
    rewrite (context_subst_fun (ctx_inst_context_subst hci) c1).
    subst Rs. rewrite List.rev_app_distr List.rev_involutive. reflexivity. }
  rewrite es in hsub.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := PiP) (Γ'' := PiU) wfU
    (wf_local_closed_context wfP) tret) as tw.
  rewrite hlU hlP -eP1 in tw. cbn [lift] in tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wf1 tw) as ts.
  cbn [subst subst_context fold_context_k List.rev List.length] in ts.
  rewrite -!(PCUICCovariantCasePush.subst_rels_lift_id N m).
  exact ts.
Qed.

(** The coercion substitution of [case_down_branch] transports a conversion
    from a branch context of the upper header to the branch context of the
    lower header. *)
Lemma case_down_branch_conv {Γ ci k mdecl idecl cdecl u u' pars p br b b' ty} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  let q := #|cdecl.(cstr_args)| in
  let Φ := inst_case_context pars u br.(bcontext) in
  let cfs := ctor_up_fields ci.(ci_ind) mdecl cdecl u u' (List.map (lift0 q) pars) (List.rev (List.map tRel (seq 0 q))) in
  wf_local Σ (Γ ,,, Φ) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  ctx_inst (typing Σ) (Γ ,,, Φ) (List.map (lift0 q) p.(pparams) ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) b b' ty ->
  convSpec0 typing Σ (Γ ,,, Φ) (subst0 (List.rev cfs) (lift q q b)) (subst0 (List.rev cfs) (lift q q b'))
    (subst0 (List.rev cfs) (lift q q ty)).
Proof.
  intros hdc alpha hlp q Φ cfs wfD wfB hi' cv.
  pose proof hdc.p1 as hd.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  assert (hlD : #|Φ| = q) by (subst Φ; rewrite /inst_case_context; len).
  set (pL := map_predicate_k id (lift q) 0 p).
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)).
  { subst pL. cbn [pparams map_predicate_k]. rewrite List.length_map. exact (eq_trans hlp hnp). }
  assert (eΔ : inst_case_branch_context pL br = lift_context q 0 (inst_case_branch_context p br)).
  { unfold inst_case_branch_context. subst pL. cbn [pparams puinst map_predicate_k]. symmetry.
    apply PCUICConstructorObserver.observer_lift_inst_case_context.
    rewrite hlp (PCUICClosedConv.closedn_ctx_alpha alpha).
    exact (PCUICClosedTyp.closed_cstr_branch_context_npars hdc). }
  assert (hlB : #|inst_case_branch_context p br| = q) by (rewrite inst_case_branch_context_length; exact eqb).
  assert (wfBL : wf_local Σ (Γ ,,, Φ ,,, case_branch_context ci.(ci_ind) mdecl pL (forget_types br.(bcontext)) cdecl)).
  { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) eΔ -hlD. exact (weakening_wf_local (wfΣ := wfΣ) wfB wfD). }
  assert (hlcfs : #|cfs| = q).
  { subst cfs. unfold ctor_up_fields. rewrite mapi_length List.length_rev List.length_map length_seq. reflexivity. }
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
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := inst_case_branch_context p br) (Γ'' := Φ) wfD
    (wf_local_closed_context wfB) cv) as tw.
  rewrite hlD hlB -eΔ -(PCUICRenameTyp.case_branch_context_eq (ci := ci) (mdecl := mdecl) (cdecl := cdecl) alpha) in tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wfBL tw) as ts.
  cbn [subst_context fold_context_k List.rev List.length app_context] in ts.
  rewrite hsb in ts. exact ts.
Qed.

Lemma conv_alpha_context {Γ Δ t t' A} :
  eq_context_upto_names Γ Δ -> wf_local Σ Δ -> wf_local Σ Γ ->
  convSpec0 typing Σ Γ t t' A -> convSpec0 typing Σ Δ t t' A.
Proof.
  intros he hw hcl h.
  pose proof (PCUICInstTyp.convSpec0_inst (wfΣ := wfΣ) hw (PCUICProofSubstitution.well_subst_alpha_identity he hw) (wf_local_closed_context hcl) h) as h'.
  now rewrite !subst_ids in h'.
Qed.

Lemma lift_ind_up_args_n {mdecl idecl u u' args i} n :
  declared_inductive Σ i mdecl idecl ->
  List.map (lift0 n) (ind_up_args mdecl idecl u u' args)
  = ind_up_args mdecl idecl u u' (List.map (lift0 n) args).
Proof.
  intros hd. induction n as [|n ih].
  - rewrite !(map_ext (lift0 0) id); [intros; apply lift0_id| intros; apply lift0_id|].
    now rewrite !map_id.
  - rewrite !(map_ext (lift0 (S n)) (fun x => lift0 1 (lift0 n x))).
    1,2: intros x; rewrite simpl_lift; [lia|lia|reflexivity].
    rewrite -!(List.map_map (lift0 n) (lift0 1)) ih.
    eapply lift_ind_up_args; eassumption.
Qed.

(** The coerced field variables of a branch instantiate the constructor of
    any header the coerced node is chained to. *)
Lemma coerced_fields_inst {Γ ci k mdecl idecl cdecl v u u' args bctx s pu pps idx' s2} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  cmp_universe_instance_cov Σ v u u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s ->
  eq_context_upto_names bctx (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|pps| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd ci.(ci_ind) pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args)) (tInd ci.(ci_ind) pu (pps ++ idx')) ->
  let pars := firstn mdecl.(ind_npars) args in
  let q := #|cdecl.(cstr_args)| in
  let Φ := inst_case_context pars u bctx in
  ctx_inst (typing Σ) (Γ ,,, Φ)
    (List.map (lift0 q) pps ++ ctor_up_fields ci.(ci_ind) mdecl cdecl u u' (List.map (lift0 q) pars) (List.rev (List.map tRel (seq 0 q))))
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl pu)).
Proof.
  intros hdc hv wfΓ cu cov hargs htgt alpha hlpp tR ch pars q Φ.
  pose proof hdc.p1 as hd.
  destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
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
  assert (hassA : assumption_context (cstr_args cdecl)) by (apply PCUICFieldRetyping.no_let_assumption_context; exact hca).
  assert (wfD : wf_local Σ (Γ ,,, Φ)).
  { refine (PCUICAlphaCase.wf_local_alpha_app (wfΣ := wfΣ) _
      (PCUICConstructorObserver.declared_observer_branch_context (wfΣ := wfΣ) wfΓ hdc cu hpars)).
    apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (hlD : #|Φ| = q).
  { subst Φ. rewrite /inst_case_context. len. rewrite (All2_length alpha). apply cstr_branch_context_length. }
  pose proof (PCUICConstructorObserver.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu hpars) as tC0.
  assert (aD : eq_context_upto_names (inst_case_context pars u (cstr_branch_context ci.(ci_ind) mdecl cdecl)) Φ).
  { apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context pars u (cstr_branch_context ci.(ci_ind) mdecl cdecl)) (Γ ,,, Φ))
    by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
  pose proof (PCUICProofSubstitution.typing_alpha_context aDD wfD tC0) as tC.
  clear tC0.
  change #|cstr_args cdecl| with q in tC.
  assert (hlpL : #|List.map (lift0 q) pars| = mdecl.(ind_npars)) by (rewrite List.length_map; exact hlp).
  assert (hlppL : #|List.map (lift0 q) pps| = mdecl.(ind_npars)) by (rewrite List.length_map; exact hlpp).
  assert (eargs : List.map (lift0 q) args = List.map (lift0 q) pars ++ List.map (lift0 q) (skipn mdecl.(ind_npars) args)).
  { rewrite -List.map_app. f_equal. symmetry. apply firstn_skipn. }
  pose proof (weakening Σ Γ Φ _ _ wfΣ wfD htgt) as tLw.
  rewrite hlD in tLw. cbn [lift] in tLw. rewrite (lift_ind_up_args_n q hd) eargs in tLw.
  pose proof (weakening Σ Γ Φ _ _ wfΣ wfD tR) as tRw.
  rewrite hlD in tRw. cbn [lift] in tRw. rewrite List.map_app in tRw.
  pose proof (PCUICNormalSound.chain_weakening_0 wfΣ (Γ' := Φ) wfD ch) as chw.
  rewrite hlD in chw. cbn [lift] in chw. rewrite (lift_ind_up_args_n q hd) eargs List.map_app in chw.
  destruct (upI_ctor_to_match wfΣ hNorm hInj hComp hdc hv cu' cov hlpL hlppL tLw tRw chw tC)
    as [_ [_ [hC' _]]].
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hC') as (md4 & id4 & cd4 & _ & hdc4 & _ & hi').
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc4)) as [e2 [e3 e4]].
  subst md4 id4 cd4.
  assert (eext : to_extended_list (cstr_args cdecl) = List.rev (List.map tRel (seq 0 q))).
  { rewrite -(List.rev_involutive (to_extended_list (cstr_args cdecl))).
    rewrite (PCUICConstructorObserver.observer_variables_idsn _ hassA). apply rev_idsn_seq. }
  rewrite eext in hi'. exact hi'.
Qed.

Lemma header_down_ret {Γ ci p p' c brs brs' T mdecl idecl v s} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in let u' := p'.(puinst) in
  let args' := p'.(pparams) ++ p'.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u (ind_up_args mdecl idecl u' u args') : tSort s ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p') p'.(preturn)
    (case_down_predicate ci mdecl u' u args' p).(preturn) (tSort p'.(psort)).
Proof.
  intros hd hv hvar hM hM' u u' args' cmp htgt hctx hret.
  pose proof (typing_wf_local hM) as wfΓ.
  pose proof (cmp_variance_sym _ _ _ cmp) as cmp'.
  destruct (cmp_var_cov cmp') as [cov' _].
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps]. subst idx.
  clear hd0.
  destruct (PCUICAlphaCase.inversion_tCase hM') as (md0 & id0 & idx & ps' & hd0 & hpr' & hc' & hside' & hb' & hct').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hidx' hps']. subst idx.
  fold u in cup, hc, hinst. fold u' in cup', hc', hinst'. fold args' in hinst', hc'.
  (* first leg: the return of p' against its own coerced form *)
  rewrite (PCUICRenameTyp.case_predicate_context_eq hpc') in hpr'.
  pose proof (ret_collapse (p := p') (p' := p') (Ty := tSort ps') hd hv hvar wfΓ wpred' cup' hinst' hpc'
    (PCUICAlphaCase.eq_context_upto_names_refl _) cov' cmp' htgt hpr') as leg1.
  cbv zeta in leg1. fold u' args' in leg1.
  assert (eps : tSort ps' = tSort p'.(psort)) by (f_equal; congruence).
  rewrite eps in leg1.
  destruct (conv_typing wfΣ _ _ _ _ leg1) as [_ tmid].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local tmid))|exact leg1|].
  refine (PCUICNormalSound.conversion_retype wfΣ _ tmid).
  (* second leg: the given conversion under the coercion substitution *)
  destruct (case_down_predicate_context_typed wfΣ (u' := u) (p := p) hd hv wfΓ cup' hinst' hpc) as [wfU hrelU].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrelU) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s2 tR].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s3 tL].
  pose proof (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp' tL htgt) as ch1.
  pose proof (typing_unique wfΣ _ _ _ _ hc' hc) as ch2.
  pose proof (chain_trans (PCUICConversionChain.chain_sym ch1) ch2) as ch0.
  assert (hlen : #|case_predicate_context ci.(ci_ind) mdecl idecl (case_down_predicate ci mdecl u' u args' p)| = S #|idecl.(ind_indices)|).
  { unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext case_down_predicate].
    rewrite map2_length; len; rewrite ?(All2_length hpc) ?ind_predicate_context_length //. }
  pose proof (case_down_chain wfΣ hNorm hInj hComp hd hv cup' (wf_predicate_length_pars wpred) htgt tR ch0 hlen wfU hA) as chU.
  cbv zeta in chU.
  rewrite -(PCUICRenameTyp.case_predicate_context_eq hpc) in hret.
  assert (eps2 : tSort p.(psort) = tSort ps) by (f_equal; congruence).
  rewrite eps2 in hret.
  pose proof (case_down_return_conv hd hv wpred cup hpc wfP (conv_Sym _ _ _ _ _ _ hret) cup' cup cov' htgt wfU hrelU chU) as leg2.
  cbv zeta in leg2.
  assert (hpl : forall q : predicate term, eq_context_upto_names q.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
     #|q.(pcontext)| = S #|idecl.(ind_indices)|).
  { intros q hq. rewrite (All2_length hq) ind_predicate_context_length. reflexivity. }
  unfold case_down_predicate at 1 2. cbn [preturn]. rewrite (hpl _ hpc) (hpl _ hpc').
  refine (conv_alpha_context _ _ _ leg2).
  - apply All2_app; [|apply PCUICAlphaCase.eq_context_upto_names_refl].
    rewrite (PCUICRenameTyp.case_predicate_context_eq (p := case_down_predicate ci mdecl u' u args' p) hpc).
    unfold inst_case_predicate_context, case_down_predicate. cbn [pparams puinst pcontext].
    replace (firstn (ind_npars mdecl) args') with p'.(pparams).
    2:{ subst args'. symmetry. apply firstn_app_exact. symmetry. exact (wf_predicate_length_pars wpred'). }
    apply PCUICRenameTyp.inst_case_context_alpha. exact hctx.
  - exact (typing_wf_local tmid).
  - exact wfU.
Qed.

Lemma All3_map2_swap {A B C C'} (Q Q' : nat -> A -> B -> Type) (R : B -> B -> C -> Type)
    (R' : B -> B -> C' -> Type) (f : A -> B -> B) ctors brs n :
  All2i Q n ctors brs -> forall brs', All2i Q' n ctors brs' -> forall typs, All3 R brs brs' typs ->
  (forall k cd br br' ty, Q k cd br -> Q' k cd br' -> R br br' ty -> ∑ ty', R' br' (f cd br) ty') ->
  ∑ typs', All3 R' brs' (map2 f ctors brs) typs'.
Proof.
  intros h. induction h as [|n a b l l' hq h ih]; intros brs' h' typs h3 hstep; depelim h'; depelim h3.
  - exists []. constructor.
  - destruct (ih _ h' _ h3 hstep) as [tl htl].
    edestruct hstep as [ty' hty']; [eassumption..|].
    exists (ty' :: tl). cbn. constructor; assumption.
Qed.

Lemma header_down_brs {Γ ci p p' c brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in let u' := p'.(puinst) in
  let args' := p'.(pparams) ++ p'.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u (ind_up_args mdecl idecl u' u args') : tSort s ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  ∑ typs', conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p' brs'
    (case_down_branches ci mdecl idecl u' u args' brs) typs'.
Proof.
  intros hd hv hvar hM hM' u u' args' cmp htgt hbrs.
  pose proof (typing_wf_local hM) as wfΓ.
  pose proof (cmp_variance_sym _ _ _ cmp) as cmp'.
  destruct (cmp_var_cov cmp') as [cov' _].
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps]. subst idx.
  clear hd0.
  destruct (PCUICAlphaCase.inversion_tCase hM') as (md0 & id0 & idx & ps' & hd0 & hpr' & hc' & hside' & hb' & hct').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct hside' as [enp' wpred' cup' wfP' hpc' hal' hrel' hinst' hcof' hneta' hidx' hps']. subst idx.
  fold u in cup, hc, hinst. fold u' in cup', hc', hinst'. fold args' in hinst', hc'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s2 tR].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s3 tL].
  pose proof (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp' tL htgt) as ch1.
  pose proof (typing_unique wfΣ _ _ _ _ hc' hc) as ch2.
  pose proof (chain_trans (PCUICConversionChain.chain_sym ch1) ch2) as ch0.
  destruct hb as [wfb hbt]. destruct hb' as [wfb' hbt'].
  assert (efn' : firstn mdecl.(ind_npars) args' = p'.(pparams)).
  { subst args'. apply firstn_app_exact. symmetry. exact (wf_predicate_length_pars wpred'). }
  unfold case_down_branches. rewrite efn'.
  pose proof (All2i_nth_full _ idecl.(ind_ctors) _ _ _ hbt (fun j x h => h)) as hbt2.
  refine (All3_map2_swap _ _ _ _ _ _ _ _ hbt2 _ hbt' _ hbrs _).
  intros k cd br br' ty [hn [alpha _]] [alpha' hbr'] [hbc hbody].
  cbv zeta in hbr'. destruct hbr' as [_ [tb' _]].
  rewrite case_branch_type_fst in tb'.
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha') in tb'.
  assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hn]).
  eexists. split; [cbn; now symmetry|].
  unfold inst_case_branch_context in tb' |- *.
  match type of tb' with _ ;;; _ |- _ : ?X =>
    pose proof (branch_collapse (br' := br') (ty := X) hdc hv hvar wfΓ cup' cmp' hinst' htgt alpha' eq_refl) as leg1 end.
  cbv zeta in leg1. rewrite efn' in leg1. specialize (leg1 tb').
  destruct (conv_typing wfΣ _ _ _ _ leg1) as [_ tmid].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local tmid))|exact leg1|].
  refine (PCUICNormalSound.conversion_retype wfΣ _ tmid).
  destruct (coerced_fields_typed hdc hv wfΓ cup' cov' hinst' htgt alpha) as [wfD _].
  cbv zeta in wfD. rewrite efn' in wfD.
  pose proof (coerced_fields_inst hdc hv wfΓ cup' cov' hinst' htgt alpha (wf_predicate_length_pars wpred) tR ch0) as hi.
  cbv zeta in hi. rewrite efn' in hi.
  destruct (conv_typing wfΣ _ _ _ _ hbody) as [tb _].
  pose proof (case_down_branch_conv (p := p) (br := br) (pars := p'.(pparams)) (u := u') (u' := u)
    hdc alpha (wf_predicate_length_pars wpred) wfD (typing_wf_local tb) hi (conv_Sym _ _ _ _ _ _ hbody)) as leg2.
  cbv zeta in leg2.
  assert (hq : forall b : branch term, eq_context_upto_names b.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cd) ->
    #|b.(bcontext)| = #|cstr_args cd|).
  { intros b hb. rewrite (All2_length hb). apply cstr_branch_context_length. }
  unfold case_down_branch. cbn [bbody]. rewrite (hq _ alpha) (hq _ alpha').
  refine (conv_alpha_context _ (typing_wf_local tmid) wfD leg2).
  apply All2_app; [|apply PCUICAlphaCase.eq_context_upto_names_refl].
  apply PCUICRenameTyp.inst_case_context_alpha. exact hbc.
Qed.

(** The downward header move: the left match is at the upper header, the
    right one at a header whose upward image is the left one's. *)
Theorem header_move_down {Γ ci p p' c brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  let u := p.(puinst) in let u' := p'.(puinst) in
  let args' := p'.(pparams) ++ p'.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u (ind_up_args mdecl idecl u' u args') : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' u u' args' cmp htgt es hctx hret hbrs.
  destruct (header_down_brs hd hv hvar hM hM' cmp htgt hbrs) as [typs' hb'].
  pose proof (header_down_ret hd hv hvar hM hM' cmp htgt hctx hret) as hr'.
  pose proof (cmp_variance_sym _ _ _ cmp) as cmp'.
  destruct (cmp_var_cov cmp') as [cov' _].
  apply conv_Sym.
  refine (header_move_up_core hd hv hvar hM' hM cov' cmp' htgt _ _ hr' hb').
  - now symmetry.
  - now symmetry.
Qed.

(** The downward move with convertible scrutinees. *)
Theorem header_move_down_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl v s typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  let u := p.(puinst) in
  let u' := p'.(puinst) in
  let args' := p'.(pparams) ++ p'.(pindices) in
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u (ind_up_args mdecl idecl u' u args') : tSort s ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hv hvar hM hM' hc u u' args' cmp htgt es hctx hret hbrs.
  destruct (case_scrutinee_swap hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move_down hd hv hvar hM1 hM' cmp htgt es hctx hret hbrs).
Qed.

End HeaderMove.
End AbstractPositivity.
