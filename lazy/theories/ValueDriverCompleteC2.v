(* Distributed under the terms of the MIT license. *)
(** * WP-V5, part C2: completeness of the case frames

    Two case frames with stored indices ([vcase_frame]), paired by
    [fagree] ([dna_case]'s predicate and branches): none of the
    comparisons rejects ([vcase_parts_sound] read as completeness, with
    [template_lv_case_branches_at_agree]'s branch walk on values), and the
    walk continues at the case's type as [lv_case_frames_step]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality
  PCUICSubslet PCUICCases PCUICCaseInstantiation PCUICSigmaCalculus PCUICClosed PCUICAnnotatedSpine
  PCUICProjectionConversion PCUICIrrelevantIota PCUICIrrelevantFields PCUICBranchInstantiation
  PCUICAnnotatedSmash.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete
  PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv
  PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  PCUICConstructorType TemplateCaseTyping PCUICCaseParameters TemplateCaseCompleteness
  PCUICSafeConversionView TemplateSyntaxEquality TemplateElaborationCompleteness
  TemplateProjectionCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel
  TemplateCaseCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionAgreements.TemplateConversionRecordTelescope
  TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionAgreements.TemplateConversionCaseSimulation
  TemplateConversionAgreementsFuel.TemplateConversionCaseSimulation PCUICConstructorType
  TemplateCaseTyping PCUICCaseParameters TemplateCaseCompleteness TemplateCaseCompletenessFuel
  TemplateConversionAgreements.TemplateConversionCaseTelescope
  TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  TemplateConversionAgreements.TemplateConversionGlobalPositive
  TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  TemplateConversionAgreements.TemplateConversionCasePositive
  TemplateConversionAgreementsFuel.TemplateConversionCasePositive
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement PCUICSafeConversionView
  TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness TemplateElaborationCompleteness
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionCoherence TemplateProjectionCompleteness.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch.
From MetaRocq.LazyLegacy Require TemplateAnnotationSearchFuel.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundB ValueDriverSoundC
  ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF ValueDriverVerdict ValueDriverCompleteA
  ValueDriverCompleteA2 ValueDriverCompleteB ValueDriverCompleteC.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteC2 (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module C := ValueDriverCompleteC L G.
Module B := C.B.
Module V := C.V.
Import V.D.
Module SB := V.B.
Module SC := V.C.
Module SD := V.SD.
Module SE := V.SE.
Module SF := V.SF.

Section Cases.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation case_of := (@L.case_of cf _ Σ declarations P).
Local Abbreviation vwalk := (@vwalk cf _ Σ declarations P).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation conv := (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A).

(** ** The branches *)
Lemma vbranches_complete n
  (terms : @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n))
  {Γ Γv ci p p' c0 c0' brs brs' T U mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2 typs0}
  (ok : vctx_ok P Γv Γ)
  (left : typing Σ Γ (tCase ci p c0 brs) T) (right : typing Σ Γ (tCase ci p' c0' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))))
  (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort)))
  (related : cumul_branches conv Γ p brs brs' typs0)
  (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) idecl = Some rawid)
  (hpa : assumption_context mdecl.(ind_params)) (hia : assumption_context idecl.(ind_indices))
  (haa : forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors) = true)
  (hcase1 : case_of Γ ci p brs mdecl idecl pars inv pred bvs1)
  (hcase2 : case_of Γ ci p' brs' mdecl idecl pars' inv' pred' bvs2)
  (lifted : @SE.case_lifts cf _ Σ declarations P Γ ci p pars inv pred bvs1) answer
  (computed : vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
    rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2 = Some answer) :
  answer = true.
Proof.
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
  destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
  destruct (case_branches_judgements (sq branches')) as [judges'].
  pose proof (relevant := template_case_branch_relevance side).
  pose proof (ctors := template_translated_inductive_constructors _ _ _ _ _ _ body).
  rw ctors in haa computed.
  pose proof hcase1 as hc1. destruct hc1 as [_ [_ [_ [len1 hbrs1]]]].
  pose proof hcase2 as hc2. destruct hc2 as [_ [_ [_ [len2 hbrs2]]]].
  assert (walk : forall k ctors0 bs bs' vs1 vs2 typs1,
    All2i (branch_declared (Σ := Σ) Γ ci mdecl idecl p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)) k ctors0 bs ->
    All2i (branch_judgement (Σ := Σ) Γ ci mdecl idecl p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p')) k ctors0 bs' ->
    cumul_branches conv Γ p bs bs' typs1 ->
    #|vs1| = #|bs| -> #|vs2| = #|bs'| ->
    (forall i names b br cdecl, nth_error vs1 i = Some (names, b) -> nth_error bs i = Some br ->
      nth_error ctors0 i = Some cdecl ->
      names = map decl_name br.(bcontext) /\
      (assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) ->
       holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody))) ->
    (forall i names b br cdecl, nth_error vs2 i = Some (names, b) -> nth_error bs' i = Some br ->
      nth_error ctors0 i = Some cdecl ->
      names = map decl_name br.(bcontext) /\
      (assumptions (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) ->
       holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) br.(bbody))) ->
    forall answer,
    vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
      (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
        (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))) idecl.(ind_ctors))
      pars pred k vs1 vs2 = Some answer -> answer = true).
  { intros k ctors0 bs bs' vs1 vs2 typs1 jl.
    induction jl as [|k cd br ctors0 bs judge tail ih] in bs', vs1, vs2, typs1 |- *;
      intros jr rel l1 l2 h1 h2 answer0 checked.
    - depelim jr. depelim rel.
      destruct vs1; [|discriminate l1]. destruct vs2; [|discriminate l2].
      cbn in checked. now injection checked.
    - depelim jr. depelim rel. destruct judge as [hd jleft].
      destruct vs1 as [|[names b1] vs1]; [discriminate l1|].
      destruct vs2 as [|[names2 b2] vs2]; [discriminate l2|].
      cbn [vbranches] in checked.
      rw nth_error_map (proj2 hd) in checked. cbn [option_map] in checked.
      destruct (h1 0 names b1 br cd eq_refl eq_refl eq_refl) as [enames cl1].
      destruct (h2 0 names2 b2 y cd eq_refl eq_refl eq_refl) as [_ cl2].
      rw enames in checked.
      destruct (vbranch_type P n #|Γv| ci p.(puinst) rawmd _ k pars pred (map decl_name br.(bcontext)))
        as [[tys vty]|] eqn:bty; [|discriminate].
      assert (haak : assumption_context cd.(cstr_args)).
      { apply (SE.cstr_args_no_lets ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
          (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))).
        apply (proj1 (forallb_forall _ _) haa). apply in_map. exact (nth_error_In _ _ (proj2 hd)). }
      pose proof (bok := SE.vbranch_type_ok wfΣ hInj translated oracle P n ok left hd block jleft.1 hpa hia haak hcase1 lifted bty).
      cbn zeta in bok. destruct bok as [okcb [[ur [hur cur]]]].
      set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) k cd) in *.
      set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p' y
        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p') k cd) in *.
      rw (SE.branch_fresh_args P ok okcb) in checked.
      destruct (L.apply n P b1 (L.fresh_args P #|Γ| cbty.1)) as [v1|] eqn:a1; [|discriminate].
      destruct (L.apply n P b2 (L.fresh_args P #|Γ| cbty.1)) as [v2|] eqn:a2; [|discriminate].
      unfold template_and in checked.
      destruct jleft as [alphaL [wfL [tyL sortL]]].
      destruct b as [alphaR [wfR [tyR sortR]]].
      assert (acb : assumption_context cbty.1).
      { unfold cbty. rw case_branch_type_fst (case_branch_context_eq alphaL).
        unfold inst_case_branch_context, inst_case_context.
        apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
        apply (SD.assumption_context_alpha alphaL). unfold cstr_branch_context.
        rw (expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      assert (acb' : assumption_context cbty'.1).
      { unfold cbty'. rw case_branch_type_fst (case_branch_context_eq alphaR).
        unfold inst_case_branch_context, inst_case_context.
        apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
        apply (SD.assumption_context_alpha alphaR). unfold cstr_branch_context.
        rw (expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      pose proof (as1 := SD.assumptions_of_assumption_context _ acb).
      pose proof (as2 := SD.assumptions_of_assumption_context _ acb').
      destruct (L.closure_enter_holds env n P Γ cbty.1 b1 _ _ v1 (cl1 as1) as1 wfL tyL a1) as [[u1 [hu1 cu1]]].
      rw (SB.fresh_args_length P #|Γ| cbty.1 cbty'.1) in a2.
      { unfold cbty, cbty'. rw !case_branch_type_fst (case_branch_context_eq alphaL) (case_branch_context_eq alphaR).
        rw !inst_case_branch_context_length (All2_length alphaL) (All2_length alphaR). reflexivity. }
      destruct (L.closure_enter_holds env n P Γ cbty'.1 b2 _ _ v2 (cl2 as2) as2 wfR tyR a2) as [[u2 [hu2 cu2]]].
      destruct (case_branch_ctx_conv (sq wfΣ) instances hd (sq alphaL) (sq alphaR) (sq wfL) (sq wfR)
        (sq left) (sq right) (sq arguments)) as [cc].
      pose proof (hu2' := L.holds_conv_ctx env P _ _ v2 u2 hu2 (proj1 okcb) wfL cc).
      destruct (branch_body_moved_dep (sq wfΣ) (sq hInj) (sq (lazy_heads _)) instances sorts (sq hd) (sq left) (sq right)
        (sq arguments) (sq returns) (sq (alphaL, (wfL, (tyL, sortL)))) (sq (alphaR, (wfR, (tyR, sortR)))) (sq tyR)) as [moved].
      pose proof (cu2' := conv_retarget (wfΣ := wfΣ) (context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfL cu2) moved).
      pose proof (tur := (cumul_typing wfΣ _ Conv _ _ _ cur).2).
      pose proof (tu1 := typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu1).2 cur).
      (* the declared branch bodies, related *)
      match goal with h : cumul_branch _ _ _ br y _ |- _ => destruct h as [_ bodyconv] end.
      assert (ctxeq : Γ ,,, inst_case_branch_context p br = Γ ,,, cbty.1).
      { unfold cbty. rw case_branch_type_fst (case_branch_context_eq alphaL). reflexivity. }
      rw ctxeq in bodyconv.
      pose proof (bodies := conv_retarget (wfΣ := wfΣ) bodyconv tyL).
      pose proof (whole := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ cu1)
        (value_trans_chain wfΣ bodies cu2')).
      destruct (vcompare universes oracle P n (tys ++ Γv) vty
        (template_relevance_sort ci.(ci_relevance)) v1 v2) as [b0|] eqn:test; [|discriminate].
      pose proof (terms _ _ _ _ _ _ _ _ _ _ b0 okcb tur (eq_trans relevant eq_refl) hur hu1 hu2'
        (conv_retarget (wfΣ := wfΣ) whole tu1) test). subst b0.
      exact (ih _ vs1 vs2 _ jr rel ltac:(cbn in l1; lia) ltac:(cbn in l2; lia)
        (fun i => h1 (S i)) (fun i => h2 (S i)) answer0 checked). }
  exact (walk 0 _ _ _ _ _ _ judges judges' related len1 len2 hbrs1 hbrs2 answer computed).
Qed.

Lemma vframes_case_eq n Γv m w Kw Kr ty cur ci u pars inv pn pred brs K1 ci' u' pars' inv' pn' pred' brs' K2 :
  vframes universes oracle P (S n) Γv m w Kw Kr ty cur
    (FCase ci u pars (Some inv) pn pred brs :: K1) (FCase ci' u' pars' (Some inv') pn' pred' brs' :: K2) =
  vcase_frame universes P (vtelescope universes oracle P n)
    (vcompare universes oracle P n) (vtypes universes oracle P n)
    (vframes universes oracle P n) n Γv m w Kw Kr cur
    ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2.
Proof. rewrite vframes_S. reflexivity. Qed.

Lemma instance_compare_true {u u'} : cmp_universe_instance (compare_universe Σ Conv) u u' ->
  template_instance_compare universes u u' = Some true.
Proof.
  unfold cmp_universe_instance. intro h. cbn. f_equal.
  induction h as [|a b l l' ab rest ih]; [reflexivity|].
  cbn. rw ih andb_true_r. now apply normal_universe_eqb_spec.
Qed.

(** ** Two case frames *)
Theorem lc_case_frames_step n :
  @C.lc_telescope cf _ Σ declarations oracle P n ->
  @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @B.lc_types cf _ Σ declarations P (vtypes universes oracle P n) ->
  @C.lc_frames cf _ Σ declarations oracle P n ->
  @C.lc_case_frames cf _ Σ declarations oracle P (S n).
Proof.
  intros tele terms types frames Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U answer pair ok
    walk nk x1F mty agreed heldc x1c [fa] tT uU computed.
  destruct fa as [x1 x2|x1 x2 xs ys zs1 zs2 K1 K2 t u m1 m2 pairs fa
    |x1 x2 p0 u1 pars1 s1 u2 pars2 s2 K1 K2 t u fa
    |x1 x2 ci p p' brs0 brs0' mdecl idecl pars1 inv1 pred1 bvs1 pars2 inv2 pred2 bvs2 typs K1 K2 t u
      declared hcase1 hcase2 sorts hp related fa]; try (cbn in pair; contradiction).
  rw vframes_case_eq in computed. unfold vcase_frame in computed.
  rw (vinductive_eq P Γ _ (proj1 ok)) in computed.
  rw ReflectEq.eqb_refl in computed.
  destruct hp as [harg [instances [_ hret_conv]]].
  destruct (vnorm_other_inv Kr _ K1 nk (fun h => h)) as [ekr nk'].
  set (FC := FCase ci p.(puinst) pars1 (Some inv1) (map decl_name p.(pcontext)) pred1 bvs1) in *.
  rw ekr in walk.
  destruct (C.fagree_frames P fa) as [fo1' fo2'].
  destruct (template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:lookup; [|discriminate].
  cbv beta iota in computed.
  destruct (vno_lets (Ast.Env.ind_params md) && vno_lets (Ast.Env.ind_indices id) &&
    forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) (Ast.Env.ind_ctors id)) eqn:nolets; [|discriminate].
  rw (instance_compare_true instances) in computed. cbn [template_and] in computed.
  destruct (SC.frames_typed wfΣ P fo1' tT) as [X1 [left]].
  destruct (SC.frames_typed wfΣ P fo2' uU) as [X2 [right]].
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  pose proof nolets as nolets0.
  move/andP: nolets0 => [/andP [nlp nli] nla].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply SD.vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply SD.vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  pose proof hcase1 as hc1'. destruct hc1' as [hpars1 [hinv1 [hpclos1 _]]].
  pose proof hcase2 as hc2'. destruct hc2' as [hpars2 [hinv2 [hpclos2 _]]].
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  pose proof (wfΓ := typing_wf_local left).
  (* the parameters and indices along the telescope *)
  destruct (vtelescope universes oracle P n Γv [] (template_inductive_telescope p.(puinst) rawmd rawid)
    (inj_of P (template_inductive_telescope p.(puinst) rawmd rawid)) 0
    (pars1 ++ inv1) (pars2 ++ inv2)) as [b0|] eqn:tel_test; cbn [template_and] in computed; [|discriminate].
  rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) in tel_test.
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu) as [telescope_wf _].
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl p.(puinst)))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  pose proof (harg0 := harg). rw -(subst_telescope_empty 0 (List.rev (ind_telescope mdecl idecl p.(puinst)))) in harg0.
  pose proof (tele Γ Γv (List.rev (ind_telescope mdecl idecl p.(puinst))) [] [] [] _ _ _ _ [] _ _ b0 ok conv_subslet2_empty
    wf_tel (sq harg0) (sq (C.pointwise_refl _ _)) (sq (C.pointwise_refl _ _))
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
    (Forall2_app hpars1 hinv1) (Forall2_app hpars2 hinv2) _ _ (inj_of_ok P _) tel_test). subst b0.
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst)))).
  { refine (cumul_ctx_inst_impl (Γ' := Γ) harg _). intros a b A d. exact (d, cumul_typing wfΣ _ Conv _ _ _ d). }
  (* the return clauses, under the predicate context *)
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := ctx_inst_length (template_case_parameters wfΣ declared side)).
    rw context_assumptions_rev context_assumptions_subst_instance (context_assumptions_context hpa) in l. exact l. }
  assert (lpars' : #|pars1| = #|mdecl.(ind_params)|) by (rw (Forall2_length hpars1); exact lpars).
  destruct (vpred_types P #|Γv| ci p.(puinst) rawmd rawid pars1 (map decl_name p.(pcontext))) as [ptys|] eqn:eptys;
    [|discriminate].
  destruct (L.apply n P pred1 _) as [r1|] eqn:a1; [|discriminate].
  destruct (L.apply n P pred2 _) as [r2|] eqn:a2; [|discriminate].
  unfold vpred_types in eptys. rw lpars' (SE.p_R_trans wfΣ declared cu hpa _ cache block body) in eptys.
  cbv beta iota in eptys.
  pose proof (predctx_eq := SE.p_R_inst wfΣ (ci := ci) (md := mdecl) (id := idecl) (u := p.(puinst)) declared hpa p.(pcontext) cache p eq_refl eq_refl lpars).
  pose proof (wfp := typing_wf_local hret).
  pose proof (okp := SD.vfield_types_ok wfΣ hInj translated P ok hpars1 (SE.p_Δ_assum (u := p.(puinst)) hpa)
    (SE.p_R_assum (ci := ci) (u := p.(puinst)) hpa hia _) (SE.p_R_wf wfΣ declared cu hpa hia _ cache) (template_case_parameters wfΣ declared side)
    ltac:(rw predctx_eq; exact wfp) eptys).
  rw predctx_eq in okp.
  rw (SE.branch_fresh_args P ok okp) in a1, a2.
  pose proof (apred := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  pose proof (apred' := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p' hpa hia).
  pose proof (asp := SD.assumptions_of_assumption_context _ apred).
  pose proof (asp' := SD.assumptions_of_assumption_context _ apred').
  destruct (L.closure_enter_holds env n P Γ _ pred1 _ _ r1 (hpclos1 asp) asp wfp hret a1) as [[ur1 [hur1 cur1]]].
  rw (SB.fresh_args_length P #|Γ| (case_predicate_context ci.(ci_ind) mdecl idecl p)
    (case_predicate_context ci.(ci_ind) mdecl idecl p')) in a2.
  { rw (case_predicate_context_length (ci := ci) wfpred) (case_predicate_context_length (ci := ci) wfpred').
    rw (All2_length cache) (All2_length cache'). reflexivity. }
  destruct (L.closure_enter_holds env n P Γ _ pred2 _ _ r2 (hpclos2 asp') asp' (typing_wf_local hret') hret' a2)
    as [[ur2 [hur2 cur2]]].
  pose proof (same_instances := instances).
  destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared (sq left) (sq right) (sq typed_arguments)) as [ccp].
  pose proof (hur2' := L.holds_conv_ctx env P _ _ r2 ur2 hur2 (proj1 okp) wfp ccp).
  pose proof (cur2' := context_conversion_cumulSpec0 (wfΣ := wfΣ) ccp wfp cur2).
  assert (converted_returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort))).
  { rw (case_predicate_context_eq cache). exact hret_conv. }
  pose proof (tur1 := (cumul_typing wfΣ _ Conv _ _ _ cur1).2).
  pose proof (rets := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ cur1)
    (value_trans_chain wfΣ (conv_retarget (wfΣ := wfΣ) converted_returns (cumul_typing wfΣ _ Conv _ _ _ cur1).1)
      (conv_retarget (wfΣ := wfΣ) cur2' (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2))).
  destruct (vtypes universes oracle P n (ptys ++ Γv) r1 r2) as [b1|] eqn:rtest;
    cbn [template_and] in computed; [|discriminate].
  pose proof (types _ _ _ _ _ _ _ b1 okp tur1 hur1 hur2' (conv_retarget (wfΣ := wfΣ) rets tur1) rtest). subst b1.
  (* the branches *)
  pose proof (lifted := SF.lifted_case_frame wfΣ hInj translated P walk nk' fo1').
  destruct (vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
    (Ast.Env.ind_ctors rawid) pars1 pred1 0 bvs1 bvs2) as [b2|] eqn:btest;
    cbn [template_and] in computed; [|discriminate].
  pose proof (vbranches_complete n terms ok left right instances sorts typed_arguments converted_returns related
    declared block body hpa hia nla hcase1 hcase2 lifted b2 btest). subst b2.
  (* the walk goes on at the case's type *)
  destruct (L.apply n P pred1 (inv1 ++ [cur])) as [vl|] eqn:evl; [|discriminate].
  rw ekr in computed. cbn [firstn skipn] in computed.
  destruct (L.plug m P (Kw ++ [FC]) (L.head P w)) as [cur'|] eqn:epl; [|discriminate].
  pose proof (x1c' := conv_retarget (wfΣ := wfΣ) x1c hc).
  pose proof (hcc := (cumul_typing wfΣ _ Conv _ _ _ x1c').2).
  destruct (case_frame_conversion (sq wfΣ) same_instances sorts declared (sq left) (sq right)
    (sq typed_arguments) (sq (conv_retarget (wfΣ := wfΣ) agreed hc)) (sq converted_returns) (sq (typs; related)))
    as [heads].
  pose proof (ctype := case_type_scrutinee_conv (wfΣ := wfΣ) declared hret side hc hcc x1c').
  pose proof (tcase_c := type_Case Σ Γ ci p c brs0 p.(pindices) p.(psort) mdecl idecl declared hret hcc side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).2).
  pose proof (tyF := type_Case Σ Γ ci p x1 brs0 p.(pindices) p.(psort) mdecl idecl declared hret hc side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).1).
  destruct (SD.guard_left wfΣ hInj translated oracle P n tcase_c declared hcase1 heldc apred evl) as [[ul [hul cul]]].
  destruct (SF.walk_split wfΣ hInj translated P walk nk' fo1') as [[x0 [hx0 D]]].
  assert (lfC : forallb (vframe_lets_ok (template_inductive declarations)) (Kw ++ [FC]) = true).
  { destruct walk as [_ [_ [_ [_ lfw]]]]. rw forallb_app. apply andb_true_intro. split.
    - apply forallb_forall. intros G hG. exact (proj1 (Forall_forall _ _) lfw G hG).
    - cbn. rw lookup'. now rw nlp nli nla. }
  pose proof walk as [fixed [held [vw [rigid lfw]]]].
  assert (view : L.view P w = (fst (L.view P w), (Kw ++ [FC]) ++ skipn 1 Kr)).
  { rw -app_assoc. cbn [app]. rw -vw. now destruct (L.view P w). }
  destruct (L.plug_prefix_holds env m P Γ w t _ (Kw ++ [FC]) (skipn 1 Kr) (L.head P w) x0 _ _ cur'
    held (is_whnf_at P held fixed) view hx0 D (SD.frames_letfree_of wfΣ translated P D lfC) left epl) as [[c' [hcur' cc']]].
  assert (lf1 : Forall (vlet_free declarations) [FC]).
  { constructor; [|constructor]. unfold vlet_free. cbn. rw lookup'. now rw nlp nli nla. }
  pose proof (walk' := vwalk_step _ _ _ _ _ _ _ _ _ lf1 walk).
  pose proof (c'conv := conv_retarget (wfΣ := wfΣ) cc' tyF).
  pose proof (FF' := value_trans_chain wfΣ ctype cul).
  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv m w (Kw ++ [FC]) (skipn 1 Kr) vl cur' K1 K2 _ _ _ ul _ c' t u T U answer ok
    walk' nk' tyF hul FF' (conv_retarget (wfΣ := wfΣ) heads tyF) hcur' c'conv (sq fa) tT uU computed).
Qed.

End Cases.
End ValueDriverCompleteC2.
