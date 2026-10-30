(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part F): two case frames in the frame walk

    The [FCase] pair of [vframes] ([vcase_frame], the kernel's
    `convert_stacks` on two `Zcase` frames, `conversion.ml:838-854`): part
    E's [vcase_parts_sound] without the scrutinees, which are the spines
    already compared; the type after the frame is the return clause at the
    indices and the spine's value ([guard_left] at a scrutinee convertible
    to the spine, [case_type_scrutinee_conv]); the value after it is the
    left head plugged into the raw frames walked ([plug_prefix_holds],
    VL5', on let-free case frames, v6.9).  With it, [lv_frames] at every
    budget ([lv_frames_step_full]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality
  PCUICSubslet PCUICCases PCUICCaseInstantiation PCUICSigmaCalculus PCUICClosed PCUICAnnotatedSpine
  PCUICProjectionConversion PCUICIrrelevantIota PCUICIrrelevantFields PCUICBranchInstantiation.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete PCUICDeepNormal
  PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  PCUICConstructorType TemplateCaseTyping PCUICCaseParameters TemplateCaseCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateCaseCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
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
  TemplateConversionAgreementsFuel.TemplateConversionCasePositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundB
  ValueDriverSoundC ValueDriverSoundD ValueDriverSoundE.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundF (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import VD := ValueDriverSound L G.
Module SB := ValueDriverSoundB L G.
Module SC := ValueDriverSoundC L G.
Module SD := ValueDriverSoundD L G.
Module SE := ValueDriverSoundE L G.

Section F.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation vwalk := (@vwalk cf _ Σ declarations P).

(** ** The case frame of an annotated term *)
Lemma frames_case_inv {Γ x ci u pars pinv pn pred brs K t} :
  frames_of Γ x (FCase ci u pars pinv pn pred brs :: K) t ->
  ∑ p brs0 mdecl idecl inv, (u = p.(puinst)) × (pn = map decl_name p.(pcontext)) × (pinv = Some inv) ×
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    @L.case_of cf _ Σ declarations P Γ ci p brs0 mdecl idecl pars inv pred brs ×
    frames_of Γ (tCase ci p x brs0) K t.
Proof.
  intro fo. inversion fo; subst. do 5 eexists.
  refine (eq_refl, (eq_refl, (eq_refl, (_, (_, _))))); eassumption.
Qed.

(** The hole of the frames below a term is unique ([frames_lift_unique]
    at no lift). *)
Lemma frames_unique {Γ x x' K t} : frames_of Γ x K t -> frames_of Γ x' K t -> x' = x.
Proof.
  intros fo fo'. pose proof (e := SD.frames_lift_unique P fo x' t 0 0 fo' (eq_sym (lift0_id t 0))).
  now rw lift0_id in e.
Qed.

(** A rigid view: the head value holds the spine's head. *)
Lemma view_of_rigid_held {Γ t h K hv} : rigid_head h -> @L.view_of cf _ Σ declarations P Γ t h K hv ->
  ∑ x, holds P Γ hv x × frames_of Γ x K t.
Proof.
  intros r vo. destruct vo as [x B h K hv ho tx hx fr| | |mfix mfix' idx B K hv fr bl tx hx fl];
    [|cbn in r; contradiction|cbn in r; contradiction|].
  - exact (x; (hx, fr)).
  - exact (tFix mfix' idx; (hx, fr)).
Qed.

(** The walked frames on the head: the view's own derivation, split after
    the frame walked last; its spine is the current one. *)
Lemma walk_split {Γ m w Kw F Kr' t x K1} :
  vwalk Γ m w Kw (F :: Kr') t -> vnorm Kr' = K1 -> frames_of Γ x K1 t ->
  ∥ ∑ x0, holds P Γ (L.head P w) x0 × frames_of Γ x0 (Kw ++ [F]) x ∥.
Proof.
  intros [fixed [held [vw [rigid lf]]]] nk fo.
  destruct (L.view P w) as [h K] eqn:view. cbn [fst snd] in vw, rigid. subst K.
  destruct (view_holds_at wfΣ hInj translated m P Γ w t h _ held fixed view) as [[vo] _].
  destruct (view_of_rigid_held rigid vo) as [x0 [hx fr]].
  replace (Kw ++ F :: Kr') with ((Kw ++ [F]) ++ Kr') in fr by now rw -app_assoc.
  destruct (SC.frames_split P fr) as [y [D E]].
  pose proof (E' := SB.frames_vnorm P _ _ _ _ E : frames_of Γ y (vnorm Kr') t). rw nk in E'.
  pose proof (e := frames_unique fo E'). subst y.
  exact (sq (x0; (hx, D))).
Qed.

(** [case_lifts] for a case frame of the walk: the view of the lifted
    value read at the frame ([lifted_case_view]'s argument). *)
Lemma lifted_case_frame {Γ m w Kw Kr' t ci u pars inv pn pred brs K1 p x brs0} :
  vwalk Γ m w Kw (FCase ci u pars (Some inv) pn pred brs :: Kr') t -> vnorm Kr' = K1 ->
  frames_of Γ (tCase ci p x brs0) K1 t ->
  @SE.case_lifts cf _ Σ declarations P Γ ci p pars inv pred brs.
Proof.
  intros [fixed [held [vw [rigid lf]]]] nk fo Δ a wf.
  pose proof (held' := L.holds_lift env P Γ Δ w t held a wf).
  destruct (L.view P w) as [h K] eqn:view. cbn [fst snd] in vw, rigid. subst K.
  destruct (view_holds_at wfΣ hInj translated m P (Γ ,,, Δ) w _ h _ held' fixed view) as [[vo] _].
  destruct (view_of_rigid_held rigid vo) as [x0 [_ fr]].
  replace (Kw ++ FCase ci u pars (Some inv) pn pred brs :: Kr')
    with (Kw ++ [FCase ci u pars (Some inv) pn pred brs] ++ Kr') in fr by reflexivity.
  destruct (SC.frames_split P fr) as [y [_ E]].
  destruct (frames_case_inv E) as [p' [brs0' [mdecl [idecl [inv' [_ [_ [[= <-] [hd [hc fr']]]]]]]]]].
  pose proof (fr'' := SB.frames_vnorm P _ _ _ _ fr' : frames_of (Γ ,,, Δ) _ (vnorm Kr') _). rw nk in fr''.
  pose proof (e := SD.frames_lift_unique P fo _ _ _ _ fr'' eq_refl).
  rw lift_rename in e. cbn [rename] in e. injection e as ep ec eb.
  rw -ep. exact (sq (brs0'; (mdecl; (idecl; (hd, hc))))).
Qed.

(** ** Two case frames ([vcase_frame]) *)
Lemma vframes_case_eq n Γv m w Kw Kr ty cur ci u pars inv pn pred brs K1 ci' u' pars' inv' pn' pred' brs' K2 :
  vframes universes oracle P (S n) Γv m w Kw Kr ty cur
    (FCase ci u pars (Some inv) pn pred brs :: K1) (FCase ci' u' pars' (Some inv') pn' pred' brs' :: K2) =
  vcase_frame universes P (vtelescope universes oracle P n)
    (vcompare universes oracle P n) (vtypes universes oracle P n)
    (vframes universes oracle P n) n Γv m w Kw Kr cur
    ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2.
Proof. rewrite vframes_S. reflexivity. Qed.

Theorem lv_case_frames_step n :
  @lv_telescope cf _ Σ declarations oracle P n ->
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n) ->
  @lv_frames cf _ Σ declarations oracle P n ->
  @SC.lv_case_frames cf _ Σ declarations oracle P (S n).
Proof.
  intros tele terms types frames Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U pair ok computed
    walk nk x1F mty agreed heldc x1c [fo1] [fo2] tT uU.
  change (vframes universes oracle P (S n) Γv m w Kw Kr ty cur K1 K2 = Some true) in computed.
  change (vwalk Γ m w Kw Kr t) in walk. change (vnorm Kr = K1) in nk.
  destruct K1 as [|F1 K1]; [contradiction|]. destruct K2 as [|F2 K2]; [destruct F1; contradiction|].
  destruct F1 as [|ci u1 pars1 pinv1 pn1 pred1 brs1| |]; try contradiction.
  destruct F2 as [|ci' u2 pars2 pinv2 pn2 pred2 brs2| |]; try contradiction.
  destruct (frames_case_inv fo1) as [p [brs0 [mdecl [idecl [inv1 [-> [-> [-> [declared [hcase1 fo1']]]]]]]]]].
  destruct (frames_case_inv fo2) as [p' [brs0' [mdecl' [idecl' [inv2 [-> [-> [-> [declared' [hcase2 fo2']]]]]]]]]].
  rw vframes_case_eq in computed. unfold vcase_frame in computed.
  rw (vinductive_eq P Γ _ (proj1 ok)) in computed.
  destruct (eqb ci ci') eqn:info; [|discriminate]. apply ReflectEq.eqb_eq in info. subst ci'.
  assert (mdecl' = mdecl /\ idecl' = idecl) as [-> ->].
  { pose proof declared as hg. pose proof declared' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  (* the raw frame walked: the normalised one *)
  destruct (vnorm_other_inv Kr _ K1 nk (fun h => h)) as [ekr nk'].
  set (FC := FCase ci p.(puinst) pars1 (Some inv1) (map decl_name p.(pcontext)) pred1 brs1) in *.
  rw ekr in walk.
  (* the computation's parts *)
  destruct (template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:lookup; [|discriminate].
  cbv beta iota in computed.
  destruct (vno_lets (Ast.Env.ind_params md) && vno_lets (Ast.Env.ind_indices id) &&
    forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) (Ast.Env.ind_ctors id)) eqn:nolets; [|discriminate].
  destruct (template_instance_compare universes p.(puinst) p'.(puinst)) as [[]|] eqn:inst;
    cbn [template_and] in computed; try discriminate.
  destruct (vtelescope universes oracle P n Γv [] (template_inductive_telescope p.(puinst) md id)
    (inj_of P (template_inductive_telescope p.(puinst) md id)) 0 (pars1 ++ inv1) (pars2 ++ inv2))
    as [[]|] eqn:tel_test; cbn [template_and] in computed; try discriminate.
  destruct (vpred_types P #|Γv| ci p.(puinst) md id pars1 (map decl_name p.(pcontext))) as [ptys|] eqn:eptys;
    [|discriminate].
  destruct (L.apply n P pred1 _) as [r1|] eqn:a1; [|discriminate].
  destruct (L.apply n P pred2 _) as [r2|] eqn:a2; [|discriminate].
  destruct (vtypes universes oracle P n (ptys ++ Γv) r1 r2) as [[]|] eqn:rtest;
    cbn [template_and] in computed; try discriminate.
  destruct (vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) md
    (Ast.Env.ind_ctors id) pars1 pred1 0 brs1 brs2) as [[]|] eqn:btest;
    cbn [template_and] in computed; try discriminate.
  destruct (L.apply n P pred1 (inv1 ++ [cur])) as [vl|] eqn:evl; [|discriminate].
  rw ekr in computed. cbn [firstn skipn] in computed.
  destruct (L.plug m P (Kw ++ [FC]) (L.head P w)) as [cur'|] eqn:epl; [|discriminate].
  (* the two cases *)
  destruct (SC.frames_typed wfΣ P fo1' tT) as [X1 [tt1]].
  destruct (SC.frames_typed wfΣ P fo2' uU) as [X2 [tt2]].
  destruct (SE.vcase_parts_sound wfΣ hInj hNorm translated oracle P n tele terms types ok tt1 tt2 declared
    hcase1 hcase2 (lifted_case_frame walk nk' fo1') lookup nolets inst tel_test eptys a1 a2 rtest btest)
    as [_ heads_of].
  destruct (case_node_data (sq wfΣ) declared (sq tt1)) as [[hret [hx1 [side hbr]]]].
  pose proof (x1c' := conv_retarget (wfΣ := wfΣ) x1c hx1).
  pose proof (hcc := (cumul_typing wfΣ _ Conv _ _ _ x1c').2).
  destruct (heads_of (conv_retarget (wfΣ := wfΣ) agreed hx1)) as [heads].
  (* the type after the frame: the return clause at the indices and [cur] *)
  pose proof (ctype := case_type_scrutinee_conv (wfΣ := wfΣ) declared hret side hx1 hcc x1c').
  pose proof (tcase_c := type_Case Σ Γ ci p c brs0 p.(pindices) p.(psort) mdecl idecl declared hret hcc side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).2).
  pose proof (tyF := type_Case Σ Γ ci p x1 brs0 p.(pindices) p.(psort) mdecl idecl declared hret hx1 side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).1).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as -> ->.
  move/andP: nolets => [/andP [nlp nli] nla].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply SD.vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply SD.vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  pose proof (apred := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (SD.guard_left wfΣ hInj translated oracle P n tcase_c declared hcase1 heldc apred evl) as [[ul [hul cul]]].
  (* the value after the frame: the head plugged into the walked frames *)
  destruct (walk_split walk nk' fo1') as [[x0 [hx0 D]]].
  assert (lfC : forallb (vframe_lets_ok (template_inductive declarations)) (Kw ++ [FC]) = true).
  { destruct walk as [_ [_ [_ [_ lfw]]]]. rw forallb_app. apply andb_true_intro. split.
    - apply forallb_forall. intros G hG. exact (proj1 (Forall_forall _ _) lfw G hG).
    - cbn. rw lookup'. now rw nlp nli nla. }
  pose proof walk as [fixed [held [vw [rigid lfw]]]].
  assert (view : L.view P w = (fst (L.view P w), (Kw ++ [FC]) ++ skipn 1 Kr)).
  { rw -app_assoc. cbn [app]. rw -vw. now destruct (L.view P w). }
  destruct (L.plug_prefix_holds env m P Γ w t _ (Kw ++ [FC]) (skipn 1 Kr) (L.head P w) x0 _ _ cur'
    held (is_whnf_at P held fixed) view hx0 D (SD.frames_letfree_of wfΣ translated P D lfC) tt1 epl) as [[c' [hc' cc']]].
  (* the rest of the frames *)
  assert (lf1 : Forall (vlet_free declarations) [FC]).
  { constructor; [|constructor]. unfold vlet_free. cbn. rw lookup'. now rw nlp nli nla. }
  pose proof (walk' := vwalk_step _ _ _ _ _ _ _ _ _ lf1 walk).
  pose proof (c'conv := conv_retarget (wfΣ := wfΣ) cc' tyF).
  pose proof (FF' := value_trans_chain wfΣ ctype cul).
  exact (SC.frames_at_origin wfΣ oracle P n frames Γ Γv m w (Kw ++ [FC]) (skipn 1 Kr) vl cur' K1 K2 _ _ _ ul _ c' t u T U ok
    computed walk' nk' tyF hul FF' (conv_retarget (wfΣ := wfΣ) heads tyF) hc' c'conv (sq fo1') (sq fo2') tT uU).
Qed.

(** [lv_frames] at the next budget: part C's application and projection
    frames, the case frames above. *)
Theorem lv_frames_step_full n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @lv_args cf _ Σ declarations oracle P n ->
  @lv_telescope cf _ Σ declarations oracle P n ->
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n) ->
  @lv_frames cf _ Σ declarations oracle P n -> @lv_frames cf _ Σ declarations oracle P (S n).
Proof.
  intros reduces args tele terms types frames.
  exact (SC.lv_frames_step wfΣ hInj translated oracle P n reduces args frames
    (lv_case_frames_step n tele terms types frames)).
Qed.

End F.
End ValueDriverSoundF.
