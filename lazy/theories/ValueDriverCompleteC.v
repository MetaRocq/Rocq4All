(* Distributed under the terms of the MIT license. *)
(** * WP-V5, part C: completeness of the walks

    The generic completeness facts of the value driver's walks at one
    budget — the telescope ([vtelescope]), the arguments of an application
    frame ([vargs]), the frames of two neutral spines ([vframes], with the
    case frames of [vcase_frame]) and the recursive blocks ([vblock]) —
    stated as E1's [level_complete] ("converted inputs and an answer imply
    the answer [true]"), and their steps, mirroring the soundness steps
    of [ValueDriverSoundB]/[C]/[F] ([lv_telescope_step], [lv_args_step],
    [lv_frames_step], [lv_block_step]).  The frames of the two spines are
    paired by [fagree] (the frames' components related as
    [declarative_neutral_agree] relates them); part C3 builds it from the
    agreement of two plain views. *)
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
  ValueDriverCompleteA2 ValueDriverCompleteB.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteC (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module B := ValueDriverCompleteB L G.
Module V := B.V.
Import V.D.
Module SB := V.B.
Module SC := V.C.
Module SD := V.SD.
Module SE := V.SE.
Module SF := V.SF.
Arguments vsplit_args : simpl never.
Arguments vprojs : simpl never.
Arguments level_type : simpl never.
Arguments vflex : simpl never.
Arguments vkey_eqb : simpl never.
Arguments vplain : simpl never.
Arguments vreject : simpl never.

Section Walks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation block_of := (@L.block_of cf _ Σ declarations P).
Local Abbreviation case_of := (@L.case_of cf _ Σ declarations P).
Local Abbreviation vwalk := (@vwalk cf _ Σ declarations P).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Local Abbreviation conv := (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A).
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).

Lemma vtelescope_cons n Γv vals d tel ij j xs ys : inj_ok P (d :: tel) ij j ->
  vtelescope universes oracle P (S n) Γv vals (d :: tel) ij j xs ys =
  match d.(TemplateBasicAst.decl_body) with
  | Some b => let* bv := L.inject P #|Γv| vals b in
    vtelescope universes oracle P n Γv (bv :: vals) tel ij (S j) xs ys
  | None =>
    match xs, ys with
    | x :: xs, y :: ys =>
      let* ty := L.inject P #|Γv| vals d.(TemplateBasicAst.decl_type) in
      template_and (vcompare universes oracle P n Γv ty
        (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y)
        (fun _ => vtelescope universes oracle P n Γv (x :: vals) tel ij (S j) xs ys)
    | _, _ => Some false
    end
  end.
Proof.
  intro h. rewrite vtelescope_S. rw (inj_ok_head P d tel ij j #|Γv| vals h). unfold decl_term.
  destruct (TemplateBasicAst.decl_body d); reflexivity.
Qed.

(** ** The telescope

    The comparison walks two lists [as]/[as'] related along the telescope
    instantiated by [σ]; the values hold witnesses [ws]/[ws'] equal or
    convertible to them, and the environment [vals] holds [s], related to
    [σ] (a record's projections only have an origin, [inject_holds]). *)
Definition pointwise (Γ : context) (l l' : list term) : Type :=
  All2 (fun a w => (a = w) + ∑ B, cumulSpec0 typing Σ Γ Conv a w B) l l'.

Lemma pointwise_refl Γ l : pointwise Γ l l.
Proof. induction l; constructor; [left; reflexivity|assumption]. Qed.

Definition lc_telescope (fuel : nat) : Prop :=
  forall Γ Γv tel Δ s σ as_ as' ws ws' vals xs ys answer, vctx_ok P Γv Γ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s σ Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst conv Γ as_ as' (subst_telescope σ 0 tel) ∥ ->
  ∥ pointwise Γ as_ ws ∥ -> ∥ pointwise Γ as' ws' ∥ ->
  @L.env_holds cf _ Σ declarations P Γ Δ vals s ->
  L.env_lets P #|Γ| Δ vals ->
  Forall2 (fun v t => holds P Γ v t) xs ws ->
  Forall2 (fun v t => holds P Γ v t) ys ws' ->
  forall ij j, inj_ok P (trans_local tel) ij j ->
  vtelescope universes oracle P fuel Γv vals (trans_local tel) ij j xs ys = Some answer ->
  answer = true.

(** An equal or convertible witness, at the type of the walked term. *)
Lemma pointwise_at {Γ a w A} : (a = w) + (∑ B, cumulSpec0 typing Σ Γ Conv a w B) ->
  typing Σ Γ a A -> cumulSpec0 typing Σ Γ Conv a w A.
Proof.
  intros [<-|[B c]] ha; [exact (cumul_Refl typing Σ Γ Conv _ _ ha)|exact (conv_retarget (wfΣ := wfΣ) c ha)].
Qed.

Theorem lc_telescope_step n :
  @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  lc_telescope n -> lc_telescope (S n).
Proof.
  intros terms tail Γ Γv tel Δ s σ as_ as' ws ws' vals xs ys answer ok hsub hwf [related] [pl] [pr]
    hvals hlets hxs hys ij j hinj computed.
  pose proof (same := proj1 (proj2 ok)). pose proof (cok := proj1 ok).
  destruct tel as [|decl tel].
  - depelim related. depelim pl. depelim pr. inversion hxs; subst. inversion hys; subst.
    vrows_in computed; cbn in computed. now injection computed.
  - rw subst_telescope_cons in related.
    destruct decl as [na [body|] T sd]; cbn in related.
    + cbn [trans_local map] in computed, hinj. rw (vtelescope_cons _ _ _ _ _ ij _ _ _ hinj) in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body vdef decl_body] in computed.
      destruct (L.inject P #|Γv| vals (trans body)) as [bv|] eqn:inj; [|discriminate computed].
      rw same in inj.
      depelim related.
      pose proof (e := subst_app_telescope [subst σ 0 body] σ 0 tel). cbn in e.
      rw -e in related.
      exact (tail Γ Γv tel (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 σ body :: σ) as_ as' ws ws'
        (bv :: vals) xs ys answer ok
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf) (sq related) (sq pl) (sq pr)
        (env_holds_cons P Γ Δ vals s (vdef na sd body T) bv _ hvals (fun e => ltac:(discriminate e)))
        (env_lets_vdef P _ _ _ _ _ _ _ _ hlets inj) hxs hys _ _ (inj_ok_tail P _ _ ij _ hinj) computed).
    + depelim related.
      pose proof (e := subst_app_telescope [i] σ 0 tel). cbn in e.
      rw -e in related.
      inversion pl as [|? w ? ws0 rw pl']; subst. inversion pr as [|? w' ? ws0' rw' pr']; subst.
      inversion hxs as [|x ? xs0 ? hx hxs']; subst.
      inversion hys as [|y ? ys0 ? hy hys']; subst.
      cbn [trans_local map] in computed, hinj. rw (vtelescope_cons _ _ _ _ _ ij _ _ _ hinj) in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body
        TemplateBasicAst.decl_type TemplateBasicAst.decl_name vass decl_body decl_type decl_name] in computed.
      destruct (L.inject P #|Γv| vals (trans T)) as [ty|] eqn:inj; [|discriminate computed].
      rw same in inj.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      pose proof hT as [hT0]. pose proof hsub as [hs].
      destruct (L.inject_holds env P Γ vals s Δ T (tSort sd) ty cok hvals hlets
        (conv_subslet2_left hs) hT0 inj) as [[uT [meaning convT]]].
      cbn in convT.
      destruct (prefix_head_conversion (sq wfΣ) hsub hT) as [hc].
      pose proof (sorted := (cumul_typing wfΣ _ Conv _ _ _ convT).2).
      pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ c).
      pose proof (aw := pointwise_at rw typed.1).
      pose proof (aw' := pointwise_at rw' typed.2).
      pose proof (hw0 := (cumul_typing wfΣ _ Conv _ _ _ aw).2).
      pose proof (hws := typing_conv_type wfΣ hw0 (cumul_Sym _ _ _ Conv _ _ _ hc)).
      pose proof (chain := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ aw) (value_trans_chain wfΣ c aw')).
      pose proof (chain' := conv_retarget (wfΣ := wfΣ) chain (typing_conv_type wfΣ hws convT)).
      unfold template_and in computed.
      destruct (vcompare universes oracle P n Γv ty
        (template_relevance_sort na.(binder_relevance)) x y) as [b|] eqn:head_test; [|discriminate computed].
      pose proof (yes := terms _ _ _ _ _ _ _ _ _ _ _ ok sorted (prefix_head_relevance hw) meaning hx hy
        chain' head_test).
      subst b.
      pose proof (wa := conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ aw) hws).
      exact (tail Γ Γv tel (Δ ,, vass na sd T) (w :: s) (i :: σ) inst inst' ws0 ws0' (x :: vals) xs0 ys0 answer ok
        (prefix_extend hsub (sq hws) (sq typed.1) (sq wa))
        (prefix_tail_wf (sq hw)) (sq related) (sq pl') (sq pr')
        (env_holds_cons P Γ Δ vals s _ x w hvals (fun _ => hx))
        (env_lets_vass P _ _ _ _ _ _ _ hlets) hxs' hys' _ _ (inj_ok_tail P _ _ ij _ hinj) computed).
Qed.

(** ** The arguments of an application frame *)
Definition lc_args (fuel : nat) : Prop :=
  forall Γ Γv f g F zs1 zs2 T U ty cur xs ys, vctx_ok P Γv Γ ->
  typing Σ Γ f F -> holds P Γ ty F -> cumulSpec0 typing Σ Γ Conv f g F ->
  typing Σ Γ (mkApps f zs1) T -> typing Σ Γ (mkApps g zs2) U ->
  Forall2 (fun v t => holds P Γ v t) xs (map aa_arg zs1) ->
  Forall2 (fun v t => holds P Γ v t) ys (map aa_arg zs2) ->
  ∥ All2 (fun a b => ∑ A, cumulSpec0 typing Σ Γ Conv a b A) (map aa_arg zs1) (map aa_arg zs2) ∥ ->
  forall c, holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv f c F ->
  vargs universes oracle P fuel Γv ty cur xs ys = Some None -> False.

Theorem lc_args_step n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  lc_args n -> lc_args (S n).
Proof.
  intros reduce terms args.
  intros Γ Γv f g F zs1 zs2 T U ty cur xs ys ok fF mty agreed left right m1 m2 [pairs]
    c heldc fc computed.
  destruct xs as [|x xs], ys as [|y ys].
  - vrows_in computed; cbn in computed. discriminate computed.
  - destruct zs1 as [|a zs1]; [|inversion m1]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn in pairs. inversion pairs.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [|inversion m2].
    cbn in pairs. inversion pairs.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn [map] in m1, m2, pairs.
    inversion m1 as [|? ? ? ? mx m1']; subst. inversion m2 as [|? ? ? ? my m2']; subst.
    inversion pairs as [|? ? ? ? [A0 ab] pairs']; subst.
    vrows_in computed; simpl in computed.
    destruct (vreduce universes oracle P n Γv true ty) as [[ty0 hK_red]|] eqn:red; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ red) as e_red; subst hK_red.
    destruct (L.view P ty0) as [h K] eqn:view0.
    destruct h; try discriminate. destruct K; [|discriminate].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [s sortedF].
    destruct (reduce true Γ Γv F (tSort s) ty ty0 _ ok sortedF mty red) as [[[H [mH converted]]] fixed].
    pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
    destruct (vprod_view wfΣ hInj translated P mH fixed view0) as [sa [sb [A [B [-> [mA mB]]]]]].
    assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
    { eapply type_Cumul; [exact fF|exact sortedH|exact converted]. }
    pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
      (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
    change (typing Σ Γ (mkApps (mkApp a f) zs1) T) in left.
    change (typing Σ Γ (mkApps (mkApp b g) zs2) U) in right.
    destruct (template_mkApps_components_typed left) as [[F0 prefix_left] _].
    destruct (template_mkApps_components_typed right) as [[G0 prefix_right] _].
    pose proof (a_left := annotated_app_argument prefix_left).
    pose proof (b_right := annotated_app_argument prefix_right).
    pose proof (a_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_left) a_left new_left).
    pose proof (b_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_right) b_right new_right).
    pose proof (binder := (inversion_tProd (wfΣ := wfΣ) sortedH).1).
    pose proof (domain := conv_boundary_vass_typ binder).
    pose proof (arguments := conv_retarget (wfΣ := wfΣ) ab a_new).
    destruct (vcompare universes oracle P n Γv dom
      (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:cmp; try discriminate.
    2:{ pose proof (terms Γ Γv A sa (template_relevance_sort na.(binder_relevance)) a.(aa_arg) b.(aa_arg)
          dom x y false ok domain (template_binder_relevance_sort binder) mA mx my arguments cmp). discriminate. }
    destruct (L.apply n P cod [x]) as [ty2|] eqn:apcod; [|discriminate].
    destruct (L.apply n P cur [x]) as [cur2|] eqn:apcur; [|discriminate].
    destruct (template_application_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
      _ _ prefix_left prefix_right) as [prefix_agreement].
    pose proof (prefix_type := template_application_retyping wfΣ hInj
      (annotated_app_head prefix_left) a_left new_left).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) prefix_type) as [sB sortedB].
    assert (typedB : typing Σ Γ (B {0 := a.(aa_arg)}) (tSort sB)) by exact sortedB.
    destruct (L.closure_subst_holds env n P Γ [vass na sa A] cod B [x] [a.(aa_arg)] (tSort sB) ty2
      mB ltac:(constructor; [exact mx|constructor]) (subslet_ass_tip a_new) typedB apcod) as [[B' [mB' convB]]].
    pose proof (sortedB' := (cumul_typing wfΣ _ Conv _ _ _ convB).2).
    assert (prefix_B' : typing Σ Γ (mkApp a f) B').
    { eapply type_Cumul; [exact prefix_type|exact sortedB'|exact convB]. }
    pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ fc).2).
    assert (cH : typing Σ Γ c (tProd na sa sb A B)).
    { eapply type_Cumul; [exact cF|exact sortedH|exact converted]. }
    pose proof (fhead := annotated_app_head prefix_left).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fhead) as [sP sortedP].
    pose proof (prods := cumul_Sym _ _ _ Conv _ _ _ (ComputationalSoundness.chain_comparison_at_sort wfΣ
      (typing_unique wfΣ Γ f _ _ fhead new_left) sortedP)).
    assert (cA : typing Σ Γ c (tProd (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a))).
    { eapply type_Cumul; [exact cH|exact sortedP|exact prods]. }
    pose proof (capp := template_application_retyping wfΣ hInj cA a_left cA).
    destruct (L.apply_holds env n P Γ c [a] _ cur [x] cur2 capp heldc
      ltac:(constructor; [exact mx|constructor]) apcur) as [[c2 [mc2 convc2]]].
    destruct (template_application_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) fc atX))
      (fun X Y atX atY => sq (cumul_Refl typing Σ Γ Conv _ _ atX))
      _ _ prefix_left capp) as [fc_app].
    pose proof (fc1 := conv_retarget (wfΣ := wfΣ) fc_app prefix_B').
    pose proof (cB' := (cumul_typing wfΣ _ Conv _ _ _ fc1).2).
    pose proof (fc2 := value_trans_chain wfΣ fc1 (conv_retarget (wfΣ := wfΣ) convc2 cB')).
    exact (args Γ Γv (mkApp a f) (mkApp b g) B' zs1 zs2 T U ty2 cur2 xs ys ok prefix_B' mB'
      (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_B') left right m1' m2' (sq pairs') c2 mc2 fc2 computed).
Qed.

(** ** The recursive blocks *)
Section Passes.
Variables (n : nat) (Γv : list L.value).

Fixpoint btypes (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
        if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
          vtypes universes oracle P n Γv ty ty' &&? btypes ds es
        else Some false
      | _, _ => Some false
      end.

Variables (xs : list L.value) (Γv' : list L.value).

Fixpoint bbodies (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, _, b) :: ds, (_, _, _, b') :: es =>
        let* v1 := L.apply n P b xs in
        let* v2 := L.apply n P b' xs in
        vcompare universes oracle P n Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2 &&? bbodies ds es
      | _, _ => Some false
      end.
End Passes.

Lemma vblock_S_passes n (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) :
  vblock universes oracle P (S n) Γv m1 m2 =
  btypes n Γv m1 m2 &&?
  bbodies n (map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|))
    (List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv) m1 m2.
Proof. rewrite vblock_S. reflexivity. Qed.

Definition lc_block (fuel : nat) : Prop :=
  forall Γ Γv ds es m1 m2 answer, vctx_ok P Γv Γ ->
  ∥ wf_local Σ (Γ ,,, fix_context ds) ∥ -> ∥ wf_local Σ (Γ ,,, fix_context es) ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥ ->
  block_of Γ m1 ds -> block_of Γ m2 es ->
  ∥ cumul_mfixpoint conv (compare_sort Σ Conv) Γ ds es ∥ ->
  vblock universes oracle P fuel Γv m1 m2 = Some answer -> answer = true.

Lemma btypes_complete n Γ Γv Δ1 Δ2
  (types : @B.lc_types cf _ Σ declarations P (vtypes universes oracle P n))
  (ok : vctx_ok P Γv Γ) :
  forall m1 ds, Forall2 (@SB.comp_held cf _ Σ declarations P Γ Δ1) m1 ds -> forall m2 es, Forall2 (@SB.comp_held cf _ Σ declarations P Γ Δ2) m2 es ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All2 (template_recursive_types (Σ := Σ) Γ) ds es ->
  forall answer, btypes n Γv m1 m2 = Some answer -> answer = true.
Proof.
  intros m1 ds h1. induction h1 as [|[[[na ty] r] b] d m1 ds c1 h1 ih]; intros m2 es h2 lt pairs answer computed.
  - depelim pairs. inversion h2; subst. vrows_in computed; cbn in computed. now injection computed.
  - depelim pairs. inversion h2 as [|[[[na' ty'] r'] b'] ? m2' ? c2 h2']; subst.
    destruct t as [tconv [er [ea sorts]]].
    destruct c1 as [-> [-> [hty _]]]. destruct c2 as [-> [-> [hty' _]]].
    cbn [btypes] in computed. rw er in computed. unfold eq_binder_annot in ea. rw ea in computed.
    rw Nat.eqb_refl ReflectEq.eqb_refl in computed. cbn [andb] in computed.
    inversion lt as [|? ? ld lt']; subst.
    destruct (def_type_typing (sq ld)) as [tyd].
    unfold template_and in computed.
    destruct (vtypes universes oracle P n Γv ty ty') as [b0|] eqn:test; [|discriminate].
    pose proof (types _ _ _ _ _ _ _ b0 ok tyd hty hty' tconv test). subst b0.
    exact (ih _ _ h2' lt' pairs answer computed).
Qed.

Lemma bbodies_complete n Γ ds es
  (terms : @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n))
  (hwf : wf_local Σ (Γ ,,, fix_context ds)) (hwf' : wf_local Σ (Γ ,,, fix_context es))
  (cc : conv_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es)) (len : #|ds| = #|es|)
  Γv' (ok' : vctx_ok P Γv' (Γ ,,, fix_context ds)) :
  forall m1 ds', Forall2 (@SB.comp_held cf _ Σ declarations P Γ (fix_context ds)) m1 ds' ->
  forall m2 es', Forall2 (@SB.comp_held cf _ Σ declarations P Γ (fix_context es)) m2 es' ->
  All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context es) e.(dbody) (lift0 #|fix_context es| e.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) (tSort d.(dsort)) ×
                  (Sort.is_sprop (template_relevance_sort d.(dname).(binder_relevance)) = Sort.is_sprop d.(dsort)))
    ds' es' ->
  All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv d.(dbody) e.(dbody)
      (lift0 #|fix_context ds| d.(dtype))) ds' es' ->
  forall answer, bbodies n (L.fresh_args P #|Γ| (fix_context ds)) Γv' m1 m2 = Some answer -> answer = true.
Proof.
  pose proof (assum := SB.assumptions_fix_context ds).
  pose proof (assum' := SB.assumptions_fix_context es).
  assert (fresh_eq : L.fresh_args P #|Γ| (fix_context ds) = L.fresh_args P #|Γ| (fix_context es)).
  { apply SB.fresh_args_length. now rw !fix_context_length. }
  intros m1 ds' h1. induction h1 as [|[[[na ty] r] b] d m1 ds' c1 h1 ih]; intros m2 es' h2 pairs bodies answer computed.
  - depelim pairs. inversion h2; subst. vrows_in computed; cbn in computed. now injection computed.
  - depelim pairs. depelim bodies. inversion h2 as [|[[[na' ty'] r'] b'] ? m2' ? c2 h2']; subst.
    match goal with h : _ × _ |- _ => destruct h as [td [te_own [te [sorted rel]]]] end.
    cbn [bbodies] in computed.
    destruct (L.apply n P b (L.fresh_args P #|Γ| (fix_context ds))) as [v1|] eqn:a1; [|discriminate].
    destruct (L.apply n P b' (L.fresh_args P #|Γ| (fix_context ds))) as [v2|] eqn:a2; [|discriminate].
    unfold template_and in computed.
    destruct (vcompare universes oracle P n Γv' ty
      (template_relevance_sort na.(binder_relevance)) v1 v2) as [b0|] eqn:test; [|discriminate].
    destruct c1 as [-> [_ [hty cl1]]]. destruct c2 as [_ [_ [_ cl2]]].
    rw fresh_eq in a2.
    destruct (L.closure_enter_holds env n P Γ (fix_context ds) b _ _ v1 cl1 assum hwf td a1) as [[u1 [hu1 cu1]]].
    destruct (L.closure_enter_holds env n P Γ (fix_context es) b' _ _ v2 cl2 assum' hwf' te_own a2) as [[u2 [hu2 cu2]]].
    pose proof (hu2' := L.holds_conv_ctx env P _ _ v2 u2 hu2 (proj1 ok') hwf cc).
    pose proof (cu2' := conv_retarget (wfΣ := wfΣ)
      (context_conversion_cumulSpec0 (wfΣ := wfΣ) cc hwf cu2) te).
    pose proof (hA := L.holds_lift env P Γ (fix_context ds) ty _ hty assum hwf).
    pose proof (tu1 := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
    pose proof (whole := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ cu1)
      (value_trans_chain wfΣ c cu2')).
    pose proof (terms _ _ _ _ _ _ _ _ _ _ b0 ok' sorted rel hA hu1 hu2' whole test). subst b0.
    exact (ih _ _ h2' pairs bodies answer computed).
Qed.

Theorem lc_block_step n :
  @B.lc_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @B.lc_types cf _ Σ declarations P (vtypes universes oracle P n) ->
  lc_block (S n).
Proof.
  intros terms types Γ Γv ds es m1 m2 answer ok [hwf] [hwf'] [lt] [rt] [lb] [rb] bo1 bo2 [mfix] computed.
  pose proof (held1 := @SB.block_comps cf _ Σ declarations P Γ m1 ds bo1). pose proof (held2 := @SB.block_comps cf _ Σ declarations P Γ m2 es bo2).
  rw vblock_S_passes in computed. unfold template_and in computed.
  assert (typesok : All2 (template_recursive_types (Σ := Σ) Γ) ds es).
  { eapply All2_impl; [exact mfix|]. intros d e [tconv [_ [er [ea sorts]]]]. exact (tconv, (er, (ea, sorts))). }
  destruct (btypes n Γv m1 m2) as [b0|] eqn:tys; [|discriminate].
  pose proof (btypes_complete n Γ Γv _ _ types ok m1 ds held1 m2 es held2 lt typesok b0 tys). subst b0.
  pose proof (len1 := Forall2_length held1).
  pose proof (lenT := All2_length typesok).
  assert (pairs : ∥ All2 (fun d e => typing Σ (Γ ,,, fix_context ds) d.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context es) e.(dbody) (lift0 #|fix_context es| e.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ×
                  typing Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) (tSort d.(dsort)) ×
                  (Sort.is_sprop (template_relevance_sort d.(dname).(binder_relevance)) = Sort.is_sprop d.(dsort)))
    ds es ∥).
  { apply SB.All2_of_nth; [exact lenT|]. intros k d e at_left at_right.
    pose proof (declared := All_nth_error _ _ _ _ _ lt at_left).
    destruct (def_type_typing (sq declared)) as [sortedd].
    destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb at_left))) as [ld].
    destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sortedd)) as [lifted].
    destruct (template_recursive_body_retyping wfΣ (sq hwf) (sq typesok) (sq lt) (sq lb) (sq rb)
      at_left at_right) as [rd].
    destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ rb at_right))) as [rown].
    exact (sq (ld, (rown, (rd, (lifted, template_binder_relevance_sort declared))))). }
  destruct pairs as [pairs].
  assert (exs : map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|) = L.fresh_args P #|Γ| (fix_context ds)).
  { unfold L.fresh_args. rw fix_context_length -len1 (proj1 (proj2 ok)). reflexivity. }
  rw exs in computed.
  destruct (recursive_contexts_conv (sq wfΣ) (sq hwf) (sq (All2_impl typesok
    (fun d e '(converted, (_, (annots, sorts))) =>
      (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))))))) as [cc].
  assert (bodies : All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv d.(dbody) e.(dbody)
      (lift0 #|fix_context ds| d.(dtype))) ds es).
  { eapply All2_impl; [exact mfix|]. intros d e [_ [body _]]. exact body. }
  exact (bbodies_complete n Γ ds es terms hwf hwf' cc lenT
    _ (SB.vctx_ok_block wfΣ hInj translated P Γ Γv _ m1 ds ok held1 hwf) m1 ds held1 m2 es held2 pairs bodies answer computed).
Qed.

(** ** The frames of two neutral spines *)

(** Two frame lists on two holes, frame by frame, with the components
    related as [declarative_neutral_agree] relates them ([dna_app]'s
    arguments, [dna_proj]'s projection, [dna_case]'s predicate and
    branches); the holes themselves are related by the walk. *)
Inductive fagree (Γ : context) : term -> list (vframe L.value) -> term -> term -> list (vframe L.value) -> term -> Type :=
| fa_nil x1 x2 : fagree Γ x1 [] x1 x2 [] x2
| fa_app x1 x2 vs ws zs1 zs2 K1 K2 t u :
    Forall2 (fun v a => holds P Γ v a) vs (map aa_arg zs1) ->
    Forall2 (fun v a => holds P Γ v a) ws (map aa_arg zs2) ->
    All2 (fun a b => ∑ A, cumulSpec0 typing Σ Γ Conv a b A) (map aa_arg zs1) (map aa_arg zs2) ->
    fagree Γ (mkApps x1 zs1) K1 t (mkApps x2 zs2) K2 u ->
    fagree Γ x1 (FApp vs :: K1) t x2 (FApp ws :: K2) u
| fa_proj x1 x2 p u1 pars1 s1 u2 pars2 s2 K1 K2 t u :
    fagree Γ (tProj p u1 pars1 s1 x1) K1 t (tProj p u2 pars2 s2 x2) K2 u ->
    fagree Γ x1 (FProj p :: K1) t x2 (FProj p :: K2) u
| fa_case x1 x2 ci p p' brs brs' mdecl idecl pars inv pred bvs pars' inv' pred' bvs' typs K1 K2 t u :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_of Γ ci p brs mdecl idecl pars inv pred bvs ->
    case_of Γ ci p' brs' mdecl idecl pars' inv' pred' bvs' ->
    compare_sort Σ Conv p.(psort) p'.(psort) ->
    cumul_predicate conv (compare_universe Σ Conv) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) p.(psort) ->
    cumul_branches conv Γ p brs brs' typs ->
    fagree Γ (tCase ci p x1 brs) K1 t (tCase ci p' x2 brs') K2 u ->
    fagree Γ x1 (FCase ci p.(puinst) pars (Some inv) (map decl_name p.(pcontext)) pred bvs :: K1) t
      x2 (FCase ci p'.(puinst) pars' (Some inv') (map decl_name p'.(pcontext)) pred' bvs' :: K2) u.

Lemma fagree_frames {Γ x1 K1 t x2 K2 u} : fagree Γ x1 K1 t x2 K2 u ->
  frames_of Γ x1 K1 t × frames_of Γ x2 K2 u.
Proof.
  induction 1 as [x1 x2|x1 x2 vs ws zs1 zs2 K1 K2 t u h1 h2 _ _ [f1 f2]
    |x1 x2 p u1 pars1 s1 u2 pars2 s2 K1 K2 t u _ [f1 f2]
    |x1 x2 ci p p' brs brs' mdecl idecl pars inv pred bvs pars' inv' pred' bvs' typs K1 K2 t u hd c1 c2 _ _ _ _ [f1 f2]].
  - split; constructor.
  - split; econstructor; eassumption.
  - split; econstructor; eassumption.
  - split; econstructor; eassumption.
Qed.

Definition lc_frames (fuel : nat) : Prop :=
  forall Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U answer, vctx_ok P Γv Γ ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> holds P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ fagree Γ x1 K1 t x2 K2 u ∥ -> typing Σ Γ t T -> typing Σ Γ u U ->
  vframes universes oracle P fuel Γv m w Kw Kr ty cur K1 K2 = Some answer -> answer = true.

(** [lc_frames] on two case frames ahead (part C2). *)
Definition lc_case_frames (fuel : nat) : Prop :=
  forall Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U answer, SC.case_pair K1 K2 -> vctx_ok P Γv Γ ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> holds P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ fagree Γ x1 K1 t x2 K2 u ∥ -> typing Σ Γ t T -> typing Σ Γ u U ->
  vframes universes oracle P fuel Γv m w Kw Kr ty cur K1 K2 = Some answer -> answer = true.

(** [lc_frames] with the type value held at a term convertible to the
    hole's type. *)
Lemma lc_frames_at_origin n (frames : lc_frames n) Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F F' X c t u T U answer :
  vctx_ok P Γv Γ -> vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> holds P Γ ty F' -> cumulSpec0 typing Σ Γ Conv F F' X ->
  cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ fagree Γ x1 K1 t x2 K2 u ∥ -> typing Σ Γ t T -> typing Σ Γ u U ->
  vframes universes oracle P n Γv m w Kw Kr ty cur K1 K2 = Some answer -> answer = true.
Proof.
  intros ok walk nk x1F mty FF' x12 heldc x1c fa tT uU computed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
  pose proof (FF := conv_retarget (wfΣ := wfΣ) FF' sortedF).
  pose proof (x1F' := typing_conv_type wfΣ x1F FF).
  exact (frames Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F' c t u T U answer ok walk nk x1F' mty
    (conv_retarget (wfΣ := wfΣ) x12 x1F') heldc (conv_retarget (wfΣ := wfΣ) x1c x1F') fa tT uU computed).
Qed.

Theorem lc_frames_step n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @lv_args cf _ Σ declarations oracle P n ->
  lc_args n -> lc_frames n -> lc_case_frames (S n) -> lc_frames (S n).
Proof.
  intros reduce sargs args frames cases Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U answer
    ok walk nk x1F mty agreed heldc x1c [fa] tT uU computed.
  pose proof (ptyped := SC.proj_type_typed_holds wfΣ).
  destruct fa as [x1 x2|x1 x2 xs ys zs1 zs2 K1 K2 t u m1 m2 pairs fa
    |x1 x2 p u1 pars1 s1 u2 pars2 s2 K1 K2 t u fa
    |x1 x2 ci p p' brs brs' mdecl idecl pars inv pred bvs pars' inv' pred' bvs' typs K1 K2 t u hd c1 c2 hs hp hb fa].
  - vrows_in computed; cbn in computed. now injection computed.
  - (* application frames *)
    pose proof (l1 := Forall2_length m1). pose proof (l2 := Forall2_length m2).
    pose proof (l12 := All2_length pairs). rw !length_map in l1 l2 l12.
    vrows_in computed; simpl in computed.
    replace (Nat.eqb #|xs| #|ys|) with true in computed by (symmetry; apply Nat.eqb_eq; lia).
    destruct (fagree_frames fa) as [fo1' fo2'].
    destruct (SC.frames_typed wfΣ P fo1' tT) as [T1 [ty1]].
    destruct (SC.frames_typed wfΣ P fo2' uU) as [U1 [ty2]].
    destruct (vargs universes oracle P n Γv ty cur xs ys) as [[[ty' cur']|]|] eqn:va;
      try discriminate.
    2:{ destruct (args Γ Γv x1 x2 F zs1 zs2 _ _ ty cur xs ys ok x1F mty agreed ty1 ty2
          m1 m2 (sq pairs) c heldc x1c va). }
    destruct (vnorm_app_inv Kr xs K1 nk) as [ekr nk'].
    destruct (vapp_run Kr) as [Ks Kr'] eqn:run. cbn [fst snd] in ekr, nk'.
    pose proof (lf := vapp_run_let_free declarations Kr). rw run in lf. cbn [fst] in lf.
    rw -ekr in walk. pose proof (walk' := vwalk_step _ _ _ _ _ _ _ _ _ lf walk).
    destruct (sargs Γ Γv x1 x2 F zs1 zs2 T1 U1 ty cur xs ys ty' cur' ok x1F mty agreed ty1 ty2
      m1 m2 va c heldc x1c) as [[spine] [T' [c' [mT' [[tT'] [heldc' [x1c']]]]]]].
    exact (frames Γ Γv m w (Kw ++ Ks) Kr' ty' cur' K1 K2 (mkApps x1 zs1) (mkApps x2 zs2) T' c' t u T U answer ok
      walk' nk' tT' mT' (conv_retarget (wfΣ := wfΣ) spine tT') heldc' x1c' (sq fa) tT uU computed).
  - (* projection frames *)
    vrows_in computed; simpl in computed. rw ReflectEq.eqb_refl in computed.
    destruct (fagree_frames fa) as [fo1' fo2'].
    destruct (vreduce universes oracle P n Γv true ty) as [[ty0 hK_red]|] eqn:red; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ red) as e_red; subst hK_red.
    destruct (L.view P ty0) as [h K] eqn:view0.
    destruct h as [| | | ind ui | | | | | |]; try discriminate.
    destruct (vsplit_args (vnorm K)) as [pars0|] eqn:split0; [|discriminate].
    rw (vdecl_ind_eq P Γ ty0 ind ui K (proj1 ok) view0) in computed.
    destruct (template_inductive declarations ind) as [[md id]|] eqn:tind; [|discriminate].
    destruct (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)) as [pdT|] eqn:tproj; [|discriminate].
    destruct (L.dinject P (DProjTy ty0 p.(proj_arg)) 0 #|Γv| (cur :: List.rev (firstn p.(proj_npars) pars0)))
      as [pty|] eqn:inj; [|discriminate].
    rw (L.dinject_proj P Γ ty0 ind ui K md id _ pdT #|Γv| _ (proj1 ok) view0 tind tproj) in inj.
    destruct (L.inject P #|Γv| [cur] (Ast.tProj p (Ast.tRel 0))) as [cur'|] eqn:pl; [|discriminate].
    destruct (vnorm_other_inv Kr (FProj p) K1 nk (fun h => h)) as [_ nk'].
    rw -(firstn_skipn 1 Kr) in walk.
    assert (lf : Forall (@vlet_free declarations) (firstn 1 Kr)).
    { destruct Kr as [|G Kr0]; cbn; constructor; [|constructor].
      destruct (vnorm_other_inv _ _ _ nk (fun h => h)) as [e _]. injection e as ->. reflexivity. }
    pose proof (walk' := vwalk_step _ _ _ _ _ _ _ _ _ lf walk).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
    destruct (reduce true Γ Γv F (tSort sF) ty ty0 _ ok sortedF mty red) as [[[H [mH FH]]] [m0 fixed]].
    pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ FH).2).
    destruct (view_holds_at wfΣ hInj translated m0 P Γ ty0 H _ _ mH fixed view0) as [[vo] _].
    destruct (SC.view_of_ind P vo) as [argsH [vs [K' [eK [hvs foH]]]]].
    destruct (SC.vsplit_shape _ _ split0) as [fapps vals].
    rw SC.fapp_values_vnorm in vals. apply SC.vnorm_fapps in fapps.
    assert (shapeK' : Forall SC.isfapp K' /\ concat (map SC.fapp_values K) = vs ++ concat (map SC.fapp_values K')).
    { subst K. destruct vs as [|v0 vs]; cbn [L.app_frame] in fapps |- *.
      - now split.
      - inversion fapps as [|? ? _ rest]; subst. now split. }
    destruct shapeK' as [fapps' valsK].
    destruct (SC.fapps_frames P fapps' foH) as [zs [eH hzs]].
    subst H. pose proof (SC.ind_spine_nil wfΣ hInj sortedH) as ->.
    inversion hzs as [nilK|]. rw -nilK app_nil_r in valsK. rw valsK in vals. subst pars0.
    cbn [mkApps] in sortedH, FH, mH.
    destruct (SC.frames_typed wfΣ P fo1' tT) as [X1 [tt1]].
    destruct (SC.frames_typed wfΣ P fo2' uU) as [X2 [tt2]].
    destruct (inversion_tProj (wfΣ := wfΣ) tt1) as [md1 [id1 [cd1 [pd1 [declared [_ [x1I _]]]]]]].
    assert (x1H : typing Σ Γ x1 (tInd ind ui argsH)).
    { eapply type_Cumul; [exact x1F|exact sortedH|exact FH]. }
    destruct (annotated_typing_boundary (wfΣ := wfΣ) x1I) as [sI sortedI].
    pose proof (same_ind := property1_ind_same hInj Γ _ _ _ _ _ _ _ _ _ sortedI sortedH
      (ComputationalSoundness.chain_comparison_at_sort wfΣ (typing_unique wfΣ Γ x1 _ _ x1I x1H) sortedI)).
    subst ind.
    destruct (template_projection_retyping wfΣ hInj tt1 declared x1H) as [count _].
    pose proof (walkH := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
      (proj1 (proj1 declared)) sortedH).
    rw (projection_parameter_telescope wfΣ declared ui) in walkH.
    pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ x1c).2).
    assert (cH : typing Σ Γ c (tInd p.(proj_ind) ui argsH)).
    { eapply type_Cumul; [exact cF|exact sortedH|exact FH]. }
    pose proof (pj := declared_projection_typing (wfΣ := wfΣ) declared cH count walkH).
    destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated (proj1 (proj1 declared)))
      as [[rmd [rid [[block body] lookup]]]|pending]; [|StagedAgree.agree_pending_contra pending].
    rw lookup in tind. injection tind as <- <-.
    rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map
      (proj1 (proj2 declared)) in tproj.
    cbn [option_map] in tproj. injection tproj as <-. cbn [trans_projection_body Ast.Env.proj_type] in inj.
    rw -(proj2 (proj2 declared)) -count -(Forall2_length hvs) firstn_all in inj.
    rw -trans_subst_instance (proj1 (proj2 ok)) in inj.
    destruct (ptyped Γ p md1 id1 cd1 pd1 ui argsH c declared cH count walkH) as [Ξ [TΞ [subΞ [tyΞ assΞ]]]].
    destruct (L.inject_holds env P Γ _ (c :: List.rev argsH) Ξ _ TΞ pty (proj1 ok)
      (env_holds_of_Forall2 _ _ _ _ _ ltac:(constructor; [exact heldc|exact (Forall2_rev _ _ _ _ _ hvs)]))
      (SC.env_lets_assumptions _ _ _ _ assΞ) subΞ tyΞ inj) as [[Fp [mpty Fpconv]]].
    pose (self := {| binder_name := nAnon; binder_relevance := relevance_of_sort sF |}).
    assert (judge : lift_typing typing Σ Γ (j_vass_s self (tInd p.(proj_ind) ui argsH) sF)).
    { split; [exact tt|]. exists sF. split; [exact sortedH|]. now split. }
    pose proof (wfΓ' := localenv_cons_abs (typing_wf_local sortedH) judge).
    pose proof (lifted := weakening Σ Γ [vass self sF (tInd p.(proj_ind) ui argsH)] _ _ wfΣ wfΓ' pj).
    cbn [lift] in lifted.
    destruct (inversion_tProj (wfΣ := wfΣ) lifted) as [md2 [id2 [cd2 [pd2 [declared2 [_ [_ [count2 [walk2 _]]]]]]]]].
    destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared2) as [<- [<- [<- <-]]].
    assert (rel0 : typing Σ (Γ ,, vass self sF (tInd p.(proj_ind) ui argsH)) (tRel 0)
      (tInd p.(proj_ind) ui (map (lift 1 0) argsH))).
    { exact (type_Rel Σ _ 0 _ wfΓ' eq_refl). }
    pose proof (pj0 := declared_projection_typing (wfΣ := wfΣ) declared rel0 count2 walk2).
    assert (cur_term : subst0 [c] (tProj p ui (map (lift 1 0) argsH) (subst_instance_sort ui (proj_sort pd1)) (tRel 0))
      = tProj p ui argsH (subst_instance_sort ui (proj_sort pd1)) c).
    { cbn. rw Nat.sub_0_r. cbn [nth_error]. rw lift0_id map_map. f_equal. rw -{2}(map_id argsH). apply map_ext. intro a.
      now apply simpl_subst_k. }
    rw (proj1 (proj2 ok)) in pl.
    change (Ast.tProj p (Ast.tRel 0)) with
      (trans (tProj p ui (map (lift 1 0) argsH) (subst_instance_sort ui (proj_sort pd1)) (tRel 0))) in pl.
    destruct (L.inject_holds env P Γ [cur] [c] [vass self sF (tInd p.(proj_ind) ui argsH)] _ _ cur'
      (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ ltac:(constructor; [exact heldc|constructor]))
      (env_lets_vass P _ _ _ _ _ _ _ (env_lets_nil P _ _)) (subslet_ass_tip cH) pj0 pl) as [[c' [mc' c'conv]]].
    rw cur_term in c'conv.
    destruct (template_projection_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ x1c) atX))
      _ _ pj tt1) as [pjx1].
    pose proof (x1nT := (cumul_typing wfΣ _ Conv _ _ _ pjx1).2).
    destruct (template_projection_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
      _ _ x1nT tt2) as [x1x2n].
    pose proof (x1c' := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ pjx1)
      (conv_retarget (wfΣ := wfΣ) c'conv (cumul_typing wfΣ _ Conv _ _ _ pjx1).1)).
    exact (lc_frames_at_origin n frames Γ Γv m w _ _ pty cur' K1 K2 _ _ _ _ _ _ t u T U answer ok walk' nk' x1nT mpty
      Fpconv x1x2n mc' x1c' (sq fa) tT uU computed).
  - (* case frames with stored indices: part C2 *)
    exact (cases Γ Γv m w Kw Kr ty cur (FCase ci p.(puinst) pars (Some inv) (map decl_name p.(pcontext)) pred bvs :: K1)
      (FCase ci p'.(puinst) pars' (Some inv') (map decl_name p'.(pcontext)) pred' bvs' :: K2) x1 x2 F c t u T U answer I ok walk nk x1F mty agreed heldc x1c
      (sq (fa_case Γ x1 x2 ci p p' brs brs' mdecl idecl pars inv pred bvs pars' inv' pred' bvs' typs K1 K2 t u
        hd c1 c2 hs hp hb fa)) tT uU computed).
Qed.

End Walks.
End ValueDriverCompleteC.
