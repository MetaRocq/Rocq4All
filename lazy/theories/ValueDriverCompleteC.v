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
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete
  PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv
  PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive TemplateConversionSyntactic
  TemplateConversionSpine TemplateFixpointCompleteness PCUICSafeConversionComplete
  TemplateConversionEnvironment TemplateConversionRecordTelescope TemplateConversionContexts
  TemplateConversionCase TemplateConversionCaseSimulation PCUICConstructorType TemplateCaseTyping
  PCUICCaseParameters TemplateCaseCompleteness TemplateConversionCaseTelescope
  TemplateConversionGlobalPositive TemplateConversionCasePositive TemplateConversionProjection
  TemplateConversionPositiveHeadAgreement PCUICSafeConversionView TemplateSyntaxEquality
  TemplateConversionCorrectness TemplateElaborationCompleteness
  TemplateConversionInferenceSoundness TemplateConversionCoherence TemplateProjectionCompleteness.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundB ValueDriverSoundC
  ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF ValueDriverVerdict ValueDriverCompleteA
  ValueDriverCompleteA2 ValueDriverCompleteB.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteC (L : VALUE_ENGINE).
Module B := ValueDriverCompleteB L.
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation block_of := (@L.block_of cf Σ declarations P).
Local Abbreviation case_of := (@L.case_of cf Σ declarations P).
Local Abbreviation vwalk := (@vwalk cf Σ declarations P).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Local Abbreviation conv := (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A).

Lemma vtelescope_cons n Γv vals d tel xs ys :
  vtelescope declarations universes oracle P (S n) Γv vals (d :: tel) xs ys =
  match d.(TemplateBasicAst.decl_body) with
  | Some b => let* bv := L.inject P #|Γv| vals b in
    vtelescope declarations universes oracle P n Γv (bv :: vals) tel xs ys
  | None =>
    match xs, ys with
    | x :: xs, y :: ys =>
      let* ty := L.inject P #|Γv| vals d.(TemplateBasicAst.decl_type) in
      template_and (vcompare declarations universes oracle P n Γv ty
        (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y)
        (fun _ => vtelescope declarations universes oracle P n Γv (x :: vals) tel xs ys)
    | _, _ => Some false
    end
  end.
Proof. reflexivity. Qed.

(** ** The telescope *)
Definition lc_telescope (fuel : nat) : Prop :=
  forall Γ Γv tel Δ s ws ws' vals xs ys answer, vctx_ok P Γv Γ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst conv Γ ws ws' (subst_telescope s 0 tel) ∥ ->
  @L.env_holds cf Σ declarations P Γ Δ vals s ->
  L.env_lets P #|Γ| Δ vals ->
  Forall2 (fun v t => holds P Γ v t) xs ws ->
  Forall2 (fun v t => holds P Γ v t) ys ws' ->
  vtelescope declarations universes oracle P fuel Γv vals (trans_local tel) xs ys = Some answer ->
  answer = true.

Theorem lc_telescope_step n :
  @B.lc_terms cf Σ declarations P (vcompare declarations universes oracle P n) ->
  lc_telescope n -> lc_telescope (S n).
Proof.
  intros terms tail Γ Γv tel Δ s ws ws' vals xs ys answer ok hsub hwf [related] hvals hlets hxs hys computed.
  pose proof (same := proj1 (proj2 ok)). pose proof (cok := proj1 ok).
  destruct tel as [|decl tel].
  - depelim related. inversion hxs; subst. inversion hys; subst.
    cbn in computed. now injection computed.
  - rw subst_telescope_cons in related.
    destruct decl as [na [body|] T sd]; cbn in related.
    + cbn [trans_local map] in computed. rw vtelescope_cons in computed.
      cbn [trans_local map trans_decl option_map TemplateBasicAst.decl_body vdef decl_body] in computed.
      destruct (L.inject P #|Γv| vals (trans body)) as [bv|] eqn:inj; [|discriminate computed].
      rw same in inj.
      depelim related.
      pose proof (e := subst_app_telescope [subst s 0 body] s 0 tel). cbn in e.
      rw -e in related.
      exact (tail Γ Γv tel (Δ ,, vdef na sd body T) (subst0 s body :: s) ws ws' (bv :: vals) xs ys answer ok
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf) (sq related)
        (env_holds_cons P Γ Δ vals s (vdef na sd body T) bv _ hvals (fun e => ltac:(discriminate e)))
        (env_lets_vdef P _ _ _ _ _ _ _ _ hlets inj) hxs hys computed).
    + depelim related.
      pose proof (e := subst_app_telescope [i] s 0 tel). cbn in e.
      rw -e in related.
      inversion hxs as [|x ? xs0 ? hx hxs']; subst.
      inversion hys as [|y ? ys0 ? hy hys']; subst.
      cbn [trans_local map] in computed. rw vtelescope_cons in computed.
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
      pose proof (sorted := (cumul_typing wfΣ _ Conv _ _ _ convT).2).
      pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ c).
      pose proof (ti := typing_conv_type wfΣ typed.1 convT).
      pose proof (ti' := typing_conv_type wfΣ typed.2 convT).
      unfold template_and in computed.
      destruct (vcompare declarations universes oracle P n Γv ty
        (template_relevance_sort na.(binder_relevance)) x y) as [b|] eqn:head_test; [|discriminate computed].
      pose proof (yes := terms _ _ _ _ _ _ _ _ _ _ _ ok sorted (prefix_head_relevance hw) meaning hx hy
        (conv_retarget (wfΣ := wfΣ) c ti) head_test).
      subst b.
      exact (tail Γ Γv tel (Δ ,, vass na sd T) (i :: s) inst inst' (x :: vals) xs0 ys0 answer ok
        (prefix_extend hsub (sq typed.1) (sq typed.1) (sq (cumul_Refl typing Σ Γ Conv _ _ typed.1)))
        (prefix_tail_wf (sq hw)) (sq related)
        (env_holds_cons P Γ Δ vals s _ x i hvals (fun _ => hx))
        (env_lets_vass P _ _ _ _ _ _ _ hlets) hxs' hys' computed).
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
  vargs declarations universes oracle P fuel Γv ty cur xs ys = Some None -> False.

Theorem lc_args_step n :
  @lv_reduce cf Σ declarations oracle P n ->
  @B.lc_terms cf Σ declarations P (vcompare declarations universes oracle P n) ->
  lc_args n -> lc_args (S n).
Proof.
  intros reduce terms args.
  intros Γ Γv f g F zs1 zs2 T U ty cur xs ys ok fF mty agreed left right m1 m2 [pairs]
    c heldc fc computed.
  destruct xs as [|x xs], ys as [|y ys].
  - cbn in computed. discriminate computed.
  - destruct zs1 as [|a zs1]; [|inversion m1]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn in pairs. inversion pairs.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [|inversion m2].
    cbn in pairs. inversion pairs.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn [map] in m1, m2, pairs.
    inversion m1 as [|? ? ? ? mx m1']; subst. inversion m2 as [|? ? ? ? my m2']; subst.
    inversion pairs as [|? ? ? ? [A0 ab] pairs']; subst.
    simpl in computed.
    destruct (vreduce declarations universes oracle P n Γv true ty) as [ty0|] eqn:red; [|discriminate].
    destruct (L.view P ty0) as [h K] eqn:view0.
    destruct h; try discriminate. destruct K; [|discriminate].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [s sortedF].
    destruct (reduce true Γ Γv F (tSort s) ty ty0 ok sortedF mty red) as [[[H [mH converted]]] fixed].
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
    destruct (vcompare declarations universes oracle P n Γv dom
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

End Walks.
End ValueDriverCompleteC.
