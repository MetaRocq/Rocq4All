(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (C): the argument spine, the frames, and the level and
    constant heads of the value-level driver

    The steps [lv_args (S n)] and [lv_frames (S n)] of the level facts of
    [ValueDriverSound] (Part 3), and the soundness of [vneutral]'s level
    and constant cases from [lv_frames n].  [lv_args_step] is the value-level
    copy of [TemplateConversionAgreements.TemplateConversionPositive.template_compare_argument_spine_accepts]:
    the head's type is exposed by [vreduce] (its origin from [lv_reduce]),
    read as a product by [vprod_view], and the codomain is instantiated by
    [L.closure_subst_holds].  The frames are the annotated ones of the
    spec's [frames_of]; the projection frame needs the projection's
    declared type typed in its declaration context ([proj_type_typed],
    proved here). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst
  PCUICAnnotatedSpine PCUICSubslet PCUICWeakeningTyp PCUICAnnotatedSmash PCUICCaseInstantiation
  PCUICClosed PCUICSigmaCalculus.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICInstConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.Lazy Require Import PCUICRetainedLemmas.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  TemplateProjectionCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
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
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionAgreements.TemplateConversionGlobalPositive
  TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionCoherence TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateConversionSimulations.TemplateConversionProjection
  TemplateProjectionCompleteness.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch.
From MetaRocq.LazyLegacy Require TemplateAnnotationSearchFuel.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundC (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import D := ValueDriverSound L G.

(** ** Facts on frame lists *)

(** The values of the application frames. *)
Definition fapp_values (F : vframe L.value) : list L.value :=
  match F with FApp a => a | _ => [] end.

(** [vnorm] keeps them. *)
Lemma fapp_values_vnorm (K : list (vframe L.value)) :
  concat (map fapp_values (vnorm K)) = concat (map fapp_values K).
Proof.
  induction K as [|F K ih]; [reflexivity|].
  destruct F as [xs| | |].
  2,3,4: cbn [vnorm map concat]; now rw ih.
  cbn [vnorm]. destruct (vnorm K) as [|[ys| | |] K'] eqn:nk.
  all: cbn [map concat fapp_values] in *; rw -ih; cbn [map concat fapp_values]; try reflexivity.
  now rw app_assoc.
Qed.


Definition isfapp (F : vframe L.value) : Prop := match F with FApp _ => True | _ => False end.

Lemma vnorm_fapps (K : list (vframe L.value)) : Forall isfapp (vnorm K) -> Forall isfapp K.
Proof.
  induction K as [|F K ih]; intro all; [constructor|].
  destruct F as [xs| | |]; cbn [vnorm] in all.
  2,3,4: inversion all as [|? ? f _]; contradiction.
  constructor; [exact I|]. apply ih.
  destruct (vnorm K) as [|[ys| | |] K']; inversion all as [|? ? f rest]; subst.
  all: first [exact rest | (constructor; [exact I|exact rest]) | constructor].
Qed.

Lemma vsplit_shape (K : list (vframe L.value)) args :
  vsplit_args K = Some args -> Forall isfapp K /\ concat (map fapp_values K) = args.
Proof.
  destruct K as [|[a| | |] [|? ?]]; cbn; try discriminate.
  - intros [= <-]. split; constructor.
  - intros [= <-]. split; [constructor; [exact I|constructor]|]. now rw app_nil_r.
Qed.

Section C.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation lv_frames := (@lv_frames cf _ Σ declarations oracle P).
Local Abbreviation vwalk := (@vwalk cf _ Σ declarations P).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations P).
Local Abbreviation head_of := (@L.head_of cf _ Σ declarations P).

(** *** Inversions of the annotated frames, heads and views *)

Lemma frames_nil_inv {Γ x t} : frames_of Γ x [] t -> t = x.
Proof. intro fo. now inversion fo. Qed.

Lemma frames_app_inv {Γ x vs K t} : frames_of Γ x (FApp vs :: K) t ->
  ∑ args, Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) × frames_of Γ (mkApps x args) K t.
Proof. intro fo. inversion fo; subst. eexists; split; eassumption. Qed.

Lemma frames_proj_inv {Γ x p K t} : frames_of Γ x (FProj p :: K) t ->
  ∑ u pars s, frames_of Γ (tProj p u pars s x) K t.
Proof. intro fo. inversion fo; subst. do 3 eexists; eassumption. Qed.

(** Consecutive application frames merged. *)
Lemma frames_vnorm {Γ x K t} : frames_of Γ x K t -> frames_of Γ x (vnorm K) t.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih].
  - constructor.
  - cbn [vnorm]. destruct (vnorm K) as [|[ys| | |] K'] eqn:nk.
    2: { destruct (frames_app_inv ih) as [args2 [hys fo2]].
         apply (L.fr_app P Γ x (vs ++ ys) (args ++ args2)).
         - rw map_app. now apply Forall2_app.
         - rw mkApps_app. exact fo2. }
    all: exact (L.fr_app P Γ x vs args _ t hvs ih).
  - cbn [vnorm]. exact (L.fr_proj P Γ x p u pars s _ t ih).
  - cbn [vnorm]. exact (L.fr_fix P Γ x fixapp na sA sB A B f _ t hf ih).
  - cbn [vnorm]. exact (L.fr_case P Γ x ci p brs mdecl idecl pars pinvs pred brs' _ t hd hc ih).
Qed.

(** The partial spine under any frames of a typed term is typed. *)
Lemma frames_typed {Γ x K t T} : frames_of Γ x K t -> typing Σ Γ t T ->
  exists X, ∥ typing Σ Γ x X ∥.
Proof.
  intros fo. revert T.
  induction fo as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros T0 tt.
  - exists T0. exact (sq tt).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (template_mkApps_components_typed tX) as [[F tF] _]. exists F. exact (sq tF).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (inversion_tProj (wfΣ := wfΣ) tX) as [md [id [cd [pd [_ [_ [tc _]]]]]]].
    eexists. exact (sq tc).
  - destruct (ih T0 tt) as [X [tX]]. eexists. exact (sq (annotated_app_argument tX)).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (case_node_data (sq wfΣ) hd (sq tX)) as [[_ [tc _]]]. eexists. exact (sq tc).
Qed.

(** Frames over an appended list: through the middle spine. *)
Lemma frames_split {Γ x K1 K2 t} : frames_of Γ x (K1 ++ K2) t ->
  ∑ y, frames_of Γ x K1 y × frames_of Γ y K2 t.
Proof.
  induction K1 as [|F K1 ih] in x |- *; intro fo.
  - exists x. split; [constructor|exact fo].
  - cbn [app] in fo. inversion fo; subst.
    + match goal with h : frames_of _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as [y [f1 f2]] end.
      exists y. split; [econstructor; eassumption|exact f2].
    + match goal with h : frames_of _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as [y [f1 f2]] end.
      exists y. split; [econstructor; eassumption|exact f2].
    + match goal with h : frames_of _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as [y [f1 f2]] end.
      exists y. split; [econstructor; eassumption|exact f2].
    + match goal with h : frames_of _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as [y [f1 f2]] end.
      exists y. split; [econstructor; eassumption|exact f2].
Qed.

(** Application frames only: the term is a spine of held arguments. *)
Lemma fapps_frames {Γ x K t} : Forall isfapp K -> frames_of Γ x K t ->
  exists zs, t = mkApps x zs /\
    Forall2 (fun v a => holds P Γ v a) (concat (map fapp_values K)) (map aa_arg zs).
Proof.
  intros shape fo. revert shape.
  induction fo as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intro shape.
  - exists []. split; [reflexivity|constructor].
  - inversion shape as [|? ? _ shape']; subst.
    destruct (ih shape') as [zs [-> hzs]].
    exists (args ++ zs). split; [now rw mkApps_app|].
    cbn [map concat fapp_values]. rw map_app. now apply Forall2_app.
  - inversion shape as [|? ? f0 _]; contradiction.
  - inversion shape as [|? ? f0 _]; contradiction.
  - inversion shape as [|? ? f0 _]; contradiction.
Qed.

(** A saturated inductive node is not applied. *)
Lemma ind_spine_nil {Γ i u args zs T} : typing Σ Γ (mkApps (tInd i u args) zs) T -> zs = [].
Proof.
  destruct zs as [|a zs]; [reflexivity|]. intro typed. exfalso.
  change (typing Σ Γ (mkApps (mkApp a (tInd i u args)) zs) T) in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] _].
  exact (template_product_head_not_saturated wfΣ hInj (annotated_app_head head)).
Qed.

Lemma view_of_rigid {Γ t h K hv} :
  match h with HInd _ _ | HConstruct _ _ _ | HFix _ _ => False | _ => True end ->
  view_of Γ t h K hv -> ∑ x B, head_of Γ x h × typing Σ Γ x B × frames_of Γ x K t.
Proof.
  intros r vo. destruct vo as [x B h K hv ho tx hx fo|i u args vs K hv hvs fo|i k u args vs K hv hvs fo|mfix mfix' idx B K hv D bl tx hx fl].
  - exists x, B. split; [exact ho|split; [exact tx|exact fo]].
  - cbn in r. contradiction.
  - cbn in r. contradiction.
  - cbn in r. contradiction.
Qed.

(** [view_of_rigid] with the head value held at the hole term. *)
Lemma view_of_rigid_held {Γ t h K hv} :
  match h with HInd _ _ | HConstruct _ _ _ | HFix _ _ => False | _ => True end ->
  view_of Γ t h K hv -> ∑ x B, head_of Γ x h × typing Σ Γ x B × holds P Γ hv x × frames_of Γ x K t.
Proof.
  intros r vo. destruct vo as [x B h K hv ho tx hx fo|i u args vs K hv hvs fo|i k u args vs K hv hvs fo|mfix mfix' idx B K hv D bl tx hx fl].
  - exists x, B. repeat split; assumption.
  - cbn in r. contradiction.
  - cbn in r. contradiction.
  - cbn in r. contradiction.
Qed.

(** v6.12: the view of a fixpoint head ([vo_fix]). *)
Lemma view_of_fix {Γ t m i K hv} : view_of Γ t (HFix m i) K hv ->
  ∑ mfix' B (D : frames_of Γ (tFix mfix' i) K t), @L.block_of cf _ Σ declarations P Γ m mfix' ×
    typing Σ Γ (tFix mfix' i) B × holds P Γ hv (tFix mfix' i) × L.fix_lead_ok mfix' i (L.frames_lead_args D).
Proof.
  intro vo. remember (HFix m i) as h eqn:eh.
  destruct vo as [x B h' K hv ho tx hx fo|i' u' args vs K' hv hvs fo|i' k u' args vs K' hv hvs fo|mfix mfix' idx B K hv D bl tx hx fl].
  - subst h'. inversion ho.
  - discriminate eh.
  - discriminate eh.
  - injection eh as -> ->. exists mfix', B, D. exact (bl, (tx, (hx, fl))).
Qed.

Lemma view_of_ind {Γ t i u K hv} : view_of Γ t (HInd i u) K hv ->
  ∑ args vs K', (K = L.app_frame vs K') × (Forall2 (fun v a => holds P Γ v a) vs args) ×
    frames_of Γ (tInd i u args) K' t.
Proof.
  intro vo. remember (HInd i u) as h eqn:eh.
  destruct vo as [x B h' K hv ho tx hx fo|i' u' args vs K' hv hvs fo|i' k u' args vs K' hv hvs fo|mfix mfix' idx B K hv D bl tx hx fl].
  - subst h'. inversion ho.
  - injection eh as -> ->. exists args, vs, K'. split; [reflexivity|split; [exact hvs|exact fo]].
  - discriminate eh.
  - discriminate eh.
Qed.

Lemma head_level_inv {Γ x l} : head_of Γ x (HLevel l) -> (x = tRel (#|Γ| - 1 - l)) /\ l < #|Γ|.
Proof. intro ho. inversion ho; subst. now split. Qed.

Lemma head_const_inv {Γ x c u} : head_of Γ x (HConst c u) -> x = tConst c u.
Proof. intro ho. now inversion ho. Qed.

(** The head value of a level view holds the variable. *)
Lemma view_of_level_held {Γ t l K hv} : view_of Γ t (HLevel l) K hv -> holds P Γ hv (tRel (#|Γ| - 1 - l)).
Proof.
  intro vo. remember (HLevel l) as h eqn:eh.
  destruct vo as [x B h K hv ho tx hx fo| | |]; try discriminate eh. subst h.
  destruct (head_level_inv ho) as [-> _]. exact hx.
Qed.

Theorem lv_args_step n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_args cf _ Σ declarations oracle P n ->
  @lv_args cf _ Σ declarations oracle P (S n).
Proof.
  intros reduce terms args.
  intros Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur' ok fF mty agreed left right m1 m2 computed
    c heldc fc.
  destruct xs as [|x xs], ys as [|y ys].
  - destruct zs1 as [|a zs1]; [|inversion m1]. destruct zs2 as [|b zs2]; [|inversion m2].
    vrows_in computed; cbn in computed. injection computed as <- <-.
    split.
    + exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
    + exists F, c. split; [exact mty|split; [exact (sq fF)|split; [exact heldc|exact (sq fc)]]].
  - vrows_in computed; discriminate computed.
  - vrows_in computed; discriminate computed.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn [map] in m1, m2.
    inversion m1 as [|? ? ? ? mx m1']; subst. inversion m2 as [|? ? ? ? my m2']; subst.
    vrows_in computed; simpl in computed.
    destruct (vreduce universes oracle P n Γv true ty) as [[ty0 hK_red]|] eqn:red; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ red) as e_red; subst hK_red.
    destruct (L.view P ty0) as [h K] eqn:view0.
    destruct h; try discriminate. destruct K; [|discriminate].
    destruct (vcompare universes oracle P n Γv dom
      (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:cmp; try discriminate.
    destruct (L.apply n P cod [x]) as [ty2|] eqn:apcod; [|discriminate].
    destruct (L.apply n P cur [x]) as [cur2|] eqn:apcur; [|discriminate].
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
    destruct (terms Γ Γv A sa (template_relevance_sort na.(binder_relevance)) a.(aa_arg) b.(aa_arg)
      dom x y ok domain (template_binder_relevance_sort binder) a_new b_new mA mx my cmp) as [arguments].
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
    (* the current value at the argument: [c] applied with the left annotation *)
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
    exact (args Γ Γv (mkApp a f) (mkApp b g) B' zs1 zs2 T U ty2 cur2 xs ys ty' cur' ok prefix_B' mB'
      (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_B') left right m1' m2' computed c2 mc2 fc2).
Qed.


(** ** (C2) the frames *)

(** The declared type of a projection is typed in its declaration context
    (the record's parameters and the record itself), which the scrutinee
    and the parameters instantiate: what [inject_holds] asks of the
    projection type the driver injects.  A fact of PCUIC's metatheory (the
    projection context of upstream MetaRocq's [declared_projection_type]),
    proved below: the declaration context is the smashed parameters and the
    record binder, where [declared_projection_sorting] at the context's own
    variables types the projection type (the substitution is the identity
    on the closed type). *)
Lemma assumptions_of_assumption_context Δ : assumption_context Δ -> assumptions Δ.
Proof. induction 1; constructor; [reflexivity|assumption]. Qed.

(** [env_lets] holds vacuously on a let-free telescope. *)
Lemma env_lets_assumptions P0 d Ξ e : assumptions Ξ -> L.env_lets P0 d Ξ e.
Proof.
  intros a i decl b hn hb. apply nth_error_In in hn.
  rw (proj1 (Forall_forall _ _) a decl hn) in hb. discriminate hb.
Qed.

(** [lv_frames] with the type value held at a term convertible to the
    head's type (the origin form of [inject_holds]). *)
Lemma frames_at_origin n (frames : lv_frames n) Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F F' X c t u T U :
  vctx_ok P Γv Γ ->
  vframes universes oracle P n Γv m w Kw Kr ty cur K1 K2 = Some true ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> holds P Γ ty F' -> cumulSpec0 typing Σ Γ Conv F F' X ->
  cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ frames_of Γ x1 K1 t ∥ -> ∥ frames_of Γ x2 K2 u ∥ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros ok computed walk nk x1F mty FF' x12 heldc x1c fo1 fo2 tT uU.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
  pose proof (FF := conv_retarget (wfΣ := wfΣ) FF' sortedF).
  pose proof (x1F' := typing_conv_type wfΣ x1F FF).
  exact (frames Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F' c t u T U ok computed walk nk x1F' mty
    (conv_retarget (wfΣ := wfΣ) x12 x1F') heldc (conv_retarget (wfΣ := wfΣ) x1c x1F') fo1 fo2 tT uU).
Qed.

(** Two case frames ahead ([vcase_frame]); proved in part F. *)
Definition case_pair (K1 K2 : list (vframe L.value)) : Prop :=
  match K1, K2 with FCase _ _ _ _ _ _ _ :: _, FCase _ _ _ _ _ _ _ :: _ => True | _, _ => False end.

(** [lv_frames] on two case frames ahead. *)
Definition lv_case_frames (fuel : nat) : Prop :=
  forall Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U, case_pair K1 K2 -> vctx_ok P Γv Γ ->
  vframes universes oracle P fuel Γv m w Kw Kr ty cur K1 K2 = Some true ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> holds P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ frames_of Γ x1 K1 t ∥ -> ∥ frames_of Γ x2 K2 u ∥ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

Definition proj_type_typed : Type :=
  forall Γ p md id cd pd u pars c, declared_projection Σ p md id cd pd ->
  typing Σ Γ c (tInd p.(proj_ind) u pars) -> #|pars| = ind_npars md ->
  ctx_inst (typing Σ) Γ pars (List.rev (ind_params md)@[u]) ->
  ∑ Ξ T, subslet Σ Γ (c :: List.rev pars) Ξ × typing Σ (Γ ,,, Ξ) (proj_type pd)@[u] T × assumptions Ξ.

Lemma idsn_succ m : tRel 0 :: map (lift0 1) (idsn m) = idsn (S m).
Proof.
  induction m as [|m ih]; [reflexivity|].
  change (idsn (S m)) with (idsn m ++ [tRel m]).
  rw map_app app_comm_cons ih. reflexivity.
Qed.

Lemma subst_idsn_closed k t : closedn k t -> subst0 (idsn k) t = t.
Proof.
  intro cl. rw subst0_inst. transitivity (t.[ids]); [|apply subst_ids].
  apply (inst_ext_closed _ _ k t); [|exact cl].
  intros x lt. exact (subst_idsn_consn_lt lt).
Qed.

Lemma unfolded_assumptions Δ : assumption_context Δ -> unfolded_context_entries Δ = idsn #|Δ|.
Proof.
  induction Δ as [|d Δ ih]; intro ass; [reflexivity|].
  pose proof (hb := assumption_context_hd _ _ ass).
  cbn [unfolded_context_entries length]. rw hb (ih (assumption_context_tl _ _ ass)).
  exact (idsn_succ _).
Qed.

Lemma proj_type_typed_holds : proj_type_typed.
Proof.
  intros Γ p md id cd pd u pars c declared hc hlen hip.
  pose proof (hdi := proj1 (proj1 declared)).
  pose proof (cu := annotated_scrutinee_instance (wfΣ := wfΣ) hdi hc).
  set (P0 := subst_instance u md.(ind_params)) in *.
  set (SP := smash_context [] P0).
  assert (wfP0 : wf_local Σ P0).
  { destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hdi cu) as [w _].
    rw (projection_parameter_telescope wfΣ declared u) app_context_nil_l in w. exact w. }
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (wfP := weaken_wf_local (wfΣ := wfΣ) Γ wfΓ wfP0).
  pose proof (wfΓ1 := annotated_wf_smash (wfΣ := wfΣ) wfP).
  pose proof (clP0 := declared_inductive_closed_params_inst (wfΣ := wfΣ) (u := u) hdi).
  pose proof (clSP := closedn_smash_context P0 0 clP0).
  assert (assSP : assumption_context SP) by apply assumption_context_smash_nil.
  pose proof (npars := ctx_inst_length hip). rw context_assumptions_rev in npars.
  assert (lenSP : #|SP| = context_assumptions P0) by (unfold SP; rw smash_context_length; reflexivity).
  set (pars0 := to_extended_list SP).
  assert (len0 : #|pars0| = context_assumptions P0).
  { unfold pars0, to_extended_list. rw to_extended_list_k_length. unfold SP.
    rw context_assumptions_smash_context. reflexivity. }
  assert (E0 : unfolded_context_entries SP = List.rev pars0).
  { pose proof (h1 := unfolded_context_substitution_self SP).
    rw (closed_ctx_lift _ _ _ clSP) in h1.
    exact (context_subst_fun h1 (context_subst_assumption_context SP pars0 assSP ltac:(lia))). }
  pose proof (Eid := unfolded_assumptions SP assSP).
  (* the parameters' own variables walk the parameter telescope *)
  assert (walk1 : ctx_inst (typing Σ) (Γ ,,, SP) pars0 (List.rev P0)).
  { apply (ctx_inst_of_smash (wfΣ := wfΣ)).
    - exact (weaken_wf_local (wfΣ := wfΣ) _ wfΓ1 wfP0).
    - exact len0.
    - pose proof (self := unfolded_context_subslet_self (wfΣ := wfΣ) wfΓ1).
      rw (closed_ctx_lift _ _ _ clSP) E0 in self. exact self. }
  assert (walkT : ctx_inst (typing Σ) (Γ ,,, SP) pars0 (List.rev (ind_telescope md id u))).
  { rw (projection_parameter_telescope wfΣ declared u). exact walk1. }
  pose proof (sortedS0 := type_Ind Σ (Γ ,,, SP) p.(proj_ind) u pars0 md id wfΓ1 hdi cu walkT).
  (* the record binder *)
  pose (sS := (ind_sort id)@[u]).
  pose (self := {| binder_name := nAnon; binder_relevance := relevance_of_sort sS |}).
  assert (judge : lift_typing typing Σ (Γ ,,, SP) (j_vass_s self (tInd p.(proj_ind) u pars0) sS)).
  { split; [exact tt|]. exists sS. split; [exact sortedS0|]. now split. }
  pose proof (wfΓ2 := localenv_cons_abs wfΓ1 judge).
  pose proof (lifted := weakening Σ (Γ ,,, SP) [vass self sS (tInd p.(proj_ind) u pars0)] _ _ wfΣ wfΓ2 sortedS0).
  cbn [lift] in lifted.
  pose proof (walk2 := TemplateAnnotationSearch.typed_inductive_arguments wfΣ hdi lifted).
  rw (projection_parameter_telescope wfΣ declared u) in walk2.
  assert (rel0 : typing Σ ((Γ ,,, SP) ,, vass self sS (tInd p.(proj_ind) u pars0)) (tRel 0)
    (tInd p.(proj_ind) u (map (lift 1 0) pars0))).
  { exact (type_Rel Σ _ 0 _ wfΓ2 eq_refl). }
  assert (count2 : #|map (lift 1 0) pars0| = ind_npars md) by (rw length_map; lia).
  pose proof (sorted := declared_projection_sorting (wfΣ := wfΣ) declared rel0 count2 walk2).
  assert (eqid : subst0 (tRel 0 :: List.rev (map (lift 1 0) pars0)) (proj_type pd)@[u] = (proj_type pd)@[u]).
  { rw -map_rev -E0 Eid idsn_succ. apply subst_idsn_closed.
    rw closedn_subst_instance lenSP -npars hlen. exact (declared_projection_closed (wfΣ := wfΣ) declared). }
  rw eqid in sorted.
  exists (SP ,, vass self sS (tInd p.(proj_ind) u pars0)), (tSort (subst_instance_sort u (proj_sort pd))).
  split; [|split; [exact sorted|constructor; [reflexivity|exact (assumptions_of_assumption_context _ assSP)]]].
  constructor.
  - exact (annotated_subslet_smash (ctx_inst_context_subst hip) (ctx_inst_subslet (wfΣ := wfΣ) wfP hip)).
  - cbn [subst]. unfold pars0, to_extended_list.
    rw (context_subst_subst_to_extended_list_k (context_subst_assumption_context SP pars assSP ltac:(lia))).
    exact hc.
Qed.

Theorem lv_frames_step n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @lv_args cf _ Σ declarations oracle P n ->
  lv_frames n -> lv_case_frames (S n) -> lv_frames (S n).
Proof.
  intros reduce args frames cases Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U ok computed
    walk nk x1F mty agreed heldc x1c [fo1] [fo2] tT uU.
  pose proof (ptyped := proj_type_typed_holds).
  pose proof (x2F := (cumul_typing wfΣ _ Conv _ _ _ agreed).2).
  destruct K1 as [|F1 K1], K2 as [|F2 K2].
  - rw (frames_nil_inv fo1) in tT |- *. rw (frames_nil_inv fo2).
    exact (sq (conv_retarget (wfΣ := wfΣ) agreed tT)).
  - vrows_in computed; simpl in computed. destruct F2 as [|? ? ? [] ? ? ?| |]; discriminate.
  - vrows_in computed; simpl in computed. destruct F1 as [|? ? ? [] ? ? ?| |]; discriminate.
  - destruct F1 as [xs|ci1 u1 pars1 [inv1|] pn1 pred1 brs1|p|], F2 as [ys|ci2 u2 pars2 [inv2|] pn2 pred2 brs2|q|];
      try (vrows_in computed; simpl in computed; repeat match type of computed with context [if ?b then _ else _] => destruct b end; discriminate computed).
    + (* application frames *)
      vrows_in computed; simpl in computed.
      destruct (Nat.eqb #|xs| #|ys|); [|discriminate].
      destruct (vargs universes oracle P n Γv ty cur xs ys) as [[[ty' cur']|]|] eqn:va;
        try discriminate.
      destruct (vnorm_app_inv Kr xs K1 nk) as [ekr nk'].
      destruct (vapp_run Kr) as [Ks Kr'] eqn:run. cbn [fst snd] in ekr, nk'.
      pose proof (lf := vapp_run_let_free declarations Kr). rw run in lf. cbn [fst] in lf.
      rw -ekr in walk. pose proof (walk' := vwalk_step _ _ _ _ _ _ _ _ _ lf walk).
      destruct (frames_app_inv fo1) as [zs1 [m1 fo1']].
      destruct (frames_app_inv fo2) as [zs2 [m2 fo2']].
      destruct (frames_typed fo1' tT) as [T1 [ty1]].
      destruct (frames_typed fo2' uU) as [U1 [ty2]].
      destruct (args Γ Γv x1 x2 F zs1 zs2 T1 U1 ty cur xs ys ty' cur' ok x1F mty agreed ty1 ty2
        m1 m2 va c heldc x1c) as [[spine] [T' [c' [mT' [[tT'] [heldc' [x1c']]]]]]].
      exact (frames Γ Γv m w (Kw ++ Ks) Kr' ty' cur' K1 K2 (mkApps x1 zs1) (mkApps x2 zs2) T' c' t u T U ok
        computed walk' nk' tT' mT' (conv_retarget (wfΣ := wfΣ) spine tT') heldc' x1c' (sq fo1') (sq fo2') tT uU).
    + (* case frames with stored indices: part F *)
      exact (cases Γ Γv m w Kw Kr ty cur (FCase ci1 u1 pars1 (Some inv1) pn1 pred1 brs1 :: K1) (FCase ci2 u2 pars2 (Some inv2) pn2 pred2 brs2 :: K2) x1 x2 F c t u T U I ok computed walk nk x1F mty agreed heldc x1c
        (sq fo1) (sq fo2) tT uU).
    + (* projection frames *)
      vrows_in computed; simpl in computed.
      destruct (eqb p q) eqn:pq; [|discriminate]. apply ReflectEq.eqb_eq in pq. subst q.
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
      (* the type, exposed as a saturated inductive *)
      destruct (annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
      destruct (reduce true Γ Γv F (tSort sF) ty ty0 _ ok sortedF mty red) as [[[H [mH FH]]] [m0 fixed]].
      pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ FH).2).
      destruct (view_holds_at wfΣ hInj translated m0 P Γ ty0 H _ _ mH fixed view0) as [[vo] _].
      destruct (view_of_ind vo) as [argsH [vs [K' [eK [hvs foH]]]]].
      destruct (vsplit_shape _ _ split0) as [fapps vals].
      rw fapp_values_vnorm in vals. apply vnorm_fapps in fapps.
      assert (shapeK' : Forall isfapp K' /\ concat (map fapp_values K) = vs ++ concat (map fapp_values K')).
      { subst K. destruct vs as [|v0 vs]; cbn [L.app_frame] in fapps |- *.
        - now split.
        - inversion fapps as [|? ? _ rest]; subst. now split. }
      destruct shapeK' as [fapps' valsK].
      destruct (fapps_frames fapps' foH) as [zs [eH hzs]].
      subst H. pose proof (ind_spine_nil sortedH) as ->.
      inversion hzs as [nilK|]. rw -nilK app_nil_r in valsK. rw valsK in vals. subst pars0.
      cbn [mkApps] in sortedH, FH, mH.
      (* the projection on the left *)
      destruct (frames_proj_inv fo1) as [u1 [pars1 [s1 fo1']]].
      destruct (frames_proj_inv fo2) as [u2 [pars2 [s2 fo2']]].
      destruct (frames_typed fo1' tT) as [X1 [tt1]].
      destruct (frames_typed fo2' uU) as [X2 [tt2]].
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
      (* the projection's type at the current value *)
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
        (env_lets_assumptions _ _ _ _ assΞ) subΞ tyΞ inj) as [[Fp [mpty Fpconv]]].
      (* the current value after the projection: [tProj p (tRel 0)] under the record binder *)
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
      (* the new partial spines: the left and right projections *)
      destruct (template_projection_heterogeneous_conversion wfΣ hInj
        (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ x1c) atX))
        _ _ pj tt1) as [pjx1].
      pose proof (x1nT := (cumul_typing wfΣ _ Conv _ _ _ pjx1).2).
      destruct (template_projection_heterogeneous_conversion wfΣ hInj
        (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
        _ _ x1nT tt2) as [x1x2n].
      pose proof (x1c' := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ pjx1)
        (conv_retarget (wfΣ := wfΣ) c'conv (cumul_typing wfΣ _ Conv _ _ _ pjx1).1)).
      exact (frames_at_origin n frames Γ Γv m w _ _ pty cur' K1 K2 _ _ _ _ _ _ t u T U ok computed walk' nk' x1nT mpty
        Fpconv x1x2n mc' x1c' (sq fo1') (sq fo2') tT uU).
Qed.


(** ** (C3) level and constant heads *)

Theorem vneutral_level_sound n :
  lv_frames n ->
  forall Γ Γv t u T U m1 w1 w2 l K1 K2 ty,
  vctx_ok P Γv Γ -> L.whnf m1 P w1 = Some w1 -> whnfd P w2 ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
  level_type Γv l = Some ty ->
  vframes universes oracle P n Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U m1 w1 w2 l K1 K2 ty ok fixed1 [m2 fixed2] tT uU mt mu view1 view2 lt
    computed.
  destruct (view_holds_at wfΣ hInj translated m1 P Γ w1 t _ _ mt fixed1 view1) as [[vo1] _].
  destruct (view_holds_at wfΣ hInj translated m2 P Γ w2 u _ _ mu fixed2 view2) as [[vo2] _].
  destruct (view_of_rigid (h := HLevel l) I vo1) as [x1 [B1 [ho1 [tx1 fo1]]]].
  destruct (view_of_rigid (h := HLevel l) I vo2) as [x2 [B2 [ho2 [tx2 fo2]]]].
  pose proof (mcur := view_of_level_held vo1).
  destruct (head_level_inv ho1) as [-> bound]. destruct (head_level_inv ho2) as [-> _].
  set (i := (#|Γ| - 1 - l)%nat) in *.
  destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
  unfold level_type in lt. rw (proj1 (proj2 ok)) in lt. fold i in lt.
  destruct (proj2 (proj2 ok) _ _ _ lt entry) as [[Fl [sl [mty Fconv]]]].
  pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
  exact (frames_at_origin n frames Γ Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tRel i) (tRel i) _ _ _
    (tRel i) t u T U ok computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) mcur (cumul_Refl typing Σ Γ Conv (tRel i) _ fF)
    (sq (frames_vnorm fo1)) (sq (frames_vnorm fo2)) tT uU).
Qed.

Theorem vneutral_const_sound n :
  lv_frames n ->
  forall Γ Γv t u T U m1 w1 w2 c u1 u2 K1 K2 cb ty,
  vctx_ok P Γv Γ -> L.whnf m1 P w1 = Some w1 -> whnfd P w2 ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HConst c u1, K1) -> L.view P w2 = (HConst c u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  L.inject P #|Γv| [] (subst_instance u1 cb.(Ast.Env.cst_type)) = Some ty ->
  vframes universes oracle P n Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U m1 w1 w2 c u1 u2 K1 K2 cb ty ok fixed1 [m2 fixed2] tT uU mt mu
    view1 view2 inst lookup inj1 computed.
  destruct (view_holds_at wfΣ hInj translated m1 P Γ w1 t _ _ mt fixed1 view1) as [[vo1] _].
  destruct (view_holds_at wfΣ hInj translated m2 P Γ w2 u _ _ mu fixed2 view2) as [[vo2] _].
  destruct (view_of_rigid_held (h := HConst c u1) I vo1) as [x1 [B1 [ho1 [th1 [hx1 fo1]]]]].
  destruct (view_of_rigid (h := HConst c u2) I vo2) as [x2 [B2 [ho2 [th2 fo2]]]].
  rw (head_const_inv ho1) in th1 hx1 fo1. rw (head_const_inv ho2) in th2 fo2.
  destruct (inversion_tConst (wfΣ := wfΣ) th1) as [decl [wfΓ [declared cu1]]].
  destruct (const_node_data (sq wfΣ) declared (sq th2)) as [[_ cu2]].
  pose proof (instances := template_constraint_instance_accepts _ _ inst).
  rw (StagedAgree.agree_declared_constant wfΣ translated c decl declared) in lookup.
  injection lookup as <-. cbn [trans_constant_body Ast.Env.cst_type] in inj1.
  rw -trans_subst_instance (proj1 (proj2 ok)) in inj1.
  pose proof (fF := type_Const Σ Γ c u1 decl wfΓ declared cu1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
  destruct (L.inject_holds env P Γ [] [] [] _ _ ty (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
    (env_lets_nil P _ _) (emptyslet _ _) sortedc inj1) as [[F' [mty cty]]].
  rw !subst_empty in cty.
  pose proof (conv := cumul_Const typing Σ Γ Conv c decl u1 u2 wfΓ declared cu1 cu2 instances).
  exact (frames_at_origin n frames Γ Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tConst c u1) (tConst c u2) _ _ _ (tConst c u1) t u T U ok
    computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty cty conv hx1 (cumul_Refl typing Σ Γ Conv (tConst c u1) _ fF)
    (sq (frames_vnorm fo1)) (sq (frames_vnorm fo2)) tT uU).
Qed.


End C.
End ValueDriverSoundC.
