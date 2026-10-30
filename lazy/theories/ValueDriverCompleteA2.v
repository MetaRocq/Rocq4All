(* Distributed under the terms of the MIT license. *)
(** * WP-V5, completeness part A2: PCUIC head agreement read through plain views

    [plain_heads_agree]: two held weak heads with PLAIN views whose terms
    are [whnf], typed and converted at a positive relevant type, have
    agreeing view heads ([vheads_agree]: the same constructor with equal
    discrete data; sorts and products with no frames).  The driver's
    mismatch branches are refuted with it.

    Route: [positive_head_tags_agree] splits sorts, products, inductives,
    constructors and opaque heads; inductives by [property1_ind_left],
    constructors by [template_positive_constructor_agreement], opaque heads
    by [template_positive_opaque_agreement] (neutral agreement), whose
    bottoms ([spine_bottom]) agree by induction on the term
    ([neutral_bottoms]); [dna_case] gives the scrutinees only convertible,
    so the induction re-applies [comparison_neutral_injectivity] at the
    scrutinee ([case_scrutinee_positive]), which needs a relevant case
    ([irr_case_head] excluded by part A's [view_plain]).  The view's base
    term is the [spine_bottom] of the held term ([frames_bottom]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  TemplateSyntaxEquality TemplateElaborationCompleteness.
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
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateSyntaxEquality
  TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness TemplateElaborationCompleteness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.Lazy Require EngineDriver ValueDriverCompleteA.
From MetaRocq.SafeChecker Require PCUICSafeConversionView TemplateConversionAgreements
  TemplateConversionVerdicts TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel
  TemplateConversionFoundationsFuel.
Import PCUICSafeConversionView TemplateConversionAgreements.TemplateConversionHeadAgreement
  TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.PCUIC Require Import PCUICEquality.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteA2 (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import A := ValueDriverCompleteA.ValueDriverCompleteA L G.
Import A.D.

(** ** The bottom of a neutral spine *)
Fixpoint spine_bottom (t : term) : term :=
  match t with
  | tApp _ _ _ _ _ f _ => spine_bottom f
  | tProj _ _ _ _ c => spine_bottom c
  | tCase _ _ c _ => spine_bottom c
  | _ => t
  end.

Definition bottom_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (x y : term) : Prop :=
  match x, y with
  | tRel i, tRel j => i = j
  | tConst c u, tConst c' u' => c = c' /\ cmp_universe_instance (compare_universe Σ Conv) u u'
  | tFix _ i, tFix _ j => i = j
  | tCoFix _ i, tCoFix _ j => i = j
  | tPrim _, tPrim _ => True
  | _, _ => False
  end.

Definition fixy (t : term) : bool :=
  match head t with tFix _ _ | tCoFix _ _ => true | _ => false end.

Lemma spine_bottom_mkApps x args : spine_bottom (mkApps x args) = spine_bottom x.
Proof. induction args as [|a args IH] in x |- *; [reflexivity|]. cbn. rw IH. reflexivity. Qed.

Lemma fixy_app na sA sB A B f a : fixy (tApp na sA sB A B f a) = fixy f.
Proof. unfold fixy. rw tApp_as_mkApps head_mkApps. reflexivity. Qed.

Section Terms.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma dna_fixy Γ t u : declarative_neutral_agree Σ Γ t u -> fixy t = fixy u.
Proof. induction 1; rw ?fixy_app; try assumption; reflexivity. Qed.

(** A fixpoint or cofixpoint application: the agreement is [dna_app]s down
    to [dna_fix]/[dna_cofix]. *)
Lemma dna_fixy_bottom Γ t u : declarative_neutral_agree Σ Γ t u -> fixy t = true ->
  bottom_agree Σ (spine_bottom t) (spine_bottom u).
Proof.
  induction 1; intro fx; rw ?fixy_app in fx; cbn [spine_bottom]; try discriminate fx.
  - exact (IHX fx).
  - reflexivity.
  - reflexivity.
Qed.

Lemma quot5_whne Γ lift u decl n1 n2 n3 n4 n5 :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  PCUICDeepNormal.whne Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5]).
Proof. intros d k. apply (PCUICDeepNormalDeterminism.quot_spine_whne wfΣ Γ lift u decl QuotLift); [exact d|exact k|cbn; lia]. Qed.

Lemma quot4_whne Γ ind u decl n1 n2 n3 n4 :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  PCUICDeepNormal.whne Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4]).
Proof. intros d k. apply (PCUICDeepNormalDeterminism.quot_spine_whne wfΣ Γ ind u decl QuotInd); [exact d|exact k|cbn; lia]. Qed.

(** WP-Q Q7: a stuck eliminator spine's function is the eliminator waiting
    for its node, a neutral ([quot_spine_whne]). *)
Lemma whne_app_inv Γ na sA sB A B f a :
  PCUICDeepNormal.whne Σ Γ (tApp na sA sB A B f a) ->
  PCUICDeepNormal.whne Σ Γ f + (PCUICNormalSyntax.isFixApp f = true).
Proof.
  unfold PCUICDeepNormal.whne. intros h.
  remember (PCUICDeepNormal.nj_whne Γ (tApp na sA sB A B f a)) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate.
  all: try (left; first [eapply quot5_whne|eapply quot4_whne]; eassumption).
  all: try (left; assumption).
  all: right; match goal with H : mkApps (tFix _ _) _ = _ |- _ => rename H into E' end;
    apply (f_equal PCUICNormalSyntax.isFixApp) in E';
    rw EngineDriver.isFixApp_mkApps_fix tApp_as_mkApps isFixApp_mkApps in E'; now symmetry.
Qed.

(** An irrelevant case along the spine (functions, relevant scrutinees,
    projected terms): [irr_case_head] without its fixpoint clause, which
    [qrel] keeps. *)
Inductive irr_chain : term -> Type :=
| ic_base ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
    irr_chain (tCase ci p c brs)
| ic_app na sA sB A B f a : irr_chain f -> irr_chain (tApp na sA sB A B f a)
| ic_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    irr_chain c -> irr_chain (tCase ci p c brs)
| ic_proj p u pars s c : irr_chain c -> irr_chain (tProj p u pars s c).

Lemma irr_chain_head t : irr_chain t -> @irr_case_head Σ t.
Proof. induction 1; [eapply ih_base|apply ih_app|eapply ih_case|apply ih_proj]; eassumption. Qed.

Lemma qrel_irr_chain Γ t t' : qrel (Σ := Σ) Γ t t' -> irr_chain t' -> irr_chain t.
Proof.
  induction 1 as [t|na sA sB A B f f' a r IH|na sA sB A B f a a' r _|na sA sB A B f a a' X c
    |ci p c c' brs r IH|p u pars s c c' r IH]; intro h; try exact h.
  - inversion h; subst. apply ic_app. now apply IH.
  - inversion h; subst. now apply ic_app.
  - inversion h; subst. now apply ic_app.
  - inversion h; subst; [eapply ic_base; eassumption|eapply ic_case; [eassumption|eassumption|now apply IH]].
  - inversion h; subst. apply ic_proj. now apply IH.
Qed.

Lemma qrel_bottom Γ t t' : qrel (Σ := Σ) Γ t t' -> spine_bottom t' = spine_bottom t.
Proof. induction 1; cbn; congruence. Qed.

Lemma whne_proj_inv Γ p u pars s c :
  PCUICDeepNormal.whne Σ Γ (tProj p u pars s c) -> PCUICDeepNormal.whne Σ Γ c.
Proof.
  unfold PCUICDeepNormal.whne. intro h.
  remember (PCUICDeepNormal.nj_whne Γ (tProj p u pars s c)) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate.
  all: try assumption.
  all: match goal with H : mkApps (tFix _ _) _ = _ |- _ => rename H into E' end;
    head_contra E'.
Qed.

Lemma whne_case_inv Γ ci p c brs :
  PCUICDeepNormal.whne Σ Γ (tCase ci p c brs) ->
  (∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl × (idecl.(ind_relevance) = Relevant) ×
     PCUICDeepNormal.whne Σ Γ c) +
  (∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl × (idecl.(ind_relevance) = Irrelevant)).
Proof.
  unfold PCUICDeepNormal.whne. intro h.
  remember (PCUICDeepNormal.nj_whne Γ (tCase ci p c brs)) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate.
  all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ => rename H into E' end;
    head_contra E').
  - left. eexists _, _. split; [eassumption|split; eassumption].
  - right. eexists _, _. exact (PCUICDeepNormal.ic_declared d, PCUICDeepNormal.ic_relevance d).
  - right. eexists _, _. split; eassumption.
Qed.

Lemma positive_ind_args Γ i u args args' :
  declarative_positive_type Σ Γ (tInd i u args) -> declarative_positive_type Σ Γ (tInd i u args').
Proof.
  intro h. depelim h.
  - eapply dpt_ind; eassumption.
  - exfalso. pose proof (neutral_source_head_tag _ _ w) as tag. cbn in tag. discriminate tag.
Qed.

(** Agreeing neutrals have agreeing bottoms. *)
Lemma neutral_bottoms Γ t : forall u T, declarative_neutral_agree Σ Γ t u -> typing Σ Γ t T ->
  PCUICDeepNormal.whne Σ Γ t -> PCUICDeepNormal.whne Σ Γ u ->
  (irr_chain t -> False) -> (irr_chain u -> False) ->
  bottom_agree Σ (spine_bottom t) (spine_bottom u).
Proof.
  induction t; intros u0 T0 agree typed wt wu nt nu; depelim agree; cbn [spine_bottom].
  - reflexivity.
  - (* application *)
    destruct (fixy t3) eqn:fx; [exact (dna_fixy_bottom _ _ _ agree fx)|].
    destruct (whne_app_inv _ _ _ _ _ _ _ _ wt) as [wf|isfix].
    2:{ unfold fixy, PCUICNormalSyntax.isFixApp in *. destruct (head t3); discriminate. }
    destruct (whne_app_inv _ _ _ _ _ _ _ _ wu) as [wg|isfix].
    2:{ rw (dna_fixy _ _ _ agree) in fx. unfold fixy, PCUICNormalSyntax.isFixApp in *. destruct (head g); discriminate. }
    destruct (inversion_App_parts typed) as [_ [_ [function _]]].
    exact (IHt3 _ _ agree function wf wg (fun h => nt (ic_app _ _ _ _ _ _ _ h)) (fun h => nu (ic_app _ _ _ _ _ _ _ h))).
  - split; [reflexivity|assumption].
  - (* case: the scrutinees are convertible; injectivity at the scrutinee *)
    destruct (whne_case_inv _ _ _ _ _ wt) as [[md [id [dd [rel wc]]]]|[md [id [dd irr]]]];
      [|exfalso; exact (nt (ic_base _ _ _ _ _ _ dd irr))].
    destruct (whne_case_inv _ _ _ _ _ wu) as [[md' [id' [dd' [rel' wc']]]]|[md' [id' [dd' irr]]]];
      [|exfalso; exact (nu (ic_base _ _ _ _ _ _ dd' irr))].
    pose proof (tc := (cumul_typing wfΣ _ Conv _ _ _ c2).1).
    pose proof (tc' := (cumul_typing wfΣ _ Conv _ _ _ c2).2).
    destruct (case_scrutinee_positive (sq wfΣ) dd (sq typed) rel) as [positive].
    pose proof (positive' := positive_ind_args _ _ _ _ (pparams p ++ indices) positive).
    pose proof (cwc := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) wc _ tc).
    pose proof (cwc' := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) wc' _ tc').
    pose proof (scrutinees := comparison_neutral_injectivity hComparison Γ _ _ _ positive'
      (doh_neutral _ _ _ cwc) (doh_neutral _ _ _ cwc') c2).
    exact (IHt _ _ scrutinees tc wc wc' (fun h => nt (ic_case _ _ _ _ _ _ dd rel h))
      (fun h => nu (ic_case _ _ _ _ _ _ dd' rel' h))).
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) typed) as [md0 [id0 [cd0 [pd0 [declared [cu [scrutinee _]]]]]]].
    exact (IHt _ _ agree scrutinee (whne_proj_inv _ _ _ _ _ _ wt) (whne_proj_inv _ _ _ _ _ _ wu)
      (fun h => nt (ic_proj _ _ _ _ _ h)) (fun h => nu (ic_proj _ _ _ _ _ h))).
  - reflexivity.
  - reflexivity.
  - (* a primitive is weak-head normal but not neutral *)
    exfalso. unfold PCUICDeepNormal.whne in wt.
    remember (PCUICDeepNormal.nj_whne Γ (tPrim prim)) as j eqn:E.
    destruct wt; try discriminate E; injection E; intros; subst; try discriminate.
    all: match goal with H : mkApps (tFix _ _) _ = _ |- _ => head_contra H end.
Qed.
End Terms.

(** ** Two converted [whnf] terms at a positive type *)
Inductive term_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : term -> term -> Type :=
| ta_sort s s' : term_agree Σ (tSort s) (tSort s')
| ta_prod na sA sB A B na' sA' sB' A' B' : term_agree Σ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| ta_ind i v v' args args' : cmp_universe_instance (compare_universe Σ Conv) v v' ->
    term_agree Σ (tInd i v args) (tInd i v' args')
| ta_construct i k v v' args args' : cmp_universe_instance (compare_universe Σ Conv) v v' ->
    term_agree Σ (tConstruct i k v args) (tConstruct i k v' args')
| ta_bottom t u : bottom_agree Σ (spine_bottom t) (spine_bottom u) -> term_agree Σ t u.

Lemma tag_shape_sort u : source_head_tag u = 1 -> ∑ s, u = tSort s.
Proof. destruct u; cbn; try destruct (PCUICNormalSyntax.head_cofix _); intro h; try discriminate h. eexists; reflexivity. Qed.
Lemma tag_shape_prod u : source_head_tag u = 2 -> ∑ na sA sB A B, u = tProd na sA sB A B.
Proof. destruct u; cbn; try destruct (PCUICNormalSyntax.head_cofix _); intro h; try discriminate h. do 5 eexists; reflexivity. Qed.
Lemma tag_shape_ind u : source_head_tag u = 3 -> ∑ i v args, u = tInd i v args.
Proof. destruct u; cbn; try destruct (PCUICNormalSyntax.head_cofix _); intro h; try discriminate h. do 3 eexists; reflexivity. Qed.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma opaque_not_ind Γ i v args : declarative_opaque_head Σ Γ (tInd i v args) -> False.
Proof.
  intro h. remember (tInd i v args) as y eqn:E. destruct h; try discriminate E.
  - pose proof (neutral_source_head_tag _ _ w) as tag. subst. discriminate tag.
  - head_contra E.
Qed.

Lemma opaque_not_construct Γ i k v args : declarative_opaque_head Σ Γ (tConstruct i k v args) -> False.
Proof.
  intro h. remember (tConstruct i k v args) as y eqn:E. destruct h; try discriminate E.
  - pose proof (neutral_source_head_tag _ _ w) as tag. subst. discriminate tag.
  - head_contra E.
Qed.

Lemma opaque_neutral_agree Γ t u : declarative_opaque_head Σ Γ t ->
  template_declarative_head_agree Σ Γ t u -> declarative_neutral_agree Σ Γ t u.
Proof.
  intros o a. revert o. destruct a; intro o.
  - exact d.
  - exfalso. exact (opaque_not_ind _ _ _ _ o).
  - exfalso. exact (opaque_not_construct _ _ _ _ _ o).
Qed.

Lemma whnf_tag_whne Γ u : PCUICDeepNormal.whnf Σ Γ u -> source_head_tag u = 6 -> isLambda u = false ->
  PCUICDeepNormal.whne Σ Γ u.
Proof.
  unfold PCUICDeepNormal.whnf. intros h tag nl.
  remember (PCUICDeepNormal.nj_whnf Γ u) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate tag; try discriminate nl.
  all: try (rw cofix_source_head_tag in tag; discriminate tag).
  assumption.
Qed.

Theorem term_heads_agree Γ t u T s :
  typing Σ Γ t T -> typing Σ Γ u T -> typing Σ Γ T (tSort s) -> Sort.is_sprop s = false ->
  declarative_positive_type Σ Γ T ->
  PCUICDeepNormal.whnf Σ Γ t -> PCUICDeepNormal.whnf Σ Γ u ->
  (@irr_chain Σ t -> False) -> (@irr_chain Σ u -> False) ->
  cumulSpec0 typing Σ Γ Conv t u T -> ∥ term_agree Σ t u ∥.
Proof.
  intros tt tu sorted nonproof positive nt nu it iu conv.
  pose proof (ct := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) nt _ tt).
  pose proof (cu := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) nu _ tu).
  pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
    Γ t u T s (sq tt) (sq tu) (sq sorted) nonproof (sq positive) (sq ct) (sq cu) (sq conv)).
  pose proof (lt := template_positive_not_lambda wfΣ hInj tt sorted positive).
  pose proof (lu := template_positive_not_lambda wfΣ hInj tu sorted positive).
  assert (opaque : declarative_opaque_head Σ Γ t -> ∥ declarative_neutral_agree Σ Γ t u ∥).
  { intro o. destruct (template_positive_opaque_agreement wfΣ hInj hNorm hComparison tt tu sorted nonproof
      positive ct cu o conv) as [a]. sq. exact (opaque_neutral_agree _ _ _ o a). }
  unfold PCUICDeepNormal.whnf in nt.
  remember (PCUICDeepNormal.nj_whnf Γ t) as j eqn:E.
  destruct nt; try discriminate E; injection E; intros; subst; try discriminate lt.
  - (* neutral *)
    pose proof (cw := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) nt _ tt).
    pose proof (tag := neutral_source_head_tag _ _ cw). rw tag in tags.
    pose proof (wu := whnf_tag_whne _ _ nu (eq_sym tags) lu).
    destruct (opaque (doh_neutral _ _ _ cw)) as [a]. sq. apply ta_bottom.
    exact (neutral_bottoms wfΣ hInj hComparison _ _ _ _ a tt nt wu it iu).
  - destruct (tag_shape_sort u (eq_sym tags)) as [s' ->]. sq. apply ta_sort.
  - destruct (tag_shape_prod u (eq_sym tags)) as [na' [sA' [sB' [A' [B' ->]]]]]. sq. apply ta_prod.
  - (* inductive *)
    destruct (tag_shape_ind u (eq_sym tags)) as [i' [v' [args' ->]]].
    destruct (inversion_tInd (wfΣ := wfΣ) tt) as [md [id [_ [declared _]]]].
    pose proof (atsort := template_source_head_typing wfΣ tt (head_Ind Σ Γ i u0 args md id declared)).
    pose proof (conv' := conv_retarget (wfΣ := wfΣ) conv atsort).
    pose proof (tu' := (cumul_typing wfΣ _ Conv _ _ _ conv').2).
    destruct (property1_ind_left hInj Γ Conv _ _ _ _ _ _ _ ct cu atsort tu' conv')
      as [v'' [args'' [md' [id' [Eu [_ [_ [_ [instances _]]]]]]]]].
    injection Eu as -> -> ->. sq. now apply ta_ind.
  - (* constructor *)
    destruct (inversion_tConstruct (wfΣ := wfΣ) tt) as [md [id [cd [_ [declared _]]]]].
    destruct (template_positive_constructor_agreement wfΣ hInj hNorm hComparison declared tt tu sorted
      nonproof positive cu conv) as [a].
    sq. revert a. clear. intro a. depelim a.
    + depelim d.
    + now apply ta_construct.
  - destruct (opaque ltac:(change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])); apply doh_cofix)) as [a].
    sq. apply ta_bottom. exact (dna_fixy_bottom _ _ _ a eq_refl).
  - (* primitive: an opaque head, like a cofixpoint *)
    destruct (opaque (doh_prim _ _ _)) as [a].
    sq. apply ta_bottom. depelim a. exact I.
  - destruct (opaque (doh_cofix _ _ _ _ _)) as [a].
    sq. apply ta_bottom. apply (dna_fixy_bottom _ _ _ a). unfold fixy. now rw head_mkApps.
Qed.
End Heads.

(** ** Reading the agreement through plain views *)
Definition vheads_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (V1 V2 : vhead L.value * list (vframe L.value)) : Prop :=
  match V1, V2 with
  | (HSort _, K1), (HSort _, K2) => K1 = [] /\ K2 = []
  | (HProd _ _ _, K1), (HProd _ _ _, K2) => K1 = [] /\ K2 = []
  | (HLevel l, _), (HLevel l', _) => l = l'
  | (HConst c u, _), (HConst c' u', _) => c = c' /\ cmp_universe_instance (compare_universe Σ Conv) u u'
  | (HInd i u, _), (HInd i' u', _) => i = i' /\ cmp_universe_instance (compare_universe Σ Conv) u u'
  | (HConstruct i k u, _), (HConstruct i' k' u', _) =>
      i = i' /\ k = k' /\ cmp_universe_instance (compare_universe Σ Conv) u u'
  | (HFix _ i, _), (HFix _ i', _) => i = i'
  | (HCoFix _ i, _), (HCoFix _ i', _) => i = i'
  | _, _ => False
  end.

Definition atomic (t : term) : bool :=
  match t with tApp _ _ _ _ _ _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => false | _ => true end.

Lemma atomic_mkApps y args : atomic y = false -> atomic (mkApps y args) = false.
Proof. induction args as [|a args IH] in y |- *; intro h; [exact h|]. cbn. apply IH. reflexivity. Qed.

(** The base of a plain view: what its head term is, read at the bottom of the spine. *)
Definition vhead_bottom (n : nat) (h : vhead L.value) (b : term) : Prop :=
  match h with
  | HLevel l => l < n /\ b = tRel (n - 1 - l)
  | HConst c u => b = tConst c u
  | HFix _ i => exists m, b = tFix m i
  | HCoFix _ i => exists m, b = tCoFix m i
  | HSort s => b = tSort s
  | HProd _ _ _ => exists na sA sB A B, b = tProd na sA sB A B
  | HLambda _ _ _ => exists na sA sB A B t, b = tLambda na sA sB A B t
  | HInd i u => exists args, b = tInd i u args
  | HConstruct i k u => exists args, b = tConstruct i k u args
  | HCase _ _ _ _ _ _ _ _ => True
  end.

Definition not_case (h : vhead L.value) : Prop :=
  match h with HCase _ _ _ _ _ _ _ _ => False | _ => True end.

Lemma bottoms_vheads {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) n h1 K1 h2 K2 b1 b2 :
  not_case h1 -> not_case h2 -> vhead_bottom n h1 b1 -> vhead_bottom n h2 b2 ->
  bottom_agree Σ b1 b2 -> vheads_agree Σ (h1, K1) (h2, K2).
Proof.
  destruct h1, h2; cbn; intros c1 c2 H1 H2 B; try contradiction;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    subst; cbn in B; try contradiction; try exact B.
  lia.
Qed.

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).

Lemma frames_bottom P Γ x K t : frames_of P Γ x K t -> forallb plain K ->
  spine_bottom t = spine_bottom x.
Proof.
  induction 1 as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [forallb]; intros isplain.
  - reflexivity.
  - apply andb_prop in isplain as [_ isplain]. rw (IH isplain). apply spine_bottom_mkApps.
  - apply andb_prop in isplain as [_ isplain]. exact (IH isplain).
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain]. exact (IH isplain).
Qed.

Lemma frames_nonatomic P Γ x K t : frames_of P Γ x K t -> atomic x = false -> atomic t = false.
Proof.
  induction 1 as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; intro na0; try exact na0;
    apply IH; try reflexivity. now apply atomic_mkApps.
Qed.

Lemma frames_atomic P Γ x K0 t0 : frames_of P Γ x K0 t0 -> forallb plain K0 -> atomic t0 = true ->
  (K0 = []) * (x = t0).
Proof.
  destruct 1 as [|vs args K t all fr|p u pars s K t fr|fixapp na sA sB A B f K t hf fr
    |ci p brs mdecl idecl pars pinvs pred brs' K t d co fr]; cbn [forallb]; intros isplain at0.
  - split; reflexivity.
  - apply andb_prop in isplain as [here _]. destruct vs as [|v vs]; [discriminate here|].
    destruct args as [|a args]; [apply Forall2_length in all; discriminate all|].
    rw (frames_nonatomic _ _ _ _ _ fr (atomic_mkApps (mkApp a x) args eq_refl)) in at0. discriminate at0.
  - rw (frames_nonatomic _ _ _ _ _ fr eq_refl) in at0. discriminate at0.
  - rw (frames_nonatomic _ _ _ _ _ fr eq_refl) in at0. discriminate at0.
  - rw (frames_nonatomic _ _ _ _ _ fr eq_refl) in at0. discriminate at0.
Qed.

Lemma view_bottom P Γ t h K hv : view_of P Γ t h K hv -> vplain (template_inductive declarations) (h, K) = true ->
  vhead_bottom #|Γ| h (spine_bottom t).
Proof.
  intros V isplain. unfold vplain in isplain. cbn [fst snd] in isplain.
  apply andb_prop in isplain as [_ pk].
  destruct V as [x Bx h K hv hx tx hold fr|i u args vs K hv all fr|i k u args vs K hv all fr
    |mfix mfix' idx Bx K hv fr blk tx hold flo].
  - rw (frames_bottom _ _ _ _ _ fr pk).
    destruct hx; cbn; try exact I; try (split; [assumption|reflexivity]); try reflexivity; eauto 7.
  - apply plain_app_frame in pk. rw (frames_bottom _ _ _ _ _ fr pk). cbn. eauto.
  - apply plain_app_frame in pk. rw (frames_bottom _ _ _ _ _ fr pk). cbn. eauto.
  - rw (frames_bottom _ _ _ _ _ fr pk). cbn. eauto.
Qed.

(** On an atomic held term, the view is the term's own head with no frames
    (an inductive or constructor: the [vo_ind]/[vo_construct] head). *)
Lemma view_atomic P Γ t h K hv : view_of P Γ t h K hv -> vplain (template_inductive declarations) (h, K) = true ->
  atomic t = true -> match t with
    | tSort s => h = HSort s /\ K = []
    | tProd _ _ _ _ _ => (exists na dom cod, h = HProd na dom cod) /\ K = []
    | tInd i u _ => h = HInd i u
    | tConstruct i k u _ => h = HConstruct i k u
    | _ => True end.
Proof.
  intros V isplain at0. unfold vplain in isplain. cbn [fst snd] in isplain.
  apply andb_prop in isplain as [_ pk].
  destruct V as [x Bx h K hv hx tx hold fr|i u args vs K hv all fr|i k u args vs K hv all fr
    |mfix mfix' idx Bx K hv fr blk tx hold flo].
  - destruct (frames_atomic _ _ _ _ _ fr pk at0) as [-> <-].
    destruct hx; cbn; eauto; try (split; [eauto|reflexivity]); exact I.
  - apply plain_app_frame in pk. destruct (frames_atomic _ _ _ _ _ fr pk at0) as [_ <-]. reflexivity.
  - apply plain_app_frame in pk. destruct (frames_atomic _ _ _ _ _ fr pk at0) as [_ <-]. reflexivity.
  - destruct (frames_atomic _ _ _ _ _ fr pk at0) as [_ <-]. exact I.
Qed.

Lemma plain_not_case h K : vplain (template_inductive declarations) (h, K) = true -> not_case h.
Proof. unfold vplain. cbn [fst snd]. destruct h; cbn; try (intro; exact I). discriminate. Qed.
End Views.

(** ** The agreement of two plain views *)
Section Agree.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).

(** WP-Q Q7: the terms compared are the held ones with their stuck quotient
    nodes replaced ([qrel]); the views are the held terms'. *)
Theorem plain_heads_agree m1 m2 P Γ t u t1 u1 T s w1 w2 :
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  typing Σ Γ t1 T -> typing Σ Γ u1 T ->
  qrel (Σ := Σ) Γ t t1 -> qrel (Σ := Σ) Γ u u1 ->
  PCUICDeepNormal.whnf Σ Γ t1 -> PCUICDeepNormal.whnf Σ Γ u1 ->
  holds P Γ w1 t -> holds P Γ w2 u -> L.whnf m1 P w1 = Some w1 -> L.whnf m2 P w2 = Some w2 ->
  vplain (template_inductive declarations) (L.view P w1) = true -> vplain (template_inductive declarations) (L.view P w2) = true ->
  cumulSpec0 typing Σ Γ Conv t1 u1 T ->
  vheads_agree Σ (L.view P w1) (L.view P w2).
Proof.
  intros sorted nonproof positive tt tu r1 r2 nt nu h1 h2 wh1 wh2 p1 p2 conv.
  destruct (L.view P w1) as [hd1 K1] eqn:v1. destruct (L.view P w2) as [hd2 K2] eqn:v2.
  destruct (view_holds_at wfΣ hInj translated m1 P Γ w1 t hd1 K1 h1 wh1 v1) as [[V1] _].
  destruct (view_holds_at wfΣ hInj translated m2 P Γ w2 u hd2 K2 h2 wh2 v2) as [[V2] _].
  destruct (view_plain wfΣ translated _ _ _ _ _ _ V1 p1) as [_ i1].
  destruct (view_plain wfΣ translated _ _ _ _ _ _ V2 p2) as [_ i2].
  destruct (term_heads_agree wfΣ hInj hNorm hComparison Γ t1 u1 T s tt tu sorted nonproof positive
    nt nu (fun h => i1 (irr_chain_head _ (qrel_irr_chain _ _ _ r1 h)))
    (fun h => i2 (irr_chain_head _ (qrel_irr_chain _ _ _ r2 h))) conv) as [agree].
  pose proof (b1 := view_bottom _ _ _ _ _ _ V1 p1). pose proof (b2 := view_bottom _ _ _ _ _ _ V2 p2).
  pose proof (c1 := plain_not_case _ _ p1). pose proof (c2 := plain_not_case _ _ p2).
  revert V1 V2 b1 b2 r1 r2. destruct agree; intros V1 V2 b1 b2 r1 r2.
  1-4: rw (qrel_inv_free r1 eq_refl) in V1; rw (qrel_inv_free r2 eq_refl) in V2.
  - destruct (view_atomic _ _ _ _ _ _ V1 p1 eq_refl) as [-> ->].
    destruct (view_atomic _ _ _ _ _ _ V2 p2 eq_refl) as [-> ->]. cbn. now split.
  - destruct (view_atomic _ _ _ _ _ _ V1 p1 eq_refl) as [[? [? [? ->]]] ->].
    destruct (view_atomic _ _ _ _ _ _ V2 p2 eq_refl) as [[? [? [? ->]]] ->]. cbn. now split.
  - rw (view_atomic _ _ _ _ _ _ V1 p1 eq_refl) (view_atomic _ _ _ _ _ _ V2 p2 eq_refl). cbn. now split.
  - rw (view_atomic _ _ _ _ _ _ V1 p1 eq_refl) (view_atomic _ _ _ _ _ _ V2 p2 eq_refl). cbn. now split.
  - rw (qrel_bottom _ _ _ r1) (qrel_bottom _ _ _ r2) in b.
    exact (bottoms_vheads Σ _ _ K1 _ K2 _ _ c1 c2 b1 b2 b).
Qed.

(** WP-Q Q7: the node check's conclusion.  A plain view whose head is a
    neutral that is no [Quot.mk] ([vnode_head]) has its held term, with its
    stuck nodes replaced, [whne] when [whnf], and no [Quot.mk] spine. *)
Lemma whnf_bottom_whne Γ t : PCUICDeepNormal.whnf Σ Γ t ->
  match spine_bottom t with tRel _ | tConst _ _ | tFix _ _ => True | _ => False end ->
  PCUICDeepNormal.whne Σ Γ t.
Proof.
  unfold PCUICDeepNormal.whnf. intros h shape.
  remember (PCUICDeepNormal.nj_whnf Γ t) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; cbn in shape; try contradiction; try assumption.
  rw spine_bottom_mkApps in shape. cbn in shape. contradiction.
Qed.

Theorem view_node_whne P Γ u u1 h K hv : @L.view_of cf _ Σ declarations P Γ u h K hv ->
  vplain (template_inductive declarations) (h, K) = true ->
  vnode_head (template_constant_body declarations) h = true ->
  qrel (Σ := Σ) Γ u u1 -> PCUICDeepNormal.whnf Σ Γ u1 ->
  PCUICDeepNormal.whne Σ Γ u1 × (PCUICNormalSyntax.quot_mk_spineb Σ u1 = false).
Proof.
  intros V p hn r nf.
  pose proof (b := view_bottom _ _ _ _ _ _ V p).
  assert (sb : match spine_bottom u1 with tRel _ | tConst _ _ | tFix _ _ => True | _ => False end).
  { rw (qrel_bottom _ _ _ r). destruct h; cbn in hn; try discriminate hn; cbn in b;
      repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
      match goal with H : spine_bottom _ = _ |- _ => rw H end; cbn; exact I. }
  split; [exact (whnf_bottom_whne _ _ nf sb)|].
  pose proof (e := qrel_qshape r). unfold qshape in e. injection e as ek _ _.
  unfold PCUICNormalSyntax.quot_mk_spineb.
  destruct (decompose_app u1) as [hh l] eqn:du. cbn in ek.
  destruct (PCUICNormalSyntax.quot_kind_of Σ hh) as [[]|] eqn:kh; try reflexivity.
  exfalso. try rw kh in ek.
  destruct (decompose_app u) as [hu lu] eqn:du0. cbn in ek.
  pose proof (mkApps_decompose_app u) as eu. rw du0 in eu. cbn in eu.
  destruct hu as [| | | | | | | |c ui| | | | | | |]; try (cbn in ek; discriminate ek).
  assert (bu : spine_bottom u = tConst c ui) by (rw eu spine_bottom_mkApps; reflexivity).
  rw bu in b. destruct h; cbn in b; try contradiction;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    try discriminate.
  injection b as <- <-. cbn in hn, ek.
  unfold lookup_constant, lookup_constant_gen in ek.
  destruct (lookup_env Σ c) as [[d|]|] eqn:le; try discriminate ek.
  assert (dc : declared_constant Σ c d) by (apply declared_constant_from_gen; exact le).
  unfold template_constant_body in hn.
  rw (StagedAgree.agree_declared_constant wfΣ translated c d dc) in hn.
  cbn [trans_constant_body Ast.Env.cst_quot] in hn. first [rw ek in hn|rw -ek in hn]. discriminate hn.
Qed.
End Agree.

End ValueDriverCompleteA2.
