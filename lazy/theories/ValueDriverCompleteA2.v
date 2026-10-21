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
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive TemplateConversionSyntactic
  TemplateFixpointCompleteness PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionCorrectness
  TemplateElaborationCompleteness TemplateConversionEnvironment TemplateConversionCase.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.Lazy Require EngineDriver ValueDriverCompleteA.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversionHeadAgreement TemplateConversionPositiveHeadAgreement TemplateConversionInferenceSoundness.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.PCUIC Require Import PCUICEquality.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteA2 (L : VALUE_ENGINE).
Module Import A := ValueDriverCompleteA.ValueDriverCompleteA L.
Import A.D.

(** ** The bottom of a neutral spine *)
Fixpoint spine_bottom (t : term) : term :=
  match t with
  | tApp _ _ _ _ _ f _ => spine_bottom f
  | tProj _ _ _ _ c => spine_bottom c
  | tCase _ _ c _ => spine_bottom c
  | _ => t
  end.

Definition bottom_agree {cf : checker_flags} (Σ : global_env_ext) (x y : term) : Prop :=
  match x, y with
  | tRel i, tRel j => i = j
  | tConst c u, tConst c' u' => c = c' /\ cmp_universe_instance (compare_universe Σ Conv) u u'
  | tFix _ i, tFix _ j => i = j
  | tCoFix _ i, tCoFix _ j => i = j
  | _, _ => False
  end.

Definition fixy (t : term) : bool :=
  match head t with tFix _ _ | tCoFix _ _ => true | _ => false end.

Lemma spine_bottom_mkApps x args : spine_bottom (mkApps x args) = spine_bottom x.
Proof. induction args as [|a args IH] in x |- *; [reflexivity|]. cbn. rw IH. reflexivity. Qed.

Lemma fixy_app na sA sB A B f a : fixy (tApp na sA sB A B f a) = fixy f.
Proof. unfold fixy. rw tApp_as_mkApps head_mkApps. reflexivity. Qed.

Section Terms.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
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

Lemma whne_app_inv Γ na sA sB A B f a :
  PCUICDeepNormal.whne Σ Γ (tApp na sA sB A B f a) ->
  PCUICDeepNormal.whne Σ Γ f + (PCUICDeepNormal.isFixApp f = true).
Proof.
  unfold PCUICDeepNormal.whne. intro h.
  remember (PCUICDeepNormal.nj_whne Γ (tApp na sA sB A B f a)) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate.
  all: try (left; assumption).
  all: right; match goal with H : mkApps (tFix _ _) _ = _ |- _ => rename H into E' end;
    apply (f_equal PCUICDeepNormal.isFixApp) in E';
    rw EngineDriver.isFixApp_mkApps_fix tApp_as_mkApps isFixApp_mkApps in E'; now symmetry.
Qed.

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
     PCUICDeepNormal.whne Σ Γ c) + @irr_case_head Σ (tCase ci p c brs).
Proof.
  unfold PCUICDeepNormal.whne. intro h.
  remember (PCUICDeepNormal.nj_whne Γ (tCase ci p c brs)) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; try discriminate.
  all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ => rename H into E' end;
    head_contra E').
  - left. eexists _, _. split; [eassumption|split; eassumption].
  - right. exact (ih_base _ _ _ _ _ _ (PCUICDeepNormal.ic_declared d) (PCUICDeepNormal.ic_relevance d)).
  - right. eapply ih_base; eassumption.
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
  (@irr_case_head Σ t -> False) -> (@irr_case_head Σ u -> False) ->
  bottom_agree Σ (spine_bottom t) (spine_bottom u).
Proof.
  induction t; intros u0 T0 agree typed wt wu nt nu; depelim agree; cbn [spine_bottom].
  - reflexivity.
  - (* application *)
    destruct (fixy t3) eqn:fx; [exact (dna_fixy_bottom _ _ _ agree fx)|].
    destruct (whne_app_inv _ _ _ _ _ _ _ _ wt) as [wf|isfix].
    2:{ unfold fixy, PCUICDeepNormal.isFixApp in *. destruct (head t3); discriminate. }
    destruct (whne_app_inv _ _ _ _ _ _ _ _ wu) as [wg|isfix].
    2:{ rw (dna_fixy _ _ _ agree) in fx. unfold fixy, PCUICDeepNormal.isFixApp in *. destruct (head g); discriminate. }
    destruct (inversion_App_parts typed) as [_ [_ [function _]]].
    exact (IHt3 _ _ agree function wf wg (fun h => nt (ih_app _ _ _ _ _ _ _ h)) (fun h => nu (ih_app _ _ _ _ _ _ _ h))).
  - split; [reflexivity|assumption].
  - (* case: the scrutinees are convertible; injectivity at the scrutinee *)
    destruct (whne_case_inv _ _ _ _ _ wt) as [[md [id [dd [rel wc]]]]|irr]; [|contradiction].
    destruct (whne_case_inv _ _ _ _ _ wu) as [[md' [id' [dd' [rel' wc']]]]|irr]; [|contradiction].
    pose proof (tc := (cumul_typing wfΣ _ Conv _ _ _ c2).1).
    pose proof (tc' := (cumul_typing wfΣ _ Conv _ _ _ c2).2).
    destruct (case_scrutinee_positive (sq wfΣ) dd (sq typed) rel) as [positive].
    pose proof (positive' := positive_ind_args _ _ _ _ (pparams p ++ indices) positive).
    pose proof (cwc := ComputationalCertification.computational_derivation_certification wfΣ hInj wc _ tc).
    pose proof (cwc' := ComputationalCertification.computational_derivation_certification wfΣ hInj wc' _ tc').
    pose proof (scrutinees := comparison_neutral_injectivity hComparison Γ _ _ _ positive'
      (doh_neutral _ _ _ cwc) (doh_neutral _ _ _ cwc') c2).
    exact (IHt _ _ scrutinees tc wc wc' (fun h => nt (ih_case _ _ _ _ _ _ dd rel h))
      (fun h => nu (ih_case _ _ _ _ _ _ dd' rel' h))).
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) typed) as [md0 [id0 [cd0 [pd0 [declared [cu [scrutinee _]]]]]]].
    exact (IHt _ _ agree scrutinee (whne_proj_inv _ _ _ _ _ _ wt) (whne_proj_inv _ _ _ _ _ _ wu)
      (fun h => nt (ih_proj _ _ _ _ _ h)) (fun h => nu (ih_proj _ _ _ _ _ h))).
  - reflexivity.
  - reflexivity.
Qed.
End Terms.

End ValueDriverCompleteA2.
