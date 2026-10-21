(* Distributed under the terms of the MIT license. *)
(** * WP-V5, completeness part A: the settle lemma

    A held weak head with a PLAIN view ([vplain], WP-V5's driver
    condition) whose head is not flex, or on which [unfold1] declines,
    holds a term that is [PCUICDeepNormal.whnf] ([settle]); on the rigid
    flex branch that term is [PCUICDeepNormal.whne] ([settle_rigid]).
    Both also return the view of that same term ([view_of], from
    [view_holds]) so that the later head-agreement arguments read the
    heads and frames of the term they get [whnf] of.

    Changes against the planned statement (VALUE_PLAN D7):
    - [vplain] takes [declarations] (e6ced28de: an [FCase] frame on an
      irrelevant inductive, and an [HFix] head applied up to its recursive
      argument, are not plain; without these the lemma is false from the
      spec, see the counterexamples in the commit message of e6ced28de);
    - [settle_view]/[settle_rigid] add the view of the held term;
    - the typing premises of the type ([typing Σ Γ T (tSort s)],
      [Sort.is_sprop s = false]) are kept in [settle]'s statement but not
      used: "no irrelevant case at the bottom" is read from the plain view,
      not from relevance.

    Route: the term [u] of [whnf_holds] (same value), [view_holds] on it;
    (a) [flex_head u] forces a flex view head and (b) an irrelevant case
    at the bottom of [u] ([irr_case_head]) is impossible on a plain view
    (both by induction on [frames_of]); (c) [whne_s] without a
    cofixpoint-projection and without an irrelevant case at the bottom is
    [PCUICDeepNormal.whne] (E1's [engine_focus_stuck_whne] without the
    driver step). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive TemplateConversionSyntactic
  TemplateFixpointCompleteness PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionCorrectness
  TemplateElaborationCompleteness TemplateConversionEnvironment TemplateConversionCase.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.Lazy Require EngineDriver.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteA (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.

(** An irrelevant case at the bottom of the spine, through what
    [flex_head]/[cofix_head] pass through. *)
Section Bottom.
Context {cf : checker_flags} {Σ : global_env_ext}.

Inductive irr_case_head : term -> Type :=
| ih_base ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
    irr_case_head (tCase ci p c brs)
| ih_app na sA sB A B f a : irr_case_head f -> irr_case_head (tApp na sA sB A B f a)
| ih_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    irr_case_head c -> irr_case_head (tCase ci p c brs)
| ih_proj p u pars s c : irr_case_head c -> irr_case_head (tProj p u pars s c)
| ih_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    irr_case_head arg.(aa_arg) -> irr_case_head (mkApps (tFix mfix idx) args).

(** (c) [whne_s] with neither driver head at the bottom is [whne]. *)
Lemma whne_s_whne {Γ t} :
  whne_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head t -> False) ->
  PCUICDeepNormal.whne Σ Γ t.
Proof.
  induction 1 as [| | na sA sB A B f a ne IH nf | ci p c brs mdecl idecl d rel ne IH
    | ci p c brs mdecl idecl d irr | p u pars s c ne IH | p u pars s mfix idx args
    | mfix idx un | mfix idx args narg fn un short | mfix idx args narg fn a un sel ne IH
    | mfix idx args narg fn a un sel irr]; intros nocofix noirr.
  - now apply PCUICDeepNormal.dn_whne_rel.
  - eapply PCUICDeepNormal.dn_whne_const; eassumption.
  - apply PCUICDeepNormal.dn_whne_app; [|exact nf].
    apply IH; intro h; [apply nocofix; now apply L.ch_app|apply noirr; now apply ih_app].
  - eapply PCUICDeepNormal.dn_whne_case; [exact d|exact rel|].
    apply IH; intro h; [apply nocofix; eapply L.ch_case; eassumption|apply noirr; eapply ih_case; eassumption].
  - exfalso. apply noirr. eapply ih_base; eassumption.
  - apply PCUICDeepNormal.dn_whne_proj.
    apply IH; intro h; [apply nocofix; now apply L.ch_proj|apply noirr; now apply ih_proj].
  - exfalso. apply nocofix. apply L.ch_proj_cofix.
  - now apply PCUICDeepNormal.dn_whne_fix_undef.
  - eapply PCUICDeepNormal.dn_whne_fix_short; eassumption.
  - pose proof (sel' := sel). rw nth_error_map in sel'.
    destruct (nth_error args narg) as [y|] eqn:selected; [|discriminate sel'].
    cbn in sel'. injection sel' as same. subst a.
    destruct (relevance_of_sort y.(aa_sdom)) eqn:relevant.
    + eapply PCUICDeepNormal.dn_whne_fix_stuck; [exact un|exact sel|].
      apply IH; intro h; [apply nocofix; eapply L.ch_fix; eassumption|apply noirr; eapply ih_fix; eassumption].
    + eapply PCUICDeepNormal.dn_whne_fix_irrel; eassumption.
  - eapply PCUICDeepNormal.dn_whne_fix_irrel; eassumption.
Qed.

Lemma whnf_s_whnf {Γ t} :
  whnf_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head t -> False) ->
  PCUICDeepNormal.whnf Σ Γ t.
Proof.
  destruct 1 as [t ne| | | | | | |]; intros nocofix noirr.
  - apply PCUICDeepNormal.dn_whnf_ne. exact (whne_s_whne ne nocofix noirr).
  - apply PCUICDeepNormal.dn_whnf_sort.
  - apply PCUICDeepNormal.dn_whnf_prod.
  - apply PCUICDeepNormal.dn_whnf_lambda.
  - apply PCUICDeepNormal.dn_whnf_ind.
  - apply PCUICDeepNormal.dn_whnf_construct.
  - apply PCUICDeepNormal.dn_whnf_cofix.
  - apply PCUICDeepNormal.dn_whnf_cofix_app.
Qed.
End Bottom.
End ValueDriverCompleteA.
