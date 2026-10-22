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
      irrelevant inductive is not plain; without this the lemma is false from the
      spec, see the counterexamples in the commit message of e6ced28de; the
      [HFix] restriction of e6ced28de went with spec v6.12's [vo_fix], whose
      [fix_lead_ok] keeps the fixpoint's bottom free of both driver heads);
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
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  TemplateSyntaxEquality TemplateElaborationCompleteness.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionSimulations.TemplateConversionSyntactic TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateSyntaxEquality
  TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase.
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

(** ** Shapes at the bottom of a frame stack *)
Ltac head_contra E :=
  apply (f_equal head) in E; rw ?head_mkApps in E; cbn in E; discriminate E.

Section Shapes.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma tApp_as_mkApps na sA sB A B f a :
  tApp na sA sB A B f a = mkApps f [mk_app_annot na sA sB A B a].
Proof. reflexivity. Qed.

Lemma mkApps_fix_tApp mfix idx args na sA sB A B f a :
  mkApps (tFix mfix idx) args = tApp na sA sB A B f a ->
  ∑ l b, (args = l ++ [b]) × (f = mkApps (tFix mfix idx) l).
Proof.
  induction args as [|x xs _] using rev_ind; [cbn; discriminate|].
  rw mkApps_app. cbn. intro E. injection E as e1 e2 e3 e4 e5 e6 e7.
  exists xs, x. split; [|now symmetry]. f_equal; try (destruct x; cbn in *; now subst).
Qed.

Lemma isFixApp_mkApps x args : PCUICNormalSyntax.isFixApp (mkApps x args) = PCUICNormalSyntax.isFixApp x.
Proof. unfold PCUICNormalSyntax.isFixApp. now rw head_mkApps. Qed.

(** A fixpoint application with a δ-redex (resp. an irrelevant case) at the
    bottom has its recursive argument, and that argument is relevant. *)
Lemma nth_error_app_some {A} (l l' : list A) n a : nth_error l n = Some a -> nth_error (l ++ l') n = Some a.
Proof. intro h. rw nth_error_app1; [exact (nth_error_Some_length h)|exact h]. Qed.

Lemma flex_fix_rel Γ y : @L.flex_head Σ Γ y ->
  forall mfix idx args, y = mkApps (tFix mfix idx) args ->
  exists narg fn arg, unfold_fix mfix idx = Some (narg, fn) /\ nth_error args narg = Some arg /\
    isSortRel arg.(aa_sdom) Relevant.
Proof.
  induction 1 as [c u decl body dc cb|i decl body ni db|na sA sB A B f a fl IH
    |ci p c brs mdecl idecl d r fl IH|p u pars s c fl IH|mfix idx args narg fn arg un sel rel fl IH];
    intros mfix0 idx0 args0 E; symmetry in E.
  all: try solve [head_contra E].
  - destruct (mkApps_fix_tApp _ _ _ _ _ _ _ _ _ _ E) as [l [b [-> ->]]].
    destruct (IH _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    exists narg, fn, arg. split; [exact un|split; [exact (nth_error_app_some _ _ _ _ sel)|exact rel]].
  - destruct (mkApps_eq_inj E eq_refl eq_refl) as [E1 ->]. injection E1 as -> ->.
    now exists narg, fn, arg.
Qed.

Lemma irr_fix_rel y : @irr_case_head Σ y ->
  forall mfix idx args, y = mkApps (tFix mfix idx) args ->
  exists narg fn arg, unfold_fix mfix idx = Some (narg, fn) /\ nth_error args narg = Some arg /\
    isSortRel arg.(aa_sdom) Relevant.
Proof.
  induction 1 as [ci p c brs mdecl idecl d r|na sA sB A B f a fl IH
    |ci p c brs mdecl idecl d r fl IH|p u pars s c fl IH|mfix idx args narg fn arg un sel rel fl IH];
    intros mfix0 idx0 args0 E; symmetry in E.
  all: try solve [head_contra E].
  - destruct (mkApps_fix_tApp _ _ _ _ _ _ _ _ _ _ E) as [l [b [-> ->]]].
    destruct (IH _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    exists narg, fn, arg. split; [exact un|split; [exact (nth_error_app_some _ _ _ _ sel)|exact rel]].
  - destruct (mkApps_eq_inj E eq_refl eq_refl) as [E1 ->]. injection E1 as -> ->.
    now exists narg, fn, arg.
Qed.

Lemma flex_app_inv Γ na sA sB A B f a :
  @L.flex_head Σ Γ (tApp na sA sB A B f a) -> PCUICNormalSyntax.isFixApp f = false -> @L.flex_head Σ Γ f.
Proof.
  intros H nf. remember (tApp na sA sB A B f a) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> -> -> ->. assumption.
  - rw tApp_as_mkApps in E. apply (f_equal PCUICNormalSyntax.isFixApp) in E.
    rw !isFixApp_mkApps nf in E. discriminate E.
Qed.

Lemma irr_app_inv na sA sB A B f a :
  @irr_case_head Σ (tApp na sA sB A B f a) -> PCUICNormalSyntax.isFixApp f = false -> @irr_case_head Σ f.
Proof.
  intros H nf. remember (tApp na sA sB A B f a) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> -> -> ->. assumption.
  - rw tApp_as_mkApps in E. apply (f_equal PCUICNormalSyntax.isFixApp) in E.
    rw !isFixApp_mkApps nf in E. discriminate E.
Qed.

Lemma flex_mkApps_inv Γ x args :
  @L.flex_head Σ Γ (mkApps x args) -> PCUICNormalSyntax.isFixApp x = false -> @L.flex_head Σ Γ x.
Proof.
  induction args as [|[] args IH] in x |- *; cbn; intros fl nf; [exact fl|].
  apply (flex_app_inv Γ aa_name aa_sdom aa_scod aa_dom aa_cod x aa_arg); [|exact nf].
  apply IH; [exact fl|]. rw tApp_as_mkApps isFixApp_mkApps. exact nf.
Qed.

Lemma irr_mkApps_inv x args :
  @irr_case_head Σ (mkApps x args) -> PCUICNormalSyntax.isFixApp x = false -> @irr_case_head Σ x.
Proof.
  induction args as [|[] args IH] in x |- *; cbn; intros fl nf; [exact fl|].
  apply (irr_app_inv aa_name aa_sdom aa_scod aa_dom aa_cod x aa_arg); [|exact nf].
  apply IH; [exact fl|]. rw tApp_as_mkApps isFixApp_mkApps. exact nf.
Qed.

Lemma flex_proj_inv Γ p u pars s c : @L.flex_head Σ Γ (tProj p u pars s c) -> @L.flex_head Σ Γ c.
Proof.
  intro H. remember (tProj p u pars s c) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> ->. assumption.
  - head_contra E.
Qed.

Lemma irr_proj_inv p u pars s c : @irr_case_head Σ (tProj p u pars s c) -> @irr_case_head Σ c.
Proof.
  intro H. remember (tProj p u pars s c) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> ->. assumption.
  - head_contra E.
Qed.

Lemma flex_case_inv Γ ci p c brs : @L.flex_head Σ Γ (tCase ci p c brs) -> @L.flex_head Σ Γ c.
Proof.
  intro H. remember (tCase ci p c brs) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> ->. assumption.
  - head_contra E.
Qed.

(** The relevant-case step of [irr_case_head], given the inductive is relevant. *)
Lemma irr_case_inv ci p c brs :
  (forall mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant) ->
  @irr_case_head Σ (tCase ci p c brs) -> @irr_case_head Σ c.
Proof.
  intros relevant H. remember (tCase ci p c brs) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> ->. rw (relevant _ _ d) in e. discriminate e.
  - injection E as -> -> -> ->. assumption.
  - head_contra E.
Qed.
End Shapes.

Ltac no_shape H :=
  let E := fresh "E" in
  match type of H with ?f ?y => remember y as z eqn:E end;
  destruct H; try discriminate E; try head_contra E.

(** ** Plain views: (a) and (b) *)
Section Plain.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations).
Local Abbreviation view_of := (@L.view_of cf Σ declarations).
Local Abbreviation flex_head := (@L.flex_head Σ).
Local Abbreviation irr_case_head := (@irr_case_head Σ).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).

Lemma plain_case_relevant ci u pars inv pn pred brs mdecl idecl :
  plain (FCase ci u pars (Some inv) pn pred brs) = true ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant.
Proof.
  intros isplain d.
  destruct (template_declared_inductive wfΣ translated d) as [rmd [rid [[block body] lookup]]].
  unfold vplain_frame in isplain. rw lookup in isplain.
  rw -(template_translated_relevance _ _ _ _ _ _ body).
  destruct (Ast.Env.ind_relevance rid); [reflexivity|discriminate isplain].
Qed.

Lemma frames_flex P Γ x K t : frames_of P Γ x K t -> forallb plain K ->
  PCUICNormalSyntax.isFixApp x = false -> flex_head Γ t -> flex_head Γ x.
Proof.
  induction 1 as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [forallb]; intros isplain nf fl.
  - exact fl.
  - apply andb_prop in isplain as [_ isplain].
    apply (flex_mkApps_inv Γ _ args); [|exact nf].
    apply IH; [exact isplain|rw isFixApp_mkApps; exact nf|exact fl].
  - apply andb_prop in isplain as [_ isplain].
    apply (flex_proj_inv Γ p u pars s). apply IH; [exact isplain|reflexivity|exact fl].
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain].
    apply (flex_case_inv Γ ci p _ brs). apply IH; [exact isplain|reflexivity|exact fl].
Qed.

Lemma frames_irr P Γ x K t : frames_of P Γ x K t -> forallb plain K ->
  PCUICNormalSyntax.isFixApp x = false -> irr_case_head t -> irr_case_head x.
Proof.
  induction 1 as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [forallb]; intros isplain nf fl.
  - exact fl.
  - apply andb_prop in isplain as [_ isplain].
    apply (irr_mkApps_inv _ args); [|exact nf].
    apply IH; [exact isplain|rw isFixApp_mkApps; exact nf|exact fl].
  - apply andb_prop in isplain as [_ isplain].
    apply (irr_proj_inv p u pars s). apply IH; [exact isplain|reflexivity|exact fl].
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [here isplain].
    apply (irr_case_inv ci p _ brs).
    + intros md id d'. exact (plain_case_relevant _ _ _ _ _ _ _ _ _ here d').
    + apply IH; [exact isplain|reflexivity|exact fl].
Qed.

(** The leading arguments of a fixpoint ([fix_lead_ok]: the recursive
    one, if there, is irrelevant) keep a δ-redex and an irrelevant case
    from its bottom, through plain frames. *)
Lemma frames_fix_flex P Γ x K t (D : frames_of P Γ x K t) :
  forall mfix idx args0, x = mkApps (tFix mfix idx) args0 ->
  (forall narg fn arg, unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (args0 ++ L.frames_lead_args D) narg = Some arg -> isSortRel arg.(aa_sdom) Irrelevant) ->
  forallb plain K -> flex_head Γ t -> False.
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH];
    intros mfix idx args0 -> lead isplain fl; cbn [L.frames_lead_args] in lead;
    cbn [forallb] in isplain; rw ?app_nil_r in lead.
  - destruct (flex_fix_rel _ _ fl _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
  - apply andb_prop in isplain as [_ isplain].
    apply (IH mfix idx (args0 ++ args)); [now rw mkApps_app| |exact isplain|exact fl].
    intros narg fn arg un. rw -app_assoc. exact (lead narg fn arg un).
  - apply andb_prop in isplain as [_ isplain].
    pose proof (fx := flex_proj_inv _ _ _ _ _ _ (frames_flex _ _ _ _ _ fr isplain eq_refl fl)).
    destruct (flex_fix_rel _ _ fx _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain].
    pose proof (fx := flex_case_inv _ _ _ _ _ (frames_flex _ _ _ _ _ fr isplain eq_refl fl)).
    destruct (flex_fix_rel _ _ fx _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
Qed.

Lemma frames_fix_irr P Γ x K t (D : frames_of P Γ x K t) :
  forall mfix idx args0, x = mkApps (tFix mfix idx) args0 ->
  (forall narg fn arg, unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (args0 ++ L.frames_lead_args D) narg = Some arg -> isSortRel arg.(aa_sdom) Irrelevant) ->
  forallb plain K -> irr_case_head t -> False.
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH];
    intros mfix idx args0 -> lead isplain fl; cbn [L.frames_lead_args] in lead;
    cbn [forallb] in isplain; rw ?app_nil_r in lead.
  - destruct (irr_fix_rel _ fl _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
  - apply andb_prop in isplain as [_ isplain].
    apply (IH mfix idx (args0 ++ args)); [now rw mkApps_app| |exact isplain|exact fl].
    intros narg fn arg un. rw -app_assoc. exact (lead narg fn arg un).
  - apply andb_prop in isplain as [_ isplain].
    pose proof (fx := irr_proj_inv _ _ _ _ _ (frames_irr _ _ _ _ _ fr isplain eq_refl fl)).
    destruct (irr_fix_rel _ fx _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [here isplain].
    pose proof (fx := irr_case_inv _ _ _ _ (fun md id d' => plain_case_relevant _ _ _ _ _ _ _ _ _ here d')
      (frames_irr _ _ _ _ _ fr isplain eq_refl fl)).
    destruct (irr_fix_rel _ fx _ _ _ eq_refl) as [narg [fn [arg [un [sel rel]]]]].
    pose proof (lead _ _ _ un sel). congruence.
Qed.

Lemma plain_app_frame vs K : forallb plain (L.app_frame vs K) = true -> forallb plain K = true.
Proof. destruct vs; cbn; [easy|]. intro h. try apply andb_prop in h as [_ h]. exact h. Qed.

(** (a) and (b): on a plain view, a δ-redex at the bottom means a flex
    view head, and there is no irrelevant case at the bottom. *)
Theorem view_plain P Γ t h K hv : view_of P Γ t h K hv -> vplain (template_inductive declarations) (h, K) = true ->
  (flex_head Γ t -> vflex h = None -> False) * (irr_case_head t -> False).
Proof.
  intros V isplain. unfold vplain in isplain. cbn [fst snd] in isplain.
  apply andb_prop in isplain as [ph pk].
  destruct V as [x Bx h K hv hx tx hold fr|i u args vs K hv all fr|i k u args vs K hv all fr
    |mfix mfix' idx Bx K hv fr blk tx hold flo].
  - destruct hx as [s|na sA sB A B dom cod hd hc|na sA sB A B b dom body hd hb|l lt|c u
      |mfix mfix' idx blk|ci p c brs mdecl idecl pars pinvs pred cv brs' d co hc].
    all: try solve [cbn in ph; discriminate ph].
    all: solve [split;
      [intros fl vn; try (unfold vflex in vn; discriminate vn);
       pose proof (fx := frames_flex _ _ _ _ _ fr pk eq_refl fl); no_shape fx
      |intros ir; pose proof (fx := frames_irr _ _ _ _ _ fr pk eq_refl ir); no_shape fx]].
  - apply plain_app_frame in pk. split.
    + intros fl _. pose proof (fx := frames_flex _ _ _ _ _ fr pk eq_refl fl). no_shape fx.
    + intros ir. pose proof (fx := frames_irr _ _ _ _ _ fr pk eq_refl ir). no_shape fx.
  - apply plain_app_frame in pk. split.
    + intros fl _. pose proof (fx := frames_flex _ _ _ _ _ fr pk eq_refl fl). no_shape fx.
    + intros ir. pose proof (fx := frames_irr _ _ _ _ _ fr pk eq_refl ir). no_shape fx.
  - (* the fixpoint head: [fix_lead_ok] *)
    split; [intros fl _|intros ir].
    + exact (frames_fix_flex _ _ _ _ _ fr mfix' idx [] eq_refl flo pk fl).
    + exact (frames_fix_irr _ _ _ _ _ fr mfix' idx [] eq_refl flo pk ir).
Qed.
End Plain.

(** ** A flex view head: the term is neutral *)
Definition rigid_top (y : term) : bool :=
  match head y with tRel _ | tConst _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => true | _ => false end.

Lemma rigid_top_whne {cf : checker_flags} {Σ : global_env_ext} {Γ y} :
  whnf_s Σ Γ y -> rigid_top y = true -> whne_s Σ Γ y.
Proof.
  destruct 1 as [y ne| | | | | | |]; unfold rigid_top; rw ?head_mkApps; cbn; intro top;
    try discriminate top. exact ne.
Qed.

Section Rigid.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations).
Local Abbreviation view_of := (@L.view_of cf Σ declarations).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).

Lemma frames_top P Γ x K t : frames_of P Γ x K t -> forallb plain K ->
  rigid_top x = true -> rigid_top t = true.
Proof.
  induction 1 as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [forallb]; intros isplain top.
  - exact top.
  - apply andb_prop in isplain as [_ isplain]. apply IH; [exact isplain|].
    unfold rigid_top in *. now rw head_mkApps.
  - apply andb_prop in isplain as [_ isplain]. now apply IH.
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain]. now apply IH.
Qed.

Lemma view_rigid_whne P Γ u h K hv : view_of P Γ u h K hv -> vplain (template_inductive declarations) (h, K) = true ->
  vflex h <> None -> whnf_s Σ Γ u -> whne_s Σ Γ u.
Proof.
  intros V isplain vf ws. unfold vplain in isplain. cbn [fst snd] in isplain.
  apply andb_prop in isplain as [_ pk].
  destruct V as [x Bx h K hv hx tx hold fr|i u0 args vs K hv all fr|i k u0 args vs K hv all fr
    |mfix mfix' idx Bx K hv fr blk tx hold flo];
    [destruct hx|..]; unfold vflex in vf; try congruence.
  all: apply (rigid_top_whne ws); exact (frames_top _ _ _ _ _ fr pk eq_refl).
Qed.
End Rigid.

(** ** The settle lemma *)
Section Settle.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation view_of := (@L.view_of cf Σ declarations).

(** The common core: the held term of a plain weak head, non-flex or
    rigid, is [whnf_s] with neither driver head at its bottom, and has the
    value's view. *)
Lemma settle_core n P Γ t T v :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u, holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × whnf_s Σ Γ u ×
     (@L.cofix_head Σ Γ u -> False) × (@irr_case_head Σ u -> False) ×
     view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain branch.
  destruct (L.whnf_holds env n P Γ t T v v typed held wh) as [[u [hu [cu [exposed nocofix]]]]].
  pose proof (tu := (cumul_typing wfΣ _ Conv _ _ _ cu).2).
  destruct (L.view P v) as [h K] eqn:vw. cbn [fst snd] in *.
  destruct (L.view_holds env n P Γ v u h K hu wh vw) as [[V] _].
  destruct (view_plain wfΣ translated _ _ _ _ _ _ V isplain) as [noflex noirr].
  assert (ws : ∥ whnf_s Σ Γ u ∥).
  { destruct branch as [vn|[m unf]].
    - destruct exposed as [ws|fl]; [now sq|exfalso; exact (noflex fl vn)].
    - destruct (L.unfold1_rigid env m n P Γ u T v tu hu wh unf) as [[ws _]]. now sq. }
  destruct ws as [ws]. sq. exists u.
  exact (hu, (cu, (ws, (nocofix, (noirr, V))))).
Qed.

(** SETTLE with the view of the held term. *)
Theorem settle_view n P Γ t T v :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u, holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × PCUICDeepNormal.whnf Σ Γ u ×
     view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain branch.
  destruct (settle_core n P Γ t T v typed held wh isplain branch)
    as [[u [hu [cu [ws [nocofix [noirr V]]]]]]].
  sq. exists u. exact (hu, (cu, (whnf_s_whnf ws nocofix noirr, V))).
Qed.

Theorem settle n P Γ t T s v :
  typing Σ Γ t T -> typing Σ Γ T (tSort s) -> Sort.is_sprop s = false ->
  holds P Γ v t -> L.whnf n P v = Some v -> vplain (template_inductive declarations) (L.view P v) = true ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u, holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × PCUICDeepNormal.whnf Σ Γ u ∥.
Proof.
  intros typed _ _ held wh isplain branch.
  destruct (settle_view n P Γ t T v typed held wh isplain branch) as [[u [hu [cu [nf _]]]]].
  sq. exists u. exact (hu, (cu, nf)).
Qed.

(** The rigid flex branch: the held term is an opaque neutral; its view
    head (a constant or a level, [vflex]) is its bottom: [view_of] with
    [ho_const]/[ho_level] and plain frames. *)
Theorem settle_rigid n m P Γ t T v k :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true ->
  vflex (fst (L.view P v)) = Some k -> L.unfold1 m P v = Some None ->
  ∥ ∑ u, holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × PCUICDeepNormal.whne Σ Γ u ×
     declarative_opaque_head Σ Γ u ×
     view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain vf unf.
  destruct (settle_core n P Γ t T v typed held wh isplain (or_intror (ex_intro _ m unf)))
    as [[u [hu [cu [ws [nocofix [noirr V]]]]]]].
  pose proof (ne := view_rigid_whne _ _ _ _ _ _ V isplain ltac:(rw vf; discriminate) ws).
  pose proof (dne := whne_s_whne ne nocofix noirr).
  pose proof (tu := (cumul_typing wfΣ _ Conv _ _ _ cu).2).
  pose proof (cne := PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj dne _ tu).
  sq. exists u. exact (hu, (cu, (dne, (doh_neutral _ _ _ cne, V)))).
Qed.
End Settle.

End ValueDriverCompleteA.
