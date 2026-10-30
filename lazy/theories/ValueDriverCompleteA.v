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
From MetaRocq.Lazy Require EngineDriver.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteA (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import D := ValueDriverSound L G.

(** An irrelevant case at the bottom of the spine, through what
    [flex_head]/[cofix_head] pass through. *)
Section Bottom.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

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

(** A quotient eliminator applied to its matched node at the bottom of the
    spine (LAZY_URP_NOFUEL §2.14 U5, Q-R1): [Quot.lift] with at least six
    nodes, [Quot.ind] with at least five ([quot_eliminator_headb] on the
    function of an application), through what [irr_case_head] passes
    through.  PR #8's [whne] has no [dn_whne_app] for it (a stuck one is
    neutral only by [dn_whne_quot_*_stuck]/[_irrel]); the driver refuses it
    for rejections ([vplain]'s [vquot_head]). *)
Inductive quot_head : term -> Type :=
| qh_base na sA sB A B f a :
    PCUICNormalSyntax.quot_eliminator_headb Σ f = true -> quot_head (tApp na sA sB A B f a)
| qh_app na sA sB A B f a : quot_head f -> quot_head (tApp na sA sB A B f a)
| qh_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    quot_head c -> quot_head (tCase ci p c brs)
| qh_proj p u pars s c : quot_head c -> quot_head (tProj p u pars s c)
| qh_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    quot_head arg.(aa_arg) -> quot_head (mkApps (tFix mfix idx) args).

(** (c) [whne_s] with neither driver head nor a quotient eliminator spine at
    the bottom is [whne]. *)
Lemma whne_s_whne {Γ t} :
  whne_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head t -> False) -> (quot_head t -> False) ->
  PCUICDeepNormal.whne Σ Γ t.
Proof.
  induction 1 as [| | na sA sB A B f a ne IH nf | ci p c brs mdecl idecl d rel ne IH
    | ci p c brs mdecl idecl d irr | p u pars s c ne IH | p u pars s mfix idx args
    | mfix idx un | mfix idx args narg fn un short | mfix idx args narg fn a un sel ne IH
    | mfix idx args narg fn a un sel irr]; intros nocofix noirr noquot.
  - now apply PCUICDeepNormal.dn_whne_rel.
  - eapply PCUICDeepNormal.dn_whne_const; eassumption.
  - destruct (PCUICNormalSyntax.quot_eliminator_headb Σ f) eqn:qe; [exfalso; apply noquot; now apply qh_base|].
    apply PCUICDeepNormal.dn_whne_app; [|exact nf|exact qe].
    apply IH; intro h;
      [apply nocofix; now apply L.ch_app|apply noirr; now apply ih_app|apply noquot; now apply qh_app].
  - eapply PCUICDeepNormal.dn_whne_case; [exact d|exact rel|].
    apply IH; intro h; [apply nocofix; eapply L.ch_case; eassumption|apply noirr; eapply ih_case; eassumption
      |apply noquot; eapply qh_case; eassumption].
  - exfalso. apply noirr. eapply ih_base; eassumption.
  - apply PCUICDeepNormal.dn_whne_proj.
    apply IH; intro h; [apply nocofix; now apply L.ch_proj|apply noirr; now apply ih_proj|apply noquot; now apply qh_proj].
  - exfalso. apply nocofix. apply L.ch_proj_cofix.
  - now apply PCUICDeepNormal.dn_whne_fix_undef.
  - eapply PCUICDeepNormal.dn_whne_fix_short; eassumption.
  - pose proof (sel' := sel). rw nth_error_map in sel'.
    destruct (nth_error args narg) as [y|] eqn:selected; [|discriminate sel'].
    cbn in sel'. injection sel' as same. subst a.
    destruct (relevance_of_sort y.(aa_sdom)) eqn:relevant.
    + eapply PCUICDeepNormal.dn_whne_fix_stuck; [exact un|exact sel|].
      apply IH; intro h; [apply nocofix; eapply L.ch_fix; eassumption|apply noirr; eapply ih_fix; eassumption
        |apply noquot; eapply qh_fix; eassumption].
    + eapply PCUICDeepNormal.dn_whne_fix_irrel; eassumption.
  - eapply PCUICDeepNormal.dn_whne_fix_irrel; eassumption.
Qed.

Lemma whnf_s_whnf {Γ t} :
  whnf_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head t -> False) -> (quot_head t -> False) ->
  PCUICDeepNormal.whnf Σ Γ t.
Proof.
  destruct 1 as [t ne| | | | | | |]; intros nocofix noirr noquot.
  - apply PCUICDeepNormal.dn_whnf_ne. exact (whne_s_whne ne nocofix noirr noquot).
  - apply PCUICDeepNormal.dn_whnf_sort.
  - apply PCUICDeepNormal.dn_whnf_prod.
  - apply PCUICDeepNormal.dn_whnf_lambda.
  - apply PCUICDeepNormal.dn_whnf_ind.
  - apply PCUICDeepNormal.dn_whnf_construct.
  - apply PCUICDeepNormal.dn_whnf_cofix.
  - apply PCUICDeepNormal.dn_whnf_cofix_app.
Qed.
End Bottom.

(** ** WP-Q Q7 (LAZY_URP_NOFUEL §2.14 U5, Q-R2): stuck quotient eliminator spines

    [qnode t n]: [n] is the matched node of a quotient eliminator spine at
    the bottom of [t] (through what [irr_case_head] passes through): the
    argument of an application whose function is an eliminator waiting for
    its node ([quot_eliminator_headb], PR #8's [dn_whne_app] premise).
    [qrel Γ t t']: [t'] is [t] with application arguments replaced by
    convertible terms, along the spine (functions, scrutinees, projected
    terms and arguments are followed; nothing else changes).  A stuck
    spine is not [whne] as it is held (its node is the value's own,
    possibly unreduced, argument), but the term with each such node
    replaced by its stuck weak head is ([whne_s_qrel], by
    [dn_whne_quot_*_stuck]); the comparison facts are read on that term
    and carried back by [qrel] (the spine's bottom, its frames and its
    arguments up to conversion are unchanged). *)
Section QNode.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

Inductive qnode : term -> term -> Type :=
| qn_base na sA sB A B f a :
    PCUICNormalSyntax.quot_eliminator_headb Σ f = true -> qnode (tApp na sA sB A B f a) a
| qn_app na sA sB A B f a n : qnode f n -> qnode (tApp na sA sB A B f a) n
| qn_case ci p c brs mdecl idecl n :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    qnode c n -> qnode (tCase ci p c brs) n
| qn_proj p u pars s c n : qnode c n -> qnode (tProj p u pars s c) n
| qn_fix mfix idx args narg fn arg n :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    qnode arg.(aa_arg) n -> qnode (mkApps (tFix mfix idx) args) n.

Inductive qrel (Γ : context) : term -> term -> Type :=
| qr_refl t : qrel Γ t t
| qr_app na sA sB A B f f' a : qrel Γ f f' -> qrel Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| qr_arg na sA sB A B f a a' : qrel Γ a a' -> qrel Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| qr_node na sA sB A B f a a' X : cumulSpec0 typing Σ Γ Conv a a' X ->
    qrel Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| qr_case ci p c c' brs : qrel Γ c c' -> qrel Γ (tCase ci p c brs) (tCase ci p c' brs)
| qr_proj p u pars s c c' : qrel Γ c c' -> qrel Γ (tProj p u pars s c) (tProj p u pars s c').

(** A node whose weak head the stuck rules accept. *)
Definition node_ok (Γ : context) (n : term) : Type :=
  ∑ n' X, cumulSpec0 typing Σ Γ Conv n n' X × PCUICDeepNormal.whne Σ Γ n' ×
    (PCUICNormalSyntax.quot_mk_spineb Σ n' = false).

Lemma qnode_quot_head t n : qnode t n -> @quot_head Σ t.
Proof.
  induction 1.
  - now apply qh_base.
  - now apply qh_app.
  - eapply qh_case; eassumption.
  - now apply qh_proj.
  - eapply qh_fix; eassumption.
Qed.
End QNode.

(** The two eliminator spines of PR #8's stuck rules are quotient eliminator
    spines ([dn_whne_quot_*_stuck]/[_irrel] are refuted by [quot_head]'s
    exclusion). *)
Section QuotSpines.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma quot_lift_head {lift u decl n1 n2 n3 n4 n5 n6} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  @quot_head Σ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]).
Proof. intros d hk. apply qh_base. exact (PCUICNormalComplete.quot_eliminator_headb_lift wfΣ d hk). Qed.

Lemma quot_ind_head {ind u decl n1 n2 n3 n4 n5} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  @quot_head Σ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]).
Proof. intros d hk. apply qh_base. exact (PCUICNormalComplete.quot_eliminator_headb_ind wfΣ d hk). Qed.
End QuotSpines.

(** Refutes a goal from [noquot : quot_head (tApp _ _ _ _ _ f _) -> False]
    where [f] is an eliminator spine waiting for its matched node (the
    shape [dn_whne_quot_*] leave after inversion). *)
Ltac quot_spine_absurd wfΣ noquot :=
  exfalso; apply noquot; apply qh_base;
  match goal with
  | d : declared_constant _ ?c ?decl, k : cst_quot ?decl = Some QuotLift |- _ =>
      exact (PCUICNormalComplete.quot_eliminator_headb_lift wfΣ d k)
  | d : declared_constant _ ?c ?decl, k : cst_quot ?decl = Some QuotInd |- _ =>
      exact (PCUICNormalComplete.quot_eliminator_headb_ind wfΣ d k)
  end.

(** ** Shapes at the bottom of a frame stack *)
Ltac head_contra E :=
  apply (f_equal head) in E; rw ?head_mkApps in E; cbn in E; discriminate E.

Section Shapes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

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
(** Quotient eliminator spines at the bottom (U5, Q-R1): their shapes. *)
Definition quot_arity (k : quot_kind) : option nat :=
  match k with QuotLift => Some 5 | QuotInd => Some 4 | _ => None end.

(** What a quotient eliminator spine at the bottom of [mkApps x args] can be:
    one at the bottom of [x], [x] an eliminator applied to its matched node
    among [args], or [x] a fixpoint whose relevant recursive argument (among
    [args]) has one at its bottom. *)
Definition quot_spine_at (x : term) (args : list app_annot) : Type :=
  @quot_head Σ x +
  (∑ k m, (PCUICNormalSyntax.quot_kind_of Σ x = Some k) × (quot_arity k = Some m) × (m < #|args|)) +
  (∑ mfix idx narg fn arg, (x = tFix mfix idx) × (unfold_fix mfix idx = Some (narg, fn)) ×
     (nth_error args narg = Some arg) × isSortRel arg.(aa_sdom) Relevant).

Lemma quot_mkApps_inv x args : isApp x = false -> @quot_head Σ (mkApps x args) -> quot_spine_at x args.
Proof.
  intros nx. induction args as [|a args IH] using rev_ind; intro qh.
  - left. left. exact qh.
  - remember (mkApps x (args ++ [a])) as y eqn:E.
    rw mkApps_app in E. cbn [mkApps mkApp] in E.
    destruct qh as [na sA sB A B f a0 qe|na sA sB A B f a0 qf|ci p c brs mdecl idecl d r qc|p u pars s c qc
      |mfix idx args0 narg fn arg un sel rel qa]; try discriminate E.
    + injection E as -> -> -> -> -> -> ->.
      unfold PCUICNormalSyntax.quot_eliminator_headb in qe.
      rw (decompose_app_mkApps x args ltac:(now rw nx)) in qe.
      left. right.
      destruct (PCUICNormalSyntax.quot_kind_of Σ x) as [[]|] eqn:kx; try discriminate qe;
        apply Nat.eqb_eq in qe; eexists; eexists; (split; [reflexivity|split; [reflexivity|]]);
        rw length_app; cbn; lia.
    + injection E as -> -> -> -> -> -> ->.
      destruct (IH qf) as [[q|[k [m [kx [km lt]]]]]|[mfix [idx [narg [fn [arg [ex [un [sel rel]]]]]]]]].
      * left. left. exact q.
      * left. right. exists k, m. split; [exact kx|split; [exact km|rw length_app; lia]].
      * right. exists mfix, idx, narg, fn, arg.
        split; [exact ex|split; [exact un|split; [exact (nth_error_app_some _ _ _ _ sel)|exact rel]]].
    + destruct (mkApps_fix_tApp _ _ _ _ _ _ _ _ _ _ E) as [l [b [-> eqf]]].
      rw mkApps_app in E. cbn [mkApps mkApp] in E. injection E as e1 e2 e3 e4 e5 e6 e7.
      assert (eb : b = a) by (destruct a, b; cbn in *; congruence). subst b.
      destruct (mkApps_eq_inj (eq_sym eqf) eq_refl ltac:(now rw nx)) as [<- <-].
      right. exists mfix, idx, narg, fn, arg. now repeat split.
Qed.

Lemma quot_proj_inv p u pars s c : @quot_head Σ (tProj p u pars s c) -> @quot_head Σ c.
Proof.
  intro H. remember (tProj p u pars s c) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> ->. assumption.
  - head_contra E.
Qed.

Lemma quot_case_inv ci p c brs : @quot_head Σ (tCase ci p c brs) -> @quot_head Σ c.
Proof.
  intro H. remember (tCase ci p c brs) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> ->. assumption.
  - head_contra E.
Qed.

Lemma quot_fix_inv mfix idx : @quot_head Σ (tFix mfix idx) -> False.
Proof.
  intro H. remember (tFix mfix idx) as y eqn:E. destruct H; try discriminate E.
  destruct args as [|a args _] using rev_ind.
  - destruct narg; discriminate.
  - rw mkApps_app in E. discriminate E.
Qed.

(** WP-Q Q7: what a matched node at the bottom of [mkApps x args] can be. *)
Definition qnode_at (x : term) (args : list app_annot) (n : term) : Type :=
  qnode (Σ := Σ) x n +
  (∑ k m arg, (PCUICNormalSyntax.quot_kind_of Σ x = Some k) × (quot_arity k = Some m) ×
     (nth_error args m = Some arg) × (arg.(aa_arg) = n)) +
  (∑ mfix idx narg fn arg, (x = tFix mfix idx) × (unfold_fix mfix idx = Some (narg, fn)) ×
     (nth_error args narg = Some arg) × isSortRel arg.(aa_sdom) Relevant).

Lemma qnode_mkApps_inv x args n : isApp x = false -> qnode (Σ := Σ) (mkApps x args) n -> qnode_at x args n.
Proof.
  intros nx. induction args as [|a args IH] using rev_ind; intro qh.
  - left. left. exact qh.
  - remember (mkApps x (args ++ [a])) as y eqn:E.
    rw mkApps_app in E. cbn [mkApps mkApp] in E.
    destruct qh as [na sA sB A B f a0 qe|na sA sB A B f a0 n0 qf|ci p c brs mdecl idecl n0 d r qc|p u pars s c n0 qc
      |mfix idx args0 narg fn arg n0 un sel rel qa]; try discriminate E.
    + injection E as -> -> -> -> -> -> ->.
      unfold PCUICNormalSyntax.quot_eliminator_headb in qe.
      rw (decompose_app_mkApps x args ltac:(now rw nx)) in qe.
      left. right.
      destruct (PCUICNormalSyntax.quot_kind_of Σ x) as [[]|] eqn:kx; try discriminate qe;
        apply Nat.eqb_eq in qe; eexists; eexists; exists a;
        (split; [reflexivity|split; [reflexivity|split; [|reflexivity]]]);
        rw nth_error_app2; try lia; rw qe Nat.sub_diag; reflexivity.
    + injection E as -> -> -> -> -> -> ->.
      destruct (IH qf) as [[q|[k [m [arg [kx [km [sel ea]]]]]]]|[mfix [idx [narg [fn [arg [ex [un [sel rel]]]]]]]]].
      * left. left. exact q.
      * left. right. exists k, m, arg. split; [exact kx|split; [exact km|split; [exact (nth_error_app_some _ _ _ _ sel)|exact ea]]].
      * right. exists mfix, idx, narg, fn, arg.
        split; [exact ex|split; [exact un|split; [exact (nth_error_app_some _ _ _ _ sel)|exact rel]]].
    + destruct (mkApps_fix_tApp _ _ _ _ _ _ _ _ _ _ E) as [l [b [-> eqf]]].
      rw mkApps_app in E. cbn [mkApps mkApp] in E. injection E as e1 e2 e3 e4 e5 e6 e7.
      assert (eb : b = a) by (destruct a, b; cbn in *; congruence). subst b.
      destruct (mkApps_eq_inj (eq_sym eqf) eq_refl ltac:(now rw nx)) as [<- <-].
      right. exists mfix, idx, narg, fn, arg. now repeat split.
Qed.

Lemma qnode_proj_inv p u pars s c n : qnode (Σ := Σ) (tProj p u pars s c) n -> qnode (Σ := Σ) c n.
Proof.
  intro H. remember (tProj p u pars s c) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> ->. assumption.
  - head_contra E.
Qed.

Lemma qnode_case_inv ci p c brs n : qnode (Σ := Σ) (tCase ci p c brs) n -> qnode (Σ := Σ) c n.
Proof.
  intro H. remember (tCase ci p c brs) as y eqn:E. destruct H; try discriminate E.
  - injection E as -> -> -> -> . assumption.
  - head_contra E.
Qed.

End Shapes.

Ltac no_shape H :=
  let E := fresh "E" in
  match type of H with ?f ?y => remember y as z eqn:E end;
  destruct H; try discriminate E; try head_contra E.


(** The spine's head and length through [qrel]. *)
Lemma decompose_app_rec_split t l :
  decompose_app_rec t l = ((decompose_app t).1, (decompose_app t).2 ++ l).
Proof.
  induction t in l |- *; try reflexivity.
  unfold decompose_app. cbn [decompose_app_rec].
  match goal with IH : forall l, decompose_app_rec ?f l = _ |- decompose_app_rec ?f _ = _ =>
    rw !IH end.
  cbn. rw -app_assoc. reflexivity.
Qed.

Section QRel.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition qshape (t : term) : option quot_kind * bool * nat :=
  (PCUICNormalSyntax.quot_kind_of Σ (decompose_app t).1, PCUICNormalSyntax.isFixApp t, #|(decompose_app t).2|).

Lemma decompose_app_tApp na sA sB A B f a :
  decompose_app (tApp na sA sB A B f a) =
  ((decompose_app f).1, (decompose_app f).2 ++ [mk_app_annot na sA sB A B a]).
Proof. unfold decompose_app at 1. cbn [decompose_app_rec]. exact (decompose_app_rec_split f _). Qed.

Lemma qshape_app na sA sB A B f a :
  qshape (tApp na sA sB A B f a) =
  ((qshape f).1.1, (qshape f).1.2, S (qshape f).2).
Proof.
  unfold qshape, PCUICNormalSyntax.isFixApp, head. rw decompose_app_tApp. cbn [fst snd].
  rw length_app. cbn [length]. f_equal. lia.
Qed.

Lemma qrel_qshape {Γ t t'} : qrel (Σ := Σ) Γ t t' -> qshape t' = qshape t.
Proof. induction 1; rw ?qshape_app; try congruence; reflexivity. Qed.

Lemma qrel_isFixApp {Γ t t'} : qrel (Σ := Σ) Γ t t' -> PCUICNormalSyntax.isFixApp t' = PCUICNormalSyntax.isFixApp t.
Proof. intro r. pose proof (qrel_qshape r) as e. unfold qshape in e. congruence. Qed.

Lemma qrel_qeh {Γ t t'} : qrel (Σ := Σ) Γ t t' ->
  PCUICNormalSyntax.quot_eliminator_headb Σ t' = PCUICNormalSyntax.quot_eliminator_headb Σ t.
Proof.
  intro r. pose proof (qrel_qshape r) as e. unfold qshape in e. injection e as e1 _ e3.
  unfold PCUICNormalSyntax.quot_eliminator_headb.
  destruct (decompose_app t) as [h l], (decompose_app t') as [h' l']. cbn in *. now rw e1 e3.
Qed.

(** [qrel] is a conversion, read at any type of either side. *)
Lemma qrel_conv {Γ t t'} : qrel (Σ := Σ) Γ t t' ->
  (forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t t' T) ×
  (forall T, typing Σ Γ t' T -> cumulSpec0 typing Σ Γ Conv t t' T).
Proof.
  induction 1 as [t|na sA sB A B f f' a r [fl fr]|na sA sB A B f a a' r [al ar]|na sA sB A B f a a' X c
    |ci p c c' brs r [cl cr]|p u pars s c c' r [cl cr]].
  - split; intros T h; exact (cumul_Refl typing Σ Γ Conv t T h).
  - split; intros T h.
    + rw !tApp_as_mkApps in h |- *. exact (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ f f' _ fl T h).
    + rw !tApp_as_mkApps in h |- *. apply (cumul_Sym _ _ _ Conv).
      exact (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ f' f _
        (fun A0 h0 => cumul_Sym _ _ _ Conv _ _ _ (fr A0 h0)) T h).
  - split; intros T h.
    + exact (ComputationalSoundness.app_argument_comparison_sound wfΣ h (al A (inversion_App_parts h).2.2.2)).
    + apply (cumul_Sym _ _ _ Conv).
      exact (ComputationalSoundness.app_argument_comparison_sound wfΣ h
        (cumul_Sym _ _ _ Conv _ _ _ (ar A (inversion_App_parts h).2.2.2))).
  - split; intros T h.
    + exact (ComputationalSoundness.app_argument_comparison_sound wfΣ h
        (conv_retarget (wfΣ := wfΣ) c (inversion_App_parts h).2.2.2)).
    + apply (cumul_Sym _ _ _ Conv).
      exact (ComputationalSoundness.app_argument_comparison_sound wfΣ h
        (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ c) (inversion_App_parts h).2.2.2)).
  - split; intros T h.
    + exact (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ h cl).
    + apply (cumul_Sym _ _ _ Conv).
      exact (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ h
        (fun A0 h0 => cumul_Sym _ _ _ Conv _ _ _ (cr A0 h0))).
  - split; intros T h.
    + exact (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ h cl).
    + apply (cumul_Sym _ _ _ Conv).
      exact (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ h
        (fun A0 h0 => cumul_Sym _ _ _ Conv _ _ _ (cr A0 h0))).
Qed.

Lemma qrel_mkApps_r {Γ f f'} suf : qrel (Σ := Σ) Γ f f' -> qrel (Σ := Σ) Γ (mkApps f suf) (mkApps f' suf).
Proof.
  induction suf as [|[] suf IH] in f, f' |- *; intro r; [exact r|].
  cbn. apply IH. now apply qr_app.
Qed.

Lemma skipn_nth_cons {X} (l : list X) k y : nth_error l k = Some y -> skipn k l = y :: skipn (S k) l.
Proof.
  induction l as [|x l IH] in k |- *; destruct k; cbn; try discriminate; [now intros [= ->]|].
  exact (IH k).
Qed.

Lemma qrel_mkApps_arg {Γ} h args k y a' :
  nth_error args k = Some y -> qrel (Σ := Σ) Γ y.(aa_arg) a' ->
  qrel (Σ := Σ) Γ (mkApps h args)
    (mkApps h (firstn k args ++ mk_app_annot y.(aa_name) y.(aa_sdom) y.(aa_scod) y.(aa_dom) y.(aa_cod) a' :: skipn (S k) args)).
Proof.
  intros sel r.
  rw -{1}(firstn_skipn k args). rw (skipn_nth_cons _ _ _ sel).
  rw !mkApps_app. cbn [mkApps]. apply qrel_mkApps_r.
  destruct y. cbn in *. now apply qr_arg.
Qed.

(** An eliminator waiting for its node. *)
Lemma quot_headb_inv f : PCUICNormalSyntax.quot_eliminator_headb Σ f = true ->
  ∑ c u decl args, (f = mkApps (tConst c u) args) × declared_constant Σ c decl ×
    (((decl.(cst_quot) = Some QuotLift) × (#|args| = 5)) + ((decl.(cst_quot) = Some QuotInd) × (#|args| = 4))).
Proof.
  unfold PCUICNormalSyntax.quot_eliminator_headb.
  destruct (decompose_app f) as [h args] eqn:da. apply decompose_app_inv in da. subst f.
  destruct h as [| | | | | | | |kn ui| | | | | | |]; try (cbn; discriminate).
  cbn. unfold lookup_constant, lookup_constant_gen.
  destruct (lookup_env Σ kn) as [[d|]|] eqn:le; try discriminate.
  assert (dc : declared_constant Σ kn d) by (apply declared_constant_from_gen; exact le).
  intro q. exists kn, ui, d, args. split; [reflexivity|split; [exact dc|]].
  destruct (cst_quot d) as [[]|]; try discriminate q; apply Nat.eqb_eq in q; [left|right]; now split.
Qed.

Lemma quot_stuck_whne {Γ na sA sB A B f n'} :
  PCUICNormalSyntax.quot_eliminator_headb Σ f = true ->
  PCUICDeepNormal.whne Σ Γ n' -> PCUICNormalSyntax.quot_mk_spineb Σ n' = false ->
  PCUICDeepNormal.whne Σ Γ (tApp na sA sB A B f n').
Proof.
  intros qe wn nm. destruct (quot_headb_inv f qe) as [c [u [decl [args [-> [dc [[hk hl]|[hk hl]]]]]]]].
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|]]]]]]; cbn in hl; try lia.
    exact (PCUICDeepNormal.dn_whne_quot_lift_stuck Σ Γ c u decl n1 n2 n3 n4 n5
      (mk_app_annot na sA sB A B n') dc hk wn nm).
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|]]]]]; cbn in hl; try lia.
    exact (PCUICDeepNormal.dn_whne_quot_ind_stuck Σ Γ c u decl n1 n2 n3 n4
      (mk_app_annot na sA sB A B n') dc hk wn nm).
Qed.

(** (c') [whne_s] with neither driver head at the bottom, its stuck
    quotient nodes replaced by their stuck weak heads, is [whne]. *)
Lemma whne_s_qrel {Γ t} :
  whne_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head (Σ := Σ) t -> False) ->
  (forall n, qnode (Σ := Σ) t n -> ∥ node_ok (Σ := Σ) Γ n ∥) ->
  ∥ ∑ t', qrel (Σ := Σ) Γ t t' × PCUICDeepNormal.whne Σ Γ t' ∥.
Proof.
  induction 1 as [| | na sA sB A B f a ne IH nf | ci p c brs mdecl idecl d rel ne IH
    | ci p c brs mdecl idecl d irr | p u pars s c ne IH | p u pars s mfix idx args
    | mfix idx un | mfix idx args narg fn un short | mfix idx args narg fn a un sel ne IH
    | mfix idx args narg fn a un sel irr]; intros nocofix noirr nodes.
  - sq; eexists; split; [apply qr_refl|]. now apply PCUICDeepNormal.dn_whne_rel.
  - sq; eexists; split; [apply qr_refl|]. eapply PCUICDeepNormal.dn_whne_const; eassumption.
  - destruct (PCUICNormalSyntax.quot_eliminator_headb Σ f) eqn:qe.
    + destruct (nodes a (qn_base _ _ _ _ _ _ _ qe)) as [[a' [X [c [wa nm]]]]].
      sq. exists (tApp na sA sB A B f a'). split; [exact (qr_node _ _ _ _ _ _ _ _ _ _ c)|].
      exact (quot_stuck_whne qe wa nm).
    + destruct (IH (fun h => nocofix (L.ch_app _ _ _ _ _ _ _ _ h)) (fun h => noirr (ih_app _ _ _ _ _ _ _ h))
        (fun n q => nodes n (qn_app _ _ _ _ _ _ _ _ q))) as [[f' [rf wf]]].
      sq. exists (tApp na sA sB A B f' a). split; [now apply qr_app|].
      apply PCUICDeepNormal.dn_whne_app; [exact wf|rw (qrel_isFixApp rf); exact nf|rw (qrel_qeh rf); exact qe].
  - destruct (IH (fun h => nocofix (L.ch_case _ _ _ _ _ _ _ d rel h)) (fun h => noirr (ih_case _ _ _ _ _ _ d rel h))
      (fun n q => nodes n (qn_case _ _ _ _ _ _ _ d rel q))) as [[c' [rc wc]]].
    sq. exists (tCase ci p c' brs). split; [now apply qr_case|].
    eapply PCUICDeepNormal.dn_whne_case; eassumption.
  - exfalso. apply noirr. eapply ih_base; eassumption.
  - destruct (IH (fun h => nocofix (L.ch_proj _ _ _ _ _ _ h)) (fun h => noirr (ih_proj _ _ _ _ _ h))
      (fun n q => nodes n (qn_proj _ _ _ _ _ _ q))) as [[c' [rc wc]]].
    sq. exists (tProj p u pars s c'). split; [now apply qr_proj|].
    now apply PCUICDeepNormal.dn_whne_proj.
  - exfalso. apply nocofix. apply L.ch_proj_cofix.
  - sq; eexists; split; [apply qr_refl|]. now apply PCUICDeepNormal.dn_whne_fix_undef.
  - sq; eexists; split; [apply qr_refl|]. eapply PCUICDeepNormal.dn_whne_fix_short; eassumption.
  - pose proof (sel' := sel). rw nth_error_map in sel'.
    destruct (nth_error args narg) as [y|] eqn:selected; [|discriminate sel'].
    cbn in sel'. injection sel' as same. subst a.
    destruct (relevance_of_sort y.(aa_sdom)) eqn:relevant.
    + destruct (IH (fun h => nocofix (L.ch_fix _ _ _ _ _ _ _ un selected relevant h))
        (fun h => noirr (ih_fix _ _ _ _ _ _ un selected relevant h))
        (fun n q => nodes n (qn_fix _ _ _ _ _ _ _ un selected relevant q))) as [[a' [ra wa]]].
      sq. eexists. split; [exact (qrel_mkApps_arg (tFix mfix idx) args narg y a' selected ra)|].
      eapply PCUICDeepNormal.dn_whne_fix_stuck; [exact un| |exact wa].
      rw nth_error_map nth_error_app2; rw length_firstn; [lia|].
      rw (Nat.min_l _ _ (Nat.lt_le_incl _ _ (nth_error_Some_length selected))) Nat.sub_diag. reflexivity.
    + eapply PCUICDeepNormal.dn_whne_fix_irrel in relevant; [|exact un|exact selected].
      sq; eexists; split; [apply qr_refl|exact relevant].
  - sq; eexists; split; [apply qr_refl|]. eapply PCUICDeepNormal.dn_whne_fix_irrel; eassumption.
Qed.

Lemma whnf_s_qrel {Γ t} :
  whnf_s Σ Γ t -> (@L.cofix_head Σ Γ t -> False) -> (irr_case_head (Σ := Σ) t -> False) ->
  (forall n, qnode (Σ := Σ) t n -> ∥ node_ok (Σ := Σ) Γ n ∥) ->
  ∥ ∑ t', qrel (Σ := Σ) Γ t t' × PCUICDeepNormal.whnf Σ Γ t' ∥.
Proof.
  destruct 1 as [t ne| | | | | | |]; intros nocofix noirr nodes.
  2-8: sq; eexists; split; [apply qr_refl|first [apply PCUICDeepNormal.dn_whnf_sort|apply PCUICDeepNormal.dn_whnf_prod|apply PCUICDeepNormal.dn_whnf_lambda|apply PCUICDeepNormal.dn_whnf_ind|apply PCUICDeepNormal.dn_whnf_construct|apply PCUICDeepNormal.dn_whnf_cofix|apply PCUICDeepNormal.dn_whnf_cofix_app]].
  destruct (whne_s_qrel ne nocofix noirr nodes) as [[t' [r w]]].
  sq. exists t'. split; [exact r|]. now apply PCUICDeepNormal.dn_whnf_ne.
Qed.

(** A node of a typed spine is typed. *)
Lemma qnode_typed {Γ t n T} : typing Σ Γ t T -> qnode (Σ := Σ) t n -> ∑ X, typing Σ Γ n X.
Proof.
  intros h q. induction q in T, h |- *.
  - exists A. exact (inversion_App_parts h).2.2.2.
  - exact (IHq _ (inversion_App_parts h).2.2.1).
  - destruct (ComputationalSoundness.annotated_case_parts h) as [ps [md [id [hd [hp [hc _]]]]]].
    exact (IHq _ hc).
  - destruct (inversion_tProj (wfΣ := wfΣ) h) as [md0 [id0 [cd0 [pd0 [declared [cu [scrutinee _]]]]]]].
    exact (IHq _ scrutinee).
  - destruct (ComputationalSoundness.annotated_mkApps_argument h (n := narg) (a := arg) e0) as [ta _].
    exact (IHq _ ta).
Qed.

(** Inversions of [qrel] at its right side. *)
Definition arg_rel (Γ : context) (a0 a : term) : Type :=
  qrel (Σ := Σ) Γ a0 a + ∑ X, cumulSpec0 typing Σ Γ Conv a0 a X.

Lemma arg_rel_conv {Γ a0 a A} : arg_rel Γ a0 a -> typing Σ Γ a A -> cumulSpec0 typing Σ Γ Conv a0 a A.
Proof.
  intros [r|[X c]] h.
  - exact ((qrel_conv r).2 A h).
  - apply (cumul_Sym _ _ _ Conv). exact (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ c) h).
Qed.

Lemma qrel_inv_app {Γ t na sA sB A B f a} : qrel (Σ := Σ) Γ t (tApp na sA sB A B f a) ->
  ∑ f0 a0, (t = tApp na sA sB A B f0 a0) × qrel (Σ := Σ) Γ f0 f × arg_rel Γ a0 a.
Proof.
  intro r. remember (tApp na sA sB A B f a) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> -> -> -> ->.
  - exists f, a. split; [reflexivity|split; [apply qr_refl|left; apply qr_refl]].
  - eexists _, _. split; [reflexivity|split; [eassumption|left; apply qr_refl]].
  - eexists _, _. split; [reflexivity|split; [apply qr_refl|left; eassumption]].
  - eexists _, _. split; [reflexivity|split; [apply qr_refl|right; eexists; eassumption]].
Qed.

Lemma qrel_inv_case {Γ t ci p c brs} : qrel (Σ := Σ) Γ t (tCase ci p c brs) ->
  ∑ c0, (t = tCase ci p c0 brs) × qrel (Σ := Σ) Γ c0 c.
Proof.
  intro r. remember (tCase ci p c brs) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> ->.
  - exists c. split; [reflexivity|apply qr_refl].
  - eexists. split; [reflexivity|eassumption].
Qed.

Lemma qrel_inv_proj {Γ t p u pars s c} : qrel (Σ := Σ) Γ t (tProj p u pars s c) ->
  ∑ c0, (t = tProj p u pars s c0) × qrel (Σ := Σ) Γ c0 c.
Proof.
  intro r. remember (tProj p u pars s c) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> -> ->.
  - exists c. split; [reflexivity|apply qr_refl].
  - eexists. split; [reflexivity|eassumption].
Qed.

(** From the left side. *)
Lemma qrel_inv_app_l {Γ t' na sA sB A B f a} : qrel (Σ := Σ) Γ (tApp na sA sB A B f a) t' ->
  ∑ f' a', (t' = tApp na sA sB A B f' a') × qrel (Σ := Σ) Γ f f'.
Proof.
  intro r. remember (tApp na sA sB A B f a) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> -> -> -> ->.
  all: eexists _, _; split; [reflexivity|first [eassumption|apply qr_refl]].
Qed.

Lemma qrel_inv_case_l {Γ t' ci p c brs} : qrel (Σ := Σ) Γ (tCase ci p c brs) t' ->
  ∑ c', (t' = tCase ci p c' brs) × qrel (Σ := Σ) Γ c c'.
Proof.
  intro r. remember (tCase ci p c brs) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> ->.
  all: eexists; split; [reflexivity|first [eassumption|apply qr_refl]].
Qed.

Lemma qrel_inv_proj_l {Γ t' p u pars s c} : qrel (Σ := Σ) Γ (tProj p u pars s c) t' ->
  ∑ c', (t' = tProj p u pars s c') × qrel (Σ := Σ) Γ c c'.
Proof.
  intro r. remember (tProj p u pars s c) as y eqn:E. destruct r; try discriminate E; [subst| |..]; try injection E as -> -> -> -> ->.
  all: eexists; split; [reflexivity|first [eassumption|apply qr_refl]].
Qed.

(** A [qrel] onto a term that is no application, case or projection is the identity. *)
Definition spine_free (t : term) : bool :=
  match t with tApp _ _ _ _ _ _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => false | _ => true end.

Lemma qrel_inv_free {Γ t t'} : qrel (Σ := Σ) Γ t t' -> spine_free t' = true -> t = t'.
Proof. destruct 1; cbn; easy. Qed.

Lemma qrel_inv_free_l {Γ t t'} : qrel (Σ := Σ) Γ t t' -> spine_free t = true -> t' = t.
Proof. destruct 1; cbn; easy. Qed.

Lemma qrel_mkApps_l {Γ y zs t'} : isApp y = false -> qrel (Σ := Σ) Γ (mkApps y zs) t' ->
  ∑ y' zs', (t' = mkApps y' zs') × qrel (Σ := Σ) Γ y y' × (#|zs'| = #|zs|).
Proof.
  intro ny. revert t'. induction zs as [|z zs IH] using rev_ind; intros t' r.
  - exists t', []. split; [reflexivity|split; [exact r|reflexivity]].
  - rw mkApps_app in r. destruct z as [na sA sB A B a]. cbn in r.
    destruct (qrel_inv_app_l r) as [f' [a' [-> rf]]].
    destruct (IH _ rf) as [y' [zs' [-> [ry hl]]]].
    exists y', (zs' ++ [mk_app_annot na sA sB A B a']). split; [now rw mkApps_app|].
    split; [exact ry|]. rw !length_app hl. reflexivity.
Qed.

Lemma qrel_isApp {Γ t t'} : qrel (Σ := Σ) Γ t t' -> isApp t' = isApp t.
Proof. destruct 1; reflexivity. Qed.

End QRel.

(** ** Plain views: (a) and (b) *)
Section Plain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations).
Local Abbreviation flex_head := (@L.flex_head Σ).
Local Abbreviation irr_case_head := (@irr_case_head Σ).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).

Lemma plain_case_relevant ci u pars inv pn pred brs mdecl idecl :
  plain (FCase ci u pars (Some inv) pn pred brs) = true ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant.
Proof.
  intros isplain d.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated d) as [[rmd [rid [[block body] lookup]]]|pending]; [|StagedAgree.agree_pending_contra pending].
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
(** The quotient analogue of [frames_irr]: through plain frames, only the
    leading application frames can complete an eliminator spine. *)
Lemma frames_quot P Γ x K t (D : frames_of P Γ x K t) :
  forall x0 args0, x = mkApps x0 args0 -> isApp x0 = false -> forallb plain K ->
  @quot_head Σ t -> @quot_spine_at Σ x0 (args0 ++ L.frames_lead_args D).
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH];
    intros x0 args0 -> nx isplain qh; cbn [L.frames_lead_args]; cbn [forallb] in isplain; rw ?app_nil_r.
  - exact (quot_mkApps_inv x0 args0 nx qh).
  - apply andb_prop in isplain as [_ isplain]. rw app_assoc.
    exact (IH x0 (args0 ++ args) ltac:(now rw mkApps_app) nx isplain qh).
  - apply andb_prop in isplain as [_ isplain].
    destruct (IH (tProj p u pars s (mkApps x0 args0)) [] eq_refl eq_refl isplain qh)
      as [[q|[k [m [kx _]]]]|[mfix [idx [narg [fn [arg [ex _]]]]]]];
      [|cbn in kx; discriminate kx|discriminate ex].
    exact (quot_mkApps_inv x0 args0 nx (quot_proj_inv _ _ _ _ _ q)).
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain].
    destruct (IH (tCase ci p (mkApps x0 args0) brs) [] eq_refl eq_refl isplain qh)
      as [[q|[k [m [kx _]]]]|[mfix [idx [narg [fn [arg [ex _]]]]]]];
      [|cbn in kx; discriminate kx|discriminate ex].
    exact (quot_mkApps_inv x0 args0 nx (quot_case_inv _ _ _ _ q)).
Qed.

(** The leading application arguments of a derivation are the values of
    the view's leading application frames ([vapp_run]). *)
Lemma frames_lead_length P Γ x K t (D : frames_of P Γ x K t) :
  #|L.frames_lead_args D| = #|vapp_args (fst (vapp_run K))|.
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [L.frames_lead_args vapp_run]; try reflexivity.
  destruct (vapp_run K) as [a b]. cbn [fst] in IH |- *. unfold vapp_args in *. cbn [map concat].
  rw !length_app IH. f_equal. apply Forall2_length in all. rw length_map in all. now symmetry.
Qed.


(** WP-Q Q7: the quotient analogue of [frames_irr], with the node. *)
Lemma frames_qnode P Γ x K t (D : frames_of P Γ x K t) :
  forall x0 args0 n, x = mkApps x0 args0 -> isApp x0 = false -> forallb plain K ->
  qnode (Σ := Σ) t n -> qnode_at (Σ := Σ) x0 (args0 ++ L.frames_lead_args D) n.
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH];
    intros x0 args0 n -> nx isplain qh; cbn [L.frames_lead_args]; cbn [forallb] in isplain; rw ?app_nil_r.
  - exact (qnode_mkApps_inv x0 args0 n nx qh).
  - apply andb_prop in isplain as [_ isplain]. rw app_assoc.
    exact (IH x0 (args0 ++ args) n ltac:(now rw mkApps_app) nx isplain qh).
  - apply andb_prop in isplain as [_ isplain].
    destruct (IH (tProj p u pars s (mkApps x0 args0)) [] n eq_refl eq_refl isplain qh)
      as [[q|[k [m [arg [kx _]]]]]|[mfix [idx [narg [fn [arg [ex _]]]]]]];
      [|cbn in kx; discriminate kx|discriminate ex].
    exact (qnode_mkApps_inv x0 args0 n nx (qnode_proj_inv _ _ _ _ _ _ q)).
  - cbn in isplain. discriminate isplain.
  - apply andb_prop in isplain as [_ isplain].
    destruct (IH (tCase ci p (mkApps x0 args0) brs) [] n eq_refl eq_refl isplain qh)
      as [[q|[k [m [arg [kx _]]]]]|[mfix [idx [narg [fn [arg [ex _]]]]]]];
      [|cbn in kx; discriminate kx|discriminate ex].
    exact (qnode_mkApps_inv x0 args0 n nx (qnode_case_inv _ _ _ _ _ q)).
Qed.

(** The leading application arguments of a derivation are held by the values
    of the view's leading application frames ([vapp_run]). *)
Lemma frames_lead_holds P Γ x K t (D : frames_of P Γ x K t) :
  Forall2 (fun v a => @L.holds cf _ Σ declarations P Γ v a) (vapp_args (fst (vapp_run K))) (map aa_arg (L.frames_lead_args D)).
Proof.
  induction D as [x|x vs args K t all fr IH|x p u pars s K t fr IH|x fixapp na sA sB A B f K t hf fr IH
    |x ci p brs mdecl idecl pars pinvs pred brs' K t d co fr IH]; cbn [L.frames_lead_args vapp_run]; try constructor.
  destruct (vapp_run K) as [a b]. cbn [fst] in IH |- *. unfold vapp_args in *. cbn [map concat].
  rw map_app. apply Forall2_app; [exact all|exact IH].
Qed.

(** (b') on a plain view, a matched node at the bottom is the view's
    [vquot_node], held by its value. *)
Theorem view_qnode P Γ t h K hv : view_of P Γ t h K hv ->
  vplain (template_inductive declarations) (h, K) = true -> forall n, qnode (Σ := Σ) t n ->
  ∑ a, (vquot_node (template_constant_body declarations) (h, K) = Some a) × @L.holds cf _ Σ declarations P Γ a n.
Proof.
  intros V isplain n qh. unfold vplain in isplain. cbn [fst snd] in isplain.
  apply andb_prop in isplain as [ph pk].
  pose proof (qh' := qnode_quot_head _ _ qh).
  destruct V as [x Bx h K hv hx tx hold fr|i u args vs K hv all fr|i k u args vs K hv all fr
    |mfix mfix' idx Bx K hv fr blk tx hold flo].
  - destruct hx as [s|na sA sB A B dom cod hd hc|na sA sB A B b dom body hd hb|l lt|c u
      |mfix mfix' idx blk|ci p c brs mdecl idecl pars pinvs pred cv brs' d co hc].
    all: try solve [cbn in ph; discriminate ph].
    all: destruct (frames_qnode _ _ _ _ _ fr _ [] n eq_refl eq_refl pk qh)
      as [[q|[k [m [arg [kx [km [sel ea]]]]]]]|[mfix0 [idx0 [narg [fn [arg [ex _]]]]]]];
      [pose proof (q' := qnode_quot_head _ _ q); no_shape q'| |discriminate ex].
    all: try (cbn in kx; discriminate kx).
    cbn [app] in sel. subst n.
    pose proof (hl := frames_lead_holds _ _ _ _ _ fr).
    pose proof (msel := f_equal (option_map aa_arg) sel). rw -nth_error_map in msel. cbn [option_map] in msel.
    destruct (nth_error (vapp_args (fst (vapp_run K))) m) as [a|] eqn:sa.
    2:{ exfalso. apply nth_error_None in sa. pose proof (Forall2_length hl) as e.
        pose proof (nth_error_Some_length msel). lia. }
    exists a. split; [|exact (Forall2_nth_error m a arg.(aa_arg) hl sa msel)].
    cbn in kx. unfold lookup_constant, lookup_constant_gen in kx.
    destruct (lookup_env Σ c) as [[d|]|] eqn:le; try discriminate kx.
    assert (dc : declared_constant Σ c d) by (apply declared_constant_from_gen; exact le).
    unfold vquot_node, template_constant_body.
    rw (StagedAgree.agree_declared_constant wfΣ translated c d dc).
    unfold vquot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kx.
    destruct k; cbn in km; try discriminate km; injection km as <-; exact sa.
  - destruct (frames_qnode _ _ _ _ _ fr _ [] n eq_refl eq_refl (plain_app_frame _ _ pk) qh)
      as [[q|[k0 [m [arg [kx _]]]]]|[mfix0 [idx0 [narg [fn [arg [ex _]]]]]]];
      [pose proof (q' := qnode_quot_head _ _ q); no_shape q'|cbn in kx; discriminate kx|discriminate ex].
  - destruct (frames_qnode _ _ _ _ _ fr _ [] n eq_refl eq_refl (plain_app_frame _ _ pk) qh)
      as [[q|[k0 [m [arg [kx _]]]]]|[mfix0 [idx0 [narg [fn [arg [ex _]]]]]]];
      [pose proof (q' := qnode_quot_head _ _ q); no_shape q'|cbn in kx; discriminate kx|discriminate ex].
  - destruct (frames_qnode _ _ _ _ _ fr _ [] n eq_refl eq_refl pk qh)
      as [[q|[k [m [arg [kx _]]]]]|[mfix0 [idx0 [narg [fn [arg [ex [un [sel rel]]]]]]]]];
      [exact (False_rect _ (quot_fix_inv _ _ (qnode_quot_head _ _ q)))|cbn in kx; discriminate kx|].
    injection ex as <- <-. cbn [app] in sel.
    pose proof (flo _ _ _ un sel). exfalso. congruence.
Qed.

End Plain.

(** ** A flex view head: the term is neutral *)
Definition rigid_top (y : term) : bool :=
  match head y with tRel _ | tConst _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => true | _ => false end.

Lemma rigid_top_whne {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {Γ y} :
  whnf_s Σ Γ y -> rigid_top y = true -> whne_s Σ Γ y.
Proof.
  destruct 1 as [y ne| | | | | | |]; unfold rigid_top; rw ?head_mkApps; cbn; intro top;
    try discriminate top. exact ne.
Qed.

Section Rigid.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations).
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations).


(** WP-Q Q7: the node test's promise ([vqnode], ValueDriverCompleteB):
    every held term of the matched node of the view's eliminator spine has a
    stuck weak head the stuck rules accept. *)
Definition nodes_ok (P : L.prog) (Γ : context) (hK : vhead L.value * list (vframe L.value)) : Prop :=
  forall a ta X, vquot_node (template_constant_body declarations) hK = Some a ->
    holds P Γ a ta -> typing Σ Γ ta X -> ∥ node_ok (Σ := Σ) Γ ta ∥.

(** The common core: the held term of a plain weak head, non-flex or
    rigid, is [whnf_s] with neither driver head at its bottom; with its
    stuck quotient nodes replaced ([qrel]) it is [whnf]; it has the value's
    view. *)
Lemma settle_core n P Γ t T v :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true -> nodes_ok P Γ (L.view P v) ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u u', holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × whnf_s Σ Γ u ×
     (@L.cofix_head Σ Γ u -> False) × (@irr_case_head Σ u -> False) ×
     (forall n, qnode (Σ := Σ) u n -> ∥ node_ok (Σ := Σ) Γ n ∥) ×
     qrel (Σ := Σ) Γ u u' × PCUICDeepNormal.whnf Σ Γ u' ×
     view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain nodes branch.
  destruct (L.whnf_holds env n P Γ t T v v typed held wh) as [[u [hu [cu [exposed nocofix]]]]].
  pose proof (tu := (cumul_typing wfΣ _ Conv _ _ _ cu).2).
  destruct (L.view P v) as [h K] eqn:vw. cbn [fst snd] in *.
  destruct (view_holds_at wfΣ hInj translated n P Γ v u h K hu wh vw) as [[V] _].
  destruct (view_plain wfΣ translated _ _ _ _ _ _ V isplain) as [noflex noirr].
  assert (unodes : forall n, qnode (Σ := Σ) u n -> ∥ node_ok (Σ := Σ) Γ n ∥).
  { intros m q. destruct (view_qnode wfΣ translated _ _ _ _ _ _ V isplain m q) as [a [sa ha]].
    destruct (qnode_typed wfΣ tu q) as [X tx]. exact (nodes a m X sa ha tx). }
  assert (ws : ∥ whnf_s Σ Γ u ∥).
  { destruct branch as [vn|[m unf]].
    - destruct exposed as [ws|fl]; [now sq|exfalso; exact (noflex fl vn)].
    - destruct (L.unfold1_rigid env m n P Γ u T v tu hu wh unf) as [[ws _]]. now sq. }
  destruct ws as [ws]. destruct (whnf_s_qrel ws nocofix noirr unodes) as [[u' [r nf]]].
  sq. exists u, u'.
  exact (hu, (cu, (ws, (nocofix, (noirr, (unodes, (r, (nf, V)))))))).
Qed.

(** SETTLE with the view of the held term. *)
Theorem settle_view n P Γ t T v :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true -> nodes_ok P Γ (L.view P v) ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u u', holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × qrel (Σ := Σ) Γ u u' ×
     PCUICDeepNormal.whnf Σ Γ u' × view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain nodes branch.
  destruct (settle_core n P Γ t T v typed held wh isplain nodes branch)
    as [[u [u' [hu [cu [_ [_ [_ [_ [r [nf V]]]]]]]]]]].
  sq. exists u, u'. exact (hu, (cu, (r, (nf, V)))).
Qed.

Theorem settle n P Γ t T s v :
  typing Σ Γ t T -> typing Σ Γ T (tSort s) -> Sort.is_sprop s = false ->
  holds P Γ v t -> L.whnf n P v = Some v -> vplain (template_inductive declarations) (L.view P v) = true ->
  nodes_ok P Γ (L.view P v) ->
  (vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None) ->
  ∥ ∑ u u', holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × qrel (Σ := Σ) Γ u u' ×
     PCUICDeepNormal.whnf Σ Γ u' ∥.
Proof.
  intros typed _ _ held wh isplain nodes branch.
  destruct (settle_view n P Γ t T v typed held wh isplain nodes branch) as [[u [u' [hu [cu [r [nf _]]]]]]].
  sq. exists u, u'. exact (hu, (cu, (r, nf))).
Qed.

(** The rigid flex branch: the held term is an opaque neutral (with its
    stuck nodes replaced); its view head (a constant or a level, [vflex])
    is its bottom: [view_of] with [ho_const]/[ho_level] and plain frames. *)
Theorem settle_rigid n m P Γ t T v k :
  typing Σ Γ t T -> holds P Γ v t -> L.whnf n P v = Some v ->
  vplain (template_inductive declarations) (L.view P v) = true -> nodes_ok P Γ (L.view P v) ->
  vflex (fst (L.view P v)) = Some k -> L.unfold1 m P v = Some None ->
  ∥ ∑ u u', holds P Γ v u × cumulSpec0 typing Σ Γ Conv t u T × qrel (Σ := Σ) Γ u u' ×
     PCUICDeepNormal.whne Σ Γ u' × declarative_opaque_head Σ Γ u' ×
     view_of P Γ u (fst (L.view P v)) (snd (L.view P v)) (L.head P v) ∥.
Proof.
  intros typed held wh isplain nodes vf unf.
  destruct (settle_core n P Γ t T v typed held wh isplain nodes (or_intror (ex_intro _ m unf)))
    as [[u [_ [hu [cu [ws [nocofix [noirr [unodes [_ [_ V]]]]]]]]]]].
  pose proof (ne := view_rigid_whne _ _ _ _ _ _ V isplain ltac:(rw vf; discriminate) ws).
  destruct (whne_s_qrel ne nocofix noirr unodes) as [[u' [r dne]]].
  pose proof (tu := (cumul_typing wfΣ _ Conv _ _ _ cu).2).
  pose proof (tu' := (cumul_typing wfΣ _ Conv _ _ _ ((qrel_conv wfΣ r).1 T tu)).2).
  pose proof (cne := PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj (lazy_heads _) dne _ tu').
  sq. exists u, u'. exact (hu, (cu, (r, (dne, (doh_neutral _ _ _ cne, V))))).
Qed.

End Settle.

End ValueDriverCompleteA.
