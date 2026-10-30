(* Distributed under the terms of the MIT license. *)
(** * WP-V5, part C3: the walks' invariant

    [walks n]: the generic completeness facts of parts C and C2 at [n]
    (telescope, arguments, frames, blocks).  True at budget 0, preserved by
    a step, and implying the walks at their entry points ([B.lc_walks]):
    two plain views of converted weak-head normal terms at a positive type
    are paired frame by frame ([fagree], from [declarative_neutral_agree],
    re-applying injectivity at each case scrutinee as
    [ValueDriverCompleteA2.neutral_bottoms] does), their bottoms agree,
    saturated nodes have related arguments (Property1,
    [construct_arguments_conversion_inverse]), and record η relates the
    projections ([record_eta_conversion_walk_inverse]). *)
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
  PCUICComputationalNormalCertification PCUICNormalComparisonSteps.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  PCUICConstructorType TemplateCaseTyping PCUICCaseParameters TemplateCaseCompleteness
  PCUICSafeConversionView TemplateSyntaxEquality TemplateElaborationCompleteness
  TemplateProjectionCompleteness PCUICConstructorComparison.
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
  TemplateConversionSimulations.TemplateConversionCoherence TemplateProjectionCompleteness
  PCUICConstructorComparison.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch.
From MetaRocq.LazyLegacy Require TemplateAnnotationSearchFuel.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundB ValueDriverSoundC
  ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF ValueDriverVerdict ValueDriverCompleteA
  ValueDriverCompleteA2 ValueDriverCompleteB ValueDriverCompleteC
  ValueDriverCompleteC2.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteC3 (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module C2 := ValueDriverCompleteC2 L G.
Module C := C2.C.
Module B := C.B.
Module V := C.V.
Module A2 := B.A2.
Module CA := A2.A.
Import V.D.
Module SB := V.B.
Module SC := V.C.
Module SD := V.SD.
Module SE := V.SE.
Module SF := V.SF.

(** ** Normal and plain frame lists *)
Fixpoint vnormal (K : list (vframe L.value)) : bool :=
  match K with
  | [] => true
  | F :: K' => (match F, K' with FApp _, FApp _ :: _ => false | _, _ => true end) && vnormal K'
  end.

Lemma vnormal_vnorm K : vnormal (vnorm K) = true.
Proof.
  induction K as [|[xs| | |] K ih]; [reflexivity| | | |].
  - cbn [vnorm]. destruct (vnorm K) as [|[ys| | |] K'] eqn:e; cbn in ih |- *; try exact ih; try reflexivity.
  - cbn [vnorm vnormal]. exact ih.
  - cbn [vnorm vnormal]. exact ih.
  - cbn [vnorm vnormal]. exact ih.
Qed.

Lemma vnormal_app_l K L : vnormal (K ++ L) = true -> vnormal K = true.
Proof.
  induction K as [|F K ih]; [reflexivity|]. cbn [app vnormal]. intro h. apply andb_true_iff in h as [hF hK].
  apply andb_true_iff. split; [|exact (ih hK)].
  destruct F, K as [|G K]; try reflexivity. destruct G; try reflexivity. exact hF.
Qed.

Section Plain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).

Lemma plain_vnorm K : forallb plain K = true -> forallb plain (vnorm K) = true.
Proof.
  induction K as [|[xs| | |] K ih]; cbn [forallb vnorm]; intro h; [reflexivity| | | |];
    apply andb_true_iff in h as [hF hK]; pose proof (ih hK) as ih'.
  - destruct (vnorm K) as [|[ys| | |] K'] eqn:e; cbn [forallb] in ih' |- *;
      try (apply andb_true_iff; split; [exact hF|exact ih']).
    apply andb_true_iff in ih' as [hy hK'].
    apply andb_true_iff. split; [|exact hK']. destruct xs; [discriminate hF|reflexivity].
  - apply andb_true_iff. split; [exact hF|exact ih'].
  - apply andb_true_iff. split; [exact hF|exact ih'].
  - discriminate hF.
Qed.
End Plain.

(** ** Pairing the frames of two agreeing neutral spines *)
Section Match.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (P : L.prog).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).
Local Abbreviation irr := (@CA.irr_case_head Σ).
Local Abbreviation qh := (@CA.quot_head Σ).
Local Abbreviation atomic := A2.atomic.
Local Abbreviation fagree := (@C.fagree cf _ Σ declarations P).
Local Abbreviation fa_nil := (@C.fa_nil cf _ Σ declarations P).
Local Abbreviation fa_app := (@C.fa_app cf _ Σ declarations P).
Local Abbreviation fa_proj := (@C.fa_proj cf _ Σ declarations P).
Local Abbreviation fa_case := (@C.fa_case cf _ Σ declarations P).

(** A spine the agreement can be descended through: a neutral, a
    cofixpoint spine, or an atomic bottom. *)
Definition opq (Γ : context) (t : term) : Type :=
  PCUICDeepNormal.whne Σ Γ t + (∑ mfix idx args, t = mkApps (tCoFix mfix idx) args) + (atomic t = true).

Lemma dna_atomic Γ t u : declarative_neutral_agree Σ Γ t u -> atomic t = atomic u.
Proof. destruct 1; reflexivity. Qed.

Lemma frames_one_app {Γ y vs t} : frames_of Γ y [FApp vs] t ->
  ∑ zs, Forall2 (fun v a => holds P Γ v a) vs (map aa_arg zs) × (t = mkApps y zs).
Proof.
  intro fo. destruct (SC.frames_app_inv P fo) as [zs [h f]]. exists zs. split; [exact h|].
  exact (SC.frames_nil_inv P f).
Qed.

Lemma frames_one_proj {Γ y p t} : frames_of Γ y [FProj p] t -> ∑ uu pars s, t = tProj p uu pars s y.
Proof.
  intro fo. destruct (SC.frames_proj_inv P fo) as [uu [pars [s f]]]. exists uu, pars, s.
  exact (SC.frames_nil_inv P f).
Qed.

Lemma frames_last {Γ x K t} : frames_of Γ x K t -> K <> [] ->
  ∑ K' G y, (K = K' ++ [G]) × frames_of Γ x K' y × frames_of Γ y [G] t.
Proof.
  intros fo ne. destruct (exists_last ne) as [K' [G ->]].
  destruct (SC.frames_split P fo) as [y [f1 f2]]. exists K', G, y. now repeat split.
Qed.

Lemma vnormal_two L G vs : vnormal (L ++ [G; FApp vs]) = true -> match G with FApp _ => False | _ => True end.
Proof.
  induction L as [|F L ih]; cbn [app vnormal].
  - destruct G; cbn; try (intro; exact I). discriminate.
  - intro h. apply andb_true_iff in h as [_ h]. exact (ih h).
Qed.

Lemma atomic_not_app x : atomic x = true -> isApp x = false.
Proof. destruct x; cbn; easy. Qed.

Lemma isApp_below {Γ x K y vs} : frames_of Γ x K y -> atomic x = true ->
  vnormal (K ++ [FApp vs]) = true -> forallb plain K = true -> isApp y = false.
Proof.
  intros fo ax nl pl.
  destruct K as [|F0 K0] eqn:eK.
  - rw (SC.frames_nil_inv P fo). exact (atomic_not_app _ ax).
  - rw -eK in fo nl pl.
    destruct (frames_last fo ltac:(now rw eK)) as [K' [G [z [-> [_ f2]]]]].
    rw -app_assoc in nl. cbn [app] in nl. pose proof (vnormal_two _ _ _ nl) as nG.
    rw forallb_app in pl. apply andb_true_iff in pl as [_ pG]. cbn in pG. rw andb_true_r in pG.
    destruct G as [xs|ci u pars [inv|] pn pred brs|q|fx]; try contradiction; try discriminate pG.
    + destruct (SF.frames_case_inv P f2) as [p [brs0 [md [id [inv' [_ [_ [_ [_ [_ f3]]]]]]]]]].
      rw (SC.frames_nil_inv P f3). reflexivity.
    + destruct (frames_one_proj f2) as [uu [pars [s ->]]]. reflexivity.
Qed.

Lemma whne_mkApps_head Γ y zs : PCUICDeepNormal.whne Σ Γ (mkApps y zs) ->
  PCUICDeepNormal.whne Σ Γ y + (PCUICNormalSyntax.isFixApp y = true).
Proof.
  induction zs as [|z zs ih] using rev_ind; intros h; [left; exact h|].
  rw mkApps_app in h. destruct z. cbn in h.
  destruct (A2.whne_app_inv wfΣ _ _ _ _ _ _ _ _ h) as [w|fx].
  - exact (ih w).
  - right. rw CA.isFixApp_mkApps in fx. exact fx.
Qed.

Lemma isFixApp_atomic y : PCUICNormalSyntax.isFixApp y = true -> isApp y = false -> atomic y = true.
Proof. destruct y; cbn; easy. Qed.

Lemma cofix_spine_head mfix idx args y zs : mkApps (tCoFix mfix idx) args = mkApps y zs -> isApp y = false ->
  y = tCoFix mfix idx.
Proof.
  intros e na. apply (f_equal decompose_app) in e.
  rw (decompose_app_mkApps (tCoFix mfix idx) args eq_refl) in e.
  rw (decompose_app_mkApps y zs ltac:(now rw na)) in e. now injection e.
Qed.

Lemma mkApps_cons_app y z zs : isApp (mkApps y (z :: zs)) = true.
Proof.
  change (mkApps y (z :: zs)) with (mkApps y ([z] ++ zs)). rw mkApps_app.
  destruct zs as [|w zs] using rev_ind; [destruct z; reflexivity|]. rw mkApps_app. destruct w. reflexivity.
Qed.

Lemma cofix_spine_shape mfix idx args : isApp (mkApps (tCoFix mfix idx) args) = true \/
  mkApps (tCoFix mfix idx) args = tCoFix mfix idx.
Proof. destruct args as [|a args]; [right; reflexivity|left; apply mkApps_cons_app]. Qed.

Lemma opq_app Γ y zs : opq Γ (mkApps y zs) -> zs <> [] -> isApp y = false -> opq Γ y.
Proof.
  intros [[w|[mfix [idx [args e]]]]|at0] ne na.
  - destruct (whne_mkApps_head _ _ _ w) as [w'|fx]; [left; left; exact w'|right; exact (isFixApp_atomic _ fx na)].
  - right. rw (cofix_spine_head _ _ _ _ _ (eq_sym e) na). reflexivity.
  - exfalso. destruct zs as [|z zs]; [contradiction|]. pose proof (mkApps_cons_app y z zs) as h.
    rw (atomic_not_app _ at0) in h. discriminate h.
Qed.

Lemma opq_proj Γ p uu pars s c : opq Γ (tProj p uu pars s c) -> opq Γ c.
Proof.
  intros [[w|[mfix [idx [args e]]]]|at0].
  - left. left. exact (A2.whne_proj_inv _ _ _ _ _ _ w).
  - exfalso. destruct (cofix_spine_shape mfix idx args) as [h|h]; rw -e in h; discriminate h.
  - discriminate at0.
Qed.

Lemma opq_case Γ ci p c brs : opq Γ (tCase ci p c brs) ->
  (forall md id, declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant) ->
  PCUICDeepNormal.whne Σ Γ c.
Proof.
  intros [[w|[mfix [idx [args e]]]]|at0] rel.
  - destruct (A2.whne_case_inv _ _ _ _ _ w) as [[md [id [_ [_ wc]]]]|[md [id [d i]]]];
      [exact wc|rw (rel _ _ d) in i; discriminate i].
  - exfalso. destruct (cofix_spine_shape mfix idx args) as [h|h]; rw -e in h; discriminate h.
  - discriminate at0.
Qed.

Lemma irr_mkApps y zs : irr y -> irr (mkApps y zs).
Proof.
  induction zs as [|z zs ih] using rev_ind; intro h; [exact h|].
  rw mkApps_app. destruct z. cbn. apply CA.ih_app. exact (ih h).
Qed.

Lemma qh_mkApps y zs : qh y -> qh (mkApps y zs).
Proof.
  induction zs as [|z zs ih] using rev_ind; intro h; [exact h|].
  rw mkApps_app. destruct z. cbn. apply CA.qh_app. exact (ih h).
Qed.

Lemma head_mkApps_ne y zs : zs <> [] -> declarative_neutral_head (mkApps y zs) = 3.
Proof.
  intro ne. destruct zs as [|z zs] using rev_ind; [contradiction|]. rw mkApps_app. destruct z. reflexivity.
Qed.

Lemma fagree_app {Γ x1 K1 y1 x2 K2 y2} : fagree Γ x1 K1 y1 x2 K2 y2 ->
  forall L1 t L2 u, fagree Γ y1 L1 t y2 L2 u -> fagree Γ x1 (K1 ++ L1) t x2 (K2 ++ L2) u.
Proof.
  induction 1; intros L1 t' L2 u' rest; cbn [app].
  - exact rest.
  - econstructor; [eassumption|eassumption|eassumption|]. exact (IHX _ _ _ _ rest).
  - econstructor. exact (IHX _ _ _ _ rest).
  - econstructor; try eassumption. exact (IHX _ _ _ _ rest).
Qed.

Lemma dna_proj_inv {Γ p uu pars s c y} : declarative_neutral_agree Σ Γ (tProj p uu pars s c) y ->
  ∑ uu' pars' s' c', (y = tProj p uu' pars' s' c') × declarative_neutral_agree Σ Γ c c'.
Proof. intro h. depelim h. eexists _, _, _, _. split; [reflexivity|eassumption]. Qed.

Lemma dna_case_inv {Γ ci p c brs y} : declarative_neutral_agree Σ Γ (tCase ci p c brs) y ->
  ∑ p' c' brs' typs indices mdecl idecl, (y = tCase ci p' c' brs') ×
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    compare_sort Σ Conv p.(psort) p'.(psort) ×
    cumul_predicate (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) p.(psort) ×
    cumulSpec0 typing Σ Γ Conv c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ×
    cumul_branches (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ p brs brs' typs.
Proof.
  intro h. depelim h. eexists _, _, _, _, _, _, _. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma declared_same {i md id md' id'} : declared_inductive Σ i md id -> declared_inductive Σ i md' id' ->
  md' = md /\ id' = id.
Proof.
  intros hg hg'.
  unshelve eapply declared_inductive_to_gen in hg; tea.
  unshelve eapply declared_inductive_to_gen in hg'; tea.
  pose proof (declared_inductive_inj hg' hg). intuition congruence.
Qed.

Lemma fagree_nil {Γ x1 t K2 x2 u} : frames_of Γ x1 [] t -> frames_of Γ x2 K2 u -> forallb plain K2 = true ->
  atomic x1 = true -> declarative_neutral_agree Σ Γ t u ->
  ∥ fagree Γ x1 [] t x2 K2 u × declarative_neutral_agree Σ Γ x1 x2 ∥.
Proof.
  intros fo1 fo2 pl ax agree. rw (SC.frames_nil_inv P fo1) in agree |- *.
  pose proof (dna_atomic _ _ _ agree) as at2. rw ax in at2.
  destruct (A2.frames_atomic P Γ x2 K2 u fo2 pl (eq_sym at2)) as [-> ->].
  exact (sq (fa_nil Γ x1 u, agree)).
Qed.

(** WP-Q Q7: the agreement of two terms carries back along [qrel] (the
    arguments it replaced are convertible, its spine is the same). *)
Lemma dna_qrel Γ t1 u1 : declarative_neutral_agree Σ Γ t1 u1 ->
  forall t u, CA.qrel (Σ := Σ) Γ t t1 -> CA.qrel (Σ := Σ) Γ u u1 -> declarative_neutral_agree Σ Γ t u.
Proof.
  induction 1 as [i|c uu uu' cu|na na' sa sa' sb sb' A A' B B' f g a b ena csa csb cA cB cfg cab dfg IH
    |ci p p' c c' brs brs' typs indices mdecl idecl d cps cp cc cbr
    |p uu uu' args args' s s' c c' mdecl idecl cdecl pdecl dp cs cuu cargs cc dcc IH
    |mfix mfix' idx cm|mfix mfix' idx cm|pr pr' cpr]; intros t0 u0 rt ru.
  - rw (CA.qrel_inv_free rt eq_refl) (CA.qrel_inv_free ru eq_refl). constructor.
  - rw (CA.qrel_inv_free rt eq_refl) (CA.qrel_inv_free ru eq_refl). now constructor.
  - destruct (CA.qrel_inv_app rt) as [f0 [a0 [-> [rf ra]]]].
    destruct (CA.qrel_inv_app ru) as [g0 [b0 [-> [rg rb]]]].
    pose proof (cf0 := (CA.qrel_conv wfΣ rf).2 _ (cumul_typing wfΣ _ Conv _ _ _ cfg).1).
    pose proof (cg0 := (CA.qrel_conv wfΣ rg).2 _ (cumul_typing wfΣ _ Conv _ _ _ cfg).2).
    pose proof (ca0 := CA.arg_rel_conv wfΣ ra (cumul_typing wfΣ _ Conv _ _ _ cab).1).
    pose proof (cb0 := CA.arg_rel_conv wfΣ rb (cumul_typing wfΣ _ Conv _ _ _ cab).2).
    eapply dna_app; [exact ena|exact csa|exact csb|exact cA|exact cB| | |exact (IH f0 g0 rf rg)].
    + exact (value_trans_chain wfΣ cf0 (value_trans_chain wfΣ cfg (cumul_Sym _ _ _ Conv _ _ _ cg0))).
    + exact (value_trans_chain wfΣ ca0 (value_trans_chain wfΣ cab (cumul_Sym _ _ _ Conv _ _ _ cb0))).
  - destruct (CA.qrel_inv_case rt) as [c0 [-> rc]].
    destruct (CA.qrel_inv_case ru) as [c0' [-> rc']].
    pose proof (e0 := (CA.qrel_conv wfΣ rc).2 _ (cumul_typing wfΣ _ Conv _ _ _ cc).1).
    pose proof (e0' := (CA.qrel_conv wfΣ rc').2 _ (cumul_typing wfΣ _ Conv _ _ _ cc).2).
    eapply dna_case; [exact d|exact cps|exact cp| |exact cbr].
    exact (value_trans_chain wfΣ e0 (value_trans_chain wfΣ cc (cumul_Sym _ _ _ Conv _ _ _ e0'))).
  - destruct (CA.qrel_inv_proj rt) as [c0 [-> rc]].
    destruct (CA.qrel_inv_proj ru) as [c0' [-> rc']].
    pose proof (e0 := (CA.qrel_conv wfΣ rc).2 _ (cumul_typing wfΣ _ Conv _ _ _ cc).1).
    pose proof (e0' := (CA.qrel_conv wfΣ rc').2 _ (cumul_typing wfΣ _ Conv _ _ _ cc).2).
    eapply dna_proj; [exact dp|exact cs|exact cuu|exact cargs| |exact (IH c0 c0' rc rc')].
    exact (value_trans_chain wfΣ e0 (value_trans_chain wfΣ cc (cumul_Sym _ _ _ Conv _ _ _ e0'))).
  - rw (CA.qrel_inv_free rt eq_refl) (CA.qrel_inv_free ru eq_refl). now constructor.
  - rw (CA.qrel_inv_free rt eq_refl) (CA.qrel_inv_free ru eq_refl). now constructor.
  - rw (CA.qrel_inv_free rt eq_refl) (CA.qrel_inv_free ru eq_refl). now constructor.
Qed.

(** The frames of two agreeing spines, from the hole up: [fagree] and the
    agreement of the holes (the bottoms). *)
Theorem fagree_match Γ N : forall K1 x1 t K2 x2 u T, #|K1| <= N ->
  frames_of Γ x1 K1 t -> frames_of Γ x2 K2 u ->
  vnormal K1 = true -> vnormal K2 = true -> forallb plain K1 = true -> forallb plain K2 = true ->
  atomic x1 = true -> atomic x2 = true -> typing Σ Γ t T ->
  (∑ t1, CA.qrel (Σ := Σ) Γ t t1 × opq Γ t1) -> (∑ u1, CA.qrel (Σ := Σ) Γ u u1 × opq Γ u1) ->
  (irr t -> False) -> (irr u -> False) ->
  declarative_neutral_agree Σ Γ t u ->
  ∥ fagree Γ x1 K1 t x2 K2 u × declarative_neutral_agree Σ Γ x1 x2 ∥.
Proof.
  induction N as [|N ih]; intros K1 x1 t K2 x2 u T len fo1 fo2 n1 n2 p1 p2 a1 a2 tT [t1 [r1 o1]] [u1 [r2 o2]] i1 i2 agree.
  all: destruct K1 as [|F1 K1'] eqn:eK1; [exact (fagree_nil fo1 fo2 p2 a1 agree)|].
  1: cbn in len; lia.
  rw -eK1 in fo1, n1, p1, len |- *.
  destruct (frames_last fo1 ltac:(now rw eK1)) as [K1a [G1 [y1 [eK [f1a f1b]]]]].
  clear eK1. subst K1.
  rw length_app in len. cbn in len.
  pose proof p1 as p1full.
  rw forallb_app in p1. apply andb_true_iff in p1 as [p1a pG1]. cbn in pG1. rw andb_true_r in pG1.
  pose proof (vnormal_app_l _ _ n1) as n1a.
  (* the right side has frames too *)
  destruct (atomic t) eqn:at1.
  { destruct (A2.frames_atomic P Γ x1 _ t fo1 p1full at1) as [e _].
    destruct K1a; discriminate e. }
  pose proof (dna_atomic _ _ _ agree) as at2. rw at1 in at2.
  destruct K2 as [|F2 K2'] eqn:eK2.
  { rw (SC.frames_nil_inv P fo2) in at2. rw a2 in at2. discriminate at2. }
  rw -eK2 in fo2, n2, p2 |- *.
  destruct (frames_last fo2 ltac:(now rw eK2)) as [K2a [G2 [y2 [eK' [f2a f2b]]]]].
  clear eK2. subst K2.
  rw forallb_app in p2. apply andb_true_iff in p2 as [p2a pG2]. cbn in pG2. rw andb_true_r in pG2.
  pose proof (vnormal_app_l _ _ n2) as n2a.
  destruct (SC.frames_typed wfΣ P f1b tT) as [Y1 [ty1]].
  pose proof (heads := declarative_neutral_head_agreement agree).
  destruct G1 as [vs|ci uu pars [inv|] pn pred brs|q|fx]; try discriminate pG1;
  destruct G2 as [ws|ci' uu' pars' [inv'|] pn' pred' brs'|q'|fx']; try discriminate pG2.
  - (* two application frames *)
    destruct (frames_one_app f1b) as [zs [hvs ->]].
    destruct (frames_one_app f2b) as [zs' [hws ->]].
    assert (ne1 : zs <> []).
    { intros ->. destruct vs; [discriminate pG1|inversion hvs]. }
    assert (ne2 : zs' <> []).
    { intros ->. destruct ws; [discriminate pG2|inversion hws]. }
    pose proof (na1 := isApp_below f1a a1 n1 p1a). pose proof (na2 := isApp_below f2a a2 n2 p2a).
    pose proof (decomposed := declarative_agreement_decompose_app_rec agree [] [] All2_nil).
    change (declarative_neutral_agree Σ Γ (decompose_app (mkApps y1 zs)).1 (decompose_app (mkApps y2 zs')).1 *
      All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps y1 zs)).2
        (decompose_app (mkApps y2 zs')).2) in decomposed.
    rw (decompose_app_mkApps y1 zs ltac:(now rw na1)) (decompose_app_mkApps y2 zs' ltac:(now rw na2)) in decomposed.
    pose proof (pairs := All2_map_inv (observer_declarative_spine_arguments na1 na2 agree)).
    pose proof (pairs' := All2_map pairs).
    destruct (CA.qrel_mkApps_l na1 r1) as [y1' [zs1 [et1 [ry1 hl1]]]]. subst t1.
    destruct (CA.qrel_mkApps_l na2 r2) as [y2' [zs2 [eu1 [ry2 hl2]]]]. subst u1.
    assert (ne1' : zs1 <> []) by (intros ->; destruct zs; [contradiction|discriminate hl1]).
    assert (ne2' : zs2 <> []) by (intros ->; destruct zs'; [contradiction|discriminate hl2]).
    pose proof (na1' := eq_trans (CA.qrel_isApp ry1) na1). pose proof (na2' := eq_trans (CA.qrel_isApp ry2) na2).
    destruct (ih K1a x1 y1 K2a x2 y2 Y1 ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 ty1
      (y1'; (ry1, opq_app _ _ _ o1 ne1' na1')) (y2'; (ry2, opq_app _ _ _ o2 ne2' na2'))
      (fun h => i1 (irr_mkApps _ _ h)) (fun h => i2 (irr_mkApps _ _ h)) decomposed.1) as [[fa bottoms]].
    exact (sq (fagree_app fa _ _ _ _ (fa_app Γ y1 y2 vs ws zs zs' [] [] _ _ hvs hws pairs'
      (fa_nil Γ _ _)), bottoms)).
  - destruct (frames_one_app f1b) as [zs [hvs ->]].
    assert (ne1 : zs <> []). { intros ->. destruct vs; [discriminate pG1|inversion hvs]. }
    destruct (SF.frames_case_inv P f2b) as [p [brs0 [md [id [inv0 [_ [_ [_ [_ [_ f3]]]]]]]]]].
    rw (SC.frames_nil_inv P f3) (head_mkApps_ne _ _ ne1) in heads. discriminate heads.
  - destruct (frames_one_app f1b) as [zs [hvs ->]].
    assert (ne1 : zs <> []). { intros ->. destruct vs; [discriminate pG1|inversion hvs]. }
    destruct (frames_one_proj f2b) as [uu2 [pars2 [s2 ->]]].
    rw (head_mkApps_ne _ _ ne1) in heads. discriminate heads.
  - destruct (frames_one_app f2b) as [zs [hws ->]].
    assert (ne2 : zs <> []). { intros ->. destruct ws; [discriminate pG2|inversion hws]. }
    destruct (SF.frames_case_inv P f1b) as [p [brs0 [md [id [inv0 [_ [_ [_ [_ [_ f3]]]]]]]]]].
    rw (SC.frames_nil_inv P f3) (head_mkApps_ne _ _ ne2) in heads. discriminate heads.
  - (* two case frames *)
    destruct (SF.frames_case_inv P f1b) as [p [brs0 [md [id [inv0 [-> [-> [[= <-] [declared [hcase1 f3]]]]]]]]]].
    destruct (SF.frames_case_inv P f2b) as [p' [brs0' [md' [id' [inv0' [-> [-> [[= <-] [declared' [hcase2 f3']]]]]]]]]].
    rw (SC.frames_nil_inv P f3) in agree tT r1 i1 ty1 heads |- *.
    rw (SC.frames_nil_inv P f3').
    rw (SC.frames_nil_inv P f3') in agree r2 i2 heads.
    destruct (dna_case_inv agree) as [p'' [c' [brs'' [typs [indices [mdecl [idecl
      [e [declared0 [sorts [predicates [scrutinees branches]]]]]]]]]]]].
    injection e as <- <- <- <-.
    destruct (declared_same declared declared') as [-> ->].
    destruct (declared_same declared declared0) as [-> ->].
    pose proof (rel := CA.plain_case_relevant wfΣ translated ci' p.(puinst) pars inv (map decl_name p.(pcontext)) pred brs md id pG1 declared).
    assert (relall : forall md0 id0, declared_inductive Σ (ci_ind ci') md0 id0 -> ind_relevance id0 = Relevant)
      by (intros md0 id0 d0; destruct (declared_same declared d0) as [-> ->]; exact rel).
    destruct (CA.qrel_inv_case_l r1) as [y1' [-> ry1]].
    destruct (CA.qrel_inv_case_l r2) as [y2' [-> ry2]].
    pose proof (wc := opq_case _ _ _ _ _ o1 relall). pose proof (wc' := opq_case _ _ _ _ _ o2 relall).
    pose proof (tc := (cumul_typing wfΣ _ Conv _ _ _ scrutinees).1).
    pose proof (tc' := (cumul_typing wfΣ _ Conv _ _ _ scrutinees).2).
    pose proof (sc1 := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ ((CA.qrel_conv wfΣ ry1).1 _ tc))
      (value_trans_chain wfΣ scrutinees ((CA.qrel_conv wfΣ ry2).1 _ tc'))).
    pose proof (tc1 := (cumul_typing wfΣ _ Conv _ _ _ sc1).1).
    pose proof (tc1' := (cumul_typing wfΣ _ Conv _ _ _ sc1).2).
    destruct (case_scrutinee_positive (sq wfΣ) declared (sq tT) rel) as [positive].
    pose proof (positive' := A2.positive_ind_args _ _ _ _ (pparams p ++ indices) positive).
    pose proof (cwc := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) wc _ tc1).
    pose proof (cwc' := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) wc' _ tc1').
    pose proof (inner1 := comparison_neutral_injectivity hComparison Γ _ _ _ positive'
      (doh_neutral _ _ _ cwc) (doh_neutral _ _ _ cwc') sc1).
    pose proof (inner := dna_qrel _ _ _ inner1 _ _ ry1 ry2).
    destruct (ih K1a x1 y1 K2a x2 y2 _ ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 tc
      (y1'; (ry1, inl (inl wc))) (y2'; (ry2, inl (inl wc'))) (fun h => i1 (CA.ih_case _ _ _ _ _ _ declared rel h))
      (fun h => i2 (CA.ih_case _ _ _ _ _ _ declared rel h)) inner) as [[fa bottoms]].
    exact (sq (fagree_app fa _ _ _ _ (fa_case Γ y1 y2 ci' p p' brs0 brs0' md id pars inv pred brs
      pars' inv' pred' brs' typs [] [] _ _ declared hcase1 hcase2 sorts predicates branches (fa_nil Γ _ _)), bottoms)).
  - destruct (SF.frames_case_inv P f1b) as [p [brs0 [md [id [inv0 [_ [_ [_ [_ [_ f3]]]]]]]]]].
    destruct (frames_one_proj f2b) as [uu2 [pars2 [s2 ->]]].
    rw (SC.frames_nil_inv P f3) in heads. discriminate heads.
  - destruct (frames_one_app f2b) as [zs [hws ->]].
    assert (ne2 : zs <> []). { intros ->. destruct ws; [discriminate pG2|inversion hws]. }
    destruct (frames_one_proj f1b) as [uu1 [pars1 [s1 ->]]].
    rw (head_mkApps_ne _ _ ne2) in heads. discriminate heads.
  - destruct (frames_one_proj f1b) as [uu1 [pars1 [s1 ->]]].
    destruct (SF.frames_case_inv P f2b) as [p [brs0 [md [id [inv0 [_ [_ [_ [_ [_ f3]]]]]]]]]].
    rw (SC.frames_nil_inv P f3) in heads. discriminate heads.
  - (* two projection frames *)
    destruct (frames_one_proj f1b) as [uu1 [pars1 [s1 ->]]].
    destruct (frames_one_proj f2b) as [uu2 [pars2 [s2 ->]]].
    destruct (dna_proj_inv agree) as [uu' [pars' [s' [c' [e inner]]]]].
    injection e as <- <- <- <- <-.
    destruct (CA.qrel_inv_proj_l r1) as [y1' [-> ry1]].
    destruct (CA.qrel_inv_proj_l r2) as [y2' [-> ry2]].
    destruct (ih K1a x1 y1 K2a x2 y2 _ ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 ty1
      (y1'; (ry1, opq_proj _ _ _ _ _ _ o1)) (y2'; (ry2, opq_proj _ _ _ _ _ _ o2))
      (fun h => i1 (CA.ih_proj _ _ _ _ _ h)) (fun h => i2 (CA.ih_proj _ _ _ _ _ h)) inner) as [[fa bottoms]].
    exact (sq (fagree_app fa _ _ _ _ (fa_proj Γ y1 y2 q' uu1 pars1 s1 uu2 pars2 s2 [] [] _ _ (fa_nil Γ _ _)), bottoms)).
Qed.

End Match.

(** ** The walks at their entry points *)
Section Entries.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation head_of := (@L.head_of cf _ Σ declarations P).
Local Abbreviation plain := (vplain_frame (template_inductive declarations)).
Local Abbreviation fagree := (@C.fagree cf _ Σ declarations P).
Local Abbreviation neutral_pair := (@B.neutral_pair cf _ Σ declarations P).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

Definition bottom_head (h : vhead L.value) : Prop :=
  match h with HLevel _ | HConst _ _ | HFix _ _ | HCoFix _ _ => True | _ => False end.

(** The hole term of a bottom head: its [head_of], or for a fixpoint
    (v6.12's [vo_fix], no [head_of]) the fixpoint node of its block. *)
Definition head_term (Γ : context) (x : term) (h : vhead L.value) : Type :=
  match h with
  | HFix m i => ∑ ds, (x = tFix ds i) × @L.block_of cf _ Σ declarations P Γ m ds
  | _ => head_of Γ x h
  end.

Lemma head_term_shape {Γ x h} : head_term Γ x h -> bottom_head h ->
  (A2.atomic x = true) × (A2.spine_bottom x = x) ×
  (match x with tRel _ | tConst _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end : Prop).
Proof.
  destruct h; cbn; intros H b; try contradiction.
  3: { destruct H as [ds [-> _]]. cbn. easy. }
  all: inversion H; subst; cbn; easy.
Qed.

(** The view of a bottom head: its hole term, typed, and the frames. *)
Lemma view_of_bottom {Γ t h K hv} : bottom_head h -> @L.view_of cf _ Σ declarations P Γ t h K hv ->
  ∑ x B, head_term Γ x h × typing Σ Γ x B × frames_of Γ x K t.
Proof.
  intros b vo. destruct vo as [x B h K hv ho tx hx fr|i u args vs K hv hvs fr|i k u args vs K hv hvs fr
    |mfix mfix' idx B K hv fr bl tx hx fl]; cbn in b; try contradiction.
  - exists x, B. split; [|split; assumption].
    destruct h; try exact ho; inversion ho.
  - exists (tFix mfix' idx), B. exact ((mfix'; (eq_refl, bl)), (tx, fr)).
Qed.

(** A [whnf] term whose spine bottom is a variable, a constant or a
    (co)fixpoint: a neutral or a cofixpoint spine. *)
Lemma whnf_opq Γ t x : PCUICDeepNormal.whnf Σ Γ t -> A2.spine_bottom t = x ->
  match x with tRel _ | tConst _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end ->
  PCUICDeepNormal.whne Σ Γ t + (∑ mfix idx args, t = mkApps (tCoFix mfix idx) args).
Proof.
  unfold PCUICDeepNormal.whnf. intros h eb shape.
  remember (PCUICDeepNormal.nj_whnf Γ t) as j eqn:E.
  destruct h; try discriminate E; injection E; intros; subst; cbn in shape; try contradiction.
  - left. assumption.
  - right. exists mfix, idx, []. reflexivity.
  - right. exists mfix, idx, args. reflexivity.
Qed.

Lemma opq_opaque Γ t T : typing Σ Γ t T ->
  PCUICDeepNormal.whne Σ Γ t + (∑ mfix idx args, t = mkApps (tCoFix mfix idx) args) ->
  declarative_opaque_head Σ Γ t.
Proof.
  intros tt [w|[mfix [idx [args ->]]]].
  - exact (doh_neutral _ _ _ (ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) w _ tt)).
  - apply doh_cofix.
Qed.

(** Two plain views of a neutral pair with bottom heads: the hole terms,
    their frames paired, their agreement. *)
Lemma pair_setup n Γ Γv T t u w1 w2 h1 K1 h2 K2 :
  neutral_pair n Γ Γv T t u w1 w2 -> L.view P w1 = (h1, K1) -> L.view P w2 = (h2, K2) ->
  bottom_head h1 -> bottom_head h2 ->
  ∥ ∑ x1 x2 B1, head_term Γ x1 h1 × head_term Γ x2 h2 × typing Σ Γ x1 B1 × holds P Γ (L.head P w1) x1 ×
    fagree Γ x1 (vnorm K1) t x2 (vnorm K2) u × declarative_neutral_agree Σ Γ x1 x2 ∥.
Proof.
  intros [ok [[s [sorted nonproof]] [positive [mt [mu [[t1 [rq1 nt]] [[u1 [rq2 nu]] [fixed1 [[m2 fixed2] [p1 [p2 conv]]]]]]]]]]]
    view1 view2 b1 b2.
  destruct (view_holds_at wfΣ hInj translated n P Γ w1 t _ _ mt fixed1 view1) as [[vo1] _].
  destruct (view_holds_at wfΣ hInj translated m2 P Γ w2 u _ _ mu fixed2 view2) as [[vo2] _].
  rw view1 in p1. rw view2 in p2.
  destruct (CA.view_plain wfΣ translated _ _ _ _ _ _ vo1 p1) as [_ i1].
  destruct (CA.view_plain wfΣ translated _ _ _ _ _ _ vo2 p2) as [_ i2].
  assert (r1 : match h1 with HInd _ _ | HConstruct _ _ _ => False | _ => True end) by (destruct h1; easy).
  assert (r2 : match h2 with HInd _ _ | HConstruct _ _ _ => False | _ => True end) by (destruct h2; easy).
  destruct (SF.view_of_rigid_held P r1 vo1) as [x1' [hx1' _]].
  destruct (view_of_bottom b1 vo1) as [x1 [B1 [ho1 [tx1 fo1]]]].
  destruct (view_of_bottom b2 vo2) as [x2 [B2 [ho2 [tx2 fo2]]]].
  destruct (SF.view_of_rigid_held P r1 vo1) as [x1'' [hx1 fo1']].
  pose proof (SF.frames_unique P fo1 fo1') as ex. subst x1''.
  unfold vplain in p1, p2. cbn [fst snd] in p1, p2.
  apply andb_true_iff in p1 as [_ pk1]. apply andb_true_iff in p2 as [_ pk2].
  destruct (head_term_shape ho1 b1) as [a1 [sb1 s1]]. destruct (head_term_shape ho2 b2) as [a2 [sb2 s2]].
  assert (bt : A2.spine_bottom t = x1).
  { rw (A2.frames_bottom P Γ x1 K1 t fo1 pk1). exact sb1. }
  assert (bu : A2.spine_bottom u = x2).
  { rw (A2.frames_bottom P Γ x2 K2 u fo2 pk2). exact sb2. }
  rw -(A2.qrel_bottom _ _ _ rq1) in bt. rw -(A2.qrel_bottom _ _ _ rq2) in bu.
  pose proof (o1 := whnf_opq Γ t1 x1 nt bt s1). pose proof (o2 := whnf_opq Γ u1 x2 nu bu s2).
  pose proof (tt := B.conv_left wfΣ conv). pose proof (tu := B.conv_right wfΣ conv).
  pose proof (conv1 := B.conv_between wfΣ ((CA.qrel_conv wfΣ rq1).1 T tt) ((CA.qrel_conv wfΣ rq2).1 T tu) conv).
  pose proof (agree1 := comparison_neutral_injectivity hComparison Γ t1 u1 T positive
    (opq_opaque Γ t1 T (B.conv_left wfΣ conv1) o1) (opq_opaque Γ u1 T (B.conv_right wfΣ conv1) o2) conv1).
  pose proof (agree := dna_qrel wfΣ _ _ _ agree1 _ _ rq1 rq2).
  destruct (fagree_match wfΣ hInj hComparison translated P Γ #|vnorm K1| (vnorm K1) x1 t (vnorm K2) x2 u T
    (le_n _) (SC.frames_vnorm P fo1) (SC.frames_vnorm P fo2) (vnormal_vnorm K1) (vnormal_vnorm K2)
    (plain_vnorm K1 pk1) (plain_vnorm K2 pk2) a1 a2 tt (t1; (rq1, inl o1)) (u1; (rq2, inl o2)) i1 i2 agree) as [[fa bottoms]].
  exact (sq (x1; (x2; (B1; (ho1, (ho2, (tx1, (hx1, (fa, bottoms))))))))).
Qed.

Theorem level_walk n : @C.lc_frames cf _ Σ declarations oracle P n ->
  @B.lc_level_walk cf _ Σ declarations oracle P n.
Proof.
  intros frames Γ Γv T t u w1 w2 l K1 K2 ty answer pair view1 view2 lt computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [tx1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  destruct (SC.head_level_inv P ho1) as [-> bound]. destruct (SC.head_level_inv P ho2) as [-> _].
  set (i := (#|Γ| - 1 - l)%nat) in *.
  destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
  unfold level_type in lt. rw (proj1 (proj2 ok)) in lt. fold i in lt.
  destruct (proj2 (proj2 ok) _ _ _ lt entry) as [[Fl [sl [mty Fconv]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tRel i) (tRel i)
    _ _ _ (tRel i) t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) hx1 (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) (sq fa) tT uU computed).
Qed.

Theorem const_walk n : @C.lc_frames cf _ Σ declarations oracle P n ->
  @B.lc_const_walk cf _ Σ declarations oracle P n.
Proof.
  intros frames Γ Γv T t u w1 w2 c u1 u2 K1 K2 cb ty answer pair view1 view2 instances lookup inj1 computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [th1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  rw (SC.head_const_inv P ho1) in th1 fa hx1. rw (SC.head_const_inv P ho2) in fa.
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct (inversion_tConst (wfΣ := wfΣ) th1) as [decl [wfΓ [declared cu1]]].
  destruct (C.fagree_frames P fa) as [_ fo2].
  destruct (SC.frames_typed wfΣ P fo2 uU) as [X2 [th2]].
  destruct (const_node_data (sq wfΣ) declared (sq th2)) as [[_ cu2]].
  rw (StagedAgree.agree_declared_constant wfΣ translated c decl declared) in lookup.
  injection lookup as <-. cbn [trans_constant_body Ast.Env.cst_type] in inj1.
  rw -trans_subst_instance (proj1 (proj2 ok)) in inj1.
  pose proof (fF := type_Const Σ Γ c u1 decl wfΓ declared cu1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
  destruct (L.inject_holds env P Γ [] [] [] _ _ ty (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
    (env_lets_nil P _ _) (emptyslet _ _) sortedc inj1) as [[F' [mty cty]]].
  rw !subst_empty in cty.
  pose proof (cv := cumul_Const typing Σ Γ Conv c decl u1 u2 wfΓ declared cu1 cu2 instances).
  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tConst c u1) (tConst c u2)
    _ _ _ (tConst c u1) t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty cty cv hx1
    (cumul_Refl typing Σ Γ Conv (tConst c u1) _ fF)
    (sq fa) tT uU computed).
Qed.

Lemma head_cofix_inv {Γ x m i} : head_of Γ x (HCoFix m i) -> ∑ ds, (x = tCoFix ds i) × @L.block_of cf _ Σ declarations P Γ m ds.
Proof. intro h. inversion h; subst. eexists. split; [reflexivity|eassumption]. Qed.

Theorem fix_walk n : @C.lc_block cf _ Σ declarations oracle P n -> @C.lc_frames cf _ Σ declarations oracle P n ->
  @B.lc_fix_walk cf _ Σ declarations oracle P n.
Proof.
  intros blocks frames Γ Γv T t u w1 w2 m1 m2 i K1 K2 answer pair view1 view2 computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [tx1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct ho1 as [ds [-> bo1]]. destruct ho2 as [es [-> bo2]].
  destruct (C.fagree_frames P fa) as [_ fo2].
  destruct (SC.frames_typed wfΣ P fo2 uU) as [X2 [tx2]].
  assert (mfix : cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) (compare_sort Σ Conv) Γ ds es)
    by (depelim bottoms; assumption).
  destruct (inversion_tFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies [wfb hob]]]]]]].
  destruct (inversion_tFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies [wfb' hob']]]]]]].
  unfold B.vblock_walk, template_and in computed.
  destruct (vblock universes oracle P n Γv m1 m2) as [b|] eqn:blk; [|discriminate].
  pose proof (blocks Γ Γv ds es m1 m2 b ok (fix_block_context_wf (sq wfΣ) (sq tx1))
    (fix_block_context_wf (sq wfΣ) (sq tx2)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) bo1 bo2 (sq mfix) blk). subst b.
  destruct (nth_error m1 i) as [[[[na ty] r] bd]|] eqn:comp; [|discriminate].
  pose proof (fF := type_Fix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb hob).
  assert (cv : cumulSpec0 typing Σ Γ Conv (tFix ds i) (tFix es i) decl.(dtype)).
  { eapply cumul_Fix; eassumption. }
  destruct ((proj2 bo1) i na ty r bd decl comp selected) as [_ [_ [mty _]]].
  exact (frames Γ Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tFix ds i) (tFix es i) decl.(dtype)
    (tFix ds i) t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty cv hx1
    (cumul_Refl typing Σ Γ Conv _ _ fF) (sq fa) tT uU computed).
Qed.

Theorem cofix_walk n : @C.lc_block cf _ Σ declarations oracle P n -> @C.lc_frames cf _ Σ declarations oracle P n ->
  @B.lc_cofix_walk cf _ Σ declarations oracle P n.
Proof.
  intros blocks frames Γ Γv T t u w1 w2 m1 m2 i K1 K2 answer pair view1 view2 computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [tx1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct (head_cofix_inv ho1) as [ds [-> bo1]]. destruct (head_cofix_inv ho2) as [es [-> bo2]].
  destruct (C.fagree_frames P fa) as [_ fo2].
  destruct (SC.frames_typed wfΣ P fo2 uU) as [X2 [tx2]].
  assert (mfix : cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) (compare_sort Σ Conv) Γ ds es)
    by (depelim bottoms; assumption).
  destruct (inversion_tCoFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies wfb]]]]]].
  destruct (inversion_tCoFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies wfb']]]]]].
  unfold B.vblock_walk, template_and in computed.
  destruct (vblock universes oracle P n Γv m1 m2) as [b|] eqn:blk; [|discriminate].
  pose proof (blocks Γ Γv ds es m1 m2 b ok (cofix_block_context_wf (sq wfΣ) (sq tx1))
    (cofix_block_context_wf (sq wfΣ) (sq tx2)) (sq ltypes) (sq rtypes)
    (sq lbodies) (sq rbodies) bo1 bo2 (sq mfix) blk). subst b.
  destruct (nth_error m1 i) as [[[[na ty] r] bd]|] eqn:comp; [|discriminate].
  pose proof (fF := type_CoFix Σ Γ ds i decl wfΓ guard selected ltypes lbodies wfb).
  assert (cv : cumulSpec0 typing Σ Γ Conv (tCoFix ds i) (tCoFix es i) decl.(dtype)).
  { eapply cumul_CoFix; eassumption. }
  destruct ((proj2 bo1) i na ty r bd decl comp selected) as [_ [_ [mty _]]].
  exact (frames Γ Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tCoFix ds i) (tCoFix es i) decl.(dtype)
    (tCoFix ds i) t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty cv hx1
    (cumul_Refl typing Σ Γ Conv _ _ fF) (sq fa) tT uU computed).
Qed.

Theorem ind_walk n : @C.lc_telescope cf _ Σ declarations oracle P n ->
  @B.lc_ind_walk cf _ Σ declarations oracle P n.
Proof.
  intros tele Γ Γv T t u w1 w2 i u1 u2 K1 K2 md id a1 a2 answer pair view1 view2 instances lookup split1 split2
    ij hinj computed.
  destruct pair as [ok [_ [_ [mt [mu [[t1 [rq1 nt]] [[u1' [rq2 nu]] [fixed1 [wh2 [_ [_ conv]]]]]]]]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct (SB.ind_node wfΣ hInj translated P Γ w1 t T i u1 K1 a1 mt (ex_intro _ n fixed1) tT view1 split1)
    as [args1 [-> hargs1]].
  destruct (SB.ind_node wfΣ hInj translated P Γ w2 u T i u2 K2 a2 mu wh2 uU view2 split2) as [args2 [-> hargs2]].
  rw (CA.qrel_inv_free_l rq1 eq_refl) in nt. rw (CA.qrel_inv_free_l rq2 eq_refl) in nu.
  destruct (inversion_tInd (wfΣ := wfΣ) tT) as [md' [id' [context [declared [cu left_args]]]]].
  pose proof (atsort := template_source_head_typing wfΣ tT (head_Ind Σ Γ i u1 args1 md' id' declared)).
  pose proof (conv' := conv_retarget (wfΣ := wfΣ) conv atsort).
  pose proof (tu' := (cumul_typing wfΣ _ Conv _ _ _ conv').2).
  pose proof (ct := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) nt _ tT).
  pose proof (cu' := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) nu _ uU).
  destruct (property1_ind_left hInj Γ Conv _ _ _ _ _ _ _ ct cu' atsort tu' conv')
    as [v'' [args'' [md0 [id0 [Eu [declared0 [_ [_ [_ related]]]]]]]]].
  injection Eu as <- <-.
  destruct (declared_same wfΣ declared declared0) as [-> ->].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md' id' u1))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_inductive_telescope_trans _ _ _ _ _ u1 block body) in computed, hinj.
  rw -(subst_telescope_empty 0 (List.rev (ind_telescope md' id' u1))) in related.
  exact (tele Γ Γv (List.rev (ind_telescope md' id' u1)) [] [] [] args1 args2 args1 args2 [] a1 a2 answer ok
    conv_subslet2_empty wf_tel (sq related) (sq (C.pointwise_refl _ _)) (sq (C.pointwise_refl _ _))
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ []) hargs1 hargs2 ij 0 hinj computed).
Qed.

Theorem construct_walk n : @C.lc_telescope cf _ Σ declarations oracle P n ->
  @B.lc_construct_walk cf _ Σ declarations oracle P n.
Proof.
  intros tele Γ Γv T t u w1 w2 i k u1 u2 K1 K2 md cd a1 a2 answer pair view1 view2 instances lookup split1 split2
    ij hinj computed.
  destruct pair as [ok [[s [sorted nonproof]] [positive [mt [mu [[t1 [rq1 nt]] [[u1' [rq2 nu]] [fixed1 [wh2 [_ [_ conv]]]]]]]]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct (SB.construct_node wfΣ hInj translated P Γ w1 t T i k u1 K1 a1 mt (ex_intro _ n fixed1) tT view1 split1)
    as [args1 [-> hargs1]].
  destruct (SB.construct_node wfΣ hInj translated P Γ w2 u T i k u2 K2 a2 mu wh2 uU view2 split2)
    as [args2 [-> hargs2]].
  destruct (inversion_tConstruct (wfΣ := wfΣ) tT) as [md' [id' [cd' [context [declared [cu left_args]]]]]].
  destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
  destruct (template_positive_constructor_type wfΣ hInj declared tT sorted normalA) as [[target_inst [params shape]]].
  subst T.
  pose proof (nonrecord := not_record _ _ _ _ _ eq_refl (proj1 declared)).
  destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
    eq_refl eq_refl declared nonrecord nonproof (sq tT) (sq uU) (sq sorted) (sq conv)) as [arguments].
  pose proof (telescope_wf := conv_boundary_cstr_telescope (wfΣ := wfΣ) context declared cu).
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i md' cd' u1))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  destruct (StagedAgree.agree_declared_constructor wfΣ translated declared) as [rawmd [block lookup']].
  rw lookup' in lookup. injection lookup as <- <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u1 block cu) in computed, hinj.
  assert (related : cumul_ctx_inst (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ args1 args2
    (subst_telescope [] 0 (List.rev (cstr_telescope i md' cd' u1)))).
  { rw subst_telescope_empty. refine (cumul_ctx_inst_impl (Γ' := Γ) arguments _). intros a b A d. exact d.1. }
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u1)) [] [] [] args1 args2 args1 args2 [] a1 a2 answer ok
    conv_subslet2_empty wf_tel (sq related) (sq (C.pointwise_refl _ _)) (sq (C.pointwise_refl _ _))
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ []) hargs1 hargs2 ij 0 hinj computed).
Qed.

Theorem record_walk n : @C.lc_telescope cf _ Σ declarations oracle P n ->
  @B.lc_record_walk cf _ Σ declarations oracle P n.
Proof.
  intros tele Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 answer ok sorted nonproof mU [m fixed] nU viewU
    mt mu conv lookup raw_record ctor split projs1 projs2 ij hinj computed.
  pose proof (left := B.conv_left wfΣ conv). pose proof (right := B.conv_right wfΣ conv).
  pose proof (same := proj1 (proj2 ok)).
  destruct (view_holds_at wfΣ hInj translated m P Γ vU U _ _ mU fixed viewU) as [[vo] _].
  depelim vo.
  { match goal with h : L.head_of _ _ _ (HInd _ _) |- _ => inversion h end. }
  all: try (match goal with H : HInd _ _ = _ |- _ => discriminate H end).
  match goal with H : HInd _ _ = HInd _ _ |- _ => injection H as e1 e2; subst i0 u1 end.
  rename args0 into args_t, f into hvs, f0 into fr.
  destruct (SB.node_view P Γ _ U _ vs K0 args
    (fun zs T => SB.ind_spine_nil wfΣ hInj Γ i u0 args_t zs T) sorted fr
    (SB.vsplit_vnorm _ _ split)) as [-> ->].
  destruct (inversion_tInd (wfΣ := wfΣ) sorted) as [md' [id' [context [declared [instance walk]]]]].
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
  destruct (eta_record_inv record) as [cd' [constructors [indices rest]]].
  assert (constructor : declared_constructor Σ (i, 0) md' id' cd').
  { split; [exact declared|now rw constructors]. }
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in ctor.
  cbn [map nth_error] in ctor. injection ctor as <-.
  rw (template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u0 block
    (annotated_scrutinee_instance (proj1 constructor) left)) in computed, hinj.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs1.
  rw same (template_translated_npars _ _ _ block)
    (template_translated_projections _ _ _ _ _ _ body) length_map in projs2.
  set (Ξ := [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd i u0 args_t)]).
  assert (slet1 : subslet Σ Γ [t] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  assert (slet2 : subslet Σ Γ [u] Ξ).
  { econstructor; [constructor|]. now rw subst_empty. }
  destruct (SB.vprojs_holds wfΣ hInj translated P Γ _ _ _ i md' id' u0 args_t t vt p1 mt slet1
    (SB.proj_open_typing wfΣ constructor indices sorted) projs1) as [[ws1 [hp1 cp1]]].
  destruct (SB.vprojs_holds wfΣ hInj translated P Γ _ _ _ i md' id' u0 args_t u vu p2 mu slet2
    (SB.proj_open_typing wfΣ constructor indices sorted) projs2) as [[ws2 [hp2 cp2]]].
  destruct (record_eta_conversion_walk_inverse (sq wfΣ) constructor record (sq left) (sq right) (sq conv))
    as [related].
  assert (related' : cumul_ctx_inst (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ
    (args_t ++ PCUICCumulativitySpec.record_projections i md' id' u0 args_t t)
    (args_t ++ PCUICCumulativitySpec.record_projections i md' id' u0 args_t u)
    (subst_telescope [] 0 (List.rev (cstr_telescope i md' cd' u0)))).
  { rw subst_telescope_empty. refine (cumul_ctx_inst_impl (Γ' := Γ) related _). intros a b A d. exact d.1. }
  assert (pw1 : @C.pointwise cf _ Σ Γ (args_t ++ PCUICCumulativitySpec.record_projections i md' id' u0 args_t t)
    (args_t ++ ws1)).
  { apply All2_app; [exact (C.pointwise_refl _ _)|]. exact (All2_impl cp1 (fun _ _ x => inr x)). }
  assert (pw2 : @C.pointwise cf _ Σ Γ (args_t ++ PCUICCumulativitySpec.record_projections i md' id' u0 args_t u)
    (args_t ++ ws2)).
  { apply All2_app; [exact (C.pointwise_refl _ _)|]. exact (All2_impl cp2 (fun _ _ x => inr x)). }
  exact (tele Γ Γv (List.rev (cstr_telescope i md' cd' u0)) [] [] [] _ _ _ _ [] _ _ answer ok conv_subslet2_empty
    (record_eta_telescope_wf (sq wfΣ) constructor (sq left)) (sq related') (sq pw1) (sq pw2)
    (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
    (Forall2_app hvs hp1) (Forall2_app hvs hp2) ij 0 hinj computed).
Qed.

End Entries.

Section Invariant.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations P).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

Definition walks (n : nat) : Prop :=
  @C.lc_telescope cf _ Σ declarations oracle P n /\ @C.lc_args cf _ Σ declarations oracle P n /\
  @C.lc_frames cf _ Σ declarations oracle P n /\ @C.lc_block cf _ Σ declarations oracle P n.

Lemma walks_zero : walks 0.
Proof.
  repeat split; hnf; intros; match reverse goal with H : _ = Some _ |- _ => vrows_in H; cbn in H; discriminate H end.
Qed.

Lemma walks_step n : @V.vsound_at cf _ Σ declarations oracle P n -> @B.vcomplete_at cf _ Σ declarations oracle P n ->
  walks n -> walks (S n).
Proof.
  intros sound complete [tel [args [frames block]]].
  pose proof (reduce := V.vs_reduce _ _ _ sound). pose proof (sargs := V.vs_args _ _ _ sound).
  pose proof (compares := B.vc_compare _ _ _ complete). pose proof (types := B.vc_types _ _ _ complete).
  split; [|split; [|split]].
  - exact (C.lc_telescope_step wfΣ hInj translated oracle P n compares tel).
  - exact (C.lc_args_step wfΣ hInj translated oracle P n reduce compares args).
  - exact (C.lc_frames_step wfΣ hInj translated oracle P n reduce sargs args frames
      (C2.lc_case_frames_step wfΣ hInj translated oracle P n tel compares types frames)).
  - exact (C.lc_block_step wfΣ hInj translated oracle P n compares types).
Qed.

Lemma walks_entry n : walks n -> @B.lc_walks cf _ Σ declarations oracle P n.
Proof.
  intros [tel [_ [frames block]]]. constructor.
  - exact (level_walk wfΣ hInj hComparison translated oracle P n frames).
  - exact (const_walk wfΣ hInj hComparison translated oracle P n frames).
  - exact (ind_walk wfΣ hInj translated oracle P n tel).
  - exact (construct_walk wfΣ hInj hNorm hComparison translated oracle P n tel).
  - exact (fix_walk wfΣ hInj hComparison translated oracle P n block frames).
  - exact (cofix_walk wfΣ hInj hComparison translated oracle P n block frames).
  - exact (record_walk wfΣ hInj translated oracle P n tel).
Qed.

End Invariant.

(** ** Part B's remaining hypothesis, discharged *)
Section Final.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).

Theorem walks_invariant_holds :
  forall oracle P, exists w, @B.walks_invariant cf _ Σ declarations oracle P w.
Proof.
  intros oracle P. exists (@walks cf _ Σ declarations oracle P). constructor.
  - exact (walks_zero oracle P).
  - exact (walks_step wfΣ hInj translated oracle P).
  - exact (walks_entry wfΣ hInj hNorm hComparison translated oracle P).
Qed.
End Final.
End ValueDriverCompleteC3.
