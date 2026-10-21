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
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete
  PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv
  PCUICComputationalNormalCertification PCUICNormalComparisonSteps.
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
  ValueDriverCompleteA2 ValueDriverCompleteB ValueDriverCompleteC
  ValueDriverCompleteC2.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteC3 (L : VALUE_ENGINE).
Module C2 := ValueDriverCompleteC2 L.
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
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation plain := (vplain_frame declarations).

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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (P : L.prog).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation plain := (vplain_frame declarations).
Local Abbreviation irr := (@CA.irr_case_head Σ).
Local Abbreviation atomic := A2.atomic.
Local Abbreviation fagree := (@C.fagree cf Σ declarations P).
Local Abbreviation fa_nil := (@C.fa_nil cf Σ declarations P).
Local Abbreviation fa_app := (@C.fa_app cf Σ declarations P).
Local Abbreviation fa_proj := (@C.fa_proj cf Σ declarations P).
Local Abbreviation fa_case := (@C.fa_case cf Σ declarations P).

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
  PCUICDeepNormal.whne Σ Γ y + (PCUICDeepNormal.isFixApp y = true).
Proof.
  induction zs as [|z zs ih] using rev_ind; intro h; [left; exact h|].
  rw mkApps_app in h. destruct z. cbn in h.
  destruct (A2.whne_app_inv _ _ _ _ _ _ _ _ h) as [w|fx].
  - exact (ih w).
  - right. rw CA.isFixApp_mkApps in fx. exact fx.
Qed.

Lemma isFixApp_atomic y : PCUICDeepNormal.isFixApp y = true -> isApp y = false -> atomic y = true.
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

Lemma opq_case Γ ci p c brs : opq Γ (tCase ci p c brs) -> (irr (tCase ci p c brs) -> False) ->
  PCUICDeepNormal.whne Σ Γ c.
Proof.
  intros [[w|[mfix [idx [args e]]]]|at0] ni.
  - destruct (A2.whne_case_inv _ _ _ _ _ w) as [[md [id [_ [_ wc]]]]|i]; [exact wc|contradiction].
  - exfalso. destruct (cofix_spine_shape mfix idx args) as [h|h]; rw -e in h; discriminate h.
  - discriminate at0.
Qed.

Lemma irr_mkApps y zs : irr y -> irr (mkApps y zs).
Proof.
  induction zs as [|z zs ih] using rev_ind; intro h; [exact h|].
  rw mkApps_app. destruct z. cbn. apply CA.ih_app. exact (ih h).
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

(** The frames of two agreeing spines, from the hole up: [fagree] and the
    agreement of the holes (the bottoms). *)
Theorem fagree_match Γ N : forall K1 x1 t K2 x2 u T, #|K1| <= N ->
  frames_of Γ x1 K1 t -> frames_of Γ x2 K2 u ->
  vnormal K1 = true -> vnormal K2 = true -> forallb plain K1 = true -> forallb plain K2 = true ->
  atomic x1 = true -> atomic x2 = true -> typing Σ Γ t T ->
  opq Γ t -> opq Γ u -> (irr t -> False) -> (irr u -> False) ->
  declarative_neutral_agree Σ Γ t u ->
  ∥ fagree Γ x1 K1 t x2 K2 u × declarative_neutral_agree Σ Γ x1 x2 ∥.
Proof.
  induction N as [|N ih]; intros K1 x1 t K2 x2 u T len fo1 fo2 n1 n2 p1 p2 a1 a2 tT o1 o2 i1 i2 agree.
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
    destruct (ih K1a x1 y1 K2a x2 y2 Y1 ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 ty1
      (opq_app _ _ _ o1 ne1 na1) (opq_app _ _ _ o2 ne2 na2)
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
    rw (SC.frames_nil_inv P f3) in agree tT o1 i1 ty1 heads |- *.
    rw (SC.frames_nil_inv P f3').
    rw (SC.frames_nil_inv P f3') in agree o2 i2 heads.
    destruct (dna_case_inv agree) as [p'' [c' [brs'' [typs [indices [mdecl [idecl
      [e [declared0 [sorts [predicates [scrutinees branches]]]]]]]]]]]].
    injection e as <- <- <- <-.
    destruct (declared_same declared declared') as [-> ->].
    destruct (declared_same declared declared0) as [-> ->].
    pose proof (rel := CA.plain_case_relevant wfΣ translated ci' p.(puinst) pars inv (map decl_name p.(pcontext)) pred brs md id pG1 declared).
    pose proof (wc := opq_case _ _ _ _ _ o1 i1). pose proof (wc' := opq_case _ _ _ _ _ o2 i2).
    pose proof (tc := (cumul_typing wfΣ _ Conv _ _ _ scrutinees).1).
    pose proof (tc' := (cumul_typing wfΣ _ Conv _ _ _ scrutinees).2).
    destruct (case_scrutinee_positive (sq wfΣ) declared (sq tT) rel) as [positive].
    pose proof (positive' := A2.positive_ind_args _ _ _ _ (pparams p ++ indices) positive).
    pose proof (cwc := ComputationalCertification.computational_derivation_certification wfΣ hInj wc _ tc).
    pose proof (cwc' := ComputationalCertification.computational_derivation_certification wfΣ hInj wc' _ tc').
    pose proof (inner := comparison_neutral_injectivity hComparison Γ _ _ _ positive'
      (doh_neutral _ _ _ cwc) (doh_neutral _ _ _ cwc') scrutinees).
    destruct (ih K1a x1 y1 K2a x2 y2 _ ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 tc
      (inl (inl wc)) (inl (inl wc')) (fun h => i1 (CA.ih_case _ _ _ _ _ _ declared rel h))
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
    destruct (ih K1a x1 y1 K2a x2 y2 _ ltac:(lia) f1a f2a n1a n2a p1a p2a a1 a2 ty1
      (opq_proj _ _ _ _ _ _ o1) (opq_proj _ _ _ _ _ _ o2)
      (fun h => i1 (CA.ih_proj _ _ _ _ _ h)) (fun h => i2 (CA.ih_proj _ _ _ _ _ h)) inner) as [[fa bottoms]].
    exact (sq (fagree_app fa _ _ _ _ (fa_proj Γ y1 y2 q' uu1 pars1 s1 uu2 pars2 s2 [] [] _ _ (fa_nil Γ _ _)), bottoms)).
Qed.

End Match.

(** ** The walks at their entry points *)
Section Entries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation head_of := (@L.head_of cf Σ declarations P).
Local Abbreviation plain := (vplain_frame declarations).
Local Abbreviation fagree := (@C.fagree cf Σ declarations P).
Local Abbreviation neutral_pair := (@B.neutral_pair cf Σ declarations P).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).

Definition bottom_head (h : vhead L.value) : Prop :=
  match h with HLevel _ | HConst _ _ | HFix _ _ | HCoFix _ _ => True | _ => False end.

Lemma head_atomic {Γ x h} : head_of Γ x h -> bottom_head h -> A2.atomic x = true.
Proof. destruct 1; cbn; easy. Qed.

Lemma bottom_spine {Γ x h} : head_of Γ x h -> bottom_head h -> A2.spine_bottom x = x.
Proof. destruct 1; cbn; easy. Qed.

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
  - exact (doh_neutral _ _ _ (ComputationalCertification.computational_derivation_certification wfΣ hInj w _ tt)).
  - apply doh_cofix.
Qed.

(** Two plain views of a neutral pair with bottom heads: the hole terms,
    their frames paired, their agreement. *)
Lemma pair_setup n Γ Γv T t u w1 w2 h1 K1 h2 K2 :
  neutral_pair n Γ Γv T t u w1 w2 -> L.view P w1 = (h1, K1) -> L.view P w2 = (h2, K2) ->
  bottom_head h1 -> bottom_head h2 ->
  ∥ ∑ x1 x2 B1, head_of Γ x1 h1 × head_of Γ x2 h2 × typing Σ Γ x1 B1 × holds P Γ (L.head P w1) x1 ×
    fagree Γ x1 (vnorm K1) t x2 (vnorm K2) u × declarative_neutral_agree Σ Γ x1 x2 ∥.
Proof.
  intros [ok [[s [sorted nonproof]] [positive [mt [mu [nt [nu [fixed1 [[m2 fixed2] [p1 [p2 conv]]]]]]]]]]]
    view1 view2 b1 b2.
  destruct (L.view_holds env n P Γ w1 t _ _ mt fixed1 view1) as [[vo1] _].
  destruct (L.view_holds env m2 P Γ w2 u _ _ mu fixed2 view2) as [[vo2] _].
  rw view1 in p1. rw view2 in p2.
  destruct (CA.view_plain wfΣ translated _ _ _ _ _ _ vo1 p1) as [_ i1].
  destruct (CA.view_plain wfΣ translated _ _ _ _ _ _ vo2 p2) as [_ i2].
  assert (r1 : match h1 with HInd _ _ | HConstruct _ _ _ => False | _ => True end) by (destruct h1; easy).
  assert (r2 : match h2 with HInd _ _ | HConstruct _ _ _ => False | _ => True end) by (destruct h2; easy).
  destruct (SF.view_of_rigid_held P r1 vo1) as [x1' [hx1' _]].
  destruct (SC.view_of_rigid P r1 vo1) as [x1 [B1 [ho1 [tx1 fo1]]]].
  destruct (SC.view_of_rigid P r2 vo2) as [x2 [B2 [ho2 [tx2 fo2]]]].
  destruct (SF.view_of_rigid_held P r1 vo1) as [x1'' [hx1 fo1']].
  pose proof (SF.frames_unique P fo1 fo1') as ex. subst x1''.
  unfold vplain in p1, p2. cbn [fst snd] in p1, p2.
  apply andb_true_iff in p1 as [_ pk1]. apply andb_true_iff in p2 as [_ pk2].
  pose proof (a1 := head_atomic ho1 b1). pose proof (a2 := head_atomic ho2 b2).
  assert (bt : A2.spine_bottom t = x1).
  { rw (A2.frames_bottom P Γ x1 K1 t fo1 pk1). exact (bottom_spine ho1 b1). }
  assert (bu : A2.spine_bottom u = x2).
  { rw (A2.frames_bottom P Γ x2 K2 u fo2 pk2). exact (bottom_spine ho2 b2). }
  assert (s1 : match x1 with tRel _ | tConst _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end)
    by (destruct ho1; cbn in b1 |- *; easy).
  assert (s2 : match x2 with tRel _ | tConst _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end)
    by (destruct ho2; cbn in b2 |- *; easy).
  pose proof (o1 := whnf_opq Γ t x1 nt bt s1). pose proof (o2 := whnf_opq Γ u x2 nu bu s2).
  pose proof (tt := B.conv_left wfΣ conv). pose proof (tu := B.conv_right wfΣ conv).
  pose proof (agree := comparison_neutral_injectivity hComparison Γ t u T positive
    (opq_opaque Γ t T tt o1) (opq_opaque Γ u T tu o2) conv).
  destruct (fagree_match wfΣ hInj hComparison translated P Γ #|vnorm K1| (vnorm K1) x1 t (vnorm K2) x2 u T
    (le_n _) (SC.frames_vnorm P fo1) (SC.frames_vnorm P fo2) (vnormal_vnorm K1) (vnormal_vnorm K2)
    (plain_vnorm K1 pk1) (plain_vnorm K2 pk2) a1 a2 tt (inl o1) (inl o2) i1 i2 agree) as [[fa bottoms]].
  exact (sq (x1; (x2; (B1; (ho1, (ho2, (tx1, (hx1, (fa, bottoms))))))))).
Qed.

Theorem level_walk n : @C.lc_frames cf Σ declarations oracle P n ->
  @B.lc_level_walk cf Σ declarations oracle P n.
Proof.
  intros frames Γ Γv T t u w1 w2 l K1 K2 ty cur answer pair view1 view2 lt inj computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [tx1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  destruct (SC.head_level_inv P ho1) as [-> bound]. destruct (SC.head_level_inv P ho2) as [-> _].
  rw (proj1 (proj2 ok)) in inj.
  set (i := (#|Γ| - 1 - l)%nat) in *.
  destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
  unfold level_type in lt. rw (proj1 (proj2 ok)) in lt. fold i in lt.
  destruct (proj2 (proj2 ok) _ _ _ lt entry) as [[Fl [sl [mty Fconv]]]].
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
  change (Ast.tRel i) with (trans (tRel i)) in inj.
  destruct (L.inject_holds env P Γ [] [] [] _ _ cur (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
    (env_lets_nil P _ _) (emptyslet _ _) fF inj) as [[c [mcur ccur]]].
  rw !subst_empty in ccur.
  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2) (tRel i) (tRel i)
    _ _ _ c t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) mcur ccur (sq fa) tT uU computed).
Qed.

Theorem const_walk n : @C.lc_frames cf Σ declarations oracle P n ->
  @B.lc_const_walk cf Σ declarations oracle P n.
Proof.
  intros frames Γ Γv T t u w1 w2 c u1 u2 K1 K2 cb ty cur answer pair view1 view2 instances lookup inj1 inj2 computed.
  destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [th1 [hx1 [fa bottoms]]]]]]]]].
  destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
  rw (SC.head_const_inv P ho1) in th1 fa. rw (SC.head_const_inv P ho2) in fa.
  pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
  destruct (inversion_tConst (wfΣ := wfΣ) th1) as [decl [wfΓ [declared cu1]]].
  destruct (C.fagree_frames P fa) as [_ fo2].
  destruct (SC.frames_typed wfΣ P fo2 uU) as [X2 [th2]].
  destruct (const_node_data (sq wfΣ) declared (sq th2)) as [[_ cu2]].
  rw (template_declared_constant wfΣ translated c decl declared) in lookup.
  injection lookup as <-. cbn [trans_constant_body Ast.Env.cst_type] in inj1.
  rw -trans_subst_instance (proj1 (proj2 ok)) in inj1.
  rw (proj1 (proj2 ok)) in inj2.
  pose proof (fF := type_Const Σ Γ c u1 decl wfΓ declared cu1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
  destruct (L.inject_holds env P Γ [] [] [] _ _ ty (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
    (env_lets_nil P _ _) (emptyslet _ _) sortedc inj1) as [[F' [mty cty]]].
  rw !subst_empty in cty.
  change (Ast.tConst c u1) with (trans (tConst c u1)) in inj2.
  destruct (L.inject_holds env P Γ [] [] [] _ _ cur (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
    (env_lets_nil P _ _) (emptyslet _ _) fF inj2) as [[c' [mcur ccur]]].
  rw !subst_empty in ccur.
  pose proof (cv := cumul_Const typing Σ Γ Conv c decl u1 u2 wfΓ declared cu1 cu2 instances).
  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2) (tConst c u1) (tConst c u2)
    _ _ _ c' t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty cty cv mcur ccur
    (sq fa) tT uU computed).
Qed.

End Entries.

Section Invariant.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf Σ declarations P).
Local Abbreviation view_of := (@L.view_of cf Σ declarations P).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).

Definition walks (n : nat) : Prop :=
  @C.lc_telescope cf Σ declarations oracle P n /\ @C.lc_args cf Σ declarations oracle P n /\
  @C.lc_frames cf Σ declarations oracle P n /\ @C.lc_block cf Σ declarations oracle P n.

Lemma walks_zero : walks 0.
Proof.
  repeat split; hnf; intros; match reverse goal with H : _ = Some _ |- _ => cbn in H; discriminate H end.
Qed.

Lemma walks_step n : @V.vsound_at cf Σ declarations oracle P n -> @B.vcomplete_at cf Σ declarations oracle P n ->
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

End Invariant.
End ValueDriverCompleteC3.
