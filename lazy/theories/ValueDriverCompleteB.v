(* Distributed under the terms of the MIT license. *)
(** * WP-V5, part B: completeness of the value driver's level facts

    The completeness level facts [lc_*] (E1's [level_complete]: converted
    inputs and an answer imply the answer [true]), one per function of
    [ValueDriverSound]'s block, the step lemmas of [vcompare], [vtypes],
    [veqappr], [veqwhnf], [vrigid] and [vneutral]'s head dispatch, and
    their assembly [vcomplete_all] by induction on the fuel, next to
    [ValueDriverVerdict.vsound_all].  The frame, telescope and block walks
    are taken at their entry points ([lc_walks]) from an invariant of the
    walks ([walks]), a Section hypothesis for a successor. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICEquality.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalCertification PCUICDeepNormal.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete
  PCUICSafeConversionView TemplateSyntaxEquality TemplateElaborationCompleteness.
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
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionAgreements.TemplateConversionRecordTelescope
  TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope
  TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement PCUICSafeConversionView
  TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness TemplateElaborationCompleteness.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverVerdict ValueDriverCompleteA ValueDriverCompleteA2.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverCompleteB (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module V := ValueDriverVerdict L G.
Module A2 := ValueDriverCompleteA2 L G.
Module CA := A2.A.
Import V.D.
Arguments vsplit_args : simpl never.
Arguments vprojs : simpl never.
Arguments level_type : simpl never.
Arguments vflex : simpl never.
Arguments vkey_eqb : simpl never.
Arguments vplain : simpl never.
Arguments vreject : simpl never.

(** ** Facts on views that need no conversion *)
Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  (P : L.prog).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation view_of := (@L.view_of cf _ Σ declarations P).
Local Abbreviation head_of := (@L.head_of cf _ Σ declarations P).

(** A term built by frames: an application, a projection or a case. *)
Definition spine_node (t : term) : Prop :=
  match t with tApp _ _ _ _ _ _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => True | _ => False end.

Lemma mkApps_spine_node f args : args <> [] -> spine_node (mkApps f args).
Proof.
  intro ne. destruct args as [|a args] using rev_ind; [contradiction|].
  rw mkApps_app. cbn. exact I.
Qed.

(** Plain frames on a term: none, or the result is a spine node. *)
Lemma frames_shape {Γ x K t} : frames_of Γ x K t -> forallb (vplain_frame (template_inductive declarations)) K = true ->
  ((K = [] /\ t = x) + spine_node t)%type.
Proof.
  intro D. induction D as [x|x vs args K t hs D ih|x p u pars s K t D ih|x fixapp na sA sB A B f K t hf D ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc D ih]; cbn [forallb]; intro plain.
  - left. now split.
  - apply andb_true_iff in plain as [pf pk]. right.
    destruct (ih pk) as [[-> ->]|sn]; [|exact sn].
    apply mkApps_spine_node. intros ->. inversion hs; subst. discriminate pf.
  - apply andb_true_iff in plain as [pf pk]. right.
    destruct (ih pk) as [[-> ->]|sn]; [exact I|exact sn].
  - apply andb_true_iff in plain as [pf pk]. discriminate pf.
  - apply andb_true_iff in plain as [pf pk]. right.
    destruct (ih pk) as [[-> ->]|sn]; [exact I|exact sn].
Qed.

Lemma forallb_app_frame (vs : list L.value) K :
  forallb (vplain_frame (template_inductive declarations)) (L.app_frame vs K) = true -> forallb (vplain_frame (template_inductive declarations)) K = true.
Proof. destruct vs as [|v vs]; cbn; easy. Qed.

(** The view of a held product, sort or inductive type, when plain. *)
Lemma view_of_not_spine {Γ t h K hv} : view_of Γ t h K hv ->
  forallb (vplain_frame (template_inductive declarations)) K = true -> ~ spine_node t ->
  (∑ x B, head_of Γ x h × typing Σ Γ x B × (K = []) × (t = x)) +
  (∑ i u args vs, (h = HInd i u) × Forall2 (fun v a => holds P Γ v a) vs args × (K = L.app_frame vs []) × (t = tInd i u args)) +
  (∑ i k u args vs, (h = HConstruct i k u) × Forall2 (fun v a => holds P Γ v a) vs args ×
     (K = L.app_frame vs []) × (t = tConstruct i k u args)) +
  (∑ mfix' i, t = tFix mfix' i).
Proof.
  intros vo plain ns. destruct vo as [x B h K hv hh hx _ D|i u args vs K hv hs D|i k u args vs K hv hs D
    |mfix mfix' idx B K hv D bl tx hx fl].
  - destruct (frames_shape D plain) as [[-> ->]|sn]; [|contradiction].
    left. left. left. exists x, B. now repeat split.
  - destruct (frames_shape D (forallb_app_frame _ _ plain)) as [[-> ->]|sn]; [|contradiction].
    left. left. right. exists i, u, args, vs. now repeat split.
  - destruct (frames_shape D (forallb_app_frame _ _ plain)) as [[-> ->]|sn]; [|contradiction].
    left. right. exists i, k, u, args, vs. now repeat split.
  - destruct (frames_shape D plain) as [[-> ->]|sn]; [|contradiction].
    right. exists mfix', idx. reflexivity.
Qed.
End Views.

(** ** The completeness level facts *)
Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

(** The settle lemma (helper A, [ValueDriverCompleteA.settle]). *)
Definition settle := CA.settle (cf := cf) (Σ := Σ) wfΣ hInj (declarations := declarations) translated.

(** A value the settle lemma applies to. *)
Definition settleable (v : L.value) : Prop :=
  vflex (fst (L.view P v)) = None \/ exists m, L.unfold1 m P v = Some None.

(** Two views of convertible weak-head normal terms at a positive type
    (see [plain_heads_agree] below): the heads the driver dispatches on
    agree. *)
Definition vheads_agree (hK1 hK2 : vhead L.value * list (vframe L.value)) : Prop :=
  match hK1, hK2 with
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

(** Two product views with no frames ([vrigid]'s own case). *)
Definition vprod_pair (hK1 hK2 : vhead L.value * list (vframe L.value)) : bool :=
  match hK1, hK2 with (HProd _ _ _, []), (HProd _ _ _, []) => true | _, _ => false end.

Definition lc_terms (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A s r t u vA vt vu answer, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s ->
  holds P Γ vA A -> holds P Γ vt t -> holds P Γ vu u ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  compare Γv vA r vt vu = Some answer -> answer = true.

(** Types as types, at a sort. *)
Definition lc_types (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A B s vA vB answer, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> holds P Γ vA A -> holds P Γ vB B ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  cmp Γv vA vB = Some answer -> answer = true.

(** At a positive type of a relevant sort (no η, no record η, no proof
    irrelevance): [veqappr]. *)
Definition lc_positive (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv T s t u vt vu answer, vctx_ok P Γv Γ ->
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  holds P Γ vt t -> holds P Γ vu u -> cumulSpec0 typing Σ Γ Conv t u T ->
  cmp Γv vt vu = Some answer -> answer = true.

(** The same on weak heads, read through their views (ARCH-S: [veqwhnf]
    receives the views [vreduce] took). *)
Definition lc_wpositive (cmp : list L.value -> L.value -> L.value -> vview -> vview -> option bool) : Prop :=
  forall Γ Γv T s t u vt vu answer, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  holds P Γ vt t -> holds P Γ vu u -> cumulSpec0 typing Σ Γ Conv t u T ->
  cmp Γv vt vu (L.view P vt) (L.view P vu) = Some answer -> answer = true.

(** On weak heads the settle lemma applies to, not two frameless products:
    [vrigid] (called on two non-flex heads) and [vneutral] (called on two
    non-flex heads that are not both products, or two rigid flex heads). *)
Definition lc_neutral (cmp : list L.value -> L.value -> L.value -> vview -> vview -> option bool) : Prop :=
  forall Γ Γv T s t u vt vu answer, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  settleable vt -> settleable vu -> vprod_pair (L.view P vt) (L.view P vu) = false ->
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  holds P Γ vt t -> holds P Γ vu u -> cumulSpec0 typing Σ Γ Conv t u T ->
  cmp Γv vt vu (L.view P vt) (L.view P vu) = Some answer -> answer = true.

Definition lc_rigid (cmp : list L.value -> L.value -> L.value -> vview -> vview -> option bool) : Prop :=
  forall Γ Γv T s t u vt vu answer, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  settleable vt -> settleable vu ->
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  holds P Γ vt t -> holds P Γ vu u -> cumulSpec0 typing Σ Γ Conv t u T ->
  cmp Γv vt vu (L.view P vt) (L.view P vu) = Some answer -> answer = true.

(** *** The walks at their entry points

    What [vneutral] at [S n] and [vcompare]'s record η at [S n] ask of the
    walks at [n]: two plain views of weak-head normal terms, convertible
    at a positive type of a relevant sort, with matching heads.  The left
    value is its own weak head at [n] (ARCH-S: a weak head is [whnf]'s
    answer on itself at every fuel, [is_whnf_whnf]). *)
Definition neutral_pair (n : nat) (Γ : context) (Γv : list L.value) (T t u : term) (w1 w2 : L.value) : Type :=
  vctx_ok P Γv Γ × (∑ s, typing Σ Γ T (tSort s) × (Sort.is_sprop s = false)) ×
  declarative_positive_type Σ Γ T ×
  holds P Γ w1 t × holds P Γ w2 u ×
  (∑ t1, CA.qrel (Σ := Σ) Γ t t1 × PCUICDeepNormal.whnf Σ Γ t1) ×
  (∑ u1, CA.qrel (Σ := Σ) Γ u u1 × PCUICDeepNormal.whnf Σ Γ u1) ×
  (L.whnf n P w1 = Some w1) × whnfd P w2 ×
  (vplain (template_inductive declarations) (L.view P w1) = true) × (vplain (template_inductive declarations) (L.view P w2) = true) ×
  cumulSpec0 typing Σ Γ Conv t u T.

Definition lc_level_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 l K1 K2 ty answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
  level_type Γv l = Some ty ->
  vframes universes oracle P n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some answer ->
  answer = true.

Definition lc_const_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 c u1 u2 K1 K2 cb ty answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HConst c u1, K1) -> L.view P w2 = (HConst c u2, K2) ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  L.inject P #|Γv| [] (subst_instance u1 cb.(Ast.Env.cst_type)) = Some ty ->
  vframes universes oracle P n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some answer ->
  answer = true.

Definition lc_ind_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 i u1 u2 K1 K2 md id a1 a2 answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HInd i u1, K1) -> L.view P w2 = (HInd i u2, K2) ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  template_inductive declarations i = Some (md, id) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  forall ij, inj_ok P (template_inductive_telescope u1 md id) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_inductive_telescope u1 md id) ij 0 a1 a2 = Some answer ->
  answer = true.

Definition lc_construct_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 i k u1 u2 K1 K2 md cd a1 a2 answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HConstruct i k u1, K1) -> L.view P w2 = (HConstruct i k u2, K2) ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  template_constructor declarations i k = Some (md, cd) ->
  vsplit_args (vnorm K1) = Some a1 -> vsplit_args (vnorm K2) = Some a2 ->
  forall ij, inj_ok P (template_constructor_telescope i u1 md cd) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_constructor_telescope i u1 md cd) ij 0 a1 a2 = Some answer ->
  answer = true.

(** The recursive blocks, then the frames from the block's head value. *)
Definition vblock_walk (n : nat) (Γv : list L.value) (w1 : L.value) (m1 m2 : list (aname * L.value * nat * L.value))
  (i : nat) (K1 K2 : list (vframe L.value)) : option bool :=
  template_and (vblock universes oracle P n Γv m1 m2) (fun _ =>
    match nth_error m1 i with
    | Some (_, ty, _, _) => vframes universes oracle P n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2)
    | None => None
    end).

Definition lc_fix_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 m1 m2 i K1 K2 answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HFix m1 i, K1) -> L.view P w2 = (HFix m2 i, K2) ->
  vblock_walk n Γv w1 m1 m2 i K1 K2 = Some answer -> answer = true.

Definition lc_cofix_walk (n : nat) : Prop :=
  forall Γ Γv T t u w1 w2 m1 m2 i K1 K2 answer, neutral_pair n Γ Γv T t u w1 w2 ->
  L.view P w1 = (HCoFix m1 i, K1) -> L.view P w2 = (HCoFix m2 i, K2) ->
  vblock_walk n Γv w1 m1 m2 i K1 K2 = Some answer -> answer = true.

(** Record η ([vcompare]'s record branch; [template_record_walk_complete]
    on values): the projections along the constructor's telescope, at a
    weak-head normal record type. *)
Definition lc_record_walk (n : nat) : Prop :=
  forall Γ Γv U s t u vU vt vu i u0 K md id cd args p1 p2 answer,
  vctx_ok P Γv Γ -> typing Σ Γ U (tSort s) -> Sort.is_sprop s = false ->
  holds P Γ vU U -> whnfd P vU -> PCUICDeepNormal.whnf Σ Γ U -> L.view P vU = (HInd i u0, K) ->
  holds P Γ vt t -> holds P Γ vu u -> cumulSpec0 typing Σ Γ Conv t u U ->
  template_inductive declarations i = Some (md, id) -> template_eta_record id = true ->
  nth_error id.(Ast.Env.ind_ctors) 0 = Some cd -> vsplit_args K = Some args ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vt = Some p1 ->
  vprojs P #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| vu = Some p2 ->
  forall ij, inj_ok P (template_constructor_telescope i u0 md cd) ij 0 ->
  vtelescope universes oracle P n Γv [] (template_constructor_telescope i u0 md cd)
    ij 0 (args ++ p1) (args ++ p2) = Some answer ->
  answer = true.

Record lc_walks (n : nat) : Prop := {
  lw_level : lc_level_walk n;
  lw_const : lc_const_walk n;
  lw_ind : lc_ind_walk n;
  lw_construct : lc_construct_walk n;
  lw_fix : lc_fix_walk n;
  lw_cofix : lc_cofix_walk n;
  lw_record : lc_record_walk n
}.

(** The completeness facts at one budget. *)
Record vcomplete_at (fuel : nat) : Prop := {
  vc_compare : lc_terms (vcompare universes oracle P fuel);
  vc_types : lc_types (vtypes universes oracle P fuel);
  vc_eqappr : lc_positive (veqappr universes oracle P fuel false);
  vc_eqwhnf : lc_wpositive (veqwhnf universes oracle P fuel false);
  vc_rigid : lc_rigid (vrigid universes oracle P fuel false);
  vc_neutral : lc_neutral (vneutral universes oracle P fuel)
}.

Local Abbreviation LR := (@lv_reduce cf _ Σ declarations oracle P).

(** *** Conversion plumbing *)
Lemma conv_sym {Γ t u T} (c : cumulSpec0 typing Σ Γ Conv t u T) : cumulSpec0 typing Σ Γ Conv u t T.
Proof. exact (cumul_Sym _ _ _ Conv _ _ _ c). Qed.

Lemma conv_left {Γ t u T} (c : cumulSpec0 typing Σ Γ Conv t u T) : typing Σ Γ t T.
Proof. exact (cumul_typing wfΣ _ Conv _ _ _ c).1. Qed.

Lemma conv_right {Γ t u T} (c : cumulSpec0 typing Σ Γ Conv t u T) : typing Σ Γ u T.
Proof. exact (cumul_typing wfΣ _ Conv _ _ _ c).2. Qed.

(** Steps on both sides of a conversion: [t ≡ t1], [u ≡ u1], [t ≡ u] give [t1 ≡ u1]. *)
Lemma conv_between {Γ t t1 u u1 T}
  (ct : cumulSpec0 typing Σ Γ Conv t t1 T) (cu : cumulSpec0 typing Σ Γ Conv u u1 T)
  (c : cumulSpec0 typing Σ Γ Conv t u T) : cumulSpec0 typing Σ Γ Conv t1 u1 T.
Proof. exact (value_trans_chain wfΣ (conv_sym ct) (value_trans_chain wfΣ c cu)). Qed.

Lemma sort_typed {Γ A s} (sorted : typing Σ Γ A (tSort s)) : typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof. eapply type_Sort; [exact (typing_wf_local sorted)|exact (typing_wf_sort wfΣ sorted)]. Qed.

Lemma super_relevant s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

(** *** The head agreement of two plain views

    Two plain views of weak-head normal terms
    convertible at a positive type of a relevant sort have agreeing heads.
    By [positive_head_tags_agree], [template_positive_constructor_agreement]
    (constructors), the inductive type injectivity (inductives), and on
    neutrals [comparison_neutral_injectivity] followed down the spine;
    [declarative_neutral_agree]'s case rule does not descend into the
    scrutinee, which needs the injectivity again at the scrutinee's
    inductive type ([case_scrutinee_positive]; a plain case frame is
    relevant). *)
Definition plain_heads_statement : Prop := forall Γ T s t u t1 u1 w1 w2 m1 m2,
  typing Σ Γ T (tSort s) -> Sort.is_sprop s = false -> declarative_positive_type Σ Γ T ->
  CA.qrel (Σ := Σ) Γ t t1 -> CA.qrel (Σ := Σ) Γ u u1 ->
  PCUICDeepNormal.whnf Σ Γ t1 -> PCUICDeepNormal.whnf Σ Γ u1 ->
  holds P Γ w1 t -> holds P Γ w2 u -> L.whnf m1 P w1 = Some w1 -> L.whnf m2 P w2 = Some w2 ->
  vplain (template_inductive declarations) (L.view P w1) = true -> vplain (template_inductive declarations) (L.view P w2) = true ->
  cumulSpec0 typing Σ Γ Conv t1 u1 T -> vheads_agree (L.view P w1) (L.view P w2).

(** Helper A's [ValueDriverCompleteA2.plain_heads_agree]. *)
Lemma plain_heads_agree : plain_heads_statement.
Proof.
  intros Γ T s t u t1 u1 w1 w2 m1 m2 sorted nonproof positive r1 r2 nt nu h1 h2 wh1 wh2 p1 p2 c.
  exact (A2.plain_heads_agree wfΣ hInj hNorm hComparison translated m1 m2 P Γ t u t1 u1 T s w1 w2
    sorted nonproof positive (conv_left c) (conv_right c) r1 r2 nt nu h1 h2 wh1 wh2 p1 p2 c).
Qed.

Local Abbreviation nodes_ok := (CA.nodes_ok (Σ := Σ) (declarations := declarations) P).

(** Both sides settled (WP-Q Q7: with their stuck quotient nodes replaced). *)
Lemma settle_pair {Γ T s t u w1 w2}
  (f1 : whnfd P w1) (f2 : whnfd P w2) (s1 : settleable w1) (s2 : settleable w2)
  (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
  (m1 : holds P Γ w1 t) (m2 : holds P Γ w2 u) (conv : cumulSpec0 typing Σ Γ Conv t u T)
  (p1 : vplain (template_inductive declarations) (L.view P w1) = true) (p2 : vplain (template_inductive declarations) (L.view P w2) = true)
  (q1 : nodes_ok Γ (L.view P w1)) (q2 : nodes_ok Γ (L.view P w2)) :
  ∥ ∑ t' u' t1 u1, holds P Γ w1 t' × holds P Γ w2 u' × CA.qrel (Σ := Σ) Γ t' t1 × CA.qrel (Σ := Σ) Γ u' u1 ×
     PCUICDeepNormal.whnf Σ Γ t1 × PCUICDeepNormal.whnf Σ Γ u1 × cumulSpec0 typing Σ Γ Conv t1 u1 T ∥.
Proof.
  destruct f1 as [k1 f1], f2 as [k2 f2].
  destruct (settle k1 P Γ t T s w1 (conv_left conv) sorted nonproof m1 f1 p1 q1 s1) as [[t' [t1 [mt' [ct [rt nt]]]]]].
  destruct (settle k2 P Γ u T s w2 (conv_right conv) sorted nonproof m2 f2 p2 q2 s2) as [[u' [u1 [mu' [cu [ru nu]]]]]].
  pose proof (ct1 := value_trans_chain wfΣ ct ((CA.qrel_conv wfΣ rt).1 T (conv_right ct))).
  pose proof (cu1 := value_trans_chain wfΣ cu ((CA.qrel_conv wfΣ ru).1 T (conv_right cu))).
  sq. exists t', u', t1, u1. exact (mt', (mu', (rt, (ru, (nt, (nu, conv_between ct1 cu1 conv)))))).
Qed.

Lemma plain_agree {Γ T s t u w1 w2}
  (f1 : whnfd P w1) (f2 : whnfd P w2) (s1 : settleable w1) (s2 : settleable w2)
  (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
  (positive : declarative_positive_type Σ Γ T)
  (m1 : holds P Γ w1 t) (m2 : holds P Γ w2 u) (conv : cumulSpec0 typing Σ Γ Conv t u T)
  (p1 : vplain (template_inductive declarations) (L.view P w1) = true) (p2 : vplain (template_inductive declarations) (L.view P w2) = true)
  (q1 : nodes_ok Γ (L.view P w1)) (q2 : nodes_ok Γ (L.view P w2)) :
  vheads_agree (L.view P w1) (L.view P w2).
Proof.
  destruct (settle_pair f1 f2 s1 s2 sorted nonproof m1 m2 conv p1 p2 q1 q2) as [[t' [u' [t1 [u1 [mt [mu [rt [ru [nt [nu c]]]]]]]]]]].
  destruct f1 as [k1 f1], f2 as [k2 f2].
  exact (plain_heads_agree Γ T s t' u' t1 u1 w1 w2 k1 k2 sorted nonproof positive rt ru nt nu mt mu f1 f2 p1 p2 c).
Qed.

Lemma vheads_agree_flex hK1 hK2 : vheads_agree hK1 hK2 ->
  (vflex (fst hK1) = None <-> vflex (fst hK2) = None).
Proof.
  destruct hK1 as [h1 K1], hK2 as [h2 K2]. unfold vflex; cbn [fst].
  destruct h1, h2; cbn; try contradiction; intuition discriminate.
Qed.

Lemma vprod_pair_flex hK1 hK2 k : vflex (fst hK1) = Some k -> vprod_pair hK1 hK2 = false.
Proof. destruct hK1 as [[] K1]; unfold vflex; cbn; try discriminate; reflexivity. Qed.

(** WP-Q Q3: the δ-on weak head is rigid: the δ loop ends on a rigid view, the
    quotient step's reduct is reduced again, and the singleton step returns its
    input or a reduct reduced again (D7). *)
Lemma vreduce_singleton_rigid fuel Γv :
  (forall v w hK, vreduce universes oracle P fuel Γv true v = Some (w, hK) ->
    vflex (fst (L.view P w)) = None \/ exists m, L.unfold1 m P w = Some None) /\
  (forall w w' hK', vsingleton universes oracle P fuel Γv true w (L.view P w) = Some (w', hK') ->
    w' = w \/ vflex (fst (L.view P w')) = None \/ exists m, L.unfold1 m P w' = Some None).
Proof.
  induction fuel as [|n [ihr ihs]]; [split; intros ? ? ? H; vrows_in H; discriminate H|].
  split.
  - intros v w hK. vrows. simpl.
    destruct (L.whnf n P v) as [v'|]; [|discriminate].
    assert (stuck : vflex (fst (L.view P v')) = None \/ (exists m, L.unfold1 m P v' = Some None) ->
      match vquot universes oracle P n Γv v' (L.view P v') with
      | Some (Some r) => vreduce universes oracle P n Γv true r
      | Some None => vsingleton universes oracle P n Γv true v' (L.view P v')
      | None => None
      end = Some (w, hK) -> vflex (fst (L.view P w)) = None \/ exists m, L.unfold1 m P w = Some None).
    { intros rig. destruct (vquot universes oracle P n Γv v' (L.view P v')) as [[r|]|]; [exact (ihr r w hK)| |discriminate].
      intros e. destruct (ihs v' w hK e) as [<-|h]; [exact rig|exact h]. }
    destruct (vflex (fst (L.view P v'))) as [k|] eqn:fl; [|exact (stuck (or_introl eq_refl))].
    destruct (L.unfold1 n P v') as [[v''|]|] eqn:unf; [exact (ihr v'' w hK)| |discriminate].
    exact (stuck (or_intror (ex_intro _ n unf))).
  - intros w w' hK'. rewrite vsingleton_S. cbn beta iota zeta.
    destruct (L.view P w) as [h K].
    destruct h as [| | | | | | | | |ci u pars [inv|] pn pred c [|[names b] [|]]];
      try (intros [= <- _]; now left).
    destruct (vinductive P (ci_ind ci)) as [[md id]|]; [|discriminate].
    destruct (Ast.Env.ind_relevance id), (Ast.Env.ind_ctors id) as [|cd [|]], (Ast.Env.ind_kelim id);
      try (intros [= <- _]; now left).
    all: repeat match goal with
      | |- (if ?b then _ else _) = _ -> _ => destruct b
      | |- match ?x with Some _ => _ | None => _ end = _ -> _ => destruct x
      | |- (let '(_, _) := ?x in _) = _ -> _ => destruct x
      end; try discriminate; try (intros [= <- _]; now left).
    all: intros e; right; exact (ihr _ _ _ e).
Qed.

Lemma vreduce_rigid fuel Γv v w hK :
  vreduce universes oracle P fuel Γv true v = Some (w, hK) ->
  vflex (fst (L.view P w)) = None \/ exists m, L.unfold1 m P w = Some None.
Proof. exact (proj1 (vreduce_singleton_rigid fuel Γv) v w hK). Qed.


(** *** WP-Q Q7: the node check ([vqnode]) *)
Lemma vqnode_sound m : forall Γ Γv a ta X, vctx_ok P Γv Γ ->
  vqnode universes oracle P m Γv a = Some true -> holds P Γ a ta -> typing Σ Γ ta X ->
  ∥ CA.node_ok (Σ := Σ) Γ ta ∥.
Proof.
  induction m as [|m IH]; intros Γ Γv a ta X ok e ha tx; [vrows_in e; discriminate e|].
  vrows_in e. simpl in e.
  destruct (vreduce universes oracle P m Γv true a) as [[a' hK_ra]|] eqn:ra; [|discriminate e]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ ra) as e_ra; subst hK_ra.
  pose proof (reduces := V.vs_reduce _ _ _ (V.vsound_all wfΣ hInj hNorm translated oracle P m)).
  destruct (reduces _ _ _ _ _ _ _ _ ok tx ha ra) as [[[ua [hua cua]]] [k fa]].
  pose proof (rig := vreduce_rigid _ _ _ _ _ ra).
  rw (vnode_head_ind P Γ _ (proj1 ok)) (vplain_ind P Γ _ (proj1 ok)) (vquot_node_ind P Γ _ (proj1 ok)) in e.
  destruct (vnode_head (template_constant_body declarations) (fst (L.view P a')) &&
    vplain (template_inductive declarations) (L.view P a')) eqn:hp; [|discriminate e].
  apply andb_true_iff in hp as [hn pa].
  assert (nodes : CA.nodes_ok (Σ := Σ) (declarations := declarations) P Γ (L.view P a')).
  { intros b tb Y sb hb tb'. assert (sbe : vquot_node (template_constant_body declarations) (L.view P a') = Some b) by exact sb. rw sbe in e. exact (IH Γ Γv b tb Y ok e hb tb'). }
  destruct (CA.settle_view (cf := cf) (Σ := Σ) wfΣ hInj (declarations := declarations) translated k P Γ ua X a'
    (conv_right cua) hua fa pa nodes rig) as [[u [u1 [hu [cu [r [nf V]]]]]]].
  destruct (A2.view_node_whne wfΣ translated P Γ u u1 _ _ _ V pa hn r nf) as [w nm].
  pose proof (c1 := value_trans_chain wfΣ cua (value_trans_chain wfΣ cu ((CA.qrel_conv wfΣ r).1 X (conv_right cu)))).
  sq. exists u1, X. exact (c1, (w, nm)).
Qed.

Lemma vqok_nodes {Γ Γv n hK} : vctx_ok P Γv Γ ->
  vqok P (vqnode universes oracle P n Γv) hK = Some true ->
  CA.nodes_ok (Σ := Σ) (declarations := declarations) P Γ hK.
Proof.
  intros ok e a ta X sa ha tx.
  assert (sa' : vquot_node (template_constant_body declarations) hK = Some a) by exact sa.
  unfold vqok in e. rw (vquot_node_ind P Γ _ (proj1 ok)) sa' in e.
  exact (vqnode_sound n Γ Γv a ta X ok e ha tx).
Qed.

Lemma nodes_none {Γ hK} : vquot_node (template_constant_body declarations) hK = None ->
  CA.nodes_ok (Σ := Σ) (declarations := declarations) P Γ hK.
Proof.
  intros e a ta X sa. assert (sa' : vquot_node (template_constant_body declarations) hK = Some a) by exact sa.
  rw e in sa'. discriminate sa'.
Qed.

(** A rejection issued by [vreject] (WP-Q Q7: plain views whose stuck
    quotient nodes pass the node check). *)
Lemma vreject_false Γ Γv v1 v2 r n : vctx_ok P Γv Γ ->
  vreject P (vqnode universes oracle P n Γv) (L.view P v1) (L.view P v2) r = Some false ->
  r = Some false /\ vplain (template_inductive declarations) (L.view P v1) = true /\
  vplain (template_inductive declarations) (L.view P v2) = true /\
  nodes_ok Γ (L.view P v1) /\ nodes_ok Γ (L.view P v2).
Proof.
  intro ok. unfold vreject. rw (vplain_ind P Γ (L.view P v1) (proj1 ok)) (vplain_ind P Γ (L.view P v2) (proj1 ok)).
  destruct r as [[]|]; try discriminate. intro e.
  destruct (vplain (template_inductive declarations) (L.view P v1)), (vplain (template_inductive declarations) (L.view P v2)); try discriminate.
  destruct (vqok P (vqnode universes oracle P n Γv) (L.view P v1)) as [[]|] eqn:q1,
    (vqok P (vqnode universes oracle P n Γv) (L.view P v2)) as [[]|] eqn:q2; try discriminate.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact (vqok_nodes ok q1)|exact (vqok_nodes ok q2)]]]].
Qed.

(** *** [veqwhnf]: the lazy δ loop *)
Theorem lc_eqwhnf_step n :
  LR n ->
  lc_wpositive (veqwhnf universes oracle P n false) ->
  lc_rigid (vrigid universes oracle P n false) ->
  lc_neutral (vneutral universes oracle P n) ->
  lc_wpositive (veqwhnf universes oracle P (S n) false).
Proof.
  intros reduces eqwhnfs rigids neutrals Γ Γv T s t u w1 w2 answer ok f1 f2 sorted nonproof positive
    m1 m2 conv computed.
  vrows_in computed; simpl in computed.
  set (lres := match L.unfold1 n P w1 with
      | Some (Some w1') => Some (Some (match vreduce universes oracle P n Γv false w1' with
                    | Some (w1'', hK1'') => veqwhnf universes oracle P n false Γv w1'' w2 hK1'' (L.view P w2)
                    | None => None end))
      | Some None => Some None
      | None => None end) in *.
  set (rres := match L.unfold1 n P w2 with
      | Some (Some w2') => Some (Some (match vreduce universes oracle P n Γv false w2' with
                    | Some (w2'', hK2'') => veqwhnf universes oracle P n false Γv w1 w2'' (L.view P w1) hK2''
                    | None => None end))
      | Some None => Some None
      | None => None end) in *.
  assert (left_ok : forall r, lres = Some (Some r) -> r = Some answer -> answer = true).
  { intros r e ->. subst lres.
    destruct (L.unfold1 n P w1) as [[w1'|]|] eqn:unf; try discriminate.
    destruct (vreduce universes oracle P n Γv false w1') as [[w1'' hK'']|] eqn:red;
      injection e as c; [|discriminate].
    pose proof (vreduce_view _ _ _ _ _ _ _ _ _ red) as e''; subst hK''.
    destruct (unfold1_conv wfΣ hInj translated n P (conv_left conv) m1 unf) as [[t1 [mt1 ct1]]].
    destruct (reduces _ _ _ _ _ _ _ _ ok (conv_right ct1) mt1 red) as [[[t2 [mt2 ct2]]] fx].
    exact (eqwhnfs _ _ _ _ _ _ _ _ _ ok fx f2 sorted nonproof positive mt2 m2
      (conv_between (value_trans_chain wfΣ ct1 ct2) (cumul_Refl _ _ _ _ _ _ (conv_right conv)) conv) c). }
  assert (right_ok : forall r, rres = Some (Some r) -> r = Some answer -> answer = true).
  { intros r e ->. subst rres.
    destruct (L.unfold1 n P w2) as [[w2'|]|] eqn:unf; try discriminate.
    destruct (vreduce universes oracle P n Γv false w2') as [[w2'' hK'']|] eqn:red;
      injection e as c; [|discriminate].
    pose proof (vreduce_view _ _ _ _ _ _ _ _ _ red) as e''; subst hK''.
    destruct (unfold1_conv wfΣ hInj translated n P (conv_right conv) m2 unf) as [[u1 [mu1 cu1]]].
    destruct (reduces _ _ _ _ _ _ _ _ ok (conv_right cu1) mu1 red) as [[[u2 [mu2 cu2]]] fx].
    exact (eqwhnfs _ _ _ _ _ _ _ _ _ ok f1 fx sorted nonproof positive m1 mu2
      (conv_between (cumul_Refl _ _ _ _ _ _ (conv_left conv)) (value_trans_chain wfΣ cu1 cu2) conv) c). }
  assert (left_rigid : lres = Some None -> settleable w1).
  { subst lres. destruct (L.unfold1 n P w1) as [[w1'|]|] eqn:unf; try discriminate.
    intros _. right. now exists n. }
  assert (right_rigid : rres = Some None -> settleable w2).
  { subst rres. destruct (L.unfold1 n P w2) as [[w2'|]|] eqn:unf; try discriminate.
    intros _. right. now exists n. }
  (* a flex side rigid against a non-flex side: the views do not agree *)
  assert (reject : forall r, settleable w1 -> settleable w2 ->
      (vflex (fst (L.view P w1)) = None <-> vflex (fst (L.view P w2)) = None -> False) ->
      vreject P (vqnode universes oracle P n Γv) (L.view P w1) (L.view P w2) (Some false) = Some r -> r = true).
  { intros r s1 s2 differ rej. destruct r; [reflexivity|]. destruct (vreject_false Γ Γv _ _ _ _ ok rej) as [_ [p1 [p2 [q1 q2]]]].
    exfalso. apply differ. apply vheads_agree_flex.
    exact (plain_agree f1 f2 s1 s2 sorted nonproof positive m1 m2 conv p1 p2 q1 q2). }
  destruct (vflex (fst (L.view P w1))) as [k1|] eqn:fl1;
  destruct (vflex (fst (L.view P w2))) as [k2|] eqn:fl2.
  - (* two flex heads *)
    assert (unfold_one :
      match (if oracle k1 k2 then lres else rres) with
      | Some (Some r) => r
      | Some None => match (if oracle k1 k2 then rres else lres) with
        | Some (Some r) => r
        | Some None => vneutral universes oracle P n Γv w1 w2 (L.view P w1) (L.view P w2)
        | None => None
        end
      | None => None
      end = Some answer -> answer = true).
    { intro c. destruct (oracle k1 k2).
      - destruct lres as [[r|]|] eqn:el; [exact (left_ok r eq_refl c)| |discriminate].
        destruct rres as [[r'|]|] eqn:er; [exact (right_ok r' eq_refl c)| |discriminate].
        exact (neutrals _ _ _ _ _ _ _ _ _ ok f1 f2 (left_rigid eq_refl) (right_rigid eq_refl)
          (vprod_pair_flex _ _ _ fl1) sorted nonproof positive m1 m2 conv c).
      - destruct rres as [[r|]|] eqn:er; [exact (right_ok r eq_refl c)| |discriminate].
        destruct lres as [[r'|]|] eqn:el; [exact (left_ok r' eq_refl c)| |discriminate].
        exact (neutrals _ _ _ _ _ _ _ _ _ ok f1 f2 (left_rigid eq_refl) (right_rigid eq_refl)
          (vprod_pair_flex _ _ _ fl1) sorted nonproof positive m1 m2 conv c). }
    destruct (vkey_same P w1 w2 k1 k2).
    + destruct (vneutral universes oracle P n Γv w1 w2 (L.view P w1) (L.view P w2)) as [[]|] eqn:nt.
      * injection computed as <-. reflexivity.
      * exact (unfold_one computed).
      * exact (unfold_one computed).
    + exact (unfold_one computed).
  - (* flex against rigid *)
    destruct lres as [[r|]|] eqn:el; [exact (left_ok r eq_refl computed)| |discriminate].
    refine (reject answer (left_rigid eq_refl) (or_introl fl2) _ computed).
    intros [_ h]. discriminate (h eq_refl).
  - destruct rres as [[r|]|] eqn:er; [exact (right_ok r eq_refl computed)| |discriminate].
    refine (reject answer (or_introl fl1) (right_rigid eq_refl) _ computed).
    intros [h _]. discriminate (h eq_refl).
  - exact (rigids _ _ _ _ _ _ _ _ _ ok f1 f2 (or_introl fl1) (or_introl fl2)
      sorted nonproof positive m1 m2 conv computed).
Qed.

(** *** [vcompare]: η, record η, else [veqappr] at a positive type *)
(** A plain view of a weak-head normal type that is neither a frameless
    product nor a record inductive: the type is positive
    ([template_nonproduct_type_shape]). *)
Lemma type_positive {Γ U U1 s h K hv}
  (sorted : typing Σ Γ U1 (tSort s)) (nonproof : Sort.is_sprop s = false)
  (rel : CA.qrel (Σ := Σ) Γ U U1)
  (normal : PCUICDeepNormal.whnf Σ Γ U1) (vo : @L.view_of cf _ Σ declarations P Γ U h K hv)
  (plain : forallb (vplain_frame (template_inductive declarations)) K = true)
  (not_prod : forall na dom cod, h = HProd na dom cod -> K <> [])
  (not_record : forall i u, h = HInd i u -> exists md id,
     template_inductive declarations i = Some (md, id) /\ template_eta_record id = false) :
  ∥ declarative_positive_type Σ Γ U1 ∥.
Proof.
  pose proof (cert := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normal _ sorted).
  assert (not_product : match trans U1 with Ast.tProd _ _ _ => False | _ => True end).
  { destruct (trans U1) eqn:shape; try exact I.
    destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[-> _] _]]]]].
    rw (CA.qrel_inv_free rel eq_refl) in vo.
    destruct (view_of_not_spine P vo plain (fun x => x)) as [[[[x [B [hh [_ [eK ex]]]]]|[i [u [args [vs [_ [_ [_ e]]]]]]]]|
      [i [k [u [args [vs [_ [_ [_ e]]]]]]]]]|[? [? e]]]; try discriminate e.
    subst x. inversion hh; subst. exact (not_prod _ _ _ eq_refl eq_refl). }
  destruct (template_nonproduct_type_shape wfΣ hInj hNorm hComparison sorted nonproof cert not_product)
    as [positive|[[ind [inst [params [md [id [cd [-> [declared record]]]]]]]]]]; [exact positive|].
  exfalso. rw (CA.qrel_inv_free rel eq_refl) in vo.
  destruct (view_of_not_spine P vo plain (fun x => x)) as [[[[x [B [hh [_ [eK ex]]]]]|[i [u [args [vs [eh [_ [_ e]]]]]]]]|
    [i [k [u [args [vs [_ [_ [_ e]]]]]]]]]|[? [? e]]]; try discriminate e.
  - subst x. inversion hh.
  - injection e as <- <- <-.
    destruct (not_record _ _ eh) as [md' [id' [found nonrecord]]].
    destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated (proj1 declared)) as [[rmd [rid [[_ body] lookup]]]|pending]; [|StagedAgree.agree_pending_contra pending].
    rw lookup in found. injection found as <- <-.
    rw (template_translated_eta_record _ _ _ _ _ _ body) record in nonrecord. discriminate nonrecord.
Qed.

Theorem lc_compare_step n :
  LR n ->
  lc_terms (vcompare universes oracle P n) ->
  lc_positive (veqappr universes oracle P n false) ->
  lc_terms (vcompare universes oracle P (S n)).
Proof.
  intros reduces compares eqapprs Γ Γv A s r t u vA vt vu answer ok sorted relevance mA mt mu conv computed.
  vrows_in computed; simpl in computed.
  destruct (L.fast P vt vu); [injection computed as <-; reflexivity|].
  destruct (Sort.is_sprop r) eqn:irrelevant; [injection computed as <-; reflexivity|].
  assert (nonproof : Sort.is_sprop s = false) by congruence.
  destruct (vreduce universes oracle P n Γv true vA) as [[vA' hK_redA]|] eqn:redA; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ redA) as e_redA; subst hK_redA.
  rw (vplain_ind P Γ (L.view P vA') (proj1 ok)) in computed.
  destruct (vplain (template_inductive declarations) (L.view P vA')) eqn:pA; cbn [negb] in computed; [|discriminate].
  destruct (vqok P (vqnode universes oracle P n Γv) (L.view P vA')) as [[]|] eqn:qA; cbn [negb] in computed;
    try discriminate computed.
  destruct (reduces _ _ _ _ _ _ _ _ ok sorted mA redA) as [[[U [mU convA]]] [k fA]].
  pose proof (rig := vreduce_rigid _ _ _ _ _ redA).
  destruct (CA.settle_view (cf := cf) (Σ := Σ) wfΣ hInj (declarations := declarations) translated k P Γ U (tSort s) vA'
    (conv_right convA) mU fA pA (vqok_nodes ok qA) rig) as [[U' [U1 [mU' [cU [rU [nU VU]]]]]]].
  pose proof (convAU := value_trans_chain wfΣ convA
    (value_trans_chain wfΣ cU ((CA.qrel_conv wfΣ rU).1 _ (conv_right cU)))).
  pose proof (sortedU := conv_right convAU).
  pose proof (leftU := typing_conv_type wfΣ (conv_left conv) convAU).
  pose proof (rightU := typing_conv_type wfΣ (conv_right conv) convAU).
  pose proof (convU := conv_retarget (wfΣ := wfΣ) conv leftU).
  pose proof (fixA := ex_intro (fun m => L.whnf m P vA' = Some vA') k fA).
  destruct (L.view P vA') as [h K] eqn:viewA. cbn [fst snd] in VU.
  assert (plainK : forallb (vplain_frame (template_inductive declarations)) K = true).
  { unfold vplain in pA. cbn [fst snd] in pA. now apply andb_true_iff in pA as [_ pK]. }
  assert (fallback : (forall na dom cod, h = HProd na dom cod -> K <> []) ->
    (forall i u, h = HInd i u -> exists md id,
       template_inductive declarations i = Some (md, id) /\ template_eta_record id = false) ->
    veqappr universes oracle P n false Γv vt vu = Some answer -> answer = true).
  { intros np nr c. destruct (type_positive sortedU nonproof rU nU VU plainK np nr) as [positive].
    exact (eqapprs _ _ _ _ _ _ _ _ answer ok sortedU nonproof positive mt mu convU c). }
  (* WP-U7f3b D6: two bare levels; distinct ones are rejected at a positive type only *)
  destruct (vleaf P n vA' (h, K) vt vu) as [res|] eqn:leaf.
  { unfold vleaf in leaf.
    destruct (vbare P n vt) as [l|] eqn:b1; [|discriminate leaf].
    destruct (vbare P n vu) as [l'|] eqn:b2; [|discriminate leaf].
    injection leaf as <-.
    destruct (Nat.eqb l l') eqn:e; [injection computed as <-; reflexivity|].
    destruct answer; [reflexivity|exfalso].
    assert (positive : ∥ declarative_positive_type Σ Γ U1 ∥).
    { unfold vd6 in computed. apply (type_positive sortedU nonproof rU nU VU plainK).
      - intros na dom cod -> _. discriminate computed.
      - intros i ui ->. rw (vdecl_ind_eq P Γ vA' _ _ K (proj1 ok) viewA) in computed.
        destruct (template_inductive declarations i) as [[md id]|]; [|discriminate computed].
        exists md, id. split; [reflexivity|]. destruct (template_eta_record id); [discriminate computed|reflexivity]. }
    destruct positive as [positive].
    unfold vbare in b1, b2.
    destruct (L.whnf n P vt) as [w1|] eqn:wh1; [|discriminate b1].
    destruct (L.view P w1) as [h1 K1] eqn:vw1. destruct h1; try discriminate b1. destruct K1; try discriminate b1.
    destruct (L.unfold1 n P w1) as [[]|] eqn:un1; try discriminate b1. injection b1 as ->.
    destruct (L.whnf n P vu) as [w2|] eqn:wh2; [|discriminate b2].
    destruct (L.view P w2) as [h2 K2] eqn:vw2. destruct h2; try discriminate b2. destruct K2; try discriminate b2.
    destruct (L.unfold1 n P w2) as [[]|] eqn:un2; try discriminate b2. injection b2 as ->.
    pose proof (fx1 := L.whnf_idem P Γ t n vt w1 mt wh1).
    pose proof (fx2 := L.whnf_idem P Γ u n vu w2 mu wh2).
    destruct (whnf_conv wfΣ hInj translated n P (conv_left convU) mt wh1) as [[t1 [mt1 ct1]]].
    destruct (whnf_conv wfΣ hInj translated n P (conv_right convU) mu wh2) as [[u1 [mu1 cu1]]].
    pose proof (agree := plain_agree (ex_intro _ n fx1) (ex_intro _ n fx2)
      (or_intror (ex_intro _ n un1)) (or_intror (ex_intro _ n un2)) sortedU nonproof positive mt1 mu1
      (conv_between ct1 cu1 convU) ltac:(rw vw1; reflexivity) ltac:(rw vw2; reflexivity)
      ltac:(apply nodes_none; rw vw1; reflexivity) ltac:(apply nodes_none; rw vw2; reflexivity)).
    rw vw1 vw2 in agree. cbn in agree. subst. rw Nat.eqb_refl in e. discriminate e. }
  destruct h.
  all: try solve [refine (fallback _ _ computed); intros; discriminate].
  - (* product *)
    destruct K as [|F K].
    2:{ refine (fallback _ _ computed); [intros; discriminate|intros; discriminate]. }
    destruct (vprod_view wfΣ hInj translated P mU' fixA viewA) as [sa [sb [A0 [B0 [eU [mdom mcod]]]]]].
    subst U'. pose proof (eU1 := CA.qrel_inv_free_l rU eq_refl). subst U1.
    pose proof (depth := proj1 (proj2 ok)). rw depth in computed.
    destruct (L.apply n P vt [L.fresh P #|Γ|]) as [w1|] eqn:ap1; [|discriminate].
    destruct (L.apply n P vu [L.fresh P #|Γ|]) as [w2|] eqn:ap2; [|discriminate].
    destruct (L.apply n P cod [L.fresh P #|Γ|]) as [c|] eqn:apc; [|discriminate].
    destruct (eta_apply wfΣ hInj translated n P sortedU leftU mt ap1) as [[e1 [me1 conv1]]].
    destruct (eta_apply wfΣ hInj translated n P sortedU rightU mu ap2) as [[e2 [me2 conv2]]].
    pose proof (codom := (inversion_tProd (wfΣ := wfΣ) sortedU).2).
    pose proof (wfc := typing_wf_local codom).
    destruct (closure_fresh1 wfΣ hInj translated n P mcod wfc codom apc) as [[B1 [mB1 convB]]].
    destruct (eta_fun_conversion_inverse (sq wfΣ) (sq sortedU) (sq leftU) (sq rightU) (sq convU)) as [bodies].
    pose proof (between := conv_between conv1 conv2 bodies).
    pose proof (e1B1 := typing_conv_type wfΣ (conv_left between) convB).
    exact (compares _ _ _ _ _ _ _ _ _ _ answer (vctx_ok_push wfΣ hInj translated P ok mdom wfc) (conv_right convB)
      (eq_trans (eq_trans irrelevant (eq_sym nonproof)) (template_product_relevance wfΣ hInj sortedU))
      mB1 me1 me2 (conv_retarget (wfΣ := wfΣ) between e1B1) computed).
  - (* inductive *)
    rw (vdecl_ind_eq P Γ vA' _ _ K (proj1 ok) viewA) in computed.
    destruct (template_inductive declarations i) as [[md id]|] eqn:found; [|discriminate].
    destruct (template_eta_record id) eqn:record.
    2:{ refine (fallback _ _ computed); [intros; discriminate|].
        intros i' u' e. injection e as <- <-. now exists md, id. }
    (* WP-U7f3b D1: at an η-record type no rejection is issued ([vno_reject]) *)
    destruct (veqappr universes oracle P n true Γv vt vu) as [[]|]; cbn [vno_reject] in computed;
      try discriminate computed.
    injection computed as <-. reflexivity.
Qed.

(** *** [vneutral]: the head dispatch *)
(** Universe instances related by conversion compare ([normal_universe_eqb_spec]). *)
Lemma instance_compare_complete {u u'} :
  cmp_universe_instance (compare_universe Σ Conv) u u' -> forallb2 (normal_universe_eqb Σ) u u' = true.
Proof.
  unfold cmp_universe_instance. induction 1 as [|a b l l' ab rest ih]; [reflexivity|].
  cbn. rw ih andb_true_r. now apply normal_universe_eqb_spec.
Qed.

Theorem lc_neutral_step n :
  lc_walks n -> lc_neutral (vneutral universes oracle P (S n)).
Proof.
  intros walks Γ Γv T s t u w0 w2 answer ok f1 f2 sl sr np sorted nonproof positive m1 m2 conv computed.
  vrows_in computed; simpl in computed.
  (* ARCH-S: [w0] is a weak head, at this step's fuel too *)
  pose proof (again := L.is_whnf_whnf n P w0 (whnfd_is_whnf P m1 f1)).
  pose proof f1 as [k fixed].
  destruct answer; [reflexivity|exfalso].
  apply (vreject_false Γ Γv _ _ _ _ ok) in computed as [inner [p1 [p2 [q1 q2]]]].
  destruct (settle_pair f1 f2 sl sr sorted nonproof m1 m2 conv p1 p2 q1 q2)
    as [[t' [u' [t1 [u1 [mt [mu [rt [ru [nt [nu c]]]]]]]]]]].
  pose proof (agree := plain_agree f1 f2 sl sr sorted nonproof positive m1 m2 conv p1 p2 q1 q2).
  pose proof (ctu := conv_between (conv_sym ((CA.qrel_conv wfΣ rt).2 T (conv_left c)))
    (conv_sym ((CA.qrel_conv wfΣ ru).2 T (conv_right c))) c).
  pose proof (pair := (ok, ((s; (sorted, nonproof)), (positive, (mt, (mu, ((t1; (rt, nt)), ((u1; (ru, nu)),
      (again, (f2, (p1, (p2, ctu)))))))))))
    : neutral_pair n Γ Γv T t' u' w0 w2).
  destruct (L.view P w0) as [h1 K1] eqn:view1, (L.view P w2) as [h2 K2] eqn:view2.
  destruct h1, h2; cbn [vheads_agree] in agree; try contradiction agree.
  - (* sorts *)
    destruct agree as [-> ->]. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner.
    rw (V.A.vsort_view wfΣ hInj translated P mt f1 view1) in ctu.
    rw (V.A.vsort_view wfΣ hInj translated P mu f2 view2) in ctu.
    rw -normal_sort_eqb_prepared in inner.
    rw (sort_conversion_universe_agreement (sq wfΣ) (sq hInj) (sq (conv_left ctu)) (sq (conv_right ctu)) (sq ctu)) in inner.
    discriminate inner.
  - (* products: not [vneutral]'s *)
    destruct agree as [-> ->]. discriminate np.
  - (* inductives *)
    destruct agree as [<- inst]. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner.
    rw ReflectEq.eqb_refl if_true_true (instance_compare_complete inst) in inner. cbn [template_and] in inner.
    pose proof (tl := L.tele_ind P Γ w0 _ _ K1 (proj1 ok) view1). rw tl in inner.
    destruct (template_inductive declarations i) as [[md id]|] eqn:found; [|discriminate].
    cbn [option_map] in tl, inner.
    destruct (vsplit_args (vnorm K1)) as [a1|] eqn:s1; [|discriminate].
    destruct (vsplit_args (vnorm K2)) as [a2|] eqn:s2; [|discriminate].
    discriminate (lw_ind _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 inst found s1 s2 _
      (dinject_ok P _ _ tl) inner).
  - (* constructors *)
    destruct agree as [<- [<- inst]]. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner.
    rw ReflectEq.eqb_refl Nat.eqb_refl (instance_compare_complete inst) in inner. cbn [template_and andb] in inner.
    rw if_true_true in inner. cbn [template_and] in inner.
    pose proof (tl := L.tele_ctor P Γ w0 _ _ _ K1 (proj1 ok) view1). rw tl in inner.
    destruct (template_constructor declarations i k0) as [[md cd]|] eqn:found; [|discriminate].
    cbn [option_map] in tl, inner.
    destruct (vsplit_args (vnorm K1)) as [a1|] eqn:s1; [|discriminate].
    destruct (vsplit_args (vnorm K2)) as [a2|] eqn:s2; [|discriminate].
    discriminate (lw_construct _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 inst found s1 s2 _
      (dinject_ok P _ _ tl) inner).
  - (* levels *)
    subst l0. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner. rw Nat.eqb_refl in inner.
    destruct (level_type Γv l) as [ty|] eqn:lt; [|discriminate].
    discriminate (lw_level _ walks _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 lt inner).
  - (* constants *)
    destruct agree as [<- inst]. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner.
    rw ReflectEq.eqb_refl if_true_true (instance_compare_complete inst) in inner. cbn [template_and] in inner.
    destruct (L.decl_of_eq P Γ w0 _ K1 c0 (proj1 ok) view1 eq_refl) as [r ed]. rw ed in inner.
    destruct (template_lookup declarations c0) as [[cb|]|] eqn:found; try discriminate.
    cbn [option_map] in inner.
    destruct (L.dinject P (DConstTy w0) 0 #|Γv| []) as [ty|] eqn:ity; [|discriminate].
    rw (L.dinject_const P Γ w0 c0 _ K1 cb #|Γv| [] (proj1 ok) view1 found) in ity.
    discriminate (lw_const _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 inst found ity inner).
  - (* fixpoints *)
    subst idx0. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner. rw Nat.eqb_refl in inner.
    change (vblock_walk n Γv w0 mfix mfix0 idx K1 K2 = Some false) in inner.
    discriminate (lw_fix _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 inner).
  - (* cofixpoints *)
    subst idx0. cbn -[normal_sort_eqb normal_universe_eqb template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject vsame] in inner. rw Nat.eqb_refl in inner.
    change (vblock_walk n Γv w0 mfix mfix0 idx K1 K2 = Some false) in inner.
    discriminate (lw_cofix _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 inner).
Qed.

(** *** [vrigid]: sorts and products *)
Theorem lc_rigid_step n :
  lc_types (vtypes universes oracle P n) ->
  lc_neutral (vneutral universes oracle P n) ->
  lc_rigid (vrigid universes oracle P (S n) false).
Proof.
  intros types neutrals Γ Γv T s0 t u w1 w2 answer ok f1 f2 sl sr sorted nonproof positive m1 m2 conv computed.
  vrows_in computed; simpl in computed.
  assert (fallback : vprod_pair (L.view P w1) (L.view P w2) = false ->
    vneutral universes oracle P n Γv w1 w2 (L.view P w1) (L.view P w2) = Some answer -> answer = true).
  { intros np c. exact (neutrals _ _ _ _ _ _ _ _ _ ok f1 f2 sl sr np sorted nonproof positive m1 m2 conv c). }
  destruct (L.view P w1) as [h1 K1] eqn:view1, (L.view P w2) as [h2 K2] eqn:view2.
  destruct h1; try exact (fallback eq_refl computed); destruct K1; try exact (fallback eq_refl computed);
  destruct h2; try exact (fallback eq_refl computed); destruct K2; try exact (fallback eq_refl computed).
  - (* sorts *)
    rw (V.A.vsort_view wfΣ hInj translated P m1 f1 view1) in conv.
    rw (V.A.vsort_view wfΣ hInj translated P m2 f2 view2) in conv.
    cbn [template_sort_compare template_constraint_universes] in computed. injection computed as <-.
    exact (sort_conversion_universe_agreement (sq wfΣ) (sq hInj) (sq (conv_left conv)) (sq (conv_right conv)) (sq conv)).
  - (* products *)
    destruct (vprod_view wfΣ hInj translated P m1 f1 view1) as [sa [sb [A [B [-> [mA mB]]]]]].
    destruct (vprod_view wfΣ hInj translated P m2 f2 view2) as [sc [sd [C [D [-> [mC mD]]]]]].
    pose proof (left := conv_left conv). pose proof (right := conv_right conv).
    destruct (proj1 (template_products_conversion_iff wfΣ hInj hNorm left right) (sq conv))
      as [names [[domains] [codoms]]].
    pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
    pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
    pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
    pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
    pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj (conv_right domains) domain_right).
    change (na.(binder_relevance) = na0.(binder_relevance)) in names.
    rw names ReflectEq.eqb_refl in computed.
    destruct (vtypes universes oracle P n Γv dom dom0) as [[]|] eqn:checked_domain;
      cbn [template_and] in computed; try discriminate.
    2:{ injection computed as <-. exact (types _ _ _ _ _ _ _ _ ok domain_left mA mC domains checked_domain). }
    pose proof (depth := proj1 (proj2 ok)). rw depth in computed.
    destruct (L.apply n P cod [L.fresh P #|Γ|]) as [c1|] eqn:ap1; [|discriminate].
    destruct (L.apply n P cod0 [L.fresh P #|Γ|]) as [c2|] eqn:ap2; [|discriminate].
    pose proof (wfl := typing_wf_local inv_left.2).
    destruct (closure_fresh1 wfΣ hInj translated n P mB wfl inv_left.2 ap1) as [[B' [mB' cB]]].
    pose proof (wfr := typing_wf_local inv_right.2).
    destruct (closure_fresh1 wfΣ hInj translated n P mD wfr inv_right.2 ap2) as [[D' [mD0 cD0]]].
    assert (cc : PCUICContextConversionTyp.conv_ctx Σ (Γ ,, vass na sa A) (Γ ,, vass na0 sc C)).
    { exact (reconstruction_context_assumption wfΣ
        (PCUICContextConversionTyp.cumul_ctx_pb_refl (typing_wf_local left)) names domain_sorts domains). }
    pose proof (cD := PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfl cD0).
    pose proof (mD' := L.holds_conv_ctx env P _ _ c2 D' mD0
      (L.ctx_ok_push P Γ na sa A (proj1 ok)) wfl cc).
    pose proof (cD' := conv_retarget (wfΣ := wfΣ) cD (conv_right codoms)).
    exact (types _ _ _ _ _ _ _ _ (vctx_ok_push wfΣ hInj translated P ok mA wfl) (conv_right cB) mB' mD'
      (conv_between cB cD' codoms) computed).
Qed.

(** *** [vtypes] and [veqappr] *)
Theorem lc_types_step n :
  lc_positive (veqappr universes oracle P n false) ->
  lc_types (vtypes universes oracle P (S n)).
Proof.
  intros eqapprs Γ Γv A B s vA vB answer ok sorted mA mB conv computed.
  vrows_in computed; simpl in computed.
  destruct (L.fast P vA vB); [injection computed as <-; reflexivity|].
  exact (eqapprs Γ Γv (tSort s) (Sort.super s) A B vA vB answer ok (sort_typed sorted) (super_relevant s)
    (dpt_sort Σ Γ s) mA mB conv computed).
Qed.

Theorem lc_eqappr_step n :
  LR n -> lc_wpositive (veqwhnf universes oracle P n false) ->
  lc_positive (veqappr universes oracle P (S n) false).
Proof.
  intros reduces eqwhnfs Γ Γv T s t u v1 v2 answer ok sorted nonproof positive m1 m2 conv computed.
  vrows_in computed; simpl in computed.
  destruct (vreduce universes oracle P n Γv false v1) as [[w1 hK_r1]|] eqn:r1; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ r1) as e_r1; subst hK_r1.
  destruct (vreduce universes oracle P n Γv false v2) as [[w2 hK_r2]|] eqn:r2; [|discriminate]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ r2) as e_r2; subst hK_r2.
  destruct (reduces _ _ _ _ _ _ _ _ ok (conv_left conv) m1 r1) as [[[t1 [mt1 ct1]]] f1].
  destruct (reduces _ _ _ _ _ _ _ _ ok (conv_right conv) m2 r2) as [[[u1 [mu1 cu1]]] f2].
  exact (eqwhnfs _ _ _ _ _ _ _ _ _ ok f1 f2 sorted nonproof positive mt1 mu1 (conv_between ct1 cu1 conv) computed).
Qed.

(** ** The assembly

    SECTION HYPOTHESIS (to be discharged): an invariant [walks] of the
    frame, argument, telescope, block and case-frame walks (for instance
    their generic completeness facts at one budget), true at budget 0
    (every walk answers [None]), preserved by one step of the block from
    the soundness and completeness facts below, and implying the walks at
    their entry points ([lc_walks]). *)
Record walks_invariant (walks : nat -> Prop) : Prop := {
  wi_zero : walks 0;
  wi_step : forall n, @V.vsound_at cf _ Σ declarations oracle P n -> vcomplete_at n -> walks n -> walks (S n);
  wi_entry : forall n, walks n -> lc_walks n
}.

Variable walks : nat -> Prop.
Hypothesis walks_ok : walks_invariant walks.

Theorem vcomplete_all fuel : vcomplete_at fuel /\ walks fuel.
Proof.
  induction fuel as [|n [[compares types eqapprs eqwhnfs rigids neutrals] w]].
  - split; [|exact (wi_zero _ walks_ok)].
    constructor; hnf; intros; match reverse goal with H : _ = Some _ |- _ => vrows_in H; cbn in H; discriminate H end.
  - pose proof (sound := V.vsound_all wfΣ hInj hNorm translated oracle P n).
    pose proof (complete := {| vc_compare := compares; vc_types := types; vc_eqappr := eqapprs;
      vc_eqwhnf := eqwhnfs; vc_rigid := rigids; vc_neutral := neutrals |} : vcomplete_at n).
    pose proof (entries := wi_entry _ walks_ok n w).
    pose proof (reduces := V.vs_reduce _ _ _ sound).
    split; [|exact (wi_step _ walks_ok n sound complete w)].
    constructor.
    + exact (lc_compare_step n reduces compares eqapprs).
    + exact (lc_types_step n eqapprs).
    + exact (lc_eqappr_step n reduces eqwhnfs).
    + exact (lc_eqwhnf_step n reduces eqwhnfs rigids neutrals).
    + exact (lc_rigid_step n types neutrals).
    + exact (lc_neutral_step n entries).
Qed.
End Complete.
End ValueDriverCompleteB.
