(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part E): two case heads in the neutral comparison

    The value-level copy of [template_compare_neutral]'s [tCase] branch
    with stored indices ([vcase_step]), proved as its term-level soundness
    [TemplateConversionAgreements.TemplateConversionCasePositive.template_neutral_cases_accepts]: the
    instances, the parameters and indices along the telescope, the
    scrutinees at the left node, the return clauses under the predicate
    context, each branch at its type ([template_case_branches_at_accepts]),
    then [case_frame_conversion]; the frames on top as part B's recursive
    heads ([lv_frames], at the case's type up to conversion). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality
  PCUICSubslet PCUICCases PCUICCaseInstantiation PCUICSigmaCalculus PCUICClosed PCUICAnnotatedSpine
  PCUICProjectionConversion PCUICIrrelevantIota PCUICIrrelevantFields PCUICBranchInstantiation.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete PCUICDeepNormal
  PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  PCUICConstructorType TemplateCaseTyping PCUICCaseParameters TemplateCaseCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateCaseCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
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
  TemplateConversionAgreementsFuel.TemplateConversionCasePositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundB
  ValueDriverSoundC ValueDriverSoundD.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundE (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import VD := ValueDriverSound L G.
Module SB := ValueDriverSoundB L G.
Module SC := ValueDriverSoundC L G.
Module SD := ValueDriverSoundD L G.

Section E.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation origin := (@L.origin cf _ Σ declarations).

(** ** The predicate context at the parameters as variables *)

Lemma vrels_vars Δ : assumption_context Δ -> vrels #|Δ| 0 = map trans (to_extended_list Δ).
Proof. exact (SD.vrels_trans_vars Δ). Qed.

Lemma subst_context_set_binder_name s k l Γ0 :
  #|l| = #|Γ0| ->
  subst_context s k (map2 set_binder_name l Γ0) = map2 set_binder_name l (subst_context s k Γ0).
Proof.
  induction l as [|na l ih] in Γ0 |- *; destruct Γ0 as [|d Γ0]; cbn; try discriminate; [reflexivity|].
  intros [= len]. rw !subst_context_snoc /= /snoc. f_equal; [|exact (ih _ len)].
  rw /set_binder_name /subst_decl /map_decl /=. rw map2_length; [exact len|]. now rw len.
Qed.

Section PredVars.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body} {u : Instance.t}
  (hd : declared_inductive Σ ci.(ci_ind) md id)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices))
  (pctx : list context_decl)
  (hpctx : eq_context_upto_names pctx (ind_predicate_context ci.(ci_ind) md id)).

Definition pΔ := (ind_params md)@[u].
Definition pvars := to_extended_list pΔ.
Definition pz : predicate term :=
  {| pparams := pvars; pindices := []; psort := sProp; puinst := u; pcontext := pctx; preturn := tRel 0 |}.
Definition pR := case_predicate_context ci.(ci_ind) md id pz.

Lemma p_Δ_assum : assumption_context pΔ.
Proof. exact (projection_assumption_context_instance u _ hpa). Qed.

Lemma p_Δ_length : #|pΔ| = #|md.(ind_params)|.
Proof. unfold pΔ. now rw subst_instance_length. Qed.

Lemma p_wf_tel : wf_local Σ (pΔ ,,, (ind_indices id)@[u]).
Proof.
  pose proof (w := (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).1).
  rw app_context_nil_l in w. unfold ind_telescope in w. rw subst_instance_app_ctx in w. exact w.
Qed.

Lemma p_wfΔ : wf_local Σ pΔ.
Proof. exact (All_local_env_app_inv p_wf_tel).1. Qed.

Lemma p_pinst : ctx_inst (typing Σ) pΔ pvars (List.rev pΔ).
Proof.
  pose proof (h := ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) p_wfΔ localenv_nil).
  now rw app_context_nil_l in h.
Qed.

Lemma p_rev_vars : List.rev pvars = map tRel (seq 0 #|md.(ind_params)|).
Proof. unfold pvars. rw (SD.to_extended_list_rels _ p_Δ_assum) List.rev_involutive p_Δ_length. reflexivity. Qed.

Lemma p_vars_trans : map trans pvars = vrels #|md.(ind_params)| 0.
Proof. rw -p_Δ_length. exact (eq_sym (SD.vrels_trans_vars _ p_Δ_assum)). Qed.

Lemma p_head : typing Σ (pΔ ,,, inst_case_context pvars u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
  (tInd ci.(ci_ind) u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) pvars ++
    to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
  (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (wI := recovered_index_context_wf wfΣ p_wfΔ hd hu p_pinst).
  rw (expand_lets_ctx_assumption_context _ _ hpa) in wI |- *.
  eapply (type_Ind Σ _ _ u _ md id); [exact wI|exact hd|exact hu|].
  pose proof (walk := SD.inst_self_walk wfΣ (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ hia) p_wf_tel p_wfΔ p_pinst wI).
  unfold ind_telescope. rw subst_instance_app_ctx.
  rw subst_instance_length /to_extended_list to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  exact walk.
Qed.

Lemma p_R_wf : wf_local Σ (pΔ ,,, pR).
Proof.
  exact (recovered_cached_predicate_context_wf wfΣ
    (recovered_predicate_context_wf wfΣ p_wfΔ hd hu p_pinst p_head) hpctx).
Qed.

Lemma p_R_assum : assumption_context pR.
Proof. exact (SD.assumption_predicate_context ci.(ci_ind) md id pz hpa hia). Qed.

(** The predicate context at actual parameters is [pR] instantiated. *)
Lemma p_R_inst (p : predicate term) :
  p.(puinst) = u -> p.(pcontext) = pctx -> #|p.(pparams)| = #|md.(ind_params)| ->
  subst_context (List.rev p.(pparams)) 0 pR = case_predicate_context ci.(ci_ind) md id p.
Proof.
  intros eu ec _.
  unfold pR, case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  cbn [pparams puinst pcontext pz]. rw eu ec.
  assert (len : #|forget_types pctx| = #|inst_case_context pvars u (ind_predicate_context ci.(ci_ind) md id)|).
  { rw /forget_types length_map inst_case_context_length. exact (All2_length hpctx). }
  rw subst_context_set_binder_name; [exact len|]. f_equal.
  unfold inst_case_context. rw p_rev_vars SD.subst_context_rels_id; [|reflexivity].
  rw closedn_subst_instance_context -(context_assumptions_context hpa).
  apply (PCUICClosed.closed_ind_predicate_context (Σ := Σ.1) hd).
  exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 hd)).
Qed.

(** [template_predicate_context] at the parameters as variables
    ([template_predicate_context_source]'s computation, at [pz]). *)
Lemma p_R_trans {rawmd rawid}
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_predicate_context ci rawmd rawid
    {| Ast.puinst := u; Ast.pparams := vrels #|md.(ind_params)| 0; Ast.pcontext := map decl_name pctx;
       Ast.preturn := Ast.tRel 0; Ast.pinvert := None |} = Some (trans_local pR).
Proof.
  unfold template_predicate_context. cbn [Ast.puinst Ast.pparams Ast.pcontext].
  rw -p_vars_trans.
  rw (template_indices_context_trans _ _ _ _ _ _ _ block body p_pinst).
  unfold pR, case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  cbn [pparams puinst pcontext pz].
  rw inst_case_ind_predicate_context.
  assert (count : context_assumptions md.(ind_params) = #|pvars|).
  { unfold pvars, pΔ. rw /to_extended_list to_extended_list_k_length context_assumptions_subst_instance. reflexivity. }
  rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ hu)).
  unfold forget_types.
  destruct pctx as [|d ctx] eqn:cache.
  - pose proof (size := All2_length hpctx). rw ind_predicate_context_length in size. discriminate.
  - cbn [map map2].
    assert (size : #|map decl_name ctx| = #|inst_case_context pvars u (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
    { rw length_map inst_case_context_length expand_lets_ctx_length.
      pose proof (sizes := All2_length hpctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
    rw (template_context_names_trans _ _ size).
    rw template_context_arguments_trans (template_extended_names _ _ _ size).
    rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
    assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
        (inst_case_context pvars u (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
        #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
    { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
    rw len. cbn [trans_local map trans_decl set_binder_name trans].
    assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
      (map trans pvars) = map trans
        (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) pvars)).
    { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
    rw lifted -map_app. reflexivity.
Qed.

End PredVars.

(** The case's parts at every let-free extension of the context (the
    branches' guard reads the return clause under the fields): part D's
    [lifted_case_view] for a case head, part F's for a case frame. *)
Definition case_lifts (Γ : context) (ci : case_info) (p : predicate term) (pars inv : list L.value)
  (pred : L.value) (brs' : list (list aname * L.value)) : Prop :=
  forall Δ, assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  ∥ ∑ brs1 mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    @L.case_of cf _ Σ declarations P (Γ ,,, Δ) ci (rename_predicate (lift_renaming #|Δ| 0) p) brs1
      mdecl idecl pars inv pred brs' ∥.

(** ** A branch's fields and type ([vbranch_type]): part D's guard at
    constructor [ck] *)
Lemma vbranch_type_ok n {Γ Γv ck ci p c0 brs B mdecl idecl cdecl br pars inv pred brs' rawmd tys vty}
  (ok : vctx_ok P Γv Γ)
  (tcase : typing Σ Γ (tCase ci p c0 brs) B)
  (hd : declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl))
  (hpa : assumption_context mdecl.(ind_params)) (hia : assumption_context idecl.(ind_indices))
  (haa : assumption_context cdecl.(cstr_args))
  (hcase : @L.case_of cf _ Σ declarations P Γ ci p brs mdecl idecl pars inv pred brs')
  (lifted : case_lifts Γ ci p pars inv pred brs')
  (computed : vbranch_type P n #|Γv| ci p.(puinst) rawmd
     (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
        (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl)
     ck pars pred (map decl_name br.(bcontext)) = Some (tys, vty)) :
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) ck cdecl in
  vctx_ok P (tys ++ Γv) (Γ ,,, cbty.1) /\
  ∥ ∑ ur, holds P (Γ ,,, cbty.1) vty ur × cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2 ur (tSort p.(psort)) ∥.
Proof.
  intros cbty.
  pose proof hcase as hcase0.
  destruct hcase as [hpars [hinv [hpclos [hlen hbrs]]]].
  destruct (SD.case_parts_at wfΣ oracle tcase (proj1 hd)) as [hp [hc [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [hnpars wfpred cons wfpctx cache helimps hrelps hind hcofin hnoeta _ _].
  pose proof (pinst := template_case_parameters wfΣ (proj1 hd) hs).
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := ctx_inst_length pinst).
    rw context_assumptions_rev context_assumptions_subst_instance (context_assumptions_context hpa) in l. exact l. }
  assert (lpars' : #|pars| = #|mdecl.(ind_params)|) by (rw (Forall2_length hpars); exact lpars).
  assert (cbeq : cbty.1 = subst_context (List.rev p.(pparams)) 0 (SD.zR (u := p.(puinst)) br)).
  { unfold cbty. rw case_branch_type_fst (case_branch_context_eq hbr). reflexivity. }
  pose proof (wcb := recovered_constructor_context_wf wfΣ (p := p) (typing_wf_local hc) hd cons pinst hbr).
  replace (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) with cbty.1 in wcb
    by (unfold cbty; apply case_branch_type_fst).
  assert (acb : assumption_context cbty.1).
  { rw cbeq. exact (assumption_context_subst_ctx _ _ _ (SD.z_R_assum hpa haa br hbr)). }
  (* the fields' types *)
  unfold vbranch_type in computed. cbv zeta in computed.
  rw lpars' (SD.z_fields wfΣ hd cons hpa br hbr block) in computed.
  destruct (vfield_types P #|Γv| pars (trans_local (SD.zR (u := p.(puinst)) br))) as [tys'|] eqn:etys; [|discriminate].
  pose proof (okcb := SD.vfield_types_ok wfΣ hInj translated P ok hpars (SD.z_Δ_assum hpa) (SD.z_R_assum hpa haa br hbr)
    ltac:(eapply SD.z_wfR; eassumption) pinst ltac:(rw -cbeq; exact wcb) etys).
  rw -cbeq in okcb.
  (* the parameters as variables *)
  pose proof (zpinst := SD.z_pinst wfΣ hd cons).
  assert (evals : template_parameter_values rawmd p.(puinst) (vrels #|mdecl.(ind_params)| 0) =
    Some (map trans (ctx_inst_sub zpinst))).
  { unfold template_parameter_values. rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance.
    replace (vrels #|mdecl.(ind_params)| 0) with (map trans (SD.zvars (md := mdecl) (u := p.(puinst))));
      [exact (template_context_values_typed zpinst)|].
    rw -(SD.z_Δ_length (md := mdecl) (u := p.(puinst))). exact (eq_sym (SD.vrels_trans_vars _ (SD.z_Δ_assum hpa))). }
  rw evals in computed.
  assert (lenR : #|SD.zR (u := p.(puinst)) br| = #|cdecl.(cstr_args)|).
  { unfold SD.zR. rw subst_instance_length (All2_length hbr). apply cstr_branch_context_length. }
  rw trans_local_length lenR (proj1 (proj2 ok)) in computed.
  destruct (monad_map _ (Ast.Env.cstr_indices _)) as [idx|] eqn:eidx; [|discriminate].
  rw SD.monad_map_inject_comp in eidx.
  pose proof (ti := template_constructor_indices_trans (Σ := Σ) ci.(ci_ind) p.(puinst) mdecl rawmd cdecl
    (SD.zvars (md := mdecl) (u := p.(puinst))) block cons zpinst).
  cbn zeta in ti. rw ti in eidx.
  assert (wR' : wf_local Σ (Γ ,,, subst_context (List.rev p.(pparams)) 0 (SD.zR (u := p.(puinst)) br))) by (rw -cbeq; exact wcb).
  pose proof (hidx := SD.inject_inst_map wfΣ hInj translated P (proj1 ok) hpars (SD.z_Δ_assum hpa) (SD.z_R_assum hpa haa br hbr)
    ltac:(eapply SD.z_wfR; eassumption) pinst wR' ltac:(eapply SD.z_idx_typed; eassumption) ltac:(rw lenR; exact eidx)).
  rw -cbeq lenR (SD.z_idx_inst wfΣ hd hpa p.(pparams)) in hidx.
  (* the constructor applied to the fields *)
  match type of computed with context [L.inject P ?d ?e (Ast.mkApps ?f ?l)] =>
    destruct (L.inject P d e (Ast.mkApps f l)) as [cstr|] eqn:ecstr; [|discriminate] end.
  rw -(SD.z_cstr_trans hpa haa br hbr) in ecstr.
  destruct (SD.z_cstr_typed wfΣ hd cons hpa haa br hbr) as [[Tc tyc]].
  rw -lenR in ecstr.
  pose proof (hcstr := SD.inject_inst wfΣ hInj translated P (proj1 ok) hpars (SD.z_Δ_assum hpa) (SD.z_R_assum hpa haa br hbr)
    ltac:(eapply SD.z_wfR; eassumption) pinst wR' tyc ecstr).
  rw -cbeq lenR (SD.z_cstr_inst hpa haa _ lpars) in hcstr.
  destruct (L.apply n P pred (idx ++ [cstr])) as [vr|] eqn:evr; [|discriminate].
  injection computed as <- <-.
  split; [exact okcb|].
  (* the return clause at the constructor, read at the weakened context *)
  pose proof (apred := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  pose proof (acbs := SD.assumptions_of_assumption_context _ acb).
  destruct (lifted _ acbs wcb) as [[brs1 [mdecl' [idecl' [declared' hcase']]]]].
  assert (mdecl' = mdecl /\ idecl' = idecl) as [-> ->].
  { pose proof (proj1 hd) as hg. pose proof declared' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  exact (SD.guard_right wfΣ hInj translated oracle P n tcase hd hbr hpa haa apred hcase' hidx hcstr evr).
Qed.

Lemma cstr_args_no_lets kn ninds npars inst cdecl :
  vno_lets (trans_constructor_body kn ninds npars inst cdecl).(Ast.Env.cstr_args) = true ->
  assumption_context cdecl.(cstr_args).
Proof.
  intro nla. apply SD.vno_lets_trans. cbn [Ast.Env.cstr_args trans_constructor_body] in nla.
  exact (eq_trans (eq_sym (SD.vno_lets_abstract kn ninds npars inst (trans_local cdecl.(cstr_args)))) nla).
Qed.

Lemma branch_fresh_args {Γ Γv Δ tys} :
  vctx_ok P Γv Γ -> vctx_ok P (tys ++ Γv) (Γ ,,, Δ) ->
  map (fun j => L.fresh P (#|Γv| + j)) (seq 0 #|tys|) = L.fresh_args P #|Γ| Δ.
Proof.
  intros [_ [l0 _]] [_ [l1 _]]. rw length_app app_context_length in l1.
  unfold L.fresh_args. rw l0. f_equal. f_equal. lia.
Qed.

(** ** The branches ([template_case_branches_at_accepts] on values) *)
Lemma vbranches_sound n
  (terms : @lv_terms cf _ Σ declarations P (vcompare universes oracle P n))
  {Γ Γv ci p p' c0 c0' brs brs' T U mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2}
  (ok : vctx_ok P Γv Γ)
  (left : typing Σ Γ (tCase ci p c0 brs) T) (right : typing Σ Γ (tCase ci p' c0' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))))
  (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort)))
  (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) idecl = Some rawid)
  (hpa : assumption_context mdecl.(ind_params)) (hia : assumption_context idecl.(ind_indices))
  (haa : forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors) = true)
  (hcase1 : @L.case_of cf _ Σ declarations P Γ ci p brs mdecl idecl pars inv pred bvs1)
  (hcase2 : @L.case_of cf _ Σ declarations P Γ ci p' brs' mdecl idecl pars' inv' pred' bvs2)
  (lifted : case_lifts Γ ci p pars inv pred bvs1)
  (computed : vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
    rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2 = Some true) :
  ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs ∥.
Proof.
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
  destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
  destruct (case_branches_judgements (sq branches')) as [judges'].
  pose proof (relevant := template_case_branch_relevance side).
  pose proof (ctors := template_translated_inductive_constructors _ _ _ _ _ _ body).
  rw ctors in haa computed.
  pose proof hcase1 as hc1. destruct hc1 as [_ [_ [_ [len1 hbrs1]]]].
  pose proof hcase2 as hc2. destruct hc2 as [_ [_ [_ [len2 hbrs2]]]].
  assert (walk : forall k ctors0 bs bs' vs1 vs2,
    All2i (branch_declared (Σ := Σ) Γ ci mdecl idecl p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)) k ctors0 bs ->
    All2i (branch_judgement (Σ := Σ) Γ ci mdecl idecl p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p')) k ctors0 bs' ->
    #|vs1| = #|bs| -> #|vs2| = #|bs'| ->
    (forall i names b br cdecl, nth_error vs1 i = Some (names, b) -> nth_error bs i = Some br ->
      nth_error ctors0 i = Some cdecl ->
      names = map decl_name br.(bcontext) /\
      (assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) ->
       holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody))) ->
    (forall i names b br cdecl, nth_error vs2 i = Some (names, b) -> nth_error bs' i = Some br ->
      nth_error ctors0 i = Some cdecl ->
      names = map decl_name br.(bcontext) /\
      (assumptions (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) ->
       holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) br.(bbody))) ->
    vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
      (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
        (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))) idecl.(ind_ctors))
      pars pred k vs1 vs2 = Some true ->
    ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ∥).
  { intros k ctors0 bs bs' vs1 vs2 jl.
    induction jl as [|k cd br ctors0 bs judge tail ih] in bs', vs1, vs2 |- *; intros jr l1 l2 h1 h2 checked.
    - depelim jr. apply sq. exists []. constructor.
    - depelim jr. destruct judge as [hd jleft].
      destruct vs1 as [|[names b1] vs1]; [discriminate l1|].
      destruct vs2 as [|[names2 b2] vs2]; [discriminate l2|].
      cbn [vbranches] in checked.
      rw nth_error_map (proj2 hd) in checked. cbn [option_map] in checked.
      destruct (h1 0 names b1 br cd eq_refl eq_refl eq_refl) as [enames cl1].
      destruct (h2 0 names2 b2 y cd eq_refl eq_refl eq_refl) as [_ cl2].
      rw enames in checked.
      destruct (vbranch_type P n #|Γv| ci p.(puinst) rawmd _ k pars pred (map decl_name br.(bcontext)))
        as [[tys vty]|] eqn:bty; [|discriminate].
      assert (haak : assumption_context cd.(cstr_args)).
      { apply (cstr_args_no_lets ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
          (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))).
        apply (proj1 (forallb_forall _ _) haa). apply in_map. exact (nth_error_In _ _ (proj2 hd)). }
      pose proof (bok := vbranch_type_ok n ok left hd block jleft.1 hpa hia haak hcase1 lifted bty).
      cbn zeta in bok. destruct bok as [okcb [[ur [hur cur]]]].
      set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) k cd) in *.
      set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p' y
        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p') k cd) in *.
      rw (branch_fresh_args ok okcb) in checked.
      destruct (L.apply n P b1 (L.fresh_args P #|Γ| cbty.1)) as [v1|] eqn:a1; [|discriminate].
      destruct (L.apply n P b2 (L.fresh_args P #|Γ| cbty.1)) as [v2|] eqn:a2; [|discriminate].
      unfold template_and in checked.
      destruct (vcompare universes oracle P n (tys ++ Γv) vty
        (template_relevance_sort ci.(ci_relevance)) v1 v2) as [[]|] eqn:test; try discriminate.
      destruct jleft as [alphaL [wfL [tyL sortL]]].
      destruct b as [alphaR [wfR [tyR sortR]]].
      (* the assumption contexts *)
      assert (acb : assumption_context cbty.1).
      { unfold cbty. rw case_branch_type_fst (case_branch_context_eq alphaL).
        unfold inst_case_branch_context, inst_case_context.
        apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
        apply (SD.assumption_context_alpha alphaL). unfold cstr_branch_context.
        rw (expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      assert (acb' : assumption_context cbty'.1).
      { unfold cbty'. rw case_branch_type_fst (case_branch_context_eq alphaR).
        unfold inst_case_branch_context, inst_case_context.
        apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
        apply (SD.assumption_context_alpha alphaR). unfold cstr_branch_context.
        rw (expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      pose proof (as1 := SD.assumptions_of_assumption_context _ acb).
      pose proof (as2 := SD.assumptions_of_assumption_context _ acb').
      (* entering both bodies *)
      destruct (L.closure_enter_holds env n P Γ cbty.1 b1 _ _ v1 (cl1 as1) as1 wfL tyL a1) as [[u1 [hu1 cu1]]].
      rw (SB.fresh_args_length P #|Γ| cbty.1 cbty'.1) in a2.
      { unfold cbty, cbty'. rw !case_branch_type_fst (case_branch_context_eq alphaL) (case_branch_context_eq alphaR).
        rw !inst_case_branch_context_length (All2_length alphaL) (All2_length alphaR). reflexivity. }
      destruct (L.closure_enter_holds env n P Γ cbty'.1 b2 _ _ v2 (cl2 as2) as2 wfR tyR a2) as [[u2 [hu2 cu2]]].
      destruct (case_branch_ctx_conv (sq wfΣ) instances hd (sq alphaL) (sq alphaR) (sq wfL) (sq wfR)
        (sq left) (sq right) (sq arguments)) as [cc].
      pose proof (hu2' := L.holds_conv_ctx env P _ _ v2 u2 hu2 (proj1 okcb) wfL cc).
      destruct (branch_body_moved_dep (sq wfΣ) (sq hInj) (sq (lazy_heads _)) instances sorts (sq hd) (sq left) (sq right)
        (sq arguments) (sq returns) (sq (alphaL, (wfL, (tyL, sortL)))) (sq (alphaR, (wfR, (tyR, sortR)))) (sq tyR)) as [moved].
      pose proof (cu2' := conv_retarget (wfΣ := wfΣ) (context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfL cu2) moved).
      pose proof (tur := (cumul_typing wfΣ _ Conv _ _ _ cur).2).
      pose proof (tu1 := typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu1).2 cur).
      pose proof (tu2 := typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu2').2 cur).
      destruct (terms _ _ _ _ _ _ _ _ _ _ okcb tur (eq_trans relevant eq_refl) tu1 tu2 hur hu1 hu2' test) as [c12].
      pose proof (tu1' := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
      pose proof (whole := value_trans_chain wfΣ cu1 (value_trans_chain wfΣ (conv_retarget (wfΣ := wfΣ) c12 tu1')
        (cumul_Sym _ _ _ Conv _ _ _ cu2'))).
      destruct (branch_comparison_alpha (sq whole) (sq alphaL) (sq alphaR)) as [entry].
      destruct (ih _ vs1 vs2 jr ltac:(cbn in l1; lia) ltac:(cbn in l2; lia)
        (fun i => h1 (S i)) (fun i => h2 (S i)) checked) as [[typs rest]].
      apply sq. exists (cbty.2 :: typs). constructor; assumption. }
  exact (walk 0 _ _ _ _ _ judges judges' len1 len2 hbrs1 hbrs2 computed).
Qed.

(** ** The parts of two cases but the scrutinees: instances, parameters
    and indices, return clauses, branches ([vcase_step] and [vcase_frame]) *)
Lemma vcase_parts_sound n
  (tele : @lv_telescope cf _ Σ declarations oracle P n)
  (terms : @lv_terms cf _ Σ declarations P (vcompare universes oracle P n))
  (types : @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n))
  {Γ Γv ci p p' c0 c0' brs0 brs0' B B' mdecl idecl md id pars1 inv1 pred1 bvs1 pars2 inv2 pred2 bvs2 ptys r1 r2}
  (ok : vctx_ok P Γv Γ)
  (left : typing Σ Γ (tCase ci p c0 brs0) B) (right : typing Σ Γ (tCase ci p' c0' brs0') B')
  (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl)
  (hcase1 : @L.case_of cf _ Σ declarations P Γ ci p brs0 mdecl idecl pars1 inv1 pred1 bvs1)
  (hcase2 : @L.case_of cf _ Σ declarations P Γ ci p' brs0' mdecl idecl pars2 inv2 pred2 bvs2)
  (lifted : case_lifts Γ ci p pars1 inv1 pred1 bvs1)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (md, id))
  (nolets : vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
     && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) = true)
  (inst : template_instance_compare universes p.(puinst) p'.(puinst) = Some true)
  (tel_test : vtelescope universes oracle P n Γv [] (template_inductive_telescope p.(puinst) md id)
     (inj_of P (template_inductive_telescope p.(puinst) md id)) 0 (pars1 ++ inv1) (pars2 ++ inv2) = Some true)
  (eptys : vpred_types P #|Γv| ci p.(puinst) md id pars1 (map decl_name p.(pcontext)) = Some ptys)
  (a1 : L.apply n P pred1 (map (fun j => L.fresh P (#|Γv| + j)) (seq 0 #|ptys|)) = Some r1)
  (a2 : L.apply n P pred2 (map (fun j => L.fresh P (#|Γv| + j)) (seq 0 #|ptys|)) = Some r2)
  (rtest : vtypes universes oracle P n (ptys ++ Γv) r1 r2 = Some true)
  (btest : vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) md
     id.(Ast.Env.ind_ctors) pars1 pred1 0 bvs1 bvs2 = Some true) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ∥ /\
  (cumulSpec0 typing Σ Γ Conv c0 c0' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
   ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c0 brs0) (tCase ci p' c0' brs0') B ∥).
Proof.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in lookup. injection lookup as <- <-.
  move/andP: nolets => [/andP [nlp nli] nla].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply SD.vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply SD.vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  pose proof hcase1 as hc1'. destruct hc1' as [hpars1 [hinv1 [hpclos1 _]]].
  pose proof hcase2 as hc2'. destruct hc2' as [hpars2 [hinv2 [hpclos2 _]]].
  pose proof (same_instances := template_constraint_instance_accepts p.(puinst) p'.(puinst) inst).
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  pose proof (wfΓ := typing_wf_local left).
  (* the parameters and indices along the telescope *)
  rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) in tel_test.
  assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  assert (node_right : typing Σ Γ (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
    (tSort (subst_instance p'.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu) as [telescope_wf _].
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl p.(puinst)))) ∥).
  { rw List.rev_involutive. exact (sq telescope_wf). }
  destruct (ind_right_arguments (sq wfΣ) eq_refl declared same_instances (sq node_left) (sq node_right))
    as [right_arguments].
  destruct (cumul_ctx_inst_empty_move
    (tele Γ Γv (List.rev (ind_telescope mdecl idecl p.(puinst))) [] [] [] _ _ _ _ [] _ _ ok conv_subslet2_empty
      wf_tel (SB.cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed ind_inst)))
      (SB.cumul_ctx_inst_empty_unmove (sq (cumul_ctx_inst_refl_typed right_arguments)))
      (env_holds_of_Forall2 P Γ [] [] [] (Forall2_nil _)) (env_lets_nil P _ [])
      (Forall2_app hpars1 hinv1) (Forall2_app hpars2 hinv2) _ _ (inj_of_ok P _) tel_test)) as [typed_arguments].
  (* the return clauses, under the predicate context *)
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := ctx_inst_length (template_case_parameters wfΣ declared side)).
    rw context_assumptions_rev context_assumptions_subst_instance (context_assumptions_context hpa) in l. exact l. }
  assert (lpars' : #|pars1| = #|mdecl.(ind_params)|) by (rw (Forall2_length hpars1); exact lpars).
  unfold vpred_types in eptys. rw lpars' (p_R_trans declared cu hpa _ cache block body) in eptys.
  cbv beta iota in eptys.
  pose proof (predctx_eq := p_R_inst (ci := ci) (md := mdecl) (id := idecl) (u := p.(puinst)) declared hpa p.(pcontext) cache p eq_refl eq_refl lpars).
  pose proof (wfp := typing_wf_local hret).
  pose proof (okp := SD.vfield_types_ok wfΣ hInj translated P ok hpars1 (p_Δ_assum (u := p.(puinst)) hpa)
    (p_R_assum (ci := ci) (u := p.(puinst)) hpa hia _) (p_R_wf declared cu hpa hia _ cache) (template_case_parameters wfΣ declared side)
    ltac:(rw predctx_eq; exact wfp) eptys).
  rw predctx_eq in okp.
  rw (branch_fresh_args ok okp) in a1, a2.
  pose proof (apred := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  pose proof (apred' := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p' hpa hia).
  pose proof (asp := SD.assumptions_of_assumption_context _ apred).
  pose proof (asp' := SD.assumptions_of_assumption_context _ apred').
  destruct (L.closure_enter_holds env n P Γ _ pred1 _ _ r1 (hpclos1 asp) asp wfp hret a1) as [[ur1 [hur1 cur1]]].
  rw (SB.fresh_args_length P #|Γ| (case_predicate_context ci.(ci_ind) mdecl idecl p)
    (case_predicate_context ci.(ci_ind) mdecl idecl p')) in a2.
  { rw (case_predicate_context_length (ci := ci) wfpred) (case_predicate_context_length (ci := ci) wfpred').
    rw (All2_length cache) (All2_length cache'). reflexivity. }
  destruct (L.closure_enter_holds env n P Γ _ pred2 _ _ r2 (hpclos2 asp') asp' (typing_wf_local hret') hret' a2)
    as [[ur2 [hur2 cur2]]].
  destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared (sq left) (sq right) (sq typed_arguments)) as [ccp].
  pose proof (hur2' := L.holds_conv_ctx env P _ _ r2 ur2 hur2 (proj1 okp) wfp ccp).
  pose proof (right_return := context_conversion_typing (wfΣ := wfΣ) ccp wfp hret').
  pose proof (cur2' := context_conversion_cumulSpec0 (wfΣ := wfΣ) ccp wfp cur2).
  destruct (types _ _ _ _ _ _ _ _ okp (cumul_typing wfΣ _ Conv _ _ _ cur1).2 (cumul_typing wfΣ _ Conv _ _ _ cur2').2
    hur1 hur2' rtest) as [creturns].
  pose proof (converted_returns := conv_chain wfΣ cur1 cur2' creturns).
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
  (* the branches *)
  pose proof (converted_branches := vbranches_sound n terms ok left right same_instances sorts typed_arguments
    converted_returns declared block body hpa hia nla hcase1 hcase2 lifted btest).
  split; [exact (sq typed_arguments)|]. intro scr.
  exact (case_frame_conversion (sq wfΣ) same_instances sorts declared (sq left) (sq right)
    (sq typed_arguments) (sq scr) (sq converted_returns) converted_branches).
Qed.

(** ** Two case heads ([template_neutral_cases_accepts] on values) *)
Theorem vcase_step_sound n :
  @lv_telescope cf _ Σ declarations oracle P n ->
  @lv_terms cf _ Σ declarations P (vcompare universes oracle P n) ->
  @lv_neutrals cf _ Σ declarations P (vtypes universes oracle P n) ->
  @lv_frames cf _ Σ declarations oracle P n ->
  forall Γ Γv t u T U m1 w1 w2 ci u1 pars1 inv1 pn1 pred1 c1 brs1 K1 ci' u2 pars2 inv2 pn2 pred2 c2 brs2 K2,
  vctx_ok P Γv Γ -> L.whnf m1 P w1 = Some w1 -> whnfd P w2 -> typing Σ Γ t T -> typing Σ Γ u U ->
  holds P Γ w1 t -> holds P Γ w2 u ->
  L.view P w1 = (HCase ci u1 pars1 (Some inv1) pn1 pred1 c1 brs1, K1) ->
  L.view P w2 = (HCase ci' u2 pars2 (Some inv2) pn2 pred2 c2 brs2, K2) ->
  vcase_step universes P (vtelescope universes oracle P n)
    (vcompare universes oracle P n) (vtypes universes oracle P n)
    (vframes universes oracle P n) n Γv
    ci u1 pars1 inv1 pn1 pred1 c1 brs1 ci' u2 pars2 inv2 pred2 c2 brs2 m1 w1 K1 K2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros tele terms types frames Γ Γv t u T U m1 w1 w2 ci u1 pars1 inv1 pn1 pred1 c1 brs1 K1
    ci' u2 pars2 inv2 pn2 pred2 c2 brs2 K2 ok f1 [m2 f2] tT uU mt mu view1 view2 computed.
  unfold vcase_step in computed.
  rw (vinductive_eq P Γ _ (proj1 ok)) in computed.
  destruct (eqb ci ci') eqn:info; [|discriminate]. apply ReflectEq.eqb_eq in info. subst ci'.
  destruct (SD.case_view wfΣ hInj translated P mt f1 view1)
    as [[p [c0 [brs0 [mdecl [idecl [B [-> [-> [left [declared [hcase1 [hc1 [hhead1 fr1]]]]]]]]]]]]]].
  destruct (SD.case_view wfΣ hInj translated P mu f2 view2)
    as [[p' [c0' [brs0' [mdecl' [idecl' [B' [-> [-> [right [declared' [hcase2 [hc2 [hhead2 fr2]]]]]]]]]]]]]].
  assert (mdecl' = mdecl /\ idecl' = idecl) as [-> ->].
  { pose proof declared as hg. pose proof declared' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup]]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup in computed.
  destruct (vno_lets (Ast.Env.ind_params rawmd) && vno_lets (Ast.Env.ind_indices rawid) &&
    forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) (Ast.Env.ind_ctors rawid)) eqn:nolets; [|discriminate].
  pose proof nolets as nolets0.
  move/andP: nolets0 => [/andP [nlp nli] nla].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply SD.vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply SD.vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  pose proof hcase1 as hc1'. destruct hc1' as [hpars1 [hinv1 [hpclos1 _]]].
  pose proof hcase2 as hc2'. destruct hc2' as [hpars2 [hinv2 [hpclos2 _]]].
  (* the computation's parts *)
  destruct (template_instance_compare universes p.(puinst) p'.(puinst)) as [[]|] eqn:inst;
    cbn [template_and] in computed; try discriminate.
  destruct (vtelescope universes oracle P n Γv [] _ _ 0 (pars1 ++ inv1) (pars2 ++ inv2))
    as [[]|] eqn:tel_test; cbn [template_and] in computed; try discriminate.
  match type of computed with context [L.inject P ?d ?e ?x] =>
    destruct (L.inject P d e x) as [ity|] eqn:eity; [|discriminate] end.
  destruct (vcompare universes oracle P n Γv ity (subst_instance p.(puinst) (Ast.Env.ind_sort rawid)) c1 c2)
    as [[]|] eqn:scrutinees; cbn [template_and] in computed; try discriminate.
  destruct (vpred_types P #|Γv| ci p.(puinst) rawmd rawid pars1 (map decl_name p.(pcontext))) as [ptys|] eqn:eptys;
    [|discriminate].
  destruct (L.apply n P pred1 _) as [r1|] eqn:a1; [|discriminate].
  destruct (L.apply n P pred2 _) as [r2|] eqn:a2; [|discriminate].
  destruct (vtypes universes oracle P n (ptys ++ Γv) r1 r2) as [[]|] eqn:rtest;
    cbn [template_and] in computed; try discriminate.
  destruct (vbranches P (vcompare universes oracle P n) n Γv ci p.(puinst) rawmd
    (Ast.Env.ind_ctors rawid) pars1 pred1 0 brs1 brs2) as [[]|] eqn:btest;
    cbn [template_and] in computed; try discriminate.
  destruct (L.apply n P pred1 (inv1 ++ [c1])) as [vl|] eqn:evl; [|discriminate].
  destruct (vcase_parts_sound n tele terms types ok left right declared hcase1 hcase2
    (fun Δ a w => SD.lifted_case_view wfΣ hInj translated P mt f1 view1 fr1 a w)
    lookup nolets inst tel_test eptys a1 a2 rtest btest) as [[typed_arguments] heads_of].
  (* the scrutinees, at the left node *)
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  pose proof (wfΓ := typing_wf_local left).
  pose proof (same_instances := template_constraint_instance_accepts p.(puinst) p'.(puinst) inst).
  assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu) as [telescope_wf _].
  assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))).
  { eapply cumul_Ind; [exact wfΓ|exact declared|exact cu|exact cu'|exact same_instances|].
    exact (cumul_ctx_inst_impl typed_arguments (fun _ _ _ c => c.1)). }
  set (tel := ind_telescope mdecl idecl p.(puinst)) in *.
  assert (atel : assumption_context tel).
  { unfold tel, ind_telescope. apply projection_assumption_context_instance.
    exact (SD.assumption_context_app_ctx _ _ hpa hia). }
  pose proof (ltel := ctx_inst_length ind_inst).
  rw context_assumptions_rev (context_assumptions_context atel) in ltel.
  assert (lvals : (#|pars1| + #|inv1|)%nat = #|tel|).
  { rw (Forall2_length hpars1) (Forall2_length hinv1) -length_app. exact ltel. }
  rw lvals (vrels_vars _ atel) (proj1 (proj2 ok)) in eity.
  pose proof (wtel0 := (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared cu).1).
  rw app_context_nil_l in wtel0.
  assert (open_node : typing Σ (Γ ,,, tel) (tInd ci.(ci_ind) p.(puinst) (to_extended_list tel))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))).
  { eapply (type_Ind Σ _ _ _ _ mdecl idecl); [exact telescope_wf|exact declared|exact cu|].
    exact (ctx_inst_closed_self (wfΣ := wfΣ) wtel0 wfΓ). }
  change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (to_extended_list tel)))
    with (trans (tInd ci.(ci_ind) p.(puinst) (to_extended_list tel))) in eity.
  pose proof (slargs := SD.ctx_inst_subslet_assum wfΣ telescope_wf atel ind_inst).
  destruct (L.inject_holds env P Γ _ _ tel _ _ ity (proj1 ok)
    (env_holds_of_Forall2 P Γ tel _ _ (Forall2_rev _ _ _ _ _ (Forall2_app hpars1 hinv1)))
    (SD.env_lets_assumptions P _ tel _ (SD.assumptions_of_assumption_context _ atel))
    slargs open_node eity)
    as [[A' [hA' cA']]].
  cbn [subst] in cA'.
  rw (context_subst_subst_to_extended_list_k (context_subst_assumption_context tel _ atel (eq_sym ltel))) in cA'.
  rw (template_translated_sort _ _ _ _ _ _ body) in scrutinees.
  pose proof (sA' := (cumul_typing wfΣ _ Conv _ _ _ cA').2).
  assert (right_scrutinee : typing Σ Γ c0' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact hc'|exact node_left|]. now apply cumul_Sym. }
  destruct (terms Γ Γv A' _ _ c0 c0' ity c1 c2 ok sA' eq_refl
    (typing_conv_type wfΣ hc cA') (typing_conv_type wfΣ right_scrutinee cA') hA' hc1 hc2 scrutinees)
    as [scr].
  destruct (heads_of (conv_retarget (wfΣ := wfΣ) scr hc)) as [heads].
  (* the frames, at the case's type *)
  pose proof (apred := SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (SD.guard_left wfΣ hInj translated oracle P n left declared hcase1 hc1 apred evl) as [[ul [hul cul]]].
  pose proof (tyF := type_Case Σ Γ ci p c0 brs0 p.(pindices) p.(psort) mdecl idecl declared hret hc side hbr
    (cumul_typing wfΣ _ Conv _ _ _ cul).1).
  exact (SC.frames_at_origin wfΣ oracle P n frames Γ Γv m1 w1 [] K1 vl (L.head P w1) (vnorm K1) (vnorm K2) _ _ _ ul _ _ t u T U ok
    computed (vwalk_start _ _ _ _ _ _ _ _ f1 mt view1 I) eq_refl tyF hul cul (conv_retarget (wfΣ := wfΣ) heads tyF) hhead1
    (cumul_Refl typing Σ Γ Conv _ _ tyF)
    (sq (SB.frames_vnorm _ _ _ _ _ fr1)) (sq (SB.frames_vnorm _ _ _ _ _ fr2)) tT uU).
Qed.

End E.
End ValueDriverSoundE.
