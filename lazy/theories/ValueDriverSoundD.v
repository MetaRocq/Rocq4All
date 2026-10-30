(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (part D): the singleton step ([vsingleton], plan §2.5)

    The value-level copy of [template_case_step]'s [Irrelevant] branch: an
    irrelevant case with one constructor and one branch eliminating into
    any sort reduces, when the guard accepts, to its branch at the field
    projections ([cumul_iota_irrel], [irrelevant_iota_step_comparison_sound]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst PCUICEquality
  PCUICSubslet PCUICCases PCUICIrrelevantIota PCUICIrrelevantFields PCUICCaseInstantiation PCUICBranchInstantiation
  PCUICSigmaCalculus PCUICClosed PCUICAnnotatedSpine PCUICProjectionConversion.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICProofSubstitution PCUICAnnotatedBeta.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete PCUICDeepNormal
  PCUICContextSelfInstantiation PCUICConstructorObserver PCUICUnivSubstitutionConv PCUICInstConv PCUICWeakeningConv PCUICClosedConv.
From MetaRocq.PCUIC Require Import PCUICInstDef.
From MetaRocq.Lazy Require Import PCUICRetainedLemmas.
Local Open Scope sigma_scope.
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
  TemplateConversionAgreements.TemplateConversionSingleton
  TemplateConversionAgreementsFuel.TemplateConversionSingleton.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.Lazy Require Red1aKNoIdx.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundD (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import VD := ValueDriverSound L G.

Section D.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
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

(** ** Frames congruence: a head converted under its frames *)
Lemma frames_congr {Γ x K t} (fr : frames_of Γ x K t) :
  forall y, (forall A, typing Σ Γ x A -> cumulSpec0 typing Σ Γ Conv x y A) ->
  ∑ t', frames_of Γ y K t' × (forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t t' T).
Proof.
  induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih];
    intros y hxy.
  - exists y. split; [constructor|exact hxy].
  - destruct (ih (mkApps y args) (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ x y args hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hvs|exact fr']|exact conv].
  - destruct (ih (tProj p u pars s y)
      (fun A h => ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ h hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; exact fr'|exact conv].
  - destruct (ih (tApp na sA sB A B f y)
      (fun T h => ComputationalSoundness.app_argument_comparison_sound wfΣ h (hxy _ (annotated_app_argument h)))) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hf|exact fr']|exact conv].
  - destruct (ih (tCase ci p y brs)
      (fun A h => ComputationalSoundness.case_scrutinee_comparison_sound wfΣ h hxy)) as [t' [fr' conv]].
    exists t'. split; [econstructor; [exact hd|exact hc|exact fr']|exact conv].
Qed.

(** ** The view of a held case head *)
Lemma case_view {Γ w t n0 ci u pars inv pn pred c brs K} :
  holds P Γ w t -> L.whnf n0 P w = Some w ->
  L.view P w = (HCase ci u pars (Some inv) pn pred c brs, K) ->
  ∥ ∑ p c0 brs0 mdecl idecl B, (u = p.(puinst)) × (pn = map decl_name p.(pcontext)) ×
    typing Σ Γ (tCase ci p c0 brs0) B × declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    @L.case_of cf _ Σ declarations P Γ ci p brs0 mdecl idecl pars inv pred brs × holds P Γ c c0 ×
    holds P Γ (L.head P w) (tCase ci p c0 brs0) × frames_of Γ (tCase ci p c0 brs0) K t ∥.
Proof.
  intros held fixed vw.
  destruct (view_holds_at wfΣ hInj translated n0 P Γ w t _ _ held fixed vw) as [[vo] _].
  inversion vo as [x B h K' hv hh tx hx fr| | |]; subst.
  inversion hh; subst.
  match goal with hd : declared_inductive _ _ _ _, X : L.case_of _ _ _ _ _ _ _ _ _ _ _, hc : L.holds _ _ _ _ c _ |- _ =>
    exact (sq (p; (c0; (brs0; (_; (_; (B; (eq_refl, (eq_refl, (tx, (hd, (X, (hc, (hx, fr)))))))))))))) end.
Qed.

(** ** Assumption telescopes: [ctx_inst] and [subslet] *)
Lemma ctx_inst_subslet_assum {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) -> assumption_context Δ ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) -> subslet Σ Γ (List.rev args) Δ.
Proof.
  intros w a ci.
  pose proof (sl := ctx_inst_subslet (wfΣ := wfΣ) w ci).
  pose proof (len := ctx_inst_length ci).
  rw context_assumptions_rev (context_assumptions_context a) in len.
  pose proof (cs := ctx_inst_context_subst ci).
  pose proof (cs' := context_subst_assumption_context Δ args a (eq_sym len)).
  rw -(context_subst_fun cs cs'). exact sl.
Qed.

Lemma subslet_ctx_inst_assum {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) -> assumption_context Δ -> #|args| = #|Δ| ->
  subslet Σ Γ (List.rev args) Δ -> ctx_inst (typing Σ) Γ args (List.rev Δ).
Proof.
  intros w a len sl. apply (ctx_inst_of_smash (wfΣ := wfΣ) w).
  - now rw (context_assumptions_context a).
  - now rw (observer_smash_assumptions a []).
Qed.

Lemma assumption_context_lift_context n k Δ :
  assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof.
  induction 1; rw ?lift_context_snoc; constructor; assumption.
Qed.

(** A walk of an assumption telescope, weakened at the end of the context. *)
Lemma ctx_inst_lift_end {Γ Δ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  assumption_context Ξ ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (map (lift0 #|Δ|) args) (List.rev (lift_context #|Δ| 0 Ξ)).
Proof.
  intros wΞ wΔ wΔΞ a ci.
  pose proof (sl := ctx_inst_subslet_assum wΞ a ci).
  pose proof (sl' := self_instantiation_subslet_lift (wfΣ := wfΣ) wΔ sl).
  pose proof (len := ctx_inst_length ci).
  rw context_assumptions_rev (context_assumptions_context a) in len.
  apply (subslet_ctx_inst_assum wΔΞ (assumption_context_lift_context _ _ _ a)).
  - now rw length_map lift_context_length.
  - now rw -map_rev.
Qed.

(** A declared telescope [params ,,, Ξ] walked by an instance of its
    parameters followed by the variables of the instantiated [Ξ]. *)
Lemma inst_self_walk {Γ params Ξ pars} :
  assumption_context params -> assumption_context Ξ ->
  wf_local Σ (params ,,, Ξ) ->
  wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ pars (List.rev params) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pars) 0 Ξ) ->
  ctx_inst (typing Σ) (Γ ,,, subst_context (List.rev pars) 0 Ξ)
    (map (lift0 #|Ξ|) pars ++ to_extended_list (subst_context (List.rev pars) 0 Ξ))
    (List.rev (params ,,, Ξ)).
Proof.
  intros hp hΞ wPΞ wΓ parameters wI.
  set (I := subst_context (List.rev pars) 0 Ξ).
  pose proof (closedPΞ := closed_wf_local wfΣ wPΞ).
  rw closedn_ctx_app in closedPΞ. move/andP: closedPΞ => [closedP closedΞ].
  pose proof (wP := (All_local_env_app_inv wPΞ).1).
  pose proof (len := ctx_inst_length parameters).
  rw context_assumptions_rev (context_assumptions_context hp) in len.
  assert (lenI : #|I| = #|Ξ|) by (unfold I; now rw subst_context_length).
  pose proof (wΓP := weaken_wf_local (wfΣ := wfΣ) Γ wΓ wP).
  pose proof (wIP := weaken_wf_local (wfΣ := wfΣ) (Γ ,,, I) wI wP).
  rw -(closed_ctx_lift #|I| 0 params closedP) in wIP.
  pose proof (c1 := ctx_inst_lift_end wΓP wI wIP hp parameters).
  rw (closed_ctx_lift #|I| 0 params closedP) in c1.
  rw /app_context rev_app_distr. rw lenI in c1.
  apply (ctx_inst_app c1).
  assert (sub : ctx_inst_sub c1 = List.rev (map (lift0 #|Ξ|) pars)).
  { pose proof (len' := ctx_inst_length c1).
    rw context_assumptions_rev (context_assumptions_context hp) in len'.
    exact (context_subst_fun (ctx_inst_context_subst c1)
      (context_subst_assumption_context params _ hp (eq_sym len'))). }
  rw sub subst_telescope_subst_context.
  pose proof (self := ctx_inst_self (wfΣ := wfΣ) wI).
  assert (tel : subst_context (List.rev (map (lift0 #|Ξ|) pars)) 0 Ξ = lift_context #|I| 0 I).
  { unfold I. rw distr_lift_subst_context map_rev lenI.
    rw (closed_ctx_lift _ _ Ξ); [|reflexivity].
    rw List.length_rev len Nat.add_0_r. exact closedΞ. }
  rw tel. exact self.
Qed.

(** ** De Bruijn facts on assumption telescopes *)
Lemma reln_assum l k Δ : assumption_context Δ ->
  reln l k Δ = List.rev (map tRel (seq k #|Δ|)) ++ l.
Proof.
  intro a. induction a as [|na s0 t0 Δ a ih] in l, k |- *; [reflexivity|].
  cbn [reln length seq map List.rev vass decl_body]. rw ih.
  rw Nat.add_1_r -app_assoc. reflexivity.
Qed.

Lemma to_extended_list_k_assum Δ k : assumption_context Δ ->
  to_extended_list_k Δ k = List.rev (map tRel (seq k #|Δ|)).
Proof. intro a. unfold to_extended_list_k. rw (reln_assum [] k Δ a). apply app_nil_r. Qed.

Lemma rev_to_extended_list_assum Δ : assumption_context Δ ->
  List.rev (to_extended_list Δ) = map tRel (seq 0 #|Δ|).
Proof. intro a. unfold to_extended_list. rw (to_extended_list_k_assum Δ 0 a). apply List.rev_involutive. Qed.

Lemma nth_error_seq_lt s l n : n < l -> nth_error (seq s l) n = Some (s + n)%nat.
Proof.
  induction l as [|l ih] in s, n |- *; [lia|]. intro h.
  destruct n; cbn; [f_equal; lia|]. rw ih; [lia|]. f_equal. lia.
Qed.

(** Substituting the parameters (lifted over [k] variables) and the
    variables themselves is substituting the parameters under [k] binders. *)
Lemma subst_params_vars pars k t :
  closedn (k + #|pars|) t ->
  subst0 (map tRel (seq 0 k) ++ List.rev (map (lift0 k) pars)) t = subst (List.rev pars) k t.
Proof.
  intro cl. rw subst0_inst subst_inst_aux.
  apply (inst_ext_closed _ _ (k + #|pars|)); [|exact cl].
  intros x hx. rw up_Upn.
  destruct (Nat.ltb x k) eqn:lt.
  - apply Nat.ltb_lt in lt.
    rw subst_consn_lt; [rw length_app length_map length_seq; lia|].
    unfold subst_fn. rw nth_error_app1; [rw length_map length_seq; lia|].
    rw nth_error_map (nth_error_seq_lt 0 k x lt). cbn.
    rw Upn_subst_consn_lt; [lia|].
    rw subst_consn_lt; [rw idsn_length; lia|].
    unfold subst_fn. rw (nth_error_idsn_Some k x lt). reflexivity.
  - apply Nat.ltb_ge in lt.
    rw subst_consn_lt; [rw length_app length_map length_seq List.length_rev length_map; lia|].
    unfold subst_fn. rw nth_error_app2; [rw length_map length_seq; lia|].
    rw length_map length_seq -map_rev nth_error_map.
    rw Upn_subst_consn_lt; [rw List.length_rev; lia|].
    rw subst_consn_ge; [rw idsn_length; lia|].
    rw idsn_length. unfold subst_compose. cbn.
    unfold subst_fn.
    destruct (nth_error (List.rev pars) (x - k)) as [a|] eqn:e; cbn.
    + now rw lift0_inst.
    + apply nth_error_None in e. rw List.length_rev in e. lia.
Qed.

Lemma assumption_context_app_ctx Γ Δ :
  assumption_context Γ -> assumption_context Δ -> assumption_context (Γ ,,, Δ).
Proof. intros aΓ aΔ. induction aΔ; cbn; [exact aΓ|now constructor]. Qed.

(** The indices of the canonical constructor node: its declared indices at
    the parameters and the fields' variables. *)
Lemma cstr_node_indices_canonical {ind k0 md id cd u pars}
  (hd : declared_constructor Σ (ind, k0) md id cd)
  (hpa : assumption_context md.(ind_params)) (haa : assumption_context cd.(cstr_args))
  (len : #|pars| = #|md.(ind_params)|) :
  cstr_node_indices ind md cd u (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)) =
  map (subst (List.rev pars) #|cd.(cstr_args)|)
    (map (expand_lets_k (ind_params md)@[u] #|cd.(cstr_args)|) (map (subst_instance u) cd.(cstr_indices))).
Proof.
  pose proof (closed := declared_constructor_closed_indices (wfΣ := wfΣ) hd).
  unfold cstr_node_indices.
  change (subst_instance u cd.(cstr_indices)) with (map (subst_instance u) cd.(cstr_indices)).
  rw !map_map_compose. apply map_ext_in. intros t ht. unfold Basics.compose.
  assert (atel : assumption_context (cstr_telescope ind md cd u)).
  { apply assumption_context_app_ctx; apply projection_assumption_context_instance; assumption. }
  rw (expand_lets_assumption_context _ _ atel).
  rw (expand_lets_k_assumption_context _ _ _ (projection_assumption_context_instance u _ hpa)).
  rw rev_app_distr (rev_to_extended_list_assum _ haa).
  apply subst_params_vars.
  rw closedn_subst_instance.
  pose proof (ct := proj1 (forallb_forall _ _) closed t ht).
  rw len Nat.add_comm. exact ct.
Qed.

(** ** The generated matches of irrelevant iota, typed from the branch
    argument walk ([PCUICIrrelevantIota]'s section with the walk as a
    hypothesis in place of the branch type's sorting, which a generic
    predicate does not have). *)

Section WalkMatches.
Context {Γ : context} {ci : case_info} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {p : predicate term}
  {ps : sort} {indices : list term} {c : term} {br : branch term}.
Context (hd : declared_inductive Σ ci.(ci_ind) md id).
Context (hcd : nth_error id.(ind_ctors) 0 = Some cd).
Context (hrel : id.(ind_relevance) = Irrelevant).
Context (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
Let predctx := case_predicate_context ci.(ci_ind) md id p.
Let motive := case_motive predctx p.
Let cbctx := (case_branch_type ci.(ci_ind) md id p br motive 0 cd).1.
Context (hc : Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Context (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ)
  typing Σ Γ ci p ps md id indices predctx).
Context (ha : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)).
Context (hwcb : wf_local Σ (Γ ,,, cbctx)).
Context (hfields : constructor_fields_are_proofs cd = true).

Let bctx := cstr_branch_context ci.(ci_ind) md cd.
Let canonctx := inst_case_context p.(pparams) p.(puinst) bctx.
Let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant.
Definition w_projection_predicate X sx :=
  mk_predicate p.(pparams) p.(pindices) sx p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

Lemma w_projection_side_conditions X :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
    (w_projection_predicate X sSProp) sSProp md id indices predctx.
Proof using All.
  destruct hside. constructor; try assumption; [apply helim|reflexivity|reflexivity].
Qed.

Lemma w_canonical_branch_alpha : eq_context_upto_names cbctx canonctx.
Proof using All.
  unfold cbctx. rw case_branch_type_fst (case_branch_context_eq ha).
  apply inst_case_context_alpha. exact ha.
Qed.

Lemma w_canonical_branch_wf : wf_local Σ (Γ ,,, canonctx).
Proof using All.
  eapply wf_local_alpha_context; [|exact hwcb].
  apply All2_app; [exact w_canonical_branch_alpha|reflexivity].
Qed.

Lemma w_canonical_branch_length : #|canonctx| = #|cd.(cstr_args)|.
Proof using Type. unfold canonctx, bctx. now len. Qed.

Definition w_projection_branch_args :=
  map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) #|cd.(cstr_args)|)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
  [tConstruct ci.(ci_ind) 0 p.(puinst)
    (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args))].

Context (hwalk : ctx_inst (typing Σ) (Γ ,,, canonctx) w_projection_branch_args
    (List.rev (lift_context #|cd.(cstr_args)| 0 predctx))).

Lemma w_projection_branch_context X sx body :
  (case_branch_type ci.(ci_ind) md id (w_projection_predicate X sx)
    (mk_branch bctx body) (case_motive predctx (w_projection_predicate X sx)) 0 cd).1 = canonctx.
Proof using Type.
  rw case_branch_type_fst.
  assert (hh : eq_context_upto_names (mk_branch bctx body).(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd)) by reflexivity.
  rw (case_branch_context_eq hh).
  reflexivity.
Qed.

Lemma w_projection_branch_constant X sx body :
  Σ ;;; Γ |- X : tSort sx ->
  let bt := (case_branch_type ci.(ci_ind) md id (w_projection_predicate X sx)
    (mk_branch bctx body) (case_motive predctx (w_projection_predicate X sx)) 0 cd).2 in
  (Σ ;;; Γ ,,, canonctx |- bt : tSort sx) ×
  cumulSpec0 typing Σ (Γ ,,, canonctx) Conv bt
    (lift0 #|canonctx| X) (tSort sx).
Proof using All.
  intros hX bt.
  assert (hw : wf_local Σ (Γ ,,, canonctx ,,, lift_context #|cd.(cstr_args)| 0 predctx)).
  { rw -w_canonical_branch_length. apply weakening_wf_local; [|exact w_canonical_branch_wf].
    destruct hside; assumption. }
  pose proof (hx := weakening Σ Γ canonctx X (tSort sx) wfΣ w_canonical_branch_wf hX).
  pose proof (hh := annotated_constant_application hw hwalk hx).
  unfold bt, case_branch_type, case_branch_type_gen, case_motive, w_projection_predicate.
  cbn -[predctx lift_context app_spine].
  rw lift_it_mkLambda_or_LetIn. cbn -[predctx lift_context app_spine].
  rw lift_context_length in hh.
  assert (he : lift #|cd.(cstr_args)| (#|predctx| + 0) (lift0 #|predctx| X) =
    lift0 #|predctx| (lift0 #|canonctx| X)).
  { rw w_canonical_branch_length Nat.add_0_r. rw !simpl_lift; try lia.
    f_equal. lia. }
  rw he. exact hh.
Qed.

Lemma w_projection_wf_branch body : wf_branch cd (mk_branch bctx body).
Proof using Type.
  try clear hwalk.
  change (Forall2 (fun na d => eq_binder_annot na d.(decl_name))
    (forget_types bctx) cd.(cstr_args)).
  rw /bctx /cstr_branch_context /expand_lets_ctx /expand_lets_k_ctx /subst_context /lift_context
    !forget_types_fold_context_k /forget_types.
  induction (cstr_args cd); cbn; constructor; [reflexivity|assumption].
Qed.

Lemma w_projection_field_typing pre rest na A s :
  cbctx = pre ++ vass na sSProp A :: rest ->
  assumptions_prop rest -> subslet Σ Γ s rest ->
  Σ ;;; Γ ,,, rest |- A : tSort sSProp ->
  Σ ;;; Γ |- tCase ci_br (w_projection_predicate (subst0 s A) sSProp) c
    [mk_branch bctx (tRel #|pre|)] : subst0 s A.
Proof using All.
  intros he hp hs hA.
  set (X := subst0 s A).
  assert (hX : Σ ;;; Γ |- X : tSort sSProp)
    by exact (substitution (Δ := []) hs hA).
  pose proof (hv := proof_context_variable he hp hs hwcb hA).
  assert (halpha : eq_context_upto_names (Γ ,,, cbctx) (Γ ,,, canonctx)).
  { apply All2_app; [exact w_canonical_branch_alpha|reflexivity]. }
  pose proof (hv' := typing_alpha_context halpha w_canonical_branch_wf hv).
  rw (All2_length w_canonical_branch_alpha) in hv'.
  destruct (w_projection_branch_constant X sSProp (tRel #|pre|) hX) as [hbt hbeta].
  pose proof (hside' := w_projection_side_conditions X).
  assert (hm : Σ ;;; Γ ,,, predctx |- lift0 #|predctx| X : tSort sSProp).
  { exact (weakening Σ Γ predctx X (tSort sSProp) wfΣ
      ltac:(destruct hside; assumption) hX). }
  assert (hb : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
    (w_projection_predicate X sSProp) sSProp md id
    (case_motive predctx (w_projection_predicate X sSProp)) [mk_branch bctx (tRel #|pre|)]).
  { constructor.
    - unfold wf_branches. rw (irrelevant_ind_singleton hd hrel helim hcd).
      constructor; [apply w_projection_wf_branch|constructor].
    - rw (irrelevant_ind_singleton hd hrel helim hcd).
      constructor; [|constructor]. split; [reflexivity|].
      cbn zeta. rw w_projection_branch_context. split; [exact w_canonical_branch_wf|].
      split; [|exact hbt].
      eapply type_Cumul; [exact hv'|exact hbt|]. apply cumul_Sym. exact hbeta. }
  pose proof (hi := case_predicate_ctx_inst (ci := ci_br) (p := w_projection_predicate X sSProp)
    (typing_wf_local hc) hd hside' hc).
  pose proof (hw := typing_wf_local hm).
  destruct (annotated_constant_application hw hi hX) as [hct hcst].
  assert (ht : Σ ;;; Γ |- tCase ci_br (w_projection_predicate X sSProp) c
    [mk_branch bctx (tRel #|pre|)] :
    case_type predctx (w_projection_predicate X sSProp) indices c).
  { exact (type_Case Σ Γ ci_br (w_projection_predicate X sSProp) c _ indices sSProp
      md id hd hm hc hside' hb hct). }
  eapply type_Cumul; [exact ht|exact hX|exact hcst].
Qed.

Let projections Δ := make_projections ci_br c p.(pparams) p.(pindices) p.(puinst)
  p.(pcontext) bctx cbctx Δ.

Lemma w_projections_subslet (Δ : context) :
  forall pre, cbctx = pre ++ Δ ->
  ∑ s, context_subst Δ (List.rev (projections Δ)) s × subslet Σ Γ s Δ.
Proof using All.
  induction Δ as [|[na [b|] A sd] rest ih]; intros pre he.
  - exists []. split; constructor.
  - destruct (ih (pre ++ [vdef na sd b A]) ltac:(rw he -app_assoc; reflexivity))
      as [s [hcs hs]].
    assert (hjd : lift_typing typing Σ (Γ ,,, rest) (j_decl_s (vdef na sd b A) (Some sd))).
    { pose proof (hw := hwcb). rw he /app_context -app_assoc in hw.
      exact (All_local_env_tip (All_local_env_app_inv hw).1).2. }
    exists (subst0 s b :: s). split.
    + exact (context_subst_def _ _ _ na sd b A hcs).
    + eapply cons_let_def; [exact hs|].
      exact (substitution (Δ := []) hs (unlift_TermTyp hjd)).
  - destruct (ih (pre ++ [vass na sd A]) ltac:(rw he -app_assoc; reflexivity))
      as [s [hcs hs]].
    pose proof (hp := irrelevant_branch_fields (p := p) hd hrel helim hcd hfields ha).
    change (assumptions_prop cbctx) in hp. rw he in hp.
    apply Forall_app in hp as [_ hp].
    pose proof (Forall_inv hp) as hdprop. pose proof (Forall_inv_tail hp) as hp0.
    assert (esd : sd = sSProp) by exact (hdprop eq_refl). subst sd.
    assert (hjd : lift_typing typing Σ (Γ ,,, rest) (j_decl_s (vass na sSProp A) (Some sSProp))).
    { pose proof (hw := hwcb). rw he /app_context -app_assoc in hw.
      exact (All_local_env_tip (All_local_env_app_inv hw).1).2. }
    eexists. split.
    + exact (context_subst_ass _ _ _ na sSProp A _ hcs).
    + eapply cons_let_ass; [exact hs|].
      cbn [projections make_projections].
      pose proof (ex := context_subst_subst_expand_lets _ _ _ A 0 hcs).
      rw List.rev_involutive in ex. rw -ex.
      rw -(case_predicate_context_length (ci := ci) (mdecl := md) (idecl := id) (p := p) ltac:(destruct hside; assumption)).
      replace (#|cbctx| - S #|rest|) with #|pre| by (rw he length_app /=; lia).
      exact (w_projection_field_typing pre rest na A s he hp0 hs (unlift_TypUniv hjd)).
Qed.

End WalkMatches.

Lemma assumption_context_alpha {Γ Δ} : eq_context_upto_names Γ Δ -> assumption_context Δ -> assumption_context Γ.
Proof.
  intro e. induction e as [|d d' Γ Δ hd e ih]; intro a; [constructor|].
  inversion a as [|na s0 t0 Δ0 a']; subst.
  pose proof (eb := eq_decl_upto_names_body hd). cbn in eb.
  destruct d as [na' [b|] t' s']; cbn in eb; [discriminate|].
  constructor. exact (ih a').
Qed.

(** ** The generic case: parameters, indices and scrutinee as variables

    The projections are injected closed by the values of the scrutinee,
    the indices and the parameters, so their open forms are typed in the
    context [gΘ] of those variables: the inductive's instantiated
    telescope and the scrutinee's binder. *)
Section Generic.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices))
  (haa : assumption_context cd.(cstr_args)).

Definition gtel := ind_telescope md id u.
Definition gself := vass (mkBindAnn nAnon id.(ind_relevance)) (id.(ind_sort)@[u])
  (tInd ci.(ci_ind) u (to_extended_list gtel)).
Definition gΘ := gtel ,, gself.
Definition gE := map (lift0 1) (to_extended_list gtel).
Definition gpp := firstn (context_assumptions md.(ind_params)) gE.
Definition gpi := skipn (context_assumptions md.(ind_params)) gE.

Lemma g_tel_assum : assumption_context gtel.
Proof.
  unfold gtel, ind_telescope. apply projection_assumption_context_instance.
  induction hia; cbn; [exact hpa|now constructor].
Qed.

Lemma g_wf_tel : wf_local Σ gtel.
Proof.
  pose proof (w := (conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil (proj1 hd) hu).1).
  now rw app_context_nil_l in w.
Qed.

Lemma g_wf : wf_local Σ gΘ.
Proof.
  apply All_local_env_snoc; [exact g_wf_tel|].
  pose proof (ht := inductive_telescope_variables wfΣ (proj1 hd) hu).
  repeat split. exists (id.(ind_sort)@[u]). cbn. split; [exact ht|]. split; [reflexivity|]. cbn.
  change (relevance_of_sort (subst_instance_sort u (ind_sort id)) = ind_relevance id). rw relevance_subst_eq.
  exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) (proj1 hd)).2).
Qed.

Lemma g_ind_inst : ctx_inst (typing Σ) gΘ (gpp ++ gpi) (List.rev gtel).
Proof.
  unfold gpp, gpi. rw firstn_skipn.
  pose proof (closedT := closed_wf_local wfΣ g_wf_tel).
  pose proof (self := ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) g_wf_tel localenv_nil).
  rw app_context_nil_l in self.
  pose proof (wTT := weaken_wf_local (wfΣ := wfΣ) gtel g_wf_tel g_wf_tel).
  pose proof (wΘT := weaken_wf_local (wfΣ := wfΣ) gΘ g_wf g_wf_tel).
  assert (wΘT' : wf_local Σ (gtel ,,, [gself] ,,, lift_context #|[gself]| 0 gtel)).
  { rw (closed_ctx_lift 1 0 gtel closedT). exact wΘT. }
  pose proof (l := ctx_inst_lift_end (Δ := [gself]) wTT g_wf wΘT' g_tel_assum self).
  rw (closed_ctx_lift 1 0 gtel closedT) in l. exact l.
Qed.

Lemma g_params : ctx_inst (typing Σ) gΘ gpp (List.rev md.(ind_params)@[u]).
Proof.
  pose proof (ii := g_ind_inst).
  unfold gtel, ind_telescope in ii.
  rw subst_instance_app_ctx /app_context rev_app_distr in ii.
  destruct (ctx_inst_app_inv ii) as [dom _].
  assert (len : #|gpp| = context_assumptions (List.rev md.(ind_params)@[u])).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
    unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app. lia. }
  rw -len firstn_app firstn_all Nat.sub_diag in dom. cbn [firstn] in dom. rw app_nil_r in dom.
  exact dom.
Qed.

Definition gk := #|cd.(cstr_args)|.
Definition gcanon := inst_case_context gpp u (cstr_branch_context ci.(ci_ind) md cd).
Definition gcidx := map (subst (List.rev gpp) gk)
  (map (expand_lets_k (ind_params md)@[u] gk) (map (subst_instance u) cd.(cstr_indices))).
Definition gcstr := tConstruct ci.(ci_ind) 0 u (map (lift0 gk) gpp ++ to_extended_list cd.(cstr_args)).

Lemma g_canon_length : #|gcanon| = gk.
Proof. unfold gcanon, gk. now rw inst_case_context_length cstr_branch_context_length. Qed.

Lemma g_cstr_tel_wf : wf_local Σ (gΘ ,,, (ind_params md)@[u] ,,, (cstr_args cd)@[u]).
Proof.
  pose proof (w := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in w.
  pose proof (w' := weaken_wf_local (wfΣ := wfΣ) gΘ g_wf w).
  unfold cstr_telescope in w'. now rw app_context_assoc in w'.
Qed.

Lemma g_canon_wf : wf_local Σ (gΘ ,,, gcanon).
Proof. exact (recovered_declaration_context_wf wfΣ g_params g_cstr_tel_wf). Qed.

Lemma g_gpp_length : #|gpp| = #|md.(ind_params)|.
Proof.
  unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
  unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app.
  rw (context_assumptions_context hpa). lia.
Qed.

Lemma g_cstr_typing : typing Σ (gΘ ,,, gcanon) gcstr
  (tInd ci.(ci_ind) u (map (lift0 gk) gpp ++ gcidx)).
Proof.
  pose proof (wtel := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in wtel. unfold cstr_telescope in wtel.
  pose proof (walk := inst_self_walk (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ haa) wtel g_wf g_params).
  assert (canon : gcanon = subst_context (List.rev gpp) 0 (cd.(cstr_args))@[u]).
  { unfold gcanon, inst_case_context, cstr_branch_context.
    now rw (expand_lets_ctx_assumption_context _ _ hpa). }
  pose proof (wI := g_canon_wf). rw canon in wI.
  specialize (walk wI).
  rw subst_instance_length /to_extended_list to_extended_list_k_subst
    PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  pose proof (ty := type_Construct Σ _ ci.(ci_ind) 0 u _ md id cd wI hd hu walk).
  rw -canon in ty. unfold gcstr, gk.
  rw (ComputationalSoundness.cstr_node_type_aligned _ _ _ _ _ _) in ty.
  { rw length_map (context_assumptions_context hpa).
    exact g_gpp_length. }
  rw (cstr_node_indices_canonical hd hpa haa g_gpp_length) in ty.
  exact ty.
Qed.

Lemma g_conclusion : typing Σ (gΘ ,,, gcanon)
  (tInd ci.(ci_ind) u (map (lift0 gk) gpp ++ gcidx)) (tSort id.(ind_sort)@[u]).
Proof. exact (recovered_branch_conclusion wfΣ g_wf hd hu g_params). Qed.

Section GenericPredicate.
Context (pctx : list context_decl)
  (hpctx : eq_context_upto_names pctx (ind_predicate_context ci.(ci_ind) md id))
  (hnames : Forall2 (fun na decl => eq_binder_annot na decl.(decl_name))
     (forget_types pctx) (idecl_binder id :: id.(ind_indices)))
  (ps : sort) (hnpars : md.(ind_npars) = ci.(ci_npar))
  (helimps : is_allowed_ind_elimination id.(ind_kelim) ps)
  (hrelps : isSortRel ps ci.(ci_relevance))
  (hcofin : isCoFinite md.(ind_finite) = false) (hnoeta : eta_record id = false).

Definition gp : predicate term :=
  {| pparams := gpp; pindices := gpi; psort := ps; puinst := u; pcontext := pctx; preturn := tRel 0 |}.

Lemma g_npars : #|gpp| = md.(ind_npars).
Proof.
  rw -(onNpars (on_declared_inductive (wfΣ := wfΣ) (proj1 hd)).1).
  unfold gpp. rw length_firstn. unfold gE. rw length_map /to_extended_list to_extended_list_k_length.
  unfold gtel, ind_telescope. rw context_assumptions_subst_instance context_assumptions_app. lia.
Qed.

Lemma g_shape : wf_predicate md id gp.
Proof. split; [exact g_npars|exact hnames]. Qed.

Lemma g_head : typing Σ (gΘ ,,, inst_case_context gpp u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
  (tInd ci.(ci_ind) u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) gpp ++
    to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
  (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (wI := recovered_index_context_wf wfΣ g_wf (proj1 hd) hu g_params).
  rw (expand_lets_ctx_assumption_context _ _ hpa) in wI |- *.
  eapply (type_Ind Σ _ _ u _ md id); [exact wI|exact (proj1 hd)|exact hu|].
  pose proof (wtel := g_wf_tel). unfold gtel, ind_telescope in wtel.
  rw subst_instance_app_ctx in wtel.
  pose proof (walk := inst_self_walk (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ hia) wtel g_wf g_params wI).
  unfold ind_telescope. rw subst_instance_app_ctx.
  rw subst_instance_length /to_extended_list to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  exact walk.
Qed.

Lemma g_pctx_wf : wf_local Σ (gΘ ,,, case_predicate_context ci.(ci_ind) md id gp).
Proof.
  exact (recovered_cached_predicate_context_wf wfΣ
    (recovered_predicate_context_wf wfΣ g_wf (proj1 hd) hu g_params g_head) hpctx).
Qed.

Lemma g_side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ gΘ ci gp ps md id gpi
  (case_predicate_context ci.(ci_ind) md id gp).
Proof.
  constructor; try assumption; try reflexivity.
  - exact g_shape.
  - exact g_pctx_wf.
  - exact g_ind_inst.
Qed.

Lemma g_walk : ctx_inst (typing Σ) (gΘ ,,, gcanon) (gcidx ++ [gcstr])
  (List.rev (lift_context gk 0 (case_predicate_context ci.(ci_ind) md id gp))).
Proof.
  pose proof (concl := g_conclusion). pose proof (cstr := g_cstr_typing).
  rw -g_canon_length in concl, cstr |- *.
  exact (reconstructed_branch_spine wfΣ (Γ := gΘ) (p := gp) (Δ := gcanon)
    (proj1 hd) g_shape hu hpctx g_pctx_wf g_canon_wf concl cstr).
Qed.

Context (br : branch term)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (hrel : id.(ind_relevance) = Irrelevant)
  (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s)
  (hfields : constructor_fields_are_proofs cd = true).

Definition gcb := (case_branch_type ci.(ci_ind) md id gp br
  (case_motive (case_predicate_context ci.(ci_ind) md id gp) gp) 0 cd).1.
Definition gprojs := make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
  (tRel 0) gpp gpi u pctx (cstr_branch_context ci.(ci_ind) md cd) gcb gcb.

Lemma g_scrutinee : typing Σ gΘ (tRel 0) (tInd ci.(ci_ind) u (gpp ++ gpi)).
Proof.
  pose proof (h := type_Rel Σ gΘ 0 gself g_wf eq_refl).
  unfold gpp, gpi. rw firstn_skipn. exact h.
Qed.

Lemma g_cb_wf : wf_local Σ (gΘ ,,, gcb).
Proof. exact (recovered_constructor_context_wf wfΣ (p := gp) g_wf hd hu g_params hbr). Qed.

Lemma g_cb_assum : assumption_context gcb.
Proof.
  unfold gcb. rw case_branch_type_fst (case_branch_context_eq hbr).
  unfold inst_case_branch_context, inst_case_context.
  apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
  apply (assumption_context_alpha hbr). unfold cstr_branch_context.
  rw (expand_lets_ctx_assumption_context _ _ hpa). exact haa.
Qed.

Lemma g_projs_subslet : subslet Σ gΘ gprojs gcb.
Proof.
  destruct (w_projections_subslet (p := gp) (proj1 hd) (proj2 hd) hrel helim g_scrutinee g_side hbr g_cb_wf hfields
    g_walk gcb [] eq_refl) as [σ [cs sl]].
  assert (len : #|gcb| = #|List.rev gprojs|).
  { unfold gprojs. rw List.length_rev make_projections_length. exact (eq_sym (context_assumptions_context g_cb_assum)). }
  pose proof (cs' := context_subst_assumption_context gcb (List.rev gprojs) g_cb_assum len).
  rw List.rev_involutive in cs'.
  rw -(context_subst_fun cs cs'). exact sl.
Qed.

End GenericPredicate.

End Generic.

(** ** The step's toolkit *)

Lemma mkApps_inj_len (x y : term) l l' : #|l| = #|l'| -> mkApps x l = mkApps y l' -> x = y.
Proof.
  induction l as [|a l ih] in x, y, l' |- *; destruct l' as [|b l']; cbn; try discriminate; [easy|].
  intros len e. injection len as len. pose proof (ih _ _ _ len e) as h. now injection h.
Qed.

(** The frames of a held value determine its head: the head of a lifted
    term under the same frames is the lifted head. *)
Lemma frames_lift_unique {Γ Γ' x K t} (fr : frames_of Γ x K t) :
  forall x' t' n k, frames_of Γ' x' K t' -> t' = lift n k t -> x' = lift n k x.
Proof.
  induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih];
    intros x' t' n k fr' e.
  - inversion fr'; subst. reflexivity.
  - inversion fr'; subst.
    match goal with h : L.frames_of _ _ _ _ _ |- _ => pose proof (ih _ _ _ _ h eq_refl) as e end.
    rw lift_mkApps in e. refine (mkApps_inj_len _ _ _ _ _ e).
    match goal with h : Forall2 _ vs (map aa_arg ?a) |- _ =>
      pose proof (l1 := Forall2_length hvs); pose proof (l2 := Forall2_length h) end.
    rw !length_map in l1, l2 |- *. lia.
  - inversion fr'; subst;
    match goal with h : L.frames_of _ _ _ _ _ |- _ => pose proof (ih _ _ _ _ h eq_refl) as e end;
    cbn in e; now injection e.
  - inversion fr'; subst;
    match goal with h : L.frames_of _ _ _ _ _ |- _ => pose proof (ih _ _ _ _ h eq_refl) as e end;
    cbn in e; now injection e.
  - inversion fr'; subst;
    match goal with h : L.frames_of _ _ _ _ _ |- _ => pose proof (ih _ _ _ _ h eq_refl) as e end;
    cbn in e; now injection e.
Qed.

(** Weakening a conversion by a context. *)
Lemma cumul_lift_ctx {Γ Δ M N T}
  (wf : wf_local Σ (Γ ,,, Δ)) (c : cumulSpec0 typing Σ Γ Conv M N T) :
  cumulSpec0 typing Σ (Γ ,,, Δ) Conv (lift0 #|Δ| M) (lift0 #|Δ| N) (lift0 #|Δ| T).
Proof.
  pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
  exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := Δ) wf cl c).
Qed.

Lemma ctx_ok_app {Γ Δ} :
  L.ctx_ok declarations P Γ -> assumptions Δ -> L.ctx_ok declarations P (Γ ,,, Δ).
Proof.
  induction Δ as [|d Δ ih]; intros c a; [exact c|].
  inversion a as [|? ? hd a']; subst.
  destruct d as [na bd A s]. cbn in hd. subst bd.
  exact (L.ctx_ok_push P (Γ ,,, Δ) na s A (ih c a')).
Qed.

Lemma assumptions_of_assumption_context Δ : assumption_context Δ -> assumptions Δ.
Proof. induction 1; constructor; [reflexivity|assumption]. Qed.

Lemma env_lets_assumptions d Ξ e : assumptions Ξ -> L.env_lets P d Ξ e.
Proof.
  intros a i decl b hn hb. apply nth_error_In in hn.
  rw (proj1 (Forall_forall _ _) a decl hn) in hb. discriminate hb.
Qed.

(** The fresh levels of an assumption context entered at depth [#|Γ|]. *)
Lemma holds_fresh_ctx {Γ Δ} :
  L.ctx_ok declarations P Γ -> assumption_context Δ -> wf_local Σ (Γ ,,, Δ) ->
  forall j, j < #|Δ| -> holds P (Γ ,,, Δ) (L.fresh P (#|Γ| + j)) (tRel (#|Δ| - 1 - j)).
Proof.
  intros c a. induction a as [|na s0 A Δ a ih]; intros wf j lt; cbn in lt; [lia|].
  pose proof (wf0 := fst (All_local_env_tip wf)).
  destruct (Nat.eq_dec j #|Δ|) as [->|ne].
  - cbn [length]. replace (S #|Δ| - 1 - #|Δ|) with 0 by lia.
    replace (#|Γ| + #|Δ|)%nat with #|Γ ,,, Δ| by (rw app_context_length; lia).
    exact (L.fresh_holds P (Γ ,,, Δ) na s0 A (ctx_ok_app c (assumptions_of_assumption_context _ a)) wf).
  - pose proof (h := ih wf0 j ltac:(lia)).
    pose proof (h1 := holds_lift1 wfΣ hInj translated P h wf). cbn [lift] in h1.
    simpl in h1. cbn [length]. replace (S #|Δ| - 1 - j)%nat with (S (#|Δ| - 1 - j))%nat by lia.
    exact h1.
Qed.

(** Pointwise conversions of an instance of an assumption context to
    witnesses: the two instances are related ([conv_subslet]). *)
Lemma conv_subslet_pointwise {Γ Δ s ws} :
  assumption_context Δ -> wf_local Σ (Γ ,,, Δ) -> subslet Σ Γ s Δ ->
  All2 (fun a w => ∑ B, cumulSpec0 typing Σ Γ Conv a w B) s ws ->
  conv_subslet (Σ := Σ) Γ s ws Δ.
Proof.
  induction Δ as [|d Δ ih] in s, ws |- *; intros a wf sl rel.
  - depelim sl. depelim rel. constructor.
  - assert (a' : assumption_context Δ) by now inversion a.
    assert (hd : decl_body d = None) by now inversion a.
    destruct d as [na bd A s0]. cbn in hd. subst bd.
    depelim sl. depelim rel.
    match goal with h : ∑ B, cumulSpec0 _ _ _ _ t ?y B |- _ => destruct h as [B c] end.
    specialize (ih s1 l' a').
    pose proof (wf0 := fst (All_local_env_tip wf)).
    pose proof (hA := unlift_TypUniv (All_local_env_tip wf).2). cbn in hA.
    pose proof (rest := ih wf0 sl rel).
    pose proof (wfΓ := fst (All_local_env_app_inv wf)).
    pose proof (c' := conv_retarget (wfΣ := wfΣ) c t0).
    pose proof (hw := (cumul_typing wfΣ _ Conv _ _ _ c').2).
    pose proof (cT := typing_subst_congr_list (wfΣ := wfΣ) wfΓ rest hA). cbn [subst] in cT.
    refine (conv_subslet_ass Γ Δ _ _ na s0 A t y rest t0 _ c').
    exact (typing_conv_type wfΣ hw cT).
Qed.

Lemma Forall2_of_nth {X Y} (R : X -> Y -> Prop) (l : list X) (l' : list Y) :
  #|l| = #|l'| -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> R a b) -> Forall2 R l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; try discriminate; intros len h.
  - constructor.
  - constructor; [exact (h 0 a b eq_refl eq_refl)|].
    apply ih; [lia|]. intros k a' b'. exact (h (S k) a' b').
Qed.

(** Substituting the variables themselves is the identity. *)
Lemma subst_rels_id m k t : closedn (k + m) t -> subst (map tRel (seq 0 m)) k t = t.
Proof.
  intro cl. rw subst_inst_aux. transitivity (inst ids t); [|apply subst_ids].
  apply (inst_ext_closed _ _ (k + m)); [|exact cl].
  intros x hx. unfold up, subst_fn. destruct (k <=? x) eqn:le; [|reflexivity].
  apply Nat.leb_le in le.
  rw nth_error_map (nth_error_seq_lt 0 m (x - k) ltac:(lia)). cbn. unfold ids. f_equal. lia.
Qed.

Lemma rev_map_seq {X} (f : nat -> X) m :
  List.rev (map f (seq 0 m)) = map (fun i => f (m - 1 - i)%nat) (seq 0 m).
Proof.
  induction m as [|m ih]; [reflexivity|].
  transitivity (List.rev (map f (seq 0 m ++ [(0 + m)%nat]))); [now rw -seq_S|].
  rw map_app rev_app_distr ih. cbn [map List.rev app seq].
  rw -seq_shift map_map. replace (S m - 1 - 0)%nat with m by lia. f_equal.
  apply map_ext. intro i. f_equal. lia.
Qed.

Lemma vrels_rev m off : vrels m off = List.rev (map (fun j => Ast.tRel (off + j)) (seq 0 m)).
Proof.
  unfold vrels. rw (rev_map_seq (fun j => Ast.tRel (off + j)) m). apply map_ext_in.
  intros i hi. apply in_seq in hi. f_equal. lia.
Qed.

Lemma nth_error_vfresh_env_rev d o i :
  i < o -> nth_error (vfresh_env P d o) i = Some (L.fresh P (d + (o - 1 - i))).
Proof.
  intro lt. unfold vfresh_env.
  pose proof (e := nth_error_rev (map (fun j => L.fresh P (d + j)) (seq 0 o)) (o - 1 - i)
    ltac:(rw length_map length_seq; lia)).
  rw length_map length_seq in e. replace (o - S (o - 1 - i))%nat with i in e by lia.
  rw -e nth_error_map (nth_error_seq_lt 0 o (o - 1 - i) ltac:(lia)). reflexivity.
Qed.

Lemma vfresh_env_length d o : #|vfresh_env P d o| = o.
Proof. unfold vfresh_env. now rw List.length_rev length_map length_seq. Qed.

(** An open term of a parameter-instantiated assumption telescope [Δ0 ,,, R]
    injected under the fresh levels of [R] and the parameters' values:
    its value means the term at the actual parameters (origin). *)
Lemma inject_inst {Γ pars pparams Δ0 R t T v} :
  L.ctx_ok declarations P Γ ->
  Forall2 (fun v a => holds P Γ v a) pars pparams ->
  assumption_context Δ0 -> assumption_context R ->
  wf_local Σ (Δ0 ,,, R) ->
  ctx_inst (typing Σ) Γ pparams (List.rev Δ0) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) ->
  typing Σ (Δ0 ,,, R) t T ->
  L.inject P (#|Γ| + #|R|) (vfresh_env P #|Γ| #|R| ++ List.rev pars) (trans t) = Some v ->
  ∥ ∑ T', origin P (Γ ,,, subst_context (List.rev pparams) 0 R) (subst (List.rev pparams) #|R| t) T' v ∥.
Proof.
  intros cok held a0 aR wΞ inst wΓ' ty inj.
  set (R' := subst_context (List.rev pparams) 0 R) in *.
  pose proof (wΓ := fst (All_local_env_app_inv wΓ')).
  assert (aR' : assumption_context R') by exact (assumption_context_subst_ctx (List.rev pparams) 0 R aR).
  assert (lenR : #|R'| = #|R|) by (unfold R'; now rw subst_context_length).
  pose proof (lenp := ctx_inst_length inst).
  rw context_assumptions_rev (context_assumptions_context a0) in lenp.
  pose proof (walk := inst_self_walk a0 aR wΞ wΓ inst wΓ').
  pose proof (wΓ'Ξ := weaken_wf_local (wfΣ := wfΣ) (Γ ,,, R') wΓ' wΞ).
  pose proof (sl := ctx_inst_subslet_assum wΓ'Ξ (assumption_context_app_ctx _ _ a0 aR) walk).
  rw rev_app_distr (rev_to_extended_list_assum _ aR') lenR in sl.
  assert (cok' : L.ctx_ok declarations P (Γ ,,, R')) by exact (ctx_ok_app cok (assumptions_of_assumption_context _ aR')).
  assert (envh : Forall2 (fun v a => holds P (Γ ,,, R') v a)
    (vfresh_env P #|Γ| #|R| ++ List.rev pars) (map tRel (seq 0 #|R|) ++ List.rev (map (lift0 #|R|) pparams))).
  { apply Forall2_app.
    - apply Forall2_of_nth; [now rw vfresh_env_length length_map length_seq|].
      intros k x y hx hy.
      assert (lt : k < #|R|) by (apply nth_error_Some_length in hy; now rw length_map length_seq in hy).
      rw nth_error_vfresh_env_rev in hx; [exact lt|]. injection hx as <-.
      rw nth_error_map (nth_error_seq_lt 0 #|R| k lt) in hy. injection hy as <-.
      pose proof (h := holds_fresh_ctx cok aR' wΓ' (#|R| - 1 - k) ltac:(lia)).
      rw lenR in h. replace (#|R| - 1 - (#|R| - 1 - k))%nat with k in h by lia. exact h.
    - rw -map_rev. apply Forall2_map_right. apply Forall2_rev.
      eapply Forall2_impl; [exact held|]. intros x y h.
      rw -lenR. exact (L.holds_lift env P Γ R' x y h (assumptions_of_assumption_context _ aR') wΓ'). }
  pose proof (ty' := weaken_ctx (wfΣ := wfΣ) (Γ ,,, R') wΓ' ty).
  replace (#|Γ| + #|R|)%nat with #|Γ ,,, R'| in inj by (rw app_context_length; lia).
  destruct (L.inject_holds env P (Γ ,,, R') _ _ (Δ0 ,,, R) t T v cok'
    (env_holds_of_Forall2 P _ _ _ _ envh)
    (env_lets_assumptions _ _ _ (assumptions_of_assumption_context _ (assumption_context_app_ctx _ _ a0 aR)))
    sl ty' inj) as [o].
  rw (subst_params_vars pparams #|R| t) in o.
  { pose proof (cl := subject_closed (wfΣ := wfΣ) ty). rw app_context_length in cl.
    rw lenp. exact cl. }
  constructor. eexists. exact o.
Qed.

(** The declarations a typed case reads (as [annotated_case_parts]), at a
    given declaration. *)
Lemma case_parts_at {Γ ci p c brs B mdecl idecl} :
  typing Σ Γ (tCase ci p c brs) B -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) (tSort p.(psort)) ×
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ×
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs.
Proof.
  intros ht hd.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd' [hp [hc [hs hb]]]]]]].
  assert (md = mdecl /\ id = idecl) as [-> ->].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hs; assumption). rw eps.
  exact (hp, (hc, (hs, hb))).
Qed.

(** The predicate context instantiated at the indices and scrutinee. *)
Lemma case_pred_subslet {Γ ci p c brs B mdecl idecl} :
  typing Σ Γ (tCase ci p c brs) B -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  subslet Σ Γ (List.rev (p.(pindices) ++ [c])) (case_predicate_context ci.(ci_ind) mdecl idecl p) ×
  context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p) (p.(pindices) ++ [c])
    (List.rev (p.(pindices) ++ [c])).
Proof.
  intros ht hd a.
  destruct (case_parts_at ht hd) as [hp [hc [hs hb]]].
  pose proof (hi := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local hc) hd hs hc).
  pose proof (wp := typing_wf_local hp).
  split; [exact (ctx_inst_subslet_assum wp a hi)|].
  pose proof (len := ctx_inst_length hi).
  rw context_assumptions_rev (context_assumptions_context a) in len.
  exact (context_subst_assumption_context _ _ a (eq_sym len)).
Qed.

(** The guard's left side: the return clause at the stored indices and
    the scrutinee ([closure_subst_holds]), a term convertible to the case's
    result type ([case_type_beta]). *)
Lemma guard_left n {Γ ci p c0 brs B mdecl idecl pars inv pred brs' c vl} :
  typing Σ Γ (tCase ci p c0 brs) B -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  @L.case_of cf _ Σ declarations P Γ ci p brs mdecl idecl pars inv pred brs' -> holds P Γ c c0 ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  L.apply n P pred (inv ++ [c]) = Some vl ->
  ∥ ∑ ul, holds P Γ vl ul ×
    cumulSpec0 typing Σ Γ Conv (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p p.(pindices) c0)
      ul (tSort p.(psort)) ∥.
Proof.
  intros ht hd [hpars [hinv [hclos _]]] hc0 a ap.
  destruct (case_parts_at ht hd) as [hp [hc [hs hb]]].
  destruct (case_pred_subslet ht hd a) as [sl cs].
  pose proof (beta := case_type_beta (wfΣ := wfΣ) hd hp hs hc cs).
  pose proof (ty := (cumul_typing wfΣ _ Conv _ _ _ beta).2).
  destruct (L.closure_subst_holds env n P Γ _ pred p.(preturn) (inv ++ [c]) (p.(pindices) ++ [c0]) _ vl
    (hclos (assumptions_of_assumption_context _ a))
    (Forall2_app hinv (Forall2_cons _ _ hc0 (Forall2_nil _))) sl ty ap) as [[ul [hul cul]]].
  exact (sq (ul; (hul, value_trans_chain wfΣ beta cul))).
Qed.

(** The let-freeness test, read on PCUIC contexts. *)
Lemma vno_lets_trans Δ : vno_lets (trans_local Δ) = true -> assumption_context Δ.
Proof.
  induction Δ as [|[na [b|] A s0] Δ ih]; cbn; [constructor|discriminate|].
  intro h. constructor. exact (ih h).
Qed.

Lemma vno_lets_mapi_rec (f : nat -> Ast.term -> Ast.term) (Δ : Ast.Env.context) k :
  vno_lets (mapi_rec (fun i d => TemplateBasicAst.map_decl (f i) d) Δ k) = vno_lets Δ.
Proof.
  unfold vno_lets. induction Δ as [|d Δ ih] in k |- *; [reflexivity|]. cbn.
  destruct d as [na [b|] A]; cbn; [reflexivity|]. apply ih.
Qed.

Lemma vno_lets_abstract kn ninds base u Δ :
  vno_lets (abstract_block_context kn ninds base u Δ) = vno_lets Δ.
Proof.
  unfold abstract_block_context, mapi.
  exact (vno_lets_mapi_rec (fun i => abstract_inductive_block kn ninds (base + (Nat.pred #|Δ| - i)) u) Δ 0).
Qed.

(** The field types the guard enters ([vfield_types]): each injected at
    its own depth, held at a term convertible to the field's type. *)
Lemma vfield_types_ok {Γ Γv pars pparams Δ0 R tys} :
  vctx_ok P Γv Γ -> Forall2 (fun v a => holds P Γ v a) pars pparams ->
  assumption_context Δ0 -> assumption_context R -> wf_local Σ (Δ0 ,,, R) ->
  ctx_inst (typing Σ) Γ pparams (List.rev Δ0) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) ->
  vfield_types P #|Γv| pars (trans_local R) = Some tys ->
  vctx_ok P (tys ++ Γv) (Γ ,,, subst_context (List.rev pparams) 0 R).
Proof.
  intros ok held a0. induction R as [|d R ih] in tys |- *; intros aR wΞ inst wΓ' computed.
  - vrows_in computed; cbn in computed. injection computed as <-. exact ok.
  - assert (aR' : assumption_context R) by now inversion aR.
    assert (hb : decl_body d = None) by now inversion aR.
    destruct d as [na bd A s0]. cbn in hb. subst bd.
    cbn [trans_local map vfield_types] in computed.
    change (map trans_decl R) with (trans_local R) in computed.
    cbn [TemplateBasicAst.decl_type trans_decl BasicAst.decl_type] in computed.
    rw trans_local_length (proj1 (proj2 ok)) in computed.
    destruct (L.inject P _ _ (trans A)) as [ty|] eqn:inj; [|discriminate].
    destruct (vfield_types P #|Γ| pars (trans_local R)) as [rest|] eqn:more; [|discriminate].
    injection computed as <-.
    rw subst_context_snoc0 in wΓ'.
    pose proof (wΓ0 := fst (All_local_env_tip wΓ')).
    pose proof (hA := unlift_TypUniv (All_local_env_tip wΞ).2). cbn in hA.
    pose proof (hA' := unlift_TypUniv (All_local_env_tip wΓ').2). cbn in hA'.
    rw -(proj1 (proj2 ok)) in more.
    pose proof (okR := ih rest aR' (fst (All_local_env_tip wΞ)) inst wΓ0 more).
    destruct (inject_inst (proj1 ok) held a0 aR'
      (fst (All_local_env_tip wΞ)) inst wΓ0 hA inj) as [[T' [U [hU cU]]]].
    pose proof (cU' := conv_retarget (wfΣ := wfΣ) cU hA').
    rw subst_context_snoc0. cbn [subst_decl map_decl vass decl_name decl_body decl_type decl_sort] in wΓ' |- *.
    exact (vctx_ok_push_origin wfΣ hInj translated P okR hU cU' wΓ').
Qed.

(** ** The canonical constructor node at given parameters (the Generic
    section's [g_cstr_typing], at any context and parameters) *)
Section Inst.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  {ck : nat} (hd : declared_constructor Σ (ci.(ci_ind), ck) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (haa : assumption_context cd.(cstr_args))
  {Γ0 : context} {pars0 : list term} (wΓ0 : wf_local Σ Γ0)
  (pinst : ctx_inst (typing Σ) Γ0 pars0 (List.rev md.(ind_params)@[u])).

Definition icanon := inst_case_context pars0 u (cstr_branch_context ci.(ci_ind) md cd).
Definition icidx := map (subst (List.rev pars0) #|cd.(cstr_args)|)
  (map (expand_lets_k (ind_params md)@[u] #|cd.(cstr_args)|) (map (subst_instance u) cd.(cstr_indices))).
Definition icstr := tConstruct ci.(ci_ind) ck u (map (lift0 #|cd.(cstr_args)|) pars0 ++ to_extended_list cd.(cstr_args)).

Lemma i_pars_length : #|pars0| = #|md.(ind_params)|.
Proof.
  pose proof (len := ctx_inst_length pinst).
  rw context_assumptions_rev context_assumptions_subst_instance (context_assumptions_context hpa) in len.
  exact len.
Qed.

Lemma i_cstr_tel_wf : wf_local Σ (Γ0 ,,, (ind_params md)@[u] ,,, (cstr_args cd)@[u]).
Proof.
  pose proof (w := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in w.
  pose proof (w' := weaken_wf_local (wfΣ := wfΣ) Γ0 wΓ0 w).
  unfold cstr_telescope in w'. now rw app_context_assoc in w'.
Qed.

Lemma i_canon_wf : wf_local Σ (Γ0 ,,, icanon).
Proof. exact (recovered_declaration_context_wf wfΣ pinst i_cstr_tel_wf). Qed.

Lemma i_cstr_typing : typing Σ (Γ0 ,,, icanon) icstr
  (tInd ci.(ci_ind) u (map (lift0 #|cd.(cstr_args)|) pars0 ++ icidx)).
Proof.
  pose proof (wtel := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in wtel. unfold cstr_telescope in wtel.
  pose proof (walk := inst_self_walk (projection_assumption_context_instance u _ hpa)
    (projection_assumption_context_instance u _ haa) wtel wΓ0 pinst).
  assert (canon : icanon = subst_context (List.rev pars0) 0 (cd.(cstr_args))@[u]).
  { unfold icanon, inst_case_context, cstr_branch_context.
    now rw (expand_lets_ctx_assumption_context _ _ hpa). }
  pose proof (wI := i_canon_wf). rw canon in wI.
  specialize (walk wI).
  rw subst_instance_length /to_extended_list to_extended_list_k_subst
    PCUICLiftSubst.map_subst_instance_to_extended_list_k in walk.
  pose proof (ty := type_Construct Σ _ ci.(ci_ind) ck u _ md id cd wI hd hu walk).
  rw -canon in ty. unfold icstr.
  rw (ComputationalSoundness.cstr_node_type_aligned _ _ _ _ _ _) in ty.
  { rw length_map (context_assumptions_context hpa). exact i_pars_length. }
  rw (cstr_node_indices_canonical hd hpa haa i_pars_length) in ty.
  exact ty.
Qed.

Lemma i_conclusion : typing Σ (Γ0 ,,, icanon)
  (tInd ci.(ci_ind) u (map (lift0 #|cd.(cstr_args)|) pars0 ++ icidx)) (tSort id.(ind_sort)@[u]).
Proof. exact (recovered_branch_conclusion wfΣ wΓ0 hd hu pinst). Qed.

End Inst.

(** The case head read again after weakening by [Δ]: the same view is the
    view of the lifted term, whose case node is the renamed one. *)
Lemma lifted_case_view {Γ Δ w t n0 ci u pars inv pn pred c brs K p c0 brs0} :
  holds P Γ w t -> L.whnf n0 P w = Some w ->
  L.view P w = (HCase ci u pars (Some inv) pn pred c brs, K) ->
  frames_of Γ (tCase ci p c0 brs0) K t -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  ∥ ∑ brs1 mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    @L.case_of cf _ Σ declarations P (Γ ,,, Δ) ci (rename_predicate (lift_renaming #|Δ| 0) p) brs1
      mdecl idecl pars inv pred brs ∥.
Proof.
  intros held fixed vw fr a wf.
  pose proof (held' := L.holds_lift env P Γ Δ w t held a wf).
  destruct (case_view held' fixed vw) as [[p' [c0' [brs0' [mdecl [idecl [B' [_ [_ [_ [hd [hc [_ [_ fr']]]]]]]]]]]]]].
  pose proof (e := frames_lift_unique fr _ _ _ _ fr' eq_refl).
  rw lift_rename in e. cbn [rename] in e. injection e as ep ec eb.
  rw -ep. exact (sq (brs0'; (mdecl; (idecl; (hd, hc))))).
Qed.

(** Pointwise origins, collected under one squash. *)
Lemma squash_origins {Γ vs ts} :
  Forall2 (fun v a => ∥ ∑ T, origin P Γ a T v ∥) vs ts ->
  ∥ ∑ ws, Forall2 (fun v w => holds P Γ v w) vs ws ×
    All2 (fun a w => ∑ T, cumulSpec0 typing Σ Γ Conv a w T) ts ws ∥.
Proof.
  induction 1 as [|v a vs ts [[T [w [hw cw]]]] _ [[ws [hws cws]]]].
  - exact (sq ([]; (Forall2_nil _, All2_nil))).
  - exact (sq (w :: ws; (Forall2_cons _ _ hw hws, All2_cons (T; cw) cws))).
Qed.

Lemma assumption_context_lift_ctx n k Δ : assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof. exact (assumption_context_lift_context n k Δ). Qed.

(** The guard's right side: the return clause, read at the weakened
    context, at the constructor's indices and the constructor applied to
    the fields; a term convertible to the branch's declared type. *)
Lemma guard_right n {Γ ck ci p c0 brs B mdecl idecl cdecl br pars inv pred brs1 brs' idx cstr vr} :
  typing Σ Γ (tCase ci p c0 brs) B ->
  declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_motive predctx p) ck cdecl in
  let k := #|cdecl.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) k)
    (map (expand_lets_k (ind_params mdecl)@[p.(puinst)] k) (map (subst_instance p.(puinst)) cdecl.(cstr_indices))) in
  let cstrapp := tConstruct ci.(ci_ind) ck p.(puinst) (map (lift0 k) p.(pparams) ++ to_extended_list cdecl.(cstr_args)) in
  @L.case_of cf _ Σ declarations P (Γ ,,, cbty.1) ci (rename_predicate (lift_renaming #|cbty.1| 0) p) brs1
    mdecl idecl pars inv pred brs' ->
  Forall2 (fun v a => ∥ ∑ T, origin P (Γ ,,, cbty.1) a T v ∥) idx indices ->
  ∥ ∑ T, origin P (Γ ,,, cbty.1) cstrapp T cstr ∥ ->
  L.apply n P pred (idx ++ [cstr]) = Some vr ->
  ∥ ∑ ur, holds P (Γ ,,, cbty.1) vr ur × cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2 ur (tSort p.(psort)) ∥.
Proof.
  intros ht hd hbr hpa haa apred predctx cbty k indices cstrapp hcase hidx hcstr ap.
  destruct (case_parts_at ht (proj1 hd)) as [hp [hc [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [_ wfpred cons _ cache _ _ _ _ _ _ _].
  pose proof (pinst := template_case_parameters wfΣ (proj1 hd) hs).
  pose proof (wΓ := typing_wf_local hc).
  assert (cbeq : cbty.1 = inst_case_context p.(pparams) p.(puinst) br.(bcontext)).
  { unfold cbty. rw case_branch_type_fst (case_branch_context_eq hbr). reflexivity. }
  pose proof (wcb := recovered_constructor_context_wf wfΣ (p := p) wΓ hd cons pinst hbr).
  change (wf_local Σ (Γ ,,, cbty.1)) in wcb.
  assert (lencb : #|cbty.1| = k).
  { rw cbeq inst_case_context_length (All2_length hbr) cstr_branch_context_length. reflexivity. }
  assert (alpha : eq_context_upto_names (Γ ,,, icanon (ci := ci) (md := mdecl) (cd := cdecl) (u := p.(puinst)) (pars0 := p.(pparams)))
      (Γ ,,, cbty.1)).
  { rw cbeq. apply All2_app; [|reflexivity]. apply inst_case_context_alpha. now symmetry. }
  pose proof (concl := typing_alpha_context alpha wcb (i_conclusion hd cons wΓ pinst)).
  pose proof (tcstr := typing_alpha_context alpha wcb (i_cstr_typing hd cons hpa haa wΓ pinst)).
  replace #|cdecl.(cstr_args)| with #|cbty.1| in concl, tcstr by exact lencb.
  pose proof (walk := reconstructed_branch_spine wfΣ (Γ := Γ) (p := p) (Δ := cbty.1)
    (proj1 hd) wfpred cons cache (typing_wf_local hp) wcb concl tcstr).
  rw lencb in walk.
  (* the beta step to the branch type *)
  set (Δ := lift_context k 0 predctx) in *.
  assert (aΔ : assumption_context Δ) by exact (assumption_context_lift_ctx _ _ _ apred).
  pose proof (wΔ := weakening_wf_local (Γ'' := cbty.1) (typing_wf_local hp) wcb).
  rw lencb in wΔ. change (wf_local Σ (Γ ,,, cbty.1 ,,, Δ)) in wΔ.
  pose proof (ht' := weakening_typing (wfΣ := wfΣ) (Γ' := predctx) (Γ'' := cbty.1) wcb hp).
  rw lencb in ht'. change (lift k #|predctx| (tSort p.(psort))) with (tSort p.(psort)) in ht'.
  change (typing Σ (Γ ,,, cbty.1 ,,, Δ) (lift k #|predctx| p.(preturn)) (tSort p.(psort))) in ht'.
  assert (hS : typing Σ (Γ ,,, cbty.1 ,,, Δ) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact wΔ|exact (typing_wf_sort wfΣ hp)]. }
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walk ht' hS) as [τ [hτ beta]].
  apply make_context_subst_spec in hτ. rw List.rev_involutive in hτ.
  pose proof (len := ctx_inst_length walk).
  rw context_assumptions_rev (context_assumptions_context aΔ) in len.
  rw (context_subst_fun hτ (context_subst_assumption_context _ _ aΔ (eq_sym len))) in beta.
  assert (eright : mkApps (it_mkLambda_or_LetIn Δ (tSort p.(psort)) (Sort.super p.(psort)) (lift k #|predctx| p.(preturn)))
      (app_spine Δ (Sort.super p.(psort)) (tSort p.(psort)) (indices ++ [cstrapp])) = cbty.2).
  { unfold cbty, case_branch_type, case_branch_type_gen, case_motive. cbn -[lift_context app_spine].
    rw lift_it_mkLambda_or_LetIn Nat.add_0_r. reflexivity. }
  rw eright in beta. cbn [subst] in beta.
  (* the closure, read at the weakened context *)
  destruct hcase as [_ [_ [hclos _]]].
  assert (eΔ : case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate (lift_renaming #|cbty.1| 0) p) = Δ).
  { rw -(rename_case_predicate_context (wfΣ := wfΣ) (proj1 hd) wfpred) rename_context_lift_context lencb. reflexivity. }
  assert (eret : (rename_predicate (lift_renaming #|cbty.1| 0) p).(preturn) = lift k #|predctx| p.(preturn)).
  { cbn. rw lift_rename shiftn_lift_renaming Nat.add_0_r lencb.
    unfold predctx. now rw (case_predicate_context_length (ci := ci) wfpred). }
  rw eΔ eret in hclos. specialize (hclos (assumptions_of_assumption_context _ aΔ)).
  (* the witnesses *)
  destruct (squash_origins hidx) as [[ws [hws cws]]].
  destruct hcstr as [[Tc [wc [hwc cwc]]]].
  pose proof (wΓ' := wcb).
  assert (slτ : subslet Σ (Γ ,,, cbty.1) (List.rev (indices ++ [cstrapp])) Δ)
    by exact (ctx_inst_subslet_assum wΔ aΔ walk).
  assert (rel : All2 (fun a w => ∑ T, cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv a w T)
      (List.rev (indices ++ [cstrapp])) (List.rev (ws ++ [wc]))).
  { apply All2_rev. apply All2_app; [exact cws|]. constructor; [exact (Tc; cwc)|constructor]. }
  pose proof (csl := conv_subslet_pointwise aΔ wΔ slτ rel).
  pose proof (congr := typing_subst_congr_list (wfΣ := wfΣ) wΓ' csl ht'). cbn [subst] in congr.
  pose proof (tyr := (cumul_typing wfΣ _ Conv _ _ _ congr).2).
  destruct (L.closure_subst_holds env n P (Γ ,,, cbty.1) Δ pred _ (idx ++ [cstr]) (ws ++ [wc]) _ vr hclos
    (Forall2_app hws (Forall2_cons _ _ hwc (Forall2_nil _))) (conv_subslet_right csl) tyr ap) as [[ur [hur cur]]].
  exact (sq (ur; (hur, value_trans_chain wfΣ beta (value_trans_chain wfΣ congr cur)))).
Qed.

(** ** The projections of the reduct *)

Lemma make_projections_ctx_len ci c pp pi u pctx bctx ctx ctx' args :
  #|ctx| = #|ctx'| ->
  make_projections ci c pp pi u pctx bctx ctx args = make_projections ci c pp pi u pctx bctx ctx' args.
Proof.
  intro e. induction args as [|[na [b|] A s0] args ih]; cbn; [reflexivity|exact ih|]. now rw ih e.
Qed.

(** A substitution commutes with the projections it is applied to. *)
Lemma subst_make_projections ts k ci c pp pi u pctx bctx ctx args :
  assumption_context args -> #|args| <= #|ctx| -> #|ctx| <= #|bctx| ->
  map (subst ts k) (make_projections ci c pp pi u pctx bctx ctx args) =
  make_projections ci (subst ts k c) (map (subst ts k) pp) (map (subst ts k) pi) u pctx bctx ctx
    (subst_context ts k args).
Proof.
  induction args as [|d args ih]; intros a l1 l2; [reflexivity|].
  assert (a' : assumption_context args) by now inversion a.
  assert (hb : decl_body d = None) by now inversion a.
  destruct d as [na bd A s0]. cbn in hb. subst bd.
  cbn [length] in l1.
  assert (eret : subst ts (#|pctx| + k) (lift0 #|pctx| (subst0 (make_projections ci c pp pi u pctx bctx ctx args)
      (expand_lets args A))) =
    lift0 #|pctx| (subst0 (make_projections ci (subst ts k c) (map (subst ts k) pp) (map (subst ts k) pi) u pctx
      bctx ctx (subst_context ts k args)) (expand_lets (subst_context ts k args) (subst ts (#|args| + k) A)))).
  { rw (expand_lets_assumption_context args A a').
    rw (expand_lets_assumption_context (subst_context ts k args) _ (assumption_context_subst_ctx _ _ _ a')).
    rw Nat.add_comm -commut_lift_subst_rec; [lia|].
    rw distr_subst (ih a' ltac:(lia) l2).
    rw make_projections_length (context_assumptions_context a').
    reflexivity. }
  rw subst_context_snoc. unfold snoc.
  cbn [make_projections subst_decl map_decl decl_body decl_type decl_sort option_map].
  rw (List.map_cons (subst ts k)). rw (ih a' ltac:(lia) l2). f_equal.
  cbn [subst]. unfold map_predicate_k, map_branches_k, map_branch_k.
  cbn [pparams pindices psort puinst pcontext preturn bcontext bbody id].
  rw eret subst_rel_lt; [lia|]. now rw subst_context_length.
Qed.


Lemma subst0_cons_lift a l t : subst0 (a :: l) (lift0 1 t) = subst0 l t.
Proof.
  change (a :: l) with ([a] ++ l). rw subst_app_simpl. cbn [length].
  rw -(commut_lift_subst_rec t l 1 0 0 ltac:(lia)).
  exact (simpl_subst_k [a] _ 0 1 eq_refl).
Qed.

(** A substitution longer than the context's free variables. *)
Lemma subst_context_app_closed l l' Δ :
  closedn_ctx #|l| Δ -> subst_context (l ++ l') 0 Δ = subst_context l 0 Δ.
Proof.
  induction Δ as [|d Δ ih]; intro cl; [reflexivity|].
  rw closedn_ctx_cons in cl. move/andP: cl => [clΔ cld].
  change (d :: Δ) with (Δ ,, d). rw !subst_context_snoc0 (ih clΔ). f_equal.
  destruct d as [na [b|] A s0]; cbn in cld |- *; unfold subst_decl, map_decl; cbn.
  - move/andP: cld => [clb clA]. cbn in clb, clA.
    assert (eb : subst (l ++ l') #|Δ| b = subst l #|Δ| b).
    { rw subst_app_simpl (subst_closedn l' _ b); [eapply closed_upwards; [eassumption|lia]|reflexivity]. }
    assert (eA : subst (l ++ l') #|Δ| A = subst l #|Δ| A).
    { rw subst_app_simpl (subst_closedn l' _ A); [eapply closed_upwards; [eassumption|lia]|reflexivity]. }
    now rw eb eA.
  - assert (eA : subst (l ++ l') #|Δ| A = subst l #|Δ| A).
    { rw subst_app_simpl (subst_closedn l' _ A); [eapply closed_upwards; [eassumption|lia]|reflexivity]. }
    now rw eA.
Qed.

Section Reduct.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices)).
Context {apars ainds : list term} {c0 : term}
  (lpars : #|apars| = #|md.(ind_params)|) (linds : #|ainds| = #|id.(ind_indices)|).

Definition rts := c0 :: List.rev (apars ++ ainds).

Lemma r_gE : map (subst0 rts) (gE (md := md) (id := id) (u := u)) = apars ++ ainds.
Proof.
  unfold gE, rts. rw map_map.
  rw (map_ext (fun x => subst0 (c0 :: List.rev (apars ++ ainds)) (lift0 1 x)) (subst0 (List.rev (apars ++ ainds))));
    [intro x; apply subst0_cons_lift|].
  assert (a : assumption_context (gtel (md := md) (id := id) (u := u))) by exact (g_tel_assum hpa hia).
  assert (len : #|gtel (md := md) (id := id) (u := u)| = #|apars ++ ainds|).
  { unfold gtel, ind_telescope. now rw subst_instance_length length_app app_context_length lpars linds Nat.add_comm. }
  exact (context_subst_subst_to_extended_list_k (context_subst_assumption_context _ _ a len)).
Qed.

Lemma r_gpp : map (subst0 rts) (gpp (md := md) (id := id) (u := u)) = apars.
Proof.
  unfold gpp. rw -firstn_map r_gE (context_assumptions_context hpa) -lpars.
  rw firstn_app Nat.sub_diag firstn_all app_nil_r. reflexivity.
Qed.

Lemma r_gpi : map (subst0 rts) (gpi (md := md) (id := id) (u := u)) = ainds.
Proof.
  unfold gpi. rw map_skipn r_gE (context_assumptions_context hpa) -lpars.
  rw skipn_all_app. reflexivity.
Qed.

End Reduct.

Lemma subslet_typed {Γ s Δ} : subslet Σ Γ s Δ -> Forall (fun t => ∥ ∑ T, typing Σ Γ t T ∥) s.
Proof. induction 1; constructor; try assumption; exact (sq (_; t0)). Qed.

(** Terms of a closed telescope [Ξ], injected under an environment of
    values instantiating it: origins of the instantiated terms. *)
Lemma inject_map_origins {Γ Ξ envv ts terms vs} :
  L.ctx_ok declarations P Γ -> @L.env_holds cf _ Σ declarations P Γ Ξ envv ts -> L.env_lets P #|Γ| Ξ envv ->
  subslet Σ Γ ts Ξ -> wf_local Σ Γ ->
  Forall (fun t => ∥ ∑ T, typing Σ Ξ t T ∥) terms ->
  monad_map (L.inject P #|Γ| envv) (map trans terms) = Some vs ->
  Forall2 (fun v a => ∥ ∑ T, origin P Γ a T v ∥) vs (map (subst0 ts) terms).
Proof.
  intros cok eh el sl wΓ typed. induction typed as [|t terms [[T ty]] _ ih] in vs |- *; cbn.
  - intros [= <-]. constructor.
  - destruct (L.inject P #|Γ| envv (trans t)) as [v|] eqn:inj; [|discriminate].
    destruct (monad_map _ (map trans terms)) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. constructor; [|exact (ih _ eq_refl)].
    destruct (L.inject_holds env P Γ envv ts Ξ t T v cok eh el sl (weaken_ctx (wfΣ := wfΣ) Γ wΓ ty) inj) as [o].
    constructor. eexists. exact o.
Qed.

Section Reduct2.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices))
  (haa : assumption_context cd.(cstr_args))
  (pctx : list context_decl)
  (hpctx : eq_context_upto_names pctx (ind_predicate_context ci.(ci_ind) md id))
  (hnames : Forall2 (fun na decl => eq_binder_annot na decl.(decl_name))
     (forget_types pctx) (idecl_binder id :: id.(ind_indices)))
  (ps : sort) (hnpars : md.(ind_npars) = ci.(ci_npar))
  (helimps : is_allowed_ind_elimination id.(ind_kelim) ps)
  (hrelps : isSortRel ps ci.(ci_relevance))
  (hcofin : isCoFinite md.(ind_finite) = false) (hnoeta : eta_record id = false)
  (br : branch term)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (hrel : id.(ind_relevance) = Irrelevant)
  (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s)
  (hfields : constructor_fields_are_proofs cd = true).
Context {apars ainds : list term} {c0 : term}
  (lpars : #|apars| = #|md.(ind_params)|) (linds : #|ainds| = #|id.(ind_indices)|).

Let ts := rts (apars := apars) (ainds := ainds) (c0 := c0).
Let cb := inst_case_context apars u br.(bcontext).

Lemma r_gcb_eq : gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br =
  inst_case_context (gpp (md := md) (id := id) (u := u)) u br.(bcontext).
Proof. unfold gcb. rw case_branch_type_fst (case_branch_context_eq hbr). reflexivity. Qed.

Lemma r_gcb : subst_context ts 0 (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br) = cb.
Proof.
  rw r_gcb_eq. unfold inst_case_context, cb. rw subst_context_comm map_rev.
  rw (r_gpp hpa hia lpars linds).
  apply subst_context_app_closed.
  rw closedn_subst_instance_context (closedn_ctx_alpha hbr) List.length_rev lpars -(context_assumptions_context hpa).
  exact (closedn_ctx_cstr_branch_context (wfΣ := wfΣ) hd).
Qed.

Definition rprojs := make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c0 apars ainds u pctx
  (cstr_branch_context ci.(ci_ind) md cd) cb cb.

Lemma r_projs : map (subst0 ts) (gprojs (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br) = rprojs.
Proof.
  assert (lgcb : #|gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br| = #|cb|).
  { rw r_gcb_eq. unfold cb. now rw !inst_case_context_length. }
  assert (lbctx : #|cb| = #|cstr_branch_context ci.(ci_ind) md cd|).
  { unfold cb. rw inst_case_context_length. exact (All2_length hbr). }
  unfold gprojs. rw (subst_make_projections ts 0); [eapply g_cb_assum; eassumption|lia|lia|].
  rw (r_gpp hpa hia lpars linds) (r_gpi hpa hia lpars linds) r_gcb.
  assert (e0 : subst0 ts (tRel 0) = c0) by (unfold ts, rts; simpl; apply lift0_id).
  rw e0. unfold rprojs. apply make_projections_ctx_len. exact lgcb.
Qed.

Lemma r_cb_assum : assumption_context cb.
Proof.
  unfold cb, inst_case_context.
  apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
  apply (assumption_context_alpha hbr). unfold cstr_branch_context.
  rw (expand_lets_ctx_assumption_context _ _ hpa). exact haa.
Qed.

(** The reduct: the branch closure at the projections' values means a
    term convertible to the iota reduct at the projections. *)
Lemma r_reduct n {Γ p B pars inv pred brs' names b c pvs r} :
  typing Σ Γ (tCase ci p c0 [br]) B ->
  p.(puinst) = u -> p.(pcontext) = pctx -> p.(pparams) = apars -> p.(pindices) = ainds ->
  @L.case_of cf _ Σ declarations P Γ ci p [br] md id pars inv pred brs' ->
  nth_error brs' 0 = Some (names, b) ->
  holds P Γ c c0 ->
  monad_map (L.inject P #|Γ| (c :: List.rev inv ++ List.rev pars))
    (map trans (gprojs (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)) = Some pvs ->
  L.apply n P b (List.rev pvs) = Some r ->
  ∥ ∑ ur T, holds P Γ r ur × cumulSpec0 typing Σ Γ Conv (iota_red 0 p (List.rev rprojs) br) ur T ∥.
Proof.
  intros ht hpu hpc hpp hpi hcase hb0 hc0 inj ap.
  destruct (case_parts_at ht (proj1 hd)) as [hp [hc [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [_ wfpred cons _ cache _ _ hind _ _ _ _].
  pose proof (wΓ := typing_wf_local hc).
  pose proof (pinst := template_case_parameters wfΣ (proj1 hd) hs).
  destruct hcase as [hpars [hinv [_ [_ hbrs]]]].
  rw hpp in hpars, pinst. rw hpi in hinv.
  rw hpu in pinst, cons.
  (* the generic telescope, instantiated *)
  assert (slΘ : subslet Σ Γ ts (gΘ (ci := ci) (md := md) (id := id) (u := u))).
  { unfold gΘ, ts, rts. constructor.
    - rw hpp hpi hpu in hind.
      exact (ctx_inst_subslet_assum (weaken_wf_local (wfΣ := wfΣ) Γ wΓ (g_wf_tel hd hu)) (g_tel_assum hpa hia) hind).
    - cbn [subst gself decl_type vass]. rw -/(subst0 (List.rev (apars ++ ainds)) _).
      assert (a : assumption_context (gtel (md := md) (id := id) (u := u))) by exact (g_tel_assum hpa hia).
      assert (len : #|gtel (md := md) (id := id) (u := u)| = #|apars ++ ainds|).
      { unfold gtel, ind_telescope. now rw subst_instance_length length_app app_context_length lpars linds Nat.add_comm. }
      rw (context_subst_subst_to_extended_list_k (context_subst_assumption_context _ _ a len)).
      rw -hpp -hpi -hpu. exact hc. }
  assert (envh : Forall2 (fun v a => holds P Γ v a) (c :: List.rev inv ++ List.rev pars) ts).
  { unfold ts, rts. rw rev_app_distr. constructor; [exact hc0|].
    apply Forall2_app; apply Forall2_rev; assumption. }
  assert (aΘ : assumption_context (gΘ (ci := ci) (md := md) (id := id) (u := u))).
  { constructor. exact (g_tel_assum hpa hia). }
  pose proof (origins := inject_map_origins (L.holds_ctx P Γ c c0 hc0)
    (env_holds_of_Forall2 P _ _ _ _ envh)
    (env_lets_assumptions _ _ _ (assumptions_of_assumption_context _ aΘ)) slΘ wΓ
    (subslet_typed (g_projs_subslet hd hu hpa hia haa pctx hpctx hnames ps hnpars helimps hrelps hcofin hnoeta br hbr hrel helim hfields))
    inj).
  rw r_projs in origins.
  destruct (squash_origins origins) as [[ws [hws cws]]].
  (* the projections are a substitution of the branch context *)
  assert (cbeq : (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) 0 cd).1 = cb).
  { rw case_branch_type_fst (case_branch_context_eq hbr). unfold inst_case_branch_context, cb. now rw hpp hpu. }
  pose proof (wcb := recovered_constructor_context_wf wfΣ (p := p) wΓ hd (eq_rect_r _ cons hpu)
    (eq_rect_r (fun l => ctx_inst _ _ l _) (eq_rect_r (fun x => ctx_inst _ _ _ (List.rev (ind_params md)@[x])) pinst hpu) hpp) hbr).
  rw (case_branch_context_eq hbr) in wcb. unfold inst_case_branch_context in wcb.
  rw hpp hpu in wcb. change (wf_local Σ (Γ ,,, cb)) in wcb.
  pose proof (wcanon := i_canon_wf hd hu wΓ pinst).
  pose proof (concl := i_conclusion hd hu wΓ pinst).
  pose proof (tcstr := i_cstr_typing hd hu hpa haa wΓ pinst).
  assert (lencanon : #|icanon (ci := ci) (md := md) (cd := cd) (u := u) (pars0 := apars)| = #|cd.(cstr_args)|).
  { unfold icanon. now rw inst_case_context_length cstr_branch_context_length. }
  rw -lencanon in concl, tcstr.
  rw -hpp -hpu in concl, tcstr, wcanon, lencanon. rw -hpu in cons.
  pose proof (walk := reconstructed_branch_spine wfΣ (proj1 hd) wfpred cons cache (typing_wf_local hp) wcanon concl tcstr).
  rw lencanon in walk.
  assert (wcb' : wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) 0 cd).1)) by now rw cbeq.
  destruct (w_projections_subslet (p := p) (proj1 hd) (proj2 hd) hrel helim hc hs hbr wcb' hfields walk _ [] eq_refl)
    as [σ [csσ slσ]].
  rw cbeq in csσ, slσ. rw hpp hpi hpu hpc in csσ.
  change (context_subst cb (List.rev rprojs) σ) in csσ.
  assert (lenp : #|cb| = #|List.rev rprojs|).
  { unfold rprojs. rw List.length_rev make_projections_length. exact (eq_sym (context_assumptions_context r_cb_assum)). }
  pose proof (cs' := context_subst_assumption_context cb (List.rev rprojs) r_cb_assum lenp).
  rw List.rev_involutive in cs'. rw (context_subst_fun csσ cs') in slσ.
  (* the projections against their witnesses *)
  pose proof (csl := conv_subslet_pointwise r_cb_assum wcb slσ cws).
  (* the branch closure *)
  destruct (hbrs 0 names b br cd hb0 eq_refl (proj2 hd)) as [_ hclos].
  rw (case_branch_context_eq hbr) in hclos. unfold inst_case_branch_context in hclos. rw hpp hpu in hclos.
  specialize (hclos (assumptions_of_assumption_context _ r_cb_assum)).
  destruct hb as [_ hall].
  destruct (All2i_nth_error hall (proj2 hd) (eq_refl : nth_error [br] 0 = Some br)) as [_ [_ [hbody _]]].
  rw cbeq in hbody.
  pose proof (congr := typing_subst_congr_list (wfΣ := wfΣ) wΓ csl hbody).
  pose proof (tyr := (cumul_typing wfΣ _ Conv _ _ _ congr).2).
  rw -(List.rev_involutive ws) in tyr, csl.
  destruct (L.closure_subst_holds env n P Γ cb b br.(bbody) (List.rev pvs) (List.rev ws) _ r hclos
    (Forall2_rev _ _ _ _ _ hws) (conv_subslet_right csl) tyr ap) as [[ur [hur cur]]].
  rw List.rev_involutive in cur congr.
  assert (eiota : iota_red 0 p (List.rev rprojs) br = subst0 rprojs br.(bbody)).
  { unfold iota_red. rw skipn_0 List.rev_involutive.
    unfold inst_case_branch_context. rw hpp hpu.
    now rw (expand_lets_assumption_context _ _ r_cb_assum). }
  rw eiota. exact (sq (ur; (_; (hur, value_trans_chain wfΣ congr cur)))).
Qed.


End Reduct2.

(** ** Small facts for the step's bookkeeping *)

Lemma subst_context_rels_id m Δ : closedn_ctx m Δ -> subst_context (map tRel (seq 0 m)) 0 Δ = Δ.
Proof.
  induction Δ as [|d Δ ih]; intro cl; [reflexivity|].
  rw closedn_ctx_cons in cl. move/andP: cl => [clΔ cld].
  change (d :: Δ) with (Δ ,, d). rw subst_context_snoc0 (ih clΔ). f_equal.
  destruct d as [na [b|] A s0]; cbn in cld |- *; unfold subst_decl, map_decl; cbn.
  - move/andP: cld => [clb clA]. rw Nat.add_comm in clb, clA.
    now rw (subst_rels_id m #|Δ| b clb) (subst_rels_id m #|Δ| A clA).
  - rw Nat.add_comm in cld. now rw (subst_rels_id m #|Δ| A cld).
Qed.

Lemma map_seq_shift {X} (f : nat -> X) s n : map f (seq s n) = map (fun j => f (s + j)%nat) (seq 0 n).
Proof.
  induction n as [|n ih] in s |- *; [reflexivity|]. cbn [seq map]. rw Nat.add_0_r. f_equal.
  rw ih. rw -seq_shift map_map. apply map_ext. intro j. f_equal. lia.
Qed.

Lemma to_extended_list_rels Δ : assumption_context Δ ->
  to_extended_list Δ = List.rev (map tRel (seq 0 #|Δ|)).
Proof. intro a. unfold to_extended_list. exact (to_extended_list_k_assum Δ 0 a). Qed.

Lemma vrels_trans_vars Δ : assumption_context Δ -> vrels #|Δ| 0 = map trans (to_extended_list Δ).
Proof.
  intro a. rw (to_extended_list_rels Δ a) vrels_rev map_rev map_map. reflexivity.
Qed.

Lemma ctx_inst_typed {Γ args tel} : ctx_inst (typing Σ) Γ args tel ->
  Forall (fun a => ∥ ∑ T, typing Σ Γ a T ∥) args.
Proof. induction 1; [constructor|constructor; [exact (sq (_; t0))|assumption]|assumption]. Qed.

Lemma monad_map_map {X Y Z} (f : Y -> option Z) (g : X -> Y) l :
  monad_map f (map g l) = monad_map (fun x => f (g x)) l.
Proof. induction l as [|x l ih]; cbn; [reflexivity|]. now rw ih. Qed.

Lemma subst_lifted_vars l k Δ : assumption_context Δ -> #|l| = #|Δ| ->
  map (subst (List.rev l) k) (map (lift0 k) (to_extended_list Δ)) = map (lift0 k) l.
Proof.
  intros a len. rw map_map.
  rw (map_ext (fun x => subst (List.rev l) k (lift0 k x)) (fun x => lift0 k (subst0 (List.rev l) x))).
  { intro x. rw -(commut_lift_subst_rec x (List.rev l) k 0 0 ltac:(lia)). reflexivity. }
  rw -map_map. f_equal.
  exact (context_subst_subst_to_extended_list_k (context_subst_assumption_context Δ l a (eq_sym len))).
Qed.

Lemma subst_ext_vars s k Δ : assumption_context Δ -> #|Δ| <= k ->
  map (subst s k) (to_extended_list Δ) = to_extended_list Δ.
Proof.
  intros a le. rw (to_extended_list_rels Δ a) map_rev map_map. f_equal.
  apply map_ext_in. intros i hi. apply in_seq in hi. apply subst_rel_lt. lia.
Qed.

(** ** The guard's open terms, at the parameters as variables *)
Section Zero.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  {ck : nat} (hd : declared_constructor Σ (ci.(ci_ind), ck) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (haa : assumption_context cd.(cstr_args))
  (br : branch term)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)).

Definition zΔ := (ind_params md)@[u].
Definition zvars := to_extended_list zΔ.
Definition zR := subst_instance u br.(bcontext).

Lemma z_Δ_assum : assumption_context zΔ.
Proof. exact (projection_assumption_context_instance u _ hpa). Qed.

Lemma z_Δ_length : #|zΔ| = #|md.(ind_params)|.
Proof. unfold zΔ. now rw subst_instance_length. Qed.

Lemma z_wfΔ : wf_local Σ zΔ.
Proof.
  pose proof (w := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd hu).
  rw app_context_nil_l in w. unfold cstr_telescope in w.
  exact (All_local_env_app_inv w).1.
Qed.

Lemma z_pinst : ctx_inst (typing Σ) zΔ zvars (List.rev zΔ).
Proof.
  pose proof (h := ctx_inst_closed_self (wfΣ := wfΣ) (Γ := []) z_wfΔ localenv_nil).
  now rw app_context_nil_l in h.
Qed.

Lemma z_rev_vars : List.rev zvars = map tRel (seq 0 #|md.(ind_params)|).
Proof. unfold zvars. rw (to_extended_list_rels _ z_Δ_assum) List.rev_involutive z_Δ_length. reflexivity. Qed.

Lemma z_R_closed : closedn_ctx #|md.(ind_params)| zR.
Proof.
  unfold zR. rw closedn_subst_instance_context (closedn_ctx_alpha hbr) -(context_assumptions_context hpa).
  exact (closedn_ctx_cstr_branch_context (wfΣ := wfΣ) hd).
Qed.

Lemma z_R_eq : inst_case_context zvars u br.(bcontext) = zR.
Proof. unfold inst_case_context. rw z_rev_vars. exact (subst_context_rels_id _ _ z_R_closed). Qed.

Lemma z_R_assum : assumption_context zR.
Proof.
  unfold zR. apply projection_assumption_context_instance.
  apply (assumption_context_alpha hbr). unfold cstr_branch_context.
  rw (expand_lets_ctx_assumption_context _ _ hpa). exact haa.
Qed.

Lemma z_alpha : eq_context_upto_names (zΔ ,,, icanon (ci := ci) (md := md) (cd := cd) (u := u) (pars0 := zvars)) (zΔ ,,, zR).
Proof.
  rw -z_R_eq. apply All2_app; [|reflexivity]. unfold icanon. apply inst_case_context_alpha. now symmetry.
Qed.

Lemma z_wfR : wf_local Σ (zΔ ,,, zR).
Proof. exact (wf_local_alpha_context z_alpha (i_canon_wf hd hu z_wfΔ z_pinst)). Qed.

Lemma z_idx_typed : Forall (fun a => ∥ ∑ T, typing Σ (zΔ ,,, zR) a T ∥)
  (icidx (cd := cd) (md := md) (u := u) (pars0 := zvars)).
Proof.
  pose proof (concl := typing_alpha_context z_alpha z_wfR (i_conclusion hd hu z_wfΔ z_pinst)).
  destruct (inversion_tInd (wfΣ := wfΣ) concl) as [? [? [_ [_ [_ walk]]]]].
  pose proof (all := ctx_inst_typed walk). apply Forall_app in all. exact (proj2 all).
Qed.

Lemma z_cstr_typed : ∥ ∑ T, typing Σ (zΔ ,,, zR) (icstr (ck := ck) (ci := ci) (cd := cd) (u := u) (pars0 := zvars)) T ∥.
Proof. exact (sq (_; typing_alpha_context z_alpha z_wfR (i_cstr_typing hd hu hpa haa z_wfΔ z_pinst))). Qed.

Lemma z_fields {rawmd} (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
  template_fields_context ci.(ci_ind) u rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (vrels #|md.(ind_params)| 0) (map decl_name br.(bcontext)) = Some (trans_local zR).
Proof.
  pose (p0 := {| pparams := zvars; pindices := []; psort := sProp; puinst := u; pcontext := []; preturn := tRel 0 |}).
  pose proof (h := template_fields_context_branch (Γ := zΔ) ci.(ci_ind) md cd rawmd p0 br block hu z_pinst hbr).
  cbn in h. replace (vrels #|md.(ind_params)| 0) with (map trans zvars); [rw h|rw -z_Δ_length; exact (eq_sym (vrels_trans_vars _ z_Δ_assum))].
  unfold inst_case_branch_context. cbn. now rw z_R_eq.
Qed.

Lemma z_idx_inst (pp : list term) :
  map (subst (List.rev pp) #|cd.(cstr_args)|) (icidx (cd := cd) (md := md) (u := u) (pars0 := zvars)) =
  map (subst (List.rev pp) #|cd.(cstr_args)|)
    (map (expand_lets_k (ind_params md)@[u] #|cd.(cstr_args)|) (map (subst_instance u) cd.(cstr_indices))).
Proof.
  unfold icidx. rw map_map. apply map_ext_in. intros y hy. f_equal.
  rw z_rev_vars. apply subst_rels_id.
  apply in_map_iff in hy as [y' [<- hy']]. apply in_map_iff in hy' as [x [<- hx]].
  rw (expand_lets_k_assumption_context _ _ _ (projection_assumption_context_instance u _ hpa)).
  rw closedn_subst_instance.
  pose proof (cl := proj1 (forallb_forall _ _) (declared_constructor_closed_indices (wfΣ := wfΣ) hd) x hx).
  now rw Nat.add_comm.
Qed.

Lemma z_cstr_trans :
  trans (icstr (ck := ck) (ci := ci) (cd := cd) (u := u) (pars0 := zvars)) =
  Ast.mkApps (Ast.tConstruct ci.(ci_ind) ck u)
    (map (Ast.lift #|cd.(cstr_args)| 0) (vrels #|md.(ind_params)| 0) ++
     template_context_arguments (trans_local zR) 0).
Proof.
  unfold icstr. cbn [trans]. rw map_app. f_equal. f_equal.
  - rw map_map. rw (map_ext (fun x => trans (lift0 #|cd.(cstr_args)| x)) (fun x => Ast.lift #|cd.(cstr_args)| 0 (trans x)));
      [intro x; apply trans_lift|].
    rw -map_map -z_Δ_length (vrels_trans_vars _ z_Δ_assum). reflexivity.
  - rw template_context_arguments_trans. f_equal.
    rw (to_extended_list_k_assum zR 0 z_R_assum).
    unfold to_extended_list. rw (to_extended_list_k_assum _ 0 haa).
    unfold zR. rw subst_instance_length (All2_length hbr) cstr_branch_context_length. reflexivity.
Qed.

Lemma z_cstr_inst (pp : list term) : #|pp| = #|md.(ind_params)| ->
  subst (List.rev pp) #|cd.(cstr_args)| (icstr (ck := ck) (ci := ci) (cd := cd) (u := u) (pars0 := zvars)) =
  tConstruct ci.(ci_ind) ck u (map (lift0 #|cd.(cstr_args)|) pp ++ to_extended_list cd.(cstr_args)).
Proof.
  intro len. unfold icstr. cbn [subst]. rw map_app. f_equal. f_equal.
  - unfold zvars. apply subst_lifted_vars; [exact z_Δ_assum|now rw z_Δ_length].
  - apply subst_ext_vars; [exact haa|lia].
Qed.

End Zero.

(** ** The projections' Template terms are the generic ones *)
Section GenTrans.
Context {ci : case_info} {md : mutual_inductive_body} {id : one_inductive_body}
  {cd : constructor_body} {u : Instance.t}
  (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
  (hu : consistent_instance_ext Σ md.(ind_universes) u)
  (hpa : assumption_context md.(ind_params)) (hia : assumption_context id.(ind_indices))
  (haa : assumption_context cd.(cstr_args))
  (pctx : list context_decl) (ps : sort) (br : branch term)
  (hbr : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)).

Lemma g_gE_trans : map trans (gE (md := md) (id := id) (u := u)) =
  List.rev (map (fun j => Ast.tRel (S j)) (seq 0 (#|id.(ind_indices)| + #|md.(ind_params)|))).
Proof.
  unfold gE. rw (to_extended_list_rels _ (g_tel_assum hpa hia)) !map_rev !map_map.
  unfold gtel, ind_telescope. rw subst_instance_length app_context_length. reflexivity.
Qed.

Lemma g_gpp_trans : map trans (gpp (md := md) (id := id) (u := u)) =
  vrels #|md.(ind_params)| (S #|id.(ind_indices)|).
Proof.
  unfold gpp. rw -firstn_map g_gE_trans (context_assumptions_context hpa) seq_app map_app rev_app_distr.
  rw firstn_app List.length_rev length_map length_seq Nat.sub_diag. cbn [firstn]. rw app_nil_r.
  rw firstn_all2; [rw List.length_rev length_map length_seq; lia|].
  rw vrels_rev (map_seq_shift (fun j => Ast.tRel (S j))). reflexivity.
Qed.

Lemma g_gpi_trans : map trans (gpi (md := md) (id := id) (u := u)) = vrels #|id.(ind_indices)| 1.
Proof.
  unfold gpi. rw map_skipn g_gE_trans (context_assumptions_context hpa) seq_app map_app rev_app_distr.
  rw skipn_all_app_eq; [now rw List.length_rev length_map length_seq|].
  rw vrels_rev. reflexivity.
Qed.

Lemma g_fields {rawmd} (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
  template_fields_context ci.(ci_ind) u rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (vrels #|md.(ind_params)| (S #|id.(ind_indices)|)) (map decl_name br.(bcontext)) =
  Some (trans_local (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)).
Proof.
  pose proof (h := template_fields_context_branch (Γ := gΘ (ci := ci) (md := md) (id := id) (u := u))
    ci.(ci_ind) md cd rawmd (gp (md := md) (id := id) (u := u) pctx ps) br block hu (g_params hd hu hpa hia) hbr).
  cbn in h. rw g_gpp_trans in h. rw h.
  unfold gcb. rw case_branch_type_fst (case_branch_context_eq hbr). reflexivity.
Qed.

Lemma g_projs_trans :
  template_make_projections ci
    {| Ast.puinst := u; Ast.pparams := vrels #|md.(ind_params)| (S #|id.(ind_indices)|);
       Ast.pcontext := map decl_name pctx; Ast.preturn := Ast.tRel 0;
       Ast.pinvert := Some (vrels #|id.(ind_indices)| 1) |}
    (Ast.tRel 0)
    (map TemplateBasicAst.decl_name
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args))
    #|trans_local (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)|
    (trans_local (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)) =
  map trans (gprojs (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br).
Proof.
  rw template_constructor_field_names -(template_branch_field_names ci.(ci_ind) md cd).
  rw trans_local_length.
  pose proof (h := template_make_projections_trans ci (tRel 0) (gp (md := md) (id := id) (u := u) pctx ps)
    (cstr_branch_context ci.(ci_ind) md cd) (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)
    (gcb (ci := ci) (md := md) (id := id) (cd := cd) (u := u) pctx ps br)).
  unfold template_erased_predicate in h. cbn in h. rw g_gpp_trans g_gpi_trans in h.
  exact h.
Qed.

End GenTrans.

Lemma assumption_map2_set_binder_name l Δ :
  assumption_context Δ -> assumption_context (map2 set_binder_name l Δ).
Proof.
  intro a. induction a as [|na s0 A Δ a ih] in l |- *; destruct l; cbn; constructor; apply ih.
Qed.

Lemma assumption_predicate_context ind mdecl idecl p :
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  assumption_context (case_predicate_context ind mdecl idecl p).
Proof.
  intros hpa hia. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  apply assumption_map2_set_binder_name. unfold inst_case_context.
  apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
  unfold ind_predicate_context. cbn zeta. constructor.
  now rw (expand_lets_ctx_assumption_context _ _ hpa).
Qed.

Lemma monad_map_inject_comp d e (g : Ast.term -> Ast.term) l :
  monad_map (fun t => L.inject P d e (g t)) l = monad_map (L.inject P d e) (map g l).
Proof. now rw monad_map_map. Qed.

Lemma inject_inst_map {Γ pars pparams Δ0 R terms vs} :
  L.ctx_ok declarations P Γ ->
  Forall2 (fun v a => holds P Γ v a) pars pparams ->
  assumption_context Δ0 -> assumption_context R ->
  wf_local Σ (Δ0 ,,, R) ->
  ctx_inst (typing Σ) Γ pparams (List.rev Δ0) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) ->
  Forall (fun t => ∥ ∑ T, typing Σ (Δ0 ,,, R) t T ∥) terms ->
  monad_map (L.inject P (#|Γ| + #|R|) (vfresh_env P #|Γ| #|R| ++ List.rev pars)) (map trans terms) = Some vs ->
  Forall2 (fun v a => ∥ ∑ T, origin P (Γ ,,, subst_context (List.rev pparams) 0 R) a T v ∥) vs
    (map (subst (List.rev pparams) #|R|) terms).
Proof.
  intros cok held a0 aR wΞ inst wΓ' typed. induction typed as [|t terms [[T ty]] _ ih] in vs |- *; cbn.
  - intros [= <-]. constructor.
  - destruct (L.inject P _ _ (trans t)) as [v|] eqn:inj; [|discriminate].
    destruct (monad_map _ (map trans terms)) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. constructor; [|exact (ih _ eq_refl)].
    exact (inject_inst cok held a0 aR wΞ inst wΓ' ty inj).
Qed.

(** ** The singleton step *)

Lemma lv_singleton_zero : @lv_singleton cf _ Σ declarations oracle P 0.
Proof. intros delta Γ Γv t A w w' hK' _ _ _ _ computed. vrows_in computed; discriminate computed. Qed.

Lemma assumption_branch_context ind mdecl p bctx cdecl :
  assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
  assumption_context (case_branch_context ind mdecl p bctx cdecl).
Proof.
  intros hpa haa. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  apply assumption_map2_set_binder_name. unfold inst_case_context.
  apply assumption_context_subst_ctx. apply projection_assumption_context_instance.
  unfold cstr_branch_context. now rw (expand_lets_ctx_assumption_context _ _ hpa).
Qed.

(** The let-freeness test of the frames ([vframe_lets_ok], C4) gives the
    let-free case frames [plug_holds]/[plug_prefix_holds] ask (v6.9). *)
Lemma case_letfree_of {ci p brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  forall u pars pinv pn pred brs',
  vframe_lets_ok (template_inductive declarations) (FCase ci u pars pinv pn pred brs') = true ->
  L.case_letfree ci p brs mdecl idecl.
Proof.
  intros hd u pars pinv pn pred brs' lf.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hd) as [[rawmd [rawid [[block body] lookup]]]|pending]; [|StagedAgree.agree_pending_contra pending].
  cbn [vframe_lets_ok] in lf. rw lookup in lf.
  move/andP: lf => [/andP [nlp nli] nla].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) in nla.
  split.
  - exact (assumptions_of_assumption_context _ (assumption_predicate_context _ _ _ p hpa hia)).
  - intros i br cdecl _ hc. apply assumptions_of_assumption_context.
    apply (assumption_branch_context _ _ _ _ _ hpa).
    pose proof (h := proj1 (forallb_forall _ _) nla _ (in_map _ _ _ (nth_error_In _ _ hc))).
    apply vno_lets_trans. cbn [Ast.Env.cstr_args trans_constructor_body] in h. now rw vno_lets_abstract in h.
Qed.

Lemma frames_letfree_of {Γ x K t} (D : frames_of Γ x K t) :
  forallb (vframe_lets_ok (template_inductive declarations)) K = true -> L.frames_letfree D.
Proof.
  induction D as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih];
    cbn [L.frames_letfree forallb]; intro lf; try exact I; try exact (ih lf).
  move/andP: lf => [l1 l2]. split; [exact (case_letfree_of hd _ _ _ _ _ _ l1)|exact (ih l2)].
Qed.

(** ** D5′ drop (WP-urp-u8fix): the case frames of a view decode to their nodes

    The singleton step plugs its reduct under the view's frames at every
    case frame, let-bearing or not, as the kernel's [knr] keeps the stack
    after [FCaseInvert].  [L.plug_holds] asks [frames_decoded] of the plugged
    derivation: the decode of each case frame on any scrutinee is the
    translation of its PCUIC node.  It comes from [view_means] (the frames'
    decode on the head's decode is the held term's translation), peeled frame
    by frame from the outside: a case, projection or fixpoint frame is
    injective in its hole, an application frame is when neither side is an
    empty application ([napp0]: decodes and translations never are). *)

Definition napp0 (t : Ast.term) : Prop :=
  match t with Ast.tApp _ [] => False | _ => True end.

Lemma napp0_mkApps_cons t a us : napp0 (Ast.mkApps t (a :: us)).
Proof. destruct t; cbn; try exact I. destruct args; exact I. Qed.

Lemma napp0_mkApps t us : napp0 t -> napp0 (Ast.mkApps t us).
Proof. intros h. destruct us as [|a us]; [exact h|apply napp0_mkApps_cons]. Qed.

Lemma napp0_trans x : napp0 (trans x).
Proof.
  destruct x; cbn [trans]; try exact I; try apply napp0_mkApps_cons; try (apply napp0_mkApps; exact I).
  destruct prim as [? m]; destruct m; cbn; exact I.
Qed.

Definition app_split (t : Ast.term) : Ast.term * list Ast.term :=
  match t with Ast.tApp f l => (f, l) | _ => (t, []) end.

Lemma mkApps_split T a A : Ast.mkApps T (a :: A) = Ast.tApp (fst (app_split T)) (snd (app_split T) ++ a :: A).
Proof. destruct T; reflexivity. Qed.

Lemma app_split_back T : napp0 T ->
  T = match snd (app_split T) with [] => fst (app_split T) | _ :: _ => Ast.tApp (fst (app_split T)) (snd (app_split T)) end.
Proof. destruct T; cbn; try reflexivity. destruct args; [contradiction|reflexivity]. Qed.

Lemma mkApps_inj_napp0 Y Z A : napp0 Y -> napp0 Z -> Ast.mkApps Y A = Ast.mkApps Z A -> Y = Z.
Proof.
  intros hY hZ e. destruct A as [|a A]; [exact e|].
  rw !mkApps_split in e. injection e as e1 e2. apply app_inv_tail in e2.
  pose proof (app_split_back Y hY) as eY. pose proof (app_split_back Z hZ) as eZ.
  rw e1 e2 in eY. exact (eq_trans eY (eq_sym eZ)).
Qed.

Lemma mkApps_last_inj f a b : Ast.mkApps f [a] = Ast.mkApps f [b] -> a = b.
Proof.
  rw !mkApps_split. intros e. injection e as e. apply app_inj_tail in e as [_ e]. exact e.
Qed.

Lemma decodes_trans {Γ vs ts} : Forall2 (fun v a => holds P Γ v a) vs ts -> L.decodes P #|Γ| vs = Some (map trans ts).
Proof.
  induction 1 as [|v a vs ts hv _ ih]; [reflexivity|]. unfold L.decodes in *. cbn [monad_map map].
  rw (L.holds_means P Γ v a hv) ih. reflexivity.
Qed.

Lemma napp0_decode_head d h x : L.decode_head P d h = Some x -> napp0 x.
Proof.
  intros e. destruct h; cbn [L.decode_head] in e; unfold option_map, L.decode_case in e;
    repeat match type of e with
    | context [match ?o with Some _ => _ | None => _ end] => destruct o
    | context [if ?b then _ else _] => destruct b
    end; try discriminate e; injection e as <-; exact I.
Qed.

Lemma napp0_decode_frame d F y z : napp0 y -> L.decode_frame P d F y = Some z -> napp0 z.
Proof.
  intros hy e. destruct F; cbn [L.decode_frame] in e; unfold option_map, L.decode_case in e;
    repeat match type of e with
    | context [match ?o with Some _ => _ | None => _ end] => destruct o
    end; try discriminate e; injection e as <-;
    first [exact (napp0_mkApps _ _ hy)|apply napp0_mkApps_cons|exact I].
Qed.

(** The decode of a case frame slots its scrutinee. *)
Lemma decode_case_slot d ci u pars pinv pnames pred c brs ci0 p0 c0 brs0 :
  L.decode_case P d ci u pars pinv pnames pred c brs = Some (Ast.tCase ci0 p0 c0 brs0) ->
  c0 = c /\ forall c', L.decode_case P d ci u pars pinv pnames pred c' brs = Some (Ast.tCase ci0 p0 c' brs0).
Proof.
  unfold L.decode_case.
  destruct (L.decodes P d pars), (L.decode_closure P d #|pnames| pred), (L.decode_branches P d brs); try discriminate.
  destruct (match pinv with Some l => L.decodes P d l | None => Some [] end); [|discriminate].
  intros e. injection e as <- <- <- <-. split; [reflexivity|]. intros c'. reflexivity.
Qed.

Lemma frames_decoded_peel {Γ x K t} (D : frames_of Γ x K t) :
  forall Y, napp0 Y -> L.decode_frames P #|Γ| K Y = Some (trans t) -> Y = trans x /\ L.frames_decoded D.
Proof.
  induction D as [x|x vs args K t hvs D ih|x p u pars s K t D ih
    |x fixapp na sA sB A B f K t hf D ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc D ih];
    intros Y hY e; cbn [L.decode_frames] in e; cbn [L.frames_decoded].
  - injection e as e. split; [exact e|exact I].
  - destruct (L.decode_frame P #|Γ| (FApp vs) Y) as [Y1|] eqn:e1; [|discriminate].
    destruct (ih Y1 (napp0_decode_frame _ _ _ _ hY e1) e) as [eY1 dD]. split; [|exact dD].
    cbn [L.decode_frame] in e1. rw (decodes_trans hvs) in e1. cbn in e1. injection e1 as e1.
    rw eY1 trans_mkApps map_map in e1.
    exact (mkApps_inj_napp0 _ _ _ hY (napp0_trans x) e1).
  - destruct (L.decode_frame P #|Γ| (FProj p) Y) as [Y1|] eqn:e1; [|discriminate].
    destruct (ih Y1 (napp0_decode_frame _ _ _ _ hY e1) e) as [eY1 dD]. split; [|exact dD].
    cbn [L.decode_frame] in e1. injection e1 as e1. rw eY1 in e1. cbn [trans] in e1. injection e1 as e1. exact e1.
  - destruct (L.decode_frame P #|Γ| (FFix fixapp) Y) as [Y1|] eqn:e1; [|discriminate].
    destruct (ih Y1 (napp0_decode_frame _ _ _ _ hY e1) e) as [eY1 dD]. split; [|exact dD].
    cbn [L.decode_frame] in e1. rw (L.holds_means P Γ fixapp f hf) in e1. cbn in e1. injection e1 as e1.
    rw eY1 in e1. cbn [trans] in e1. exact (mkApps_last_inj _ _ _ e1).
  - destruct (L.decode_frame P #|Γ| _ Y) as [Y1|] eqn:e1; [|discriminate].
    destruct (ih Y1 (napp0_decode_frame _ _ _ _ hY e1) e) as [eY1 dD]. subst Y1.
    cbn [L.decode_frame trans] in e1.
    destruct (decode_case_slot _ _ _ _ _ _ _ _ _ _ _ _ _ e1) as [eY any].
    split; [exact (eq_sym eY)|]. split; [|exact dD].
    intros y. cbn [L.decode_frame]. rw (any (trans y)). reflexivity.
Qed.

(** The frames of a view of a held value are [frames_decoded]. *)
Lemma frames_decoded_of {Γ t v n h K x} (D : frames_of Γ x K t) :
  holds P Γ v t -> L.whnf n P v = Some v -> L.view P v = (h, K) -> L.frames_decoded D.
Proof.
  intros held fixed vw.
  destruct (L.view_means env P Γ t v h K held (is_whnf_at P held fixed) vw) as (X & eX & eK).
  exact (proj2 (frames_decoded_peel D X (napp0_decode_head _ _ _ eX) eK)).
Qed.

(** The same on an outermost suffix [K2] of a view's frames (the quotient
    step plugs its reduct under the frames beyond the application run,
    [ValueDriverSoundQ.lv_quot_step]): the decode of the prefix [K1] on the
    head's decode is no empty application, then [frames_decoded_peel]. *)
Lemma frames_decoded_suffix {Γ t v n h K1 K2 x} (D : frames_of Γ x K2 t) :
  holds P Γ v t -> L.whnf n P v = Some v -> L.view P v = (h, K1 ++ K2) -> L.frames_decoded D.
Proof.
  intros held fixed vw.
  destruct (L.view_means env P Γ t v h _ held (is_whnf_at P held fixed) vw) as (X & eX & eK).
  pose proof (napp0_decode_head _ _ _ eX) as hX. clear eX vw.
  induction K1 as [|F K1 ih] in X, hX, eK |- *; cbn [app L.decode_frames] in eK.
  - exact (proj2 (frames_decoded_peel D X hX eK)).
  - destruct (L.decode_frame P #|Γ| F X) as [Y|] eqn:e1; [|discriminate].
    exact (ih Y eK (napp0_decode_frame _ _ _ _ hX e1)).
Qed.

(** [frames_congr] keeps [frames_decoded] (the frames' PCUIC nodes are the same). *)
Lemma frames_congr_decoded {Γ x K t} (fr : frames_of Γ x K t) :
  forall y, (forall A, typing Σ Γ x A -> cumulSpec0 typing Σ Γ Conv x y A) -> L.frames_decoded fr ->
  ∑ t', ∑ fr' : frames_of Γ y K t', (forall T, typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t t' T) × L.frames_decoded fr'.
Proof.
  induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih];
    intros y hxy dec; cbn [L.frames_decoded] in dec.
  - exists y. unshelve eexists; [constructor|]. split; [exact hxy|exact I].
  - destruct (ih (mkApps y args) (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ x y args hxy) dec)
      as [t' [fr' [conv dec']]].
    exists t'. unshelve eexists; [econstructor; [exact hvs|exact fr']|]. split; [exact conv|exact dec'].
  - destruct (ih (tProj p u pars s y)
      (fun A h => ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ h hxy) dec) as [t' [fr' [conv dec']]].
    exists t'. unshelve eexists; [econstructor; exact fr'|]. split; [exact conv|exact dec'].
  - destruct (ih (tApp na sA sB A B f y)
      (fun T h => ComputationalSoundness.app_argument_comparison_sound wfΣ h (hxy _ (annotated_app_argument h))) dec)
      as [t' [fr' [conv dec']]].
    exists t'. unshelve eexists; [econstructor; [exact hf|exact fr']|]. split; [exact conv|exact dec'].
  - destruct dec as [dc dec].
    destruct (ih (tCase ci p y brs)
      (fun A h => ComputationalSoundness.case_scrutinee_comparison_sound wfΣ h hxy) dec) as [t' [fr' [conv dec']]].
    exists t'. unshelve eexists; [econstructor; [exact hd|exact hc|exact fr']|]. split; [exact conv|].
    cbn [L.frames_decoded]. split; [exact dc|exact dec'].
Qed.

Theorem lv_singleton_step n :
  @lv_reduce cf _ Σ declarations oracle P n ->
  @lv_neutrals cf _ Σ declarations P (G.guard universes oracle P n) ->
  @lv_singleton cf _ Σ declarations oracle P (S n).
Proof.
  intros reduces types delta Γ Γv t A w w' hK' ok typed held [n0 fixed] computed.
  assert (stay : ∥ origin P Γ t A w ∥ /\ whnfd P w).
  { split; [|exists n0; exact fixed]. sq. exists t. exact (held, cumul_Refl typing Σ Γ Conv t A typed). }
  rewrite vsingleton_S in computed. cbn beta iota zeta in computed.
  (* ARCH-S: [w] is a weak head, no weak head re-taken *)
  pose proof (ew0 := L.is_whnf_whnf n P w (is_whnf_at P held fixed)).
  pose proof (fixed0 := ew0).
  destruct (whnf_conv wfΣ hInj translated n P typed held ew0) as [[t0 [held0 ct0]]].
  pose proof (typed0 := (cumul_typing wfΣ _ Conv _ _ _ ct0).2).
  destruct (L.view P w) as [h K] eqn:vw.
  destruct h as [| | | | | | | | |ci u pars [inv|] pn pred c [|[names b] [|]]];
    try (injection computed as <- <-; exact stay).
  rw (vinductive_eq P Γ ci.(ci_ind) (proj1 ok)) in computed.
  destruct (template_inductive declarations ci.(ci_ind)) as [[rmd rid]|] eqn:look; [|discriminate].
  destruct (Ast.Env.ind_relevance rid) eqn:rrel; [injection computed as <- <-; exact stay|].
  destruct (Ast.Env.ind_ctors rid) as [|rcd [|]] eqn:rctors; try (injection computed as <- <-; exact stay).
  destruct (Ast.Env.ind_kelim rid) eqn:rkelim; try (injection computed as <- <-; exact stay).
  destruct (vno_lets (Ast.Env.ind_params rmd) && vno_lets (Ast.Env.ind_indices rid) &&
    vno_fields (Ast.Env.cstr_args rcd)) eqn:nolets; [|discriminate].
  move/andP: nolets => [/andP [nlp nli] nfa].
  (* WP-U7f3b D3: no fields, in particular no lets *)
  assert (nla : vno_lets (Ast.Env.cstr_args rcd) = true) by (destruct (Ast.Env.cstr_args rcd); [reflexivity|discriminate nfa]).
  (* the typed case under the frames *)
  destruct (case_view held0 fixed0 vw) as [[p [c0 [brs0 [mdecl [idecl [B [-> [-> [tcase [declared [hcase [hc0 [_ fr]]]]]]]]]]]]]].
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared) as [[rawmd [rawid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rw lookup' in look. injection look as <- <-.
  pose proof (hrel := eq_trans (eq_sym (template_translated_relevance _ _ _ _ _ _ body)) rrel).
  pose proof (ctors := template_translated_inductive_constructors _ _ _ _ _ _ body).
  rw rctors in ctors.
  destruct (ind_ctors idecl) as [|cdecl [|]] eqn:pctors; try discriminate ctors.
  injection ctors as ecd. subst rcd.
  pose proof (kel := template_translated_elimination _ _ _ _ _ _ body). rw rkelim in kel.
  assert (helim : forall s, is_allowed_ind_elimination idecl.(ind_kelim) s).
  { intro s. rw kel. destruct s; reflexivity. }
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply vno_lets_trans. now rw -(template_translated_parameters _ _ _ block). }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply vno_lets_trans. now rw -(template_translated_indices _ _ _ _ _ _ body). }
  assert (haa : assumption_context cdecl.(cstr_args)).
  { apply vno_lets_trans. cbn [Ast.Env.cstr_args trans_constructor_body] in nla. now rw vno_lets_abstract in nla. }
  assert (hd : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl) by (split; [exact declared|now rw pctors]).
  pose proof hcase as hcase0.
  destruct hcase as [hpars [hinv [hpclos [hlen hbrs]]]].
  destruct brs0 as [|br [|]]; cbn in hlen; try discriminate hlen.
  destruct (case_parts_at tcase declared) as [hp [hc [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [hnpars wfpred cons wfpctx cache helimps hrelps hind hcofin hnoeta _ _].
  pose proof hb as hb0. destruct hb0 as [_ hall].
  assert (hcd : nth_error idecl.(ind_ctors) 0 = Some cdecl) by now rw pctors.
  destruct (All2i_nth_error hall hcd (eq_refl : nth_error [br] 0 = Some br)) as [hbr _].
  destruct (hbrs 0 names b br cdecl eq_refl eq_refl hcd) as [enames hbclos].
  pose proof (pinst := template_case_parameters wfΣ declared hs).
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := ctx_inst_length pinst).
    rw context_assumptions_rev context_assumptions_subst_instance (context_assumptions_context hpa) in l. exact l. }
  assert (linds : #|p.(pindices)| = #|idecl.(ind_indices)|).
  { pose proof (l := ctx_inst_length hind).
    rw context_assumptions_rev length_app /ind_telescope context_assumptions_subst_instance context_assumptions_app
      (context_assumptions_context hpa) (context_assumptions_context hia) in l. lia. }
  assert (lpars' : #|pars| = #|mdecl.(ind_params)|) by (rw (Forall2_length hpars); exact lpars).
  assert (linds' : #|inv| = #|idecl.(ind_indices)|) by (rw (Forall2_length hinv); exact linds).
  set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl) in *.
  assert (cbeq : cbty.1 = subst_context (List.rev p.(pparams)) 0 (zR (u := p.(puinst)) br)).
  { unfold cbty. rw case_branch_type_fst (case_branch_context_eq hbr). reflexivity. }
  pose proof (wcb := recovered_constructor_context_wf wfΣ (p := p) (typing_wf_local hc) hd cons pinst hbr).
  replace (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) with cbty.1 in wcb
    by (unfold cbty; apply case_branch_type_fst).
  assert (acb : assumption_context cbty.1).
  { rw cbeq. exact (assumption_context_subst_ctx _ _ _ (z_R_assum hpa haa br hbr)). }
  assert (lencb : #|cbty.1| = #|cdecl.(cstr_args)|).
  { rw cbeq subst_context_length /zR subst_instance_length (All2_length hbr) cstr_branch_context_length. reflexivity. }
  (* the fields' types *)
  rw lpars' enames (z_fields hd cons hpa br hbr block) in computed.
  destruct (vfield_types P #|Γv| pars (trans_local (zR (u := p.(puinst)) br))) as [tys|] eqn:etys; [|discriminate].
  pose proof (okcb := vfield_types_ok ok hpars (z_Δ_assum hpa) (z_R_assum hpa haa br hbr)
    ltac:(eapply z_wfR; eassumption) pinst ltac:(rw -cbeq; exact wcb) etys).
  rw -cbeq in okcb.
  (* the parameters as variables *)
  pose proof (zpinst := z_pinst hd cons).
  assert (evals : template_parameter_values rawmd p.(puinst) (vrels #|mdecl.(ind_params)| 0) =
    Some (map trans (ctx_inst_sub zpinst))).
  { unfold template_parameter_values. rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance.
    replace (vrels #|mdecl.(ind_params)| 0) with (map trans (zvars (md := mdecl) (u := p.(puinst))));
      [exact (template_context_values_typed zpinst)|].
    rw -(z_Δ_length (md := mdecl) (u := p.(puinst))). exact (eq_sym (vrels_trans_vars _ (z_Δ_assum hpa))). }
  rw evals in computed.
  assert (lenR : #|zR (u := p.(puinst)) br| = #|cdecl.(cstr_args)|).
  { unfold zR. rw subst_instance_length (All2_length hbr). apply cstr_branch_context_length. }
  rw trans_local_length lenR (proj1 (proj2 ok)) in computed.
  destruct (monad_map _ (Ast.Env.cstr_indices _)) as [idx|] eqn:eidx; [|discriminate].
  rw monad_map_inject_comp in eidx.
  pose proof (ti := template_constructor_indices_trans (Σ := Σ) ci.(ci_ind) p.(puinst) mdecl rawmd cdecl
    (zvars (md := mdecl) (u := p.(puinst))) block cons zpinst).
  cbn zeta in ti. rw ti in eidx.
  assert (wR' : wf_local Σ (Γ ,,, subst_context (List.rev p.(pparams)) 0 (zR (u := p.(puinst)) br))) by (rw -cbeq; exact wcb).
  pose proof (hidx := inject_inst_map (proj1 ok) hpars (z_Δ_assum hpa) (z_R_assum hpa haa br hbr)
    ltac:(eapply z_wfR; eassumption) pinst wR' ltac:(eapply z_idx_typed; eassumption) ltac:(rw lenR; exact eidx)).
  rw -cbeq lenR (z_idx_inst hd hpa p.(pparams)) in hidx.
  (* the constructor applied to the fields *)
  match type of computed with context [L.inject P ?d ?e (Ast.mkApps ?f ?l)] =>
    destruct (L.inject P d e (Ast.mkApps f l)) as [cstr|] eqn:ecstr; [|discriminate] end.
  rw -(z_cstr_trans hpa haa br hbr) in ecstr.
  destruct (z_cstr_typed hd cons hpa haa br hbr) as [[Tc tyc]].
  rw -lenR in ecstr.
  pose proof (hcstr := inject_inst (proj1 ok) hpars (z_Δ_assum hpa) (z_R_assum hpa haa br hbr)
    ltac:(eapply z_wfR; eassumption) pinst wR' tyc ecstr).
  rw -cbeq lenR (z_cstr_inst hpa haa _ lpars) in hcstr.
  fold (vreduce (template_universes Σ) oracle P) in computed.
  destruct (L.apply n P pred (inv ++ [c])) as [vl|] eqn:evl; [|discriminate].
  destruct (L.apply n P pred (idx ++ [cstr])) as [vr|] eqn:evr; [|discriminate].
  (* unified-import: the guard also needs every field to be a proof *)
  rw template_constructor_proof_fields in computed.
  destruct (constructor_fields_are_proofs cdecl) eqn:hfields; cbn [andb] in computed.
  2: { destruct (match Ast.Env.ind_indices rawid with [] => Some true | _ => G.guard (template_universes Σ) oracle P n (tys ++ Γv) vl vr end)
         as [g|]; vrows_in computed; cbn in computed; [injection computed as <- <-; exact stay|discriminate]. }
  (* the rule's data *)
  pose (ncc := {| ncc_npars := hnpars; ncc_predicate := wfpred; ncc_instance := cons; ncc_context := cache;
    ncc_elimination := helimps; ncc_relevance := hrelps; ncc_not_cofinite := hcofin; ncc_no_eta := hnoeta;
    ncc_sort := eq_refl |} : normal_case_constraints Σ ci p p.(psort) mdecl idecl).
  pose (d := {| ic_mdecl := mdecl; ic_idecl := idecl; ic_cdecl := cdecl; ic_branch := br;
    ic_declared := declared; ic_relevance := hrel; ic_elimination := helim; ic_one_constructor := pctors;
    ic_one_branch := eq_refl; ic_constraints := ncc; ic_branch_context := hbr |}
    : irrelevant_case_data Σ Γ ci p c0 [br]).
  (* the guard: ARCH-K, from typing on an index-free singleton (the kernel's
     [case_inversion] steps without a conversion); else the engine's verdict *)
  assert (eac : cstr_args cdecl = []).
  { destruct (cstr_args cdecl) as [|a0 l0] eqn:e0; [reflexivity|].
    cbn [Ast.Env.cstr_args trans_constructor_body] in nfa. rw e0 in nfa. discriminate nfa. }
  assert (GU : forall g, (match Ast.Env.ind_indices rawid with [] => Some true | _ => G.guard (template_universes Σ) oracle P n (tys ++ Γv) vl vr end) = Some g -> g = true ->
      ∥ cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d) (tSort p.(psort)) ∥).
  { intros g eg ->. destruct (Ast.Env.ind_indices rawid) as [|ri ris] eqn:eri.
    - assert (eidx0 : ind_indices idecl = []).
      { pose proof (ti0 := template_translated_indices _ _ _ _ _ _ body). rw eri in ti0.
        destruct (ind_indices idecl); [reflexivity|discriminate ti0]. }
      exact (sq (snd (Red1aKNoIdx.rk_guard_noidx Σ wfΣ Γ ci p c0 [br] d _ eac eidx0 tcase))).
    - cbv beta iota in eg.
      (* the guard's two sides *)
      pose proof (apred := assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
      destruct (guard_left n tcase declared hcase0 hc0 apred evl) as [[ul [hul cul]]].
      pose proof (acbs := assumptions_of_assumption_context _ acb).
      pose proof (hul' := L.holds_lift env P Γ cbty.1 vl ul hul acbs wcb).
      pose proof (cul' := cumul_lift_ctx wcb cul). cbn [lift] in cul'.
      destruct (lifted_case_view held0 fixed0 vw fr acbs wcb) as [[brs1 [mdecl' [idecl' [declared' hcase']]]]].
      assert (mdecl' = mdecl /\ idecl' = idecl) as [-> ->].
      { pose proof declared as hg. pose proof declared' as hg'.
        unshelve eapply declared_inductive_to_gen in hg; tea.
        unshelve eapply declared_inductive_to_gen in hg'; tea.
        pose proof (declared_inductive_inj hg' hg). intuition congruence. }
      destruct (guard_right n tcase hd hbr hpa haa apred hcase' hidx hcstr evr) as [[ur [hur cur]]].
      destruct (types (Γ ,,, cbty.1) (tys ++ Γv) _ ur _ _ vl vr okcb
        (cumul_typing wfΣ _ Conv _ _ _ cul').2 (cumul_typing wfΣ _ Conv _ _ _ cur).2 hul' hur eg) as [conv].
      pose proof (hguard := value_trans_chain wfΣ cul'
        (value_trans_chain wfΣ conv (cumul_Sym _ _ _ Conv _ _ _ cur))).
      exact (sq hguard). }
  destruct (match Ast.Env.ind_indices rawid with [] => Some true | _ => G.guard (template_universes Σ) oracle P n (tys ++ Γv) vl vr end)
    as [[]|] eqn:eg; [|injection computed as <- <-; exact stay|discriminate].
  destruct (GU true eq_refl eq_refl) as [hguard].
  pose proof (step := fun T0 => ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ (T := T0) d hfields hguard).
  (* the reduct: the branch at the projections *)
  rw linds' (g_fields hd cons hpa hia p.(pcontext) p.(psort) br hbr block) in computed.
  rw (g_projs_trans hpa hia p.(pcontext) p.(psort) br) in computed.
  match type of computed with context [monad_map ?f (map trans ?l)] =>
    destruct (monad_map f (map trans l)) as [pvs|] eqn:epvs; [|discriminate] end.
  destruct (L.apply n P b (List.rev pvs)) as [r|] eqn:ear; [|discriminate].
  destruct (L.plug n P K r) as [r'|] eqn:epl; [|discriminate].
  destruct (r_reduct hd cons hpa hia haa p.(pcontext) cache (proj2 wfpred) p.(psort) hnpars helimps hrelps
    hcofin hnoeta br hbr hrel helim hfields (apars := p.(pparams)) (ainds := p.(pindices)) (c0 := c0) lpars linds n
    tcase eq_refl eq_refl eq_refl eq_refl hcase0 eq_refl hc0 epvs ear) as [[ur' [T' [hur' cur']]]].
  assert (ereduct : ic_reduct d = iota_red 0 p (List.rev (rprojs (ci := ci) (md := mdecl) (cd := cdecl)
      (u := p.(puinst)) p.(pcontext) br (apars := p.(pparams)) (ainds := p.(pindices)) (c0 := c0))) br).
  { unfold ic_reduct, rprojs. cbn [ic_mdecl ic_idecl ic_cdecl ic_branch].
    change (case_branch_result ci mdecl idecl p br cdecl) with cbty. rw cbeq. reflexivity. }
  assert (hxy : forall A0, typing Σ Γ (tCase ci p c0 [br]) A0 ->
      cumulSpec0 typing Σ Γ Conv (tCase ci p c0 [br]) ur' A0).
  { intros A0 ty0. pose proof (s1 := step A0 ty0). rw ereduct in s1.
    pose proof (ty1 := (cumul_typing wfΣ _ Conv _ _ _ s1).2).
    exact (value_trans_chain wfΣ s1 (conv_retarget (wfΣ := wfΣ) cur' ty1)). }
  destruct (frames_congr_decoded fr ur' hxy (frames_decoded_of fr held0 fixed0 vw)) as [t' [fr' [ct dfr']]].
  pose proof (ctA := ct A typed0).
  pose proof (tyt' := (cumul_typing wfΣ _ Conv _ _ _ ctA).2).
  destruct (L.plug_holds env n P Γ w t0 _ K r ur' t' A r' held0 (is_whnf_at P held0 fixed0) vw hur' fr' dfr' tyt' epl) as [[t'' [ht'' ct'']]].
  pose proof (tyt'' := (cumul_typing wfΣ _ Conv _ _ _ ct'').2).
  destruct (reduces delta Γ Γv t'' A r' w' hK' ok tyt'' ht'' computed) as [[o] fx].
  split; [|exact fx].
  exact (sq (origin_before wfΣ (value_trans_chain wfΣ ct0 (value_trans_chain wfΣ ctA ct'')) o)).
Qed.

End D.
End ValueDriverSoundD.
