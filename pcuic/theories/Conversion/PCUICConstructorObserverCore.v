(* Distributed under the terms of the MIT license. *)
(** Constructor observers: the declared contexts of a constructor and of a
    match predicate, with the substitution lemmas that the header moves of a
    stuck match use (TO_REVIEW note 189.6). This part does not depend on the
    value injectivity file. [PCUICConstructorObserver] re-exports this file. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICWfUniverses PCUICClosedTyp
  PCUICCaseInstantiation PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICIrrelevantIota
  PCUICRenameTyp PCUICCtxInst PCUICSigmaCalculus PCUICBranchInstantiation
  PCUICSubstCongr PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICContextSubst PCUICUnivSubstitutionConv PCUICSubslet PCUICProofSubstitution PCUICWeakeningConv PCUICAnnotatedSmash PCUICClosed.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICContextSelfInstantiation.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma observer_parameter_variables_subst {parameters fields args σ} :
  context_subst parameters args σ ->
  map (subst σ #|fields|) (to_extended_list (parameters ,,, fields)) =
    map (lift0 #|fields|) args ++ to_extended_list fields.
Proof.
  intro substituted.
  unfold to_extended_list at 1.
  rw to_extended_list_k_app_ctx Nat.add_0_r map_app.
  f_equal.
  - rw -{2}(Nat.add_0_r #|fields|) to_extended_list_k_lift.
    transitivity (map (lift0 #|fields|) (map (subst0 σ) (to_extended_list parameters))).
    + rw !map_map_compose. apply map_ext. intro t. unfold Basics.compose.
      symmetry. exact (commut_lift_subst_rec t σ #|fields| 0 0 ltac:(lia)).
    + now rw (context_subst_subst_to_extended_list_k substituted).
  - transitivity (map (fun t => t) (to_extended_list fields)); [|apply map_id].
    apply map_ext_in. intros t atT. apply subst_closedn.
    pose proof (closedn_to_extended_list fields) as closedVariables.
    exact ((proj1 (@List.forallb_forall term (closedn #|fields|)
      (to_extended_list fields))) closedVariables t atT).
Qed.

Lemma observer_lift_inst_case_context n pars u cache :
  closedn_ctx #|pars| cache ->
  lift_context n 0 (inst_case_context pars u cache) =
    inst_case_context (map (lift0 n) pars) u cache.
Proof.
  intro closedCache.
  assert (closedInstance : closedn_ctx #|pars| cache@[u]).
  { now rw closedn_subst_instance_context. }
  rw /inst_case_context distr_lift_subst_context List.length_rev Nat.add_0_r
    (closed_ctx_lift n #|pars| cache@[u] closedInstance) map_rev.
  reflexivity.
Qed.

(** Lifting a context instance preserves computed bodies of local definitions. *)
Lemma observer_context_subst_lift n {Δ args σ} :
  context_subst Δ args σ ->
  context_subst (lift_context n 0 Δ) (map (lift0 n) args) (map (lift0 n) σ).
Proof.
  intro instance. induction instance; rw ?lift_context_snoc; cbn [map]; [constructor| |].
  - rw map_app. cbn. now constructor.
  - pose proof (context_subst_length instance) as count.
    rw /lift_decl /map_decl /= Nat.add_0_r.
    rw (distr_lift_subst b s n 0) -count Nat.add_0_r.
    now constructor.
Qed.

Lemma observer_expand_lets_context_variables P F :
  to_extended_list (expand_lets_ctx P F) = to_extended_list F.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx, to_extended_list.
  rw to_extended_list_k_subst.
  change (to_extended_list (lift_context (context_assumptions P) #|P| F) = to_extended_list F).
  apply to_extended_list_lift.
Qed.

Section ObserverTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma observer_subslet_lift {Γ Δ s Θ} :
  wf_local Σ (Γ ,,, Δ) -> subslet Σ Γ s Θ ->
  subslet Σ (Γ ,,, Δ) (map (lift0 #|Δ|) s) (lift_context #|Δ| 0 Θ).
Proof.
  intros wfExtended substituted.
  induction substituted; rw ?lift_context_snoc /=; try constructor; auto.
  - rw -(subslet_length substituted) -distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
  - rw -(subslet_length substituted) distr_lift_subst.
    constructor; [exact IHsubstituted|].
    rw -!distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
Qed.

Lemma observer_idsn_cons n : tRel 0 :: map (lift0 1) (idsn n) = idsn (S n).
Proof.
  induction n as [|n ih]; [reflexivity|].
  cbn [idsn]. rw map_app app_comm_cons ih. reflexivity.
Qed.

Lemma observer_assumption_context_lift n k Δ :
  assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [constructor| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - rw lift_context_snoc. constructor.
    apply ih. exact (assumption_context_tl _ _ assumptions).
Qed.

Lemma observer_reln_alt_idsn Δ :
  assumption_context Δ -> reln_alt 0 Δ = idsn #|Δ|.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [reflexivity| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - cbn [reln_alt length decl_body]. rw -observer_idsn_cons.
    rw -(ih (assumption_context_tl _ _ assumptions)). f_equal.
    now rw -(reln_alt_lift 1 0 Δ).
Qed.

Lemma observer_variables_idsn Δ :
  assumption_context Δ -> List.rev (to_extended_list Δ) = idsn #|Δ|.
Proof.
  intro assumptions.
  rw /to_extended_list /to_extended_list_k reln_alt_eq app_nil_r List.rev_involutive.
  exact (observer_reln_alt_idsn Δ assumptions).
Qed.

Lemma observer_assumption_context_instance u Δ :
  assumption_context Δ -> assumption_context Δ@[u].
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [constructor| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - constructor. apply ih. exact (assumption_context_tl _ _ assumptions).
Qed.

(** Branch contexts come from the declaration and its parameter instance;
    their well-formedness does not require an existing case expression. *)
Lemma declared_observer_branch_context {Γ ind k md id cd u pars} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_cstr_telescope wfΓ declared consistent) as wfConstructor.
  unfold cstr_telescope in wfConstructor.
  rw app_context_assoc in wfConstructor.
  pose proof (All_local_env_app_inv wfConstructor).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfConstructor) as wfBranch.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : #|pars| = context_assumptions md.(ind_params)@[u]).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    now rw context_assumptions_rev in lengthParameters. }
  assert (instantiated : subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u] =
      inst_case_context pars u (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev. symmetry. exact arity.
    - now rw subst_instance_expand_lets_ctx. }
  now rw instantiated in wfBranch.
Qed.

Lemma observer_parameter_context_substitution
    {Γ P F u pars}
    (parameters : ctx_inst (typing Σ) Γ pars (List.rev P@[u])) :
  subst_context (ctx_inst_sub parameters) 0 F@[u] =
    inst_case_context pars u (expand_lets_ctx P F).
Proof.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  pose proof (ctx_inst_length parameters) as arity.
  rw context_assumptions_rev in arity.
  unfold inst_case_context.
  rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution).
  rw (subst_context_map_subst_expand_lets _ _ _).
  - now rw List.length_rev.
  - now rw subst_instance_expand_lets_ctx.
Qed.

Lemma observer_branch_context_substitution
    {Γ ind md cd u pars}
    (parameters : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])) :
  subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u] =
    inst_case_context pars u (cstr_branch_context ind md cd).
Proof.
  exact (observer_parameter_context_substitution parameters).
Qed.

(** Parameter instantiation and branch variables account for every local
    definition in the field telescope. *)
Lemma observer_telescope_parameter_instance_with_lets
    {Γ P F pars} (parameters : ctx_inst (typing Σ) Γ pars (List.rev P)) :
  wf_local Σ Γ -> wf_local Σ (P ,,, F) ->
  let σ := ctx_inst_sub parameters in
  let Δ := subst_context σ 0 F in
  ctx_inst (typing Σ) (Γ ,,, Δ)
    (map (lift0 #|F|) pars ++ to_extended_list F) (List.rev (P ,,, F)) ×
  context_subst (P ,,, F) (map (lift0 #|F|) pars ++ to_extended_list F)
    (unfolded_context_entries Δ ++ map (lift0 #|F|) σ).
Proof.
  intros wfΓ wfTelescope σ Δ.
  pose proof (All_local_env_app_inv wfTelescope).1 as wfP.
  assert (wfParameterContext : wf_local Σ (Γ ,,, P)).
  { exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfP). }
  pose proof (ctx_inst_subslet wfParameterContext parameters) as parameterSubstitution.
  assert (wfFields : wf_local Σ (Γ ,,, Δ)).
  { unfold Δ. eapply substitution_wf_local; [exact parameterSubstitution|].
    rw -app_context_assoc.
    exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope). }
  assert (len : #|Δ| = #|F|) by (unfold Δ; apply subst_context_length).
  pose proof (closed_wf_local wfΣ wfP) as closedP.
  pose proof (closed_ctx_app P F (closed_wf_local wfΣ wfTelescope)) as closedF.
  pose proof (observer_subslet_lift wfFields parameterSubstitution) as liftedParameters.
  rw len (closed_ctx_lift #|F| 0 P closedP) in liftedParameters.
  assert (fieldsContext : subst_context (map (lift0 #|F|) σ) 0 F = lift_context #|F| 0 Δ).
  { unfold Δ. rw distr_lift_subst_context.
    rw (subslet_length parameterSubstitution) Nat.add_0_r (closed_ctx_lift #|F| #|P| F closedF).
    reflexivity. }
  pose proof (unfolded_context_subslet_self (Γ := Γ) (Δ := Δ) wfFields) as fieldSubstitution.
  rw len -fieldsContext in fieldSubstitution.
  pose proof (subslet_app Σ (Γ ,,, Δ) _ _ F P fieldSubstitution liftedParameters) as fullSubstitution.
  pose proof (observer_context_subst_lift #|F| (ctx_inst_context_subst parameters)) as parameterContextSubst.
  rw (closed_ctx_lift #|F| 0 P closedP) in parameterContextSubst.
  assert (vars : to_extended_list Δ = to_extended_list F).
  { unfold Δ, to_extended_list. apply to_extended_list_k_subst. }
  pose proof (unfolded_context_substitution_self Δ) as fieldContextSubst.
  rw len vars in fieldContextSubst.
  assert (entryCount : #|unfolded_context_entries Δ| = #|F|).
  { now rw unfolded_context_entries_length len. }
  assert (fullContextSubst : context_subst (P ,,, F)
    (map (lift0 #|F|) pars ++ to_extended_list F)
    (unfolded_context_entries Δ ++ map (lift0 #|F|) σ)).
  { apply context_subst_app_inv.
    pose proof (context_subst_assumptions_length parameterContextSubst) as parameterCount.
    assert (countPars : context_assumptions P = #|map (lift0 #|F|) pars|)
      by exact parameterCount.
    rw (skipn_all_app_eq #|F| (unfolded_context_entries Δ) _ (eq_sym entryCount))
      (firstn_app_left #|F| (unfolded_context_entries Δ) _ (eq_sym entryCount))
      (firstn_app_left _ (map (lift0 #|F|) pars) _ countPars)
      (skipn_all_app_eq _ (map (lift0 #|F|) pars) _ countPars).
    rw fieldsContext. split.
    - exact fieldContextSubst.
    - exact parameterContextSubst. }
  split; [|exact fullContextSubst].
  eapply ctx_inst_of_smash.
  - exact (PCUICWeakeningTyp.weaken_wf_local (Γ ,,, Δ) wfFields wfTelescope).
  - symmetry. exact (context_subst_assumptions_length fullContextSubst).
  - exact (annotated_subslet_smash fullContextSubst fullSubstitution).
Qed.

(** A constructor with let-bound parameters has the same branch variables
    as its declaration. Its indices use the complete parameter substitution. *)
Lemma declared_observer_constructor_with_lets
    {Γ ind k md id cd u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
    (tConstruct ind k u
      (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (tInd ind u (map (lift0 #|cd.(cstr_args)|) pars ++
      map (subst (List.rev pars) #|cd.(cstr_args)|)
        (map (expand_lets_k md.(ind_params)@[u] #|cd.(cstr_args)|)
          cd.(cstr_indices)@[u]))).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent) as wfTelescope.
  rw app_context_nil_l in wfTelescope.
  pose proof (observer_telescope_parameter_instance_with_lets parameters wfΓ wfTelescope) as [walk fullSubstitution].
  cbn zeta in walk, fullSubstitution.
  rw subst_instance_length to_extended_list_subst_instance in walk, fullSubstitution.
  rw (observer_branch_context_substitution (ind := ind) (cd := cd) parameters) in walk, fullSubstitution.
  pose proof (declared_observer_branch_context wfΓ declared consistent parameters) as wfBranch.
  pose proof (type_Construct Σ _ ind k u _ md id cd wfBranch declared consistent walk) as typed.
  pose proof (conv_boundary_cstr_conclusion (Γ := []) localenv_nil declared consistent) as conclusion.
  rw app_context_nil_l in conclusion.
  pose proof (subject_closed conclusion) as closedConclusion.
  assert (closed : closedn (#|cd.(cstr_args)| + #|ctx_inst_sub parameters|)
    (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]).
  { rw -(context_subst_length (ctx_inst_context_subst parameters)) subst_instance_length.
    unfold cstr_telescope in closedConclusion.
    rw app_context_length !subst_instance_length in closedConclusion.
    exact closedConclusion. }
  rw -(cstr_concl_subst consistent fullSubstitution) in typed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  assert (lengthBranch : #|Δ| = #|cd.(cstr_args)|).
  { unfold Δ. rw inst_case_context_length cstr_branch_context_length. reflexivity. }
  assert (closedBranch : closedn (#|Δ| + #|ctx_inst_sub parameters|)
    (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]).
  { now rw lengthBranch. }
  pose proof (unfold_local_definitions_parameter_substitution Δ (ctx_inst_sub parameters)
    _ closedBranch) as unfoldedConclusion.
  rw lengthBranch in unfoldedConclusion.
  rw unfoldedConclusion in typed.
  pose proof (conv_boundary_cstr_conclusion wfΓ declared consistent) as sortedConclusion.
  unfold cstr_telescope in sortedConclusion. rw app_context_assoc in sortedConclusion.
  pose proof (All_local_env_app_inv (typing_wf_local sortedConclusion)).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as parameterSubstitution.
  pose proof (substitution parameterSubstitution sortedConclusion) as sortedRaw.
  rw subst_instance_length (observer_branch_context_substitution (ind := ind) (cd := cd) parameters) in sortedRaw.
  cbn [subst] in sortedRaw.
  pose proof (typing_subst_congr sortedRaw _ _ _ _ _
    (unfold_local_definitions_conversion (Γ := Γ) (Δ := Δ) wfBranch)) as convertedType.
  rw PCUICSigmaCalculus.subst_ids in convertedType. cbn in convertedType.
  assert (typedRaw : typing Σ (Γ ,,, Δ)
    (tConstruct ind k u (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|
      (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u])).
  { eapply type_Conv; [exact typed|exact sortedRaw|]. exact convertedType. }
  clear typed. rename typedRaw into typed.
  pose proof (context_subst_subst_to_extended_list_k (ctx_inst_context_subst parameters))
    as parameterVariables.
  change (map (subst0 (ctx_inst_sub parameters)) (to_extended_list md.(ind_params)@[u]) = pars)
    in parameterVariables.
  rw to_extended_list_subst_instance in parameterVariables.
  assert (liftedParameters : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|)
    (to_extended_list_k md.(ind_params) #|cd.(cstr_args)|) =
      map (lift0 #|cd.(cstr_args)|) pars).
  { rw -{2}(Nat.add_0_r #|cd.(cstr_args)|) to_extended_list_k_lift.
    transitivity (map (lift0 #|cd.(cstr_args)|)
      (map (subst0 (ctx_inst_sub parameters)) (to_extended_list md.(ind_params)))).
    - rw !map_map_compose. apply map_ext. intro t. unfold Basics.compose.
      symmetry. exact (commut_lift_subst_rec t _ #|cd.(cstr_args)| 0 0 ltac:(lia)).
    - now rw parameterVariables. }
  unfold cstr_concl in typed.
  cbn -[subst_instance_instance abstract_ind_instance to_extended_list_k subst] in typed.
  assert (sameInstance : subst_instance_instance u (abstract_ind_instance md) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  rw sameInstance in typed.
  cbn -[to_extended_list_k subst_instance] in typed.
  rw !map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k liftedParameters in typed.
  assert (indices : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|) cd.(cstr_indices)@[u] =
    map (subst (List.rev pars) #|cd.(cstr_args)|)
      (map (expand_lets_k md.(ind_params)@[u] #|cd.(cstr_args)|) cd.(cstr_indices)@[u])).
  { rw map_map_compose. apply map_ext. intro t.
    exact (context_subst_subst_expand_lets _ _ _ _ _ (ctx_inst_context_subst parameters)). }
  rw indices in typed. destruct ind as [mind index]. exact typed.
Qed.

(** The index portion of the predicate context is likewise obtained from
    the declared arity by substituting the typed parameter spine. *)
Lemma declared_observer_index_context {Γ ind md id u pars} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u
    (expand_lets_ctx md.(ind_params) id.(ind_indices))).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_ind_telescope wfΓ declared consistent).1 as wfArity.
  unfold ind_telescope in wfArity. rw subst_instance_app_ctx app_context_assoc in wfArity.
  pose proof (All_local_env_app_inv wfArity).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfArity) as wfIndices.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : context_assumptions md.(ind_params)@[u] = #|List.rev pars|).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    rw context_assumptions_rev in lengthParameters.
    now rw List.length_rev. }
  unfold inst_case_context.
  rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution)
    (subst_context_map_subst_expand_lets _ _ _ arity)
    -subst_instance_expand_lets_ctx in wfIndices.
  exact wfIndices.
Qed.

(** Predicate metadata uses the instantiated arity, including parameter
    definitions, rather than a typing premise for an existing case. *)
Lemma declared_observer_predicate_context_with_lets
    {Γ ind md id u pars} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id)).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_ind_telescope (Γ := []) localenv_nil declared consistent).1 as wfArity.
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in wfArity.
  pose proof (observer_telescope_parameter_instance_with_lets parameters wfΓ wfArity).1 as walk.
  cbn zeta in walk.
  rw subst_instance_length to_extended_list_subst_instance
    (observer_parameter_context_substitution parameters) in walk.
  rw -subst_instance_app_ctx in walk.
  fold (ind_telescope md id u) in walk.
  pose proof (declared_observer_index_context wfΓ declared consistent parameters) as wfIndices.
  pose proof (type_Ind Σ _ ind u _ md id wfIndices declared consistent walk) as typedInductive.
  rw inst_case_ind_predicate_context expand_lets_ctx_length.
  cbn -[subst_instance_instance to_extended_list subst subst_instance].
  assert (sameInstance : subst_instance_instance u
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  apply localenv_cons_abs; [exact wfIndices|].
  split; [exact tt|]. exists id.(ind_sort)@[u]. split.
  - cbn -[subst_instance_instance to_extended_list subst].
    rw sameInstance subst_instance_to_extended_list subst_instance_app_ctx.
    assert (count : #|pars| = context_assumptions md.(ind_params)@[u]).
    { pose proof (ctx_inst_length parameters) as count.
      now rw context_assumptions_rev in count. }
    assert (smashInstance : context_subst (smash_context [] md.(ind_params))@[u] pars (List.rev pars)).
    { apply context_subst_assumption_context.
      - apply observer_assumption_context_instance. apply assumption_context_smash_nil.
      - rw subst_instance_length smash_context_length context_assumptions_subst_instance in count |- *.
        cbn. symmetry. exact count. }
    pose proof (observer_parameter_variables_subst (fields := (expand_lets_ctx md.(ind_params) id.(ind_indices))@[u])
      smashInstance) as cachedArguments.
    rw subst_instance_length expand_lets_ctx_length in cachedArguments.
    cbn -[to_extended_list subst_instance subst_context].
    rw cachedArguments to_extended_list_subst_instance observer_expand_lets_context_variables.
    exact typedInductive.
  - constructor; split; [reflexivity|]. apply relevance_subst.
    exact (ind_relevance_compat (on_declared_inductive declared).2).
Qed.

End ObserverTyping.

End AbstractPositivity.

Set Default Goal Selector "!".
