(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateCaseCompleteness]

    The definitions and proofs of [TemplateCaseCompleteness] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateCaseCompletenessFuel] is a superset of [TemplateCaseCompleteness];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp
  PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
   TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
From MetaRocq.SafeChecker Require Export TemplateCaseCompleteness.
From MetaRocq.LazyLegacy Require Import TemplateAnnotationSearchFuel
  TemplateMetadataCompletenessFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma variable_certificates_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} Γ args
    (hwΓ : ∥ wf_local Σ Γ ∥)
    (variables : Forall (fun a => match a with tRel n => n < #|Γ| | _ => False end) args) :
  {certificates & variable_certificates Γ hwΓ args = Some certificates}.
Proof.
  induction args as [|arg args ih]; [eexists; reflexivity|].
  pose proof (head := Forall_inv variables).
  pose proof (tail := Forall_inv_tail variables).
  destruct arg; cbn in head; try contradiction.
  destruct (nth_error Γ n) as [decl|] eqn:lookup.
  - cbn [variable_certificates]. eapply from_some_success; [exact lookup|].
    intro certificate. destruct (ih tail) as [rest success]. rw success.
    eexists; reflexivity.
  - apply nth_error_None in lookup. lia.
Qed.
Lemma index_variable_certificates_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    Γ params u indices
    (hw : ∥ wf_local Σ (Γ ,,, inst_case_context params u indices) ∥) :
  {certificates & variable_certificates (Γ ,,, inst_case_context params u indices)
    hw (to_extended_list indices) = Some certificates}.
Proof.
  apply variable_certificates_complete.
  eapply Forall_impl; [exact (to_extended_list_lift_above indices)|].
  intros arg [n [-> bound]]. cbn.
  unfold app_context, inst_case_context. len.
Qed.

Section PredicateCertificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
(** The reference predicate supplies its canonical inductive application.
    Comparing only the parameters transports that application to the new
    index context, before the scrutinee binder has been constructed. *)
Lemma reconstructed_predicate_head {Γ ind md id u params params'}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params))))
    (reference : wf_local Σ
      (Γ ,,, inst_case_context params u (ind_predicate_context ind md id))) :
    typing Σ
      (Γ ,,, inst_case_context params' u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
      (tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params' ++
        to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
      (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (hwPars := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).1).
  unfold ind_telescope in hwPars.
  change (wf_local Σ (Γ ,,, map (subst_instance u) (md.(ind_params) ,,, id.(ind_indices)))) in hwPars.
  rw /app_context map_app -app_assoc in hwPars.
  pose proof (parameter_context := (All_local_env_app_inv hwPars).1).
  pose proof (left := cumul_ctx_inst_left parameters).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) parameter_context parameters)
    as [right [sp [sp' [sub [sub' compared]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length left).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (bound := ctx_inst_length right).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  pose proof (contexts := alpha_case_indices_ctx_cc (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity) count count' sub sub' compared).
  rw inst_case_ind_predicate_context in reference.
  rw (case_predicate_head_args count (subst_instance_id_mdecl Σ u md instance)) in reference.
  pose proof (oldhead := wf_local_vass_typ reference).
  pose (indices := expand_lets_ctx md.(ind_params) id.(ind_indices)).
  pose (Δ := inst_case_context params' u indices).
  pose (hwΔ := recovered_index_context_wf wfΣ hwΓ declared instance right).
  assert (size : #|Δ| = #|indices|) by (unfold Δ, inst_case_context; now len).
  assert (source : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 #|indices|) params ++ to_extended_list indices))
    (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact oldhead].
    apply conv_ctx_cumul_ctx.
    exact (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local oldhead) hwΔ contexts). }
  pose proof (walk := typed_inductive_arguments wfΣ declared source).
  destruct (index_variable_certificates_complete Γ params' u indices (sq hwΔ))
    as [vars found].
  pose (lifted := lift_typed_certificates wfΣ Δ hwΔ (argument_certificates_typed right)).
  assert (typedargs : All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A)
    (map (lift0 #|indices|) params' ++ to_extended_list indices)).
  { rw -size.
    exact (All_app_inv _ _ _ lifted
      (to_extended_list_typed Δ indices (eq_sym size) hwΔ)). }
  assert (argcomparisons : All2 (cmp_at (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 #|indices|) params ++ to_extended_list indices)
    (map (lift0 #|indices|) params' ++ to_extended_list indices)).
  { apply All2_app.
    - rw -size. apply All2_map. eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
      intros a a' [A [conversion [typed typed']]].
      exact (cmp_at_lift (wfΣ := wfΣ) hwΔ typed conversion).
    - apply All2_same. intro a. exact cmp_at_refl. }
  pose proof (full := ctx_inst_cmp_at_typed (wfΣ := wfΣ) walk typedargs argcomparisons).
  pose proof (hwTel := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΔ declared instance).1).
  pose proof (arguments := (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwTel full).1).
  exact (type_Ind Σ (Γ ,,, Δ) ind u _ md id hwΔ declared instance arguments).
Qed.
End PredicateCertificates.

Lemma constructor_typing_from_motive_application {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p md id indices c f s T U}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (arguments : ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
      (List.rev (ind_telescope md id p.(puinst))))
    (application : typing Σ Γ
      (mkApps f (app_spine (case_predicate_context ci.(ci_ind) md id p) s T (indices ++ [c]))) U) :
    typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Proof.
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ declared shape instance
    hwPredicate cache arguments) as [na [sd [ty [Δ [sub [context [computed [walk [typed [names head]]]]]]]]]].
  assert (length : #|indices ++ [c]| = context_assumptions (case_predicate_context ci.(ci_ind) md id p)).
  { pose proof (bound := ctx_inst_length walk).
    rw context_assumptions_rev in bound. rw context. cbn. rw length_app. cbn. lia. }
  pose proof (full := ctx_inst_of_app_spine length application).
  rw context in full. cbn [List.rev app_context] in full.
  assert (count : context_assumptions (List.rev Δ) = #|indices|)
    by exact (eq_sym (ctx_inst_length walk)).
  destruct (ctx_inst_app_split count full) as [sub' [substitution last]].
  assert (same : sub' = sub).
  { apply make_context_subst_spec in substitution. rw List.rev_involutive in substitution.
    exact (context_subst_fun substitution computed). }
  rw same subst_telescope_cons /= in last.
  destruct (ctx_inst_ass last) as [arg [[equal typedArg] telescope]].
  injection equal as <-. now rw head in typedArg.
Qed.
Lemma reconstructed_predicate_spine_substitutions {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' mdecl idecl c c'} :
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  wf_predicate mdecl idecl p' ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ mdecl.(ind_universes) p'.(puinst) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  ctx_inst (typing Σ) Γ (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p'.(puinst))) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cumulSpec0 typing Σ Γ Conv c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  ∑ sind sind',
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (p.(pindices) ++ [c]) (c :: sind) ×
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p')
      (p'.(pindices) ++ [c']) (c' :: sind') ×
    conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind')
      (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (case_predicate_context ci.(ci_ind) mdecl idecl p').
Proof.
  intros hwΓ hd wfpred wfpred' cu cu' wfpctx wfpctx' convpctx convpctx'
    indinst indinst' hc hc' hu hargs hcc.
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd wfpred cu wfpctx convpctx indinst)
    as [na [sd [ty [Δidx [sind [epred [csind [ciind [subind [halpha hty]]]]]]]]]].
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd wfpred' cu' wfpctx' convpctx' indinst')
    as [na' [sd' [ty' [Δidx' [sind' [epred' [csind' [ciind' [subind'
        [halpha' hty']]]]]]]]]].
  pose proof (halphaS := halpha). symmetry in halphaS.
  pose proof (halphaS' := halpha'). symmetry in halphaS'.
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params mdecl) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  (* the walk along the declared telescope, at each side's instance *)
  unfold ind_telescope in hargs.
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup hd) cu cu' hu hwΓ
    (conv_boundary_ind_telescope_decl hd) hargs)
    as [_ [ss [ss' [hcss [hcss' hss]]]]].
  (* split each spine at the parameters *)
  pose proof (hcsu := hcss). pose proof (hcsv := hcss').
  rw !subst_instance_app_ctx /app_context in hcsu, hcsv.
  destruct (context_subst_app hcsu) as [hidx hpar].
  destruct (context_subst_app hcsv) as [hidx' hpar'].
  assert (hcau : context_assumptions (subst_instance p.(puinst)
    (ind_params mdecl)) = #|p.(pparams)|) by (len; lia).
  assert (hcav : context_assumptions (subst_instance p'.(puinst)
    (ind_params mdecl)) = #|p'.(pparams)|) by (len; lia).
  rw hcau in hidx, hpar. rw hcav in hidx', hpar'.
  rw (firstn_app_left _ _ _ eq_refl) in hpar.
  rw (firstn_app_left _ _ _ eq_refl) in hpar'.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx'.
  assert (hl1 : #|firstn #|subst_instance p.(puinst) (ind_indices idecl)| ss|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx); len).
  assert (hl2 : #|firstn #|subst_instance p'.(puinst) (ind_indices idecl)| ss'|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx'); len).
  (* the index halves of the two substitutions relate *)
  rw -(firstn_skipn #|subst_instance p.(puinst) (ind_indices idecl)| ss)
     -(firstn_skipn #|subst_instance p'.(puinst) (ind_indices idecl)| ss')
     in hss.
  pose proof (hind := conv_subslet2_indices (Σ := Σ) Γ mdecl idecl
    p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) _ _ _ _
    hnp hnp' hl1 hl2 hpar hpar' hss).
  (* and they are the substitutions the two splits produced *)
  rw (subst_context_params_expand_lets p.(puinst) mdecl idecl _ _ hnp hpar)
     in hidx.
  rw (subst_context_params_expand_lets p'.(puinst) mdecl idecl _ _ hnp' hpar')
     in hidx'.
  pose proof (e := context_subst_fun
    (context_subst_alpha halphaS hidx) csind).
  pose proof (e' := context_subst_fun
    (context_subst_alpha halphaS' hidx') csind').
  rw e e' in hind.
  pose proof (hia := conv_subslet2_alpha hind halphaS halphaS').
  exists sind, sind'. rw epred epred'.
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind)|].
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind')|].
  refine (conv_subslet2_ass Γ Δidx Δidx' sind sind' na na' sd sd' ty ty' c c'
    hia _ _ _).
  - rw hty. exact hc.
  - rw hty'. exact hc'.
  - rw hty. exact hcc.
Qed.
(** Comparing motive applications needs the predicate argument substitutions
    and the return comparison. It does not require typing of either case or
    of any branch body. *)
Lemma annotated_motive_spine_conversion {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ Δ' args args' σ σ' t t' s s'}
    (hwΓ : wf_local Σ Γ)
    (ht : typing Σ (Γ ,,, Δ) t (tSort s))
    (ht' : typing Σ (Γ ,,, Δ') t' (tSort s'))
    (walk : ctx_inst (typing Σ) Γ args (List.rev Δ))
    (walk' : ctx_inst (typing Σ) Γ args' (List.rev Δ'))
    (sub : context_subst Δ args σ) (sub' : context_subst Δ' args' σ')
    (compared : conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ')
    (contexts : conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ'))
    (returns : cumulSpec0 typing Σ (Γ ,,, Δ) Conv t t' (tSort s))
    (sorts : compare_sort Σ Conv s' s) :
  cumulSpec0 typing Σ Γ Conv
    (mkApps (it_mkLambda_or_LetIn Δ (tSort s) (Sort.super s) t)
      (app_spine Δ (Sort.super s) (tSort s) args))
    (mkApps (it_mkLambda_or_LetIn Δ' (tSort s') (Sort.super s') t')
      (app_spine Δ' (Sort.super s') (tSort s') args')) (tSort s).
Proof.
  pose proof (hw := typing_wf_local ht).
  pose proof (hw' := typing_wf_local ht').
  pose proof (ws := typing_wf_sort wfΣ ht).
  pose proof (ws' := typing_wf_sort wfΣ ht').
  assert (hs : typing Σ (Γ ,,, Δ) (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
  assert (hs' : typing Σ (Γ ,,, Δ') (tSort s') (tSort (Sort.super s'))) by now apply type_Sort.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walk ht hs) as [τ [computed beta]].
  apply make_context_subst_spec in computed. rw List.rev_involutive in computed.
  pose proof (context_subst_fun sub computed) as <-.
  cbn in beta.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walk' ht' hs') as [τ' [computed' beta']].
  apply make_context_subst_spec in computed'. rw List.rev_involutive in computed'.
  pose proof (context_subst_fun sub' computed') as <-.
  cbn in beta'.
  assert (rightAtLeft : typing Σ (Γ ,,, Δ) t' (tSort s)).
  { eapply type_Cumul.
    - exact (context_cumulativity_typing (wfΣ := wfΣ) (conv_ctx_cumul_ctx contexts) hw ht').
    - now apply type_Sort.
    - apply cumul_Sort; assumption. }
  pose proof (returnsSub := conv_subslet_subst_conv (wfΣ := wfΣ) hwΓ hw
    (conv_subslet2_left compared) returns).
  pose proof (argumentsSub := typing_subst_congr_list2 (wfΣ := wfΣ) hwΓ hw'
    (conv_ctx_cumul_ctx (conv_ctx_sym hw hw' contexts)) compared rightAtLeft).
  cbn in returnsSub, argumentsSub.
  assert (rightBeta : cumulSpec0 typing Σ Γ Conv
    (mkApps (it_mkLambda_or_LetIn Δ' (tSort s') (Sort.super s') t')
      (app_spine Δ' (Sort.super s') (tSort s') args')) (subst0 σ' t') (tSort s)).
  { eapply cumul_Cumul; [exact beta'|apply type_Sort; assumption|].
    apply cumul_Sort; assumption. }
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact beta|].
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact returnsSub|].
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact argumentsSub|].
  now apply cumul_Sym.
Qed.
Lemma predicate_context_conversion_from_spines {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci md id p p'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (pred : wf_predicate md id p) (pred' : wf_predicate md id p')
    (cu : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cu' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (hw : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hw' : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.

Section BranchCertificateChecking.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ)).
Lemma reconstructed_branch_constructor {Γ ind k md id cd u params params' cache}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (cached : eq_context_upto_names cache (cstr_branch_context ind md cd))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params)))) :
  let nargs := #|cd.(cstr_args)| in
  let indices := fun pars => map (subst (List.rev pars) nargs)
    (map (expand_lets_k (subst_instance u md.(ind_params)) nargs)
      (map (subst_instance u) cd.(cstr_indices))) in
  let args := fun pars => map (lift0 nargs) pars ++ to_extended_list cd.(cstr_args) in
  typing Σ (Γ ,,, inst_case_context params u cache) (tConstruct ind k u (args params))
    (tInd ind u (map (lift0 nargs) params ++ indices params)) ->
  (typing Σ (Γ ,,, inst_case_context params' u cache) (tConstruct ind k u (args params'))
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) *
  cumulSpec0 typing Σ (Γ ,,, inst_case_context params' u cache) Conv
    (tConstruct ind k u (args params)) (tConstruct ind k u (args params'))
    (tInd ind u (map (lift0 nargs) params ++ indices params))) *
  (conv_ctx Σ (Γ ,,, inst_case_context params u cache) (Γ ,,, inst_case_context params' u cache) *
    cumulSpec0 typing Σ (Γ ,,, inst_case_context params' u cache) Conv
      (tInd ind u (map (lift0 nargs) params ++ indices params))
      (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
Proof.
  intros nargs indices args reference.
  pose proof (declaration := conv_boundary_cstr_conclusion (wfΣ := wfΣ) hwΓ declared instance).
  unfold cstr_telescope in declaration. rw app_context_assoc in declaration.
  pose proof (hwParams := (All_local_env_app_inv (typing_wf_local declaration)).1).
  pose proof (left := cumul_ctx_inst_left parameters).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwParams parameters)
    as [right [s [s' [sub [sub' substitutions]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length left).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (bound := ctx_inst_length right).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  pose (Δ := inst_case_context params' u cache).
  pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ declared instance right).
  assert (hwΔ : wf_local Σ (Γ ,,, Δ)).
  { eapply wf_local_alpha_app; [|exact (typing_wf_local canonical)].
    apply inst_case_context_alpha. now symmetry. }
  pose proof (contexts := alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity) count count'
    sub sub' substitutions cached cached (typing_wf_local reference) hwΔ).
  pose proof (reverse_contexts := conv_ctx_cumul_ctx
    (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local reference) hwΔ contexts)).
  pose proof (oldConstructor := context_cumulativity_typing (wfΣ := wfΣ) reverse_contexts hwΔ reference).
  pose proof (oldWalk := typed_constructor_arguments wfΣ declared oldConstructor).
  assert (size : #|Δ| = nargs).
  { unfold Δ, inst_case_context. len.
    pose proof (bound := All2_length cached). now rw cstr_branch_context_length in bound. }
  assert (argsize : #|cd.(cstr_args)| = #|Δ|).
  { rw size. unfold nargs. reflexivity. }
  pose (lifted := lift_typed_certificates wfΣ Δ hwΔ (argument_certificates_typed right)).
  assert (known : All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (args params')).
  { unfold args. rw -size.
    exact (All_app_inv _ _ _ lifted
      (to_extended_list_typed Δ cd.(cstr_args) argsize hwΔ)). }
  assert (comparisons : All2 (cmp_at (Σ := Σ) (Γ ,,, Δ)) (args params) (args params')).
  { unfold args. apply All2_app.
    - rw -size. apply All2_map. eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
      intros a a' [A [conversion [typed typed']]].
      exact (cmp_at_lift (wfΣ := wfΣ) hwΔ typed conversion).
    - apply All2_same. intro a. exact cmp_at_refl. }
  pose proof (walk := ctx_inst_cmp_at_typed (wfΣ := wfΣ) oldWalk known comparisons).
  assert (subjects : cumulSpec0 typing Σ (Γ ,,, Δ) Conv
    (tConstruct ind k u (args params)) (tConstruct ind k u (args params'))
    (cstr_node_type ind md cd u (args params))).
  { eapply cumul_Construct; [exact hwΔ|exact declared|exact instance|exact instance
      |apply cmp_universe_instance_refl; intro z; reflexivity|].
    eapply cumul_ctx_inst_impl; [exact walk|]. intros a a' A comparison. exact comparison.1. }
  pose proof (typedOldHead := (cumul_typing wfΣ _ Conv _ _ _
    (reconstructed_subject_retype wfΣ subjects oldConstructor)).2).
  pose proof (headComparison := reconstructed_branch_conclusion_conversion wfΣ hwΓ declared instance parameters).
  assert (namedComparison : cumulSpec0 typing Σ (Γ ,,, inst_case_context params u cache) Conv
    (tInd ind u (map (lift0 nargs) params ++ indices params))
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_cumulSpec0; [|exact (typing_wf_local reference)|exact headComparison].
    apply alpha_names_cc; [now apply inst_case_context_alpha|exact (typing_wf_local reference)]. }
  pose proof (headComparison' := context_cumulativity_cumulSpec0 (wfΣ := wfΣ)
    reverse_contexts hwΔ namedComparison).
  assert (newHead : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact canonical].
    apply alpha_names_cc; [now apply inst_case_context_alpha|exact hwΔ]. }
  split.
  - split.
    + exact (type_Cumul Σ (Γ ,,, Δ) _ _ _ _ typedOldHead newHead headComparison').
    + exact (reconstructed_subject_retype wfΣ subjects oldConstructor).
  - exact (contexts, headComparison').
Qed.
(** The source branch's sorted result type contains the canonical constructor
    application. Inverting its motive application recovers the constructor
    certificate without asking the checker to validate the generated type. *)
Lemma canonical_branch_constructor_from_sorted_branch {Γ ci md id p i cd br ptm U}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (branch_cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (sorted : typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cd).1)
      (case_branch_type ci.(ci_ind) md id p br ptm i cd).2 U) :
  let nargs := #|cd.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) in
  typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
    (tConstruct ci.(ci_ind) i p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)))
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices)).
Proof.
  intros nargs indices.
  pose (Δ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd).
  pose proof (hwΔ := typing_wf_local sorted).
  change (wf_local Σ (Γ ,,, Δ)) in hwΔ.
  assert (size : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq branch_cache) inst_case_branch_context_length.
    pose proof (bound := All2_length branch_cache). now rw cstr_branch_context_length in bound. }
  pose (lifted := {| puinst := p.(puinst); pparams := map (lift0 nargs) p.(pparams);
    pcontext := p.(pcontext); preturn := tRel 0; psort := p.(psort); pindices := indices |}).
  assert (lifted_shape : wf_predicate md id lifted).
  { destruct shape as [pars names]. split; [now cbn; rw length_map|exact names]. }
  assert (context : case_predicate_context ci.(ci_ind) md id lifted =
    lift_context nargs 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ nargs (proj1 declared) shape). }
  assert (hwLifted : wf_local Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lifted)).
  { rw context -size. exact (weakening_wf_local (wfΣ := wfΣ) hwPredicate hwΔ). }
  pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ declared instance parameters).
  assert (head : typing Σ (Γ ,,, Δ)
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact canonical].
    apply alpha_names_cc; [|exact hwΔ].
    unfold Δ. rw (case_branch_context_eq branch_cache).
    now apply inst_case_context_alpha. }
  eapply (constructor_typing_from_motive_application wfΣ (p := lifted)
    hwΔ (proj1 declared) lifted_shape instance hwLifted cache
    (typed_inductive_arguments wfΣ (proj1 declared) head)).
  rw context. exact sorted.
Qed.
End BranchCertificateChecking.


Section PredicateTransport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma reconstructed_predicate_context_conversion {Γ ci md id p p' ps ps'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (left : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (right : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      p'.(pindices) (case_predicate_context ci.(ci_ind) md id p'))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  destruct left as [np pred cu hw cache elim rel typed fin eta indices sort].
  destruct right as [np' pred' cu' hw' cache' elim' rel' typed' fin' eta' indices' sort'].
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.
(** Branch-context transport needs only the constructor declaration and the
    checked parameter walks. Its well-formedness certificates are derived,
    rather than supplied by metadata validation. *)
Lemma reconstructed_branch_context_conversion {Γ ind k md id cd p p' br br'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams)
      (List.rev (subst_instance p'.(puinst) md.(ind_params))))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ind md cd)) :
  conv_ctx Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd)
    (Γ ,,, case_branch_context ind md p' (forget_types br'.(bcontext)) cd).
Proof.
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters').
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ (proj1 declared)
    instance instance' instances count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (hw := recovered_constructor_context_wf wfΣ (p := p) hwΓ declared instance parameters cache).
  pose proof (hw' := recovered_constructor_context_wf wfΣ (p := p') hwΓ declared instance' parameters' cache').
  rw (case_branch_context_eq cache) (case_branch_context_eq cache') in hw, hw' |- *.
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance' instances
    count count' sub sub' compared cache cache' hw hw').
Qed.
End PredicateTransport.

