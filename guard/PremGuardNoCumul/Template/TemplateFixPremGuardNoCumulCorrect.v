(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require
  PCUICConversionCongruence PCUICRaiseInterpolation PCUICRaiseLift PCUICSafeConversionElChains
  TemplateAnnotationDerivation TemplateAnnotationSearch TemplateBidirectional TemplateCaseTyping
  TemplateConversion TemplateConversionBinderNames TemplateConversionCumul
  TemplateConversionCumulSound TemplateConversionEnvironmentModel TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionSplitTypes TemplateConversionTwoContexts
  TemplateConversionVerdicts TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckApplicationTrace TemplateDirectCheckEliminations
  TemplateDirectCheckEliminationsTrace TemplateDirectCheckTrace TemplateDirectConversionModel
  TemplateDirectDeclarationCheck TemplateDirectInductiveCorrectness TemplateDirectReconstruction
  TemplateDirectUniverseLevels TemplateGuardSpecification TemplateRecursiveTyping
  TemplateRecursiveWellformed TemplateStaged.
From Stdlib Require
  Lia ssrbool ssreflect.
From Equations.Prop Require
  DepElim.
From MetaRocq.Utils Require
  MROption utils.
From MetaRocq.Common Require
  BasicAst Kernames Reflect Universes config.
From MetaRocq.Template Require
  Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary
  PCUICAnnotatedTypingUnique PCUICAnnotationSkeleton PCUICAnnotationSkeletonLemmas PCUICAst
  PCUICAstUtils PCUICCaseInstantiation PCUICCases PCUICClosed PCUICClosedTyp PCUICContextSubst
  PCUICConversionBoundary PCUICConversionChain PCUICCtxInst PCUICCumulativitySpec PCUICEquality
  PCUICEraseAnnotations PCUICGlobalEnv PCUICGuardSpecification PCUICInduction PCUICInductiveRenaming
  PCUICInstDef PCUICLiftSubst PCUICNamelessDef PCUICOnFreeVars PCUICPrimitive PCUICPrimitiveFree
  PCUICRecursionSyntax PCUICReflect PCUICRenameTyp PCUICSigmaCalculus PCUICSubslet PCUICSubstCongr
  PCUICSubstitution PCUICTyping PCUICUnivSubst PCUICWeakeningEnv PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require
  PCUICContextConversionTyp PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require
  PCUICAlphaCase PCUICArityRaise PCUICChainCollapse PCUICClosedConv PCUICComputationalNormalSound
  PCUICContextSelfInstantiation PCUICErasureNormalDeterminism PCUICFixArgumentRelevance
  PCUICNormalCertificate PCUICNormalComparisonInduction PCUICNormalInjectivity PCUICNormalSound
  PCUICOnFreeVarsConv PCUICOnFreeVarsSpec PCUICRaiseJoin.
From MetaRocq.PCUIC.ElimGuard Require
  PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC.PremGuardNoCumul Require
  PCUICFixPremGuardNoCumul PCUICFixPremGuardNoCumulCorrect PCUICFixPremGuardNoCumulLemmas.
From MetaRocq.SafeChecker.PremGuardNoCumul Require
  TemplateFixPremGuardNoCumul.
From MetaRocq.TemplatePCUIC Require
  PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.PCUIC.SyntacticPositivity Require
  PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivityUniformParametersLemmas.
From MetaRocq.SafeChecker.ElimGuard Require
  TemplateFixElimGuard TemplateFixElimGuardCorrect.
From MetaRocq.UntypedSafeChecker Require
  UntypedSpineNormal.
From MetaRocq.SafeChecker.GuardChecker Require
  PCUICFixShape PCUICFixShapeNameless TemplateStructuralGuard TemplateStructuralGuardTyping.
From Partial Require
  Partial Util.
From MetaRocq.SafeChecker.SyntacticPositivity Require
  TemplateSyntacticPositivityEliminatorsCorrect.
From MetaRocq.SafeChecker.PremGuardNoCumul Require Import TemplateFixPremGuardNoCumulLemmas.

(** * Scope preservation through re-annotation *)

Module ReconstructionScope.

Import TemplateAnnotationDerivation.
(** Transfer the source occurrence check to the skeleton of a reconstruction. *)
Import ssreflect ssrbool Lia.
Import DepElim.
Import utils.
Import config BasicAst Universes Reflect.

Import PCUICAst PCUICTyping PCUICCases PCUICOnFreeVars PCUICPrimitive PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst PCUICAnnotatedSpine PCUICGlobalEnv
  PCUICAnnotationSkeleton PCUICAnnotationSkeletonLemmas PCUICGuardSpecification
  PCUICConversionBoundary PCUICPrimitiveFree PCUICRecursionSyntax PCUICReflect PCUICWfUniverses
  PCUICCtxInst.
Import PCUICWeakeningEnv PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible
  PCUICCaseInstantiation PCUICEquality.
Import PCUICRenameTyp.
Import PCUICNormalCertificate PCUICAlphaCase PCUICNormalInjectivity PCUICClosedConv.
Import TemplateAnnotationSearch TemplateConversionSimulations TemplateRecursiveTyping.
Import PCUICFixElimGuardCorrect.

Import PCUICContextSelfInstantiation.
Import TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateConversionFoundations TemplateConversion
  TemplateConversionTwoContexts TemplateConversionEnvironmentModel TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace TemplateDirectCheckEliminationsTrace TemplateBidirectional.
Import VariableScope ReconstructionTyping.
Import PCUICToTemplate.
Import PCUICEnvironment.
Import PCUICFixElimGuardEliminators.Regeneration.

Module R := TemplateAnnotationDerivation.
Set Default Goal Selector "!".

Module ScopeDescent := PCUICFixPremGuardNoCumulLemmas.Descent.

Section CastTargetScope.
Context {pc : PositivityCriterion} {pst : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    {signatures_backend : direct_signature_backend declarations}
    {valid_instance : universes_decl -> Instance.t -> bool}.
Local Abbreviation derives :=
    (@R.annotation_derivation cf gc Σ declarations signatures_backend valid_instance).

Definition scoped_trace_term raw chosen :=
  forall depth width,
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) (annotation_skeleton chosen) = true.

Local Definition scoped_trace_branch depth width (chosen : branch term) :=
  on_free_vars (entry_prefix_scope (#|chosen.(bcontext)| + depth) width)
      (annotation_skeleton chosen.(bbody)).

Local Definition scoped_trace_def depth width count (chosen : def sort term) :=
  on_free_vars (entry_prefix_scope depth width) (annotation_skeleton chosen.(dtype)) &&
  on_free_vars (entry_prefix_scope (count + depth) width) (annotation_skeleton chosen.(dbody)).

Definition trace_scope_goal judgment :=
  match judgment with
  | ej_infer _ raw chosen _ | ej_sort _ raw chosen _ | ej_check _ raw chosen _ =>
      scoped_trace_term raw chosen
  | ej_mfix _ _ raw chosen =>
      #|raw| = #|chosen| /\ forall depth width count,
        forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
          (Ast.noccur_between (count + depth) width)) raw = true ->
        forallb (scoped_trace_def depth width count) chosen = true
  | ej_branches _ _ _ _ _ _ _ _ _ raw chosen =>
      forall depth width,
        Ast.test_branches_k (fun k => Ast.noccur_between k width) depth raw = true ->
        forallb (scoped_trace_branch depth width) chosen = true
  | _ => True
  end.

Local Lemma closed_skeleton_scoped depth width chosen :
  closedn 0 chosen ->
  on_free_vars (entry_prefix_scope depth width) (annotation_skeleton chosen).
Proof.
  intro closed.
  apply closedn_annotation_skeleton in closed.
  rw closedP_on_free_vars in closed.
  eapply on_free_vars_impl; [|exact closed].
  intros index impossible. exfalso. unfold closedP in impossible.
  destruct index; discriminate.
Qed.

Local Lemma global_eta_closed raw chosen T :
  direct_global_eta_trace (Σ := Σ) raw chosen T -> closedn 0 chosen.
Proof.
  destruct 1; cbn zeta.
  - apply (closedn_it_mkLambda_or_LetIn []).
    + now apply (declared_inductive_telescope_closed wfΣ ind md id inst).
    + reflexivity.
    + cbn [closedn]. apply closedn_to_extended_list.
  - apply (closedn_it_mkLambda_or_LetIn []).
    + now apply (declared_constructor_telescope_closed wfΣ ind k md id cd inst).
    + pose proof (tel := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
        localenv_nil d c).
      rw app_context_nil_l in tel.
      pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) tel localenv_nil).
      rw app_context_nil_l in args.
      pose proof (sorted := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) tel d c args).
      exact (subject_closed sorted).
    + cbn [closedn]. apply closedn_to_extended_list.
Qed.

Local Lemma argument_trace_scoped depth width raw chosen Δ :
  direct_argument_trace (fun r a _ => Box (scoped_trace_term r a)) raw chosen Δ ->
  forallb (Ast.noccur_between depth width) raw = true ->
  forallb (fun a => on_free_vars (entry_prefix_scope depth width) (annotation_skeleton a))
    chosen = true.
Proof.
  intros trace.
  induction trace as [|na s A r rs a args Δ [scope] tail ih|na s A b rs args Δ tail ih];
    cbn [forallb]; intros scoped; try reflexivity.
  - move/andP: scoped => [first rest].
    apply/andP. split; [now apply scope|now apply ih].
  - now apply ih.
Qed.

Local Lemma array_trace_scoped depth width raw chosen :
  All2 (fun r a => Box (scoped_trace_term r a)) raw chosen ->
  forallb (Ast.noccur_between depth width) raw = true ->
  forallb (fun a => on_free_vars (entry_prefix_scope depth width) (annotation_skeleton a))
    chosen = true.
Proof.
  induction 1 as [|r a raw chosen [first] rest ih]; cbn [forallb]; intros scoped; try reflexivity.
  move/andP: scoped => [head tail]. apply/andP. split; [now apply first|now apply ih].
Qed.

Local Lemma argument_trace_length {checked raw chosen Δ} :
  direct_argument_trace checked raw chosen Δ -> #|raw| = #|chosen|.
Proof. induction 1; cbn; congruence. Qed.

Local Lemma global_trace_arguments_closed raw chosen T :
  direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] chosen T ->
  closedn 0 chosen.
Proof.
  intros trace. inversion trace; subst; cbn [closedn];
    match goal with
    | H : direct_argument_trace _ [] ?args _ |- _ =>
      destruct args; [reflexivity|discriminate (argument_trace_length H)]
    end.
Qed.

Local Definition scope_argument_children Γ raw args Δ
    (select : forall r a A, derives (ej_check Γ r a A) -> scoped_trace_term r a)
    (trace : direct_argument_trace (fun r a A => derives (ej_check Γ r a A)) raw args Δ) :
  direct_argument_trace (fun r a _ => Box (scoped_trace_term r a)) raw args Δ.
Proof.
  induction trace as [|na s A r rs a args Δ child tail ih|na s A b rs args Δ tail ih].
  - constructor.
  - constructor; [exact (box (select r a A child))|exact ih].
  - now constructor.
Defined.

Lemma annotation_trace_scoped judgment :
  derives judgment -> trace_scope_goal judgment.
Proof.
  revert judgment. fix descend 2. intros judgment trace.
  destruct trace; cbn [trace_scope_goal scoped_trace_term] in *.
  - intros depth width scoped. destruct s as [eta|saturated].
    + apply closed_skeleton_scoped. exact (global_eta_closed _ _ _ eta).
    + apply closed_skeleton_scoped. exact (global_trace_arguments_closed _ _ _ saturated).
  - destruct d; intros depth width scoped; reflexivity.
  - intros depth width scoped. exact scoped.
  - intros depth width scoped; reflexivity.
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    cbn [annotation_skeleton on_free_vars forallb andb].
    exact (descend _ trace depth width scoped).
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [/andP [values_ok default_ok] type_ok].
    cbn [array_node annotation_skeleton on_free_vars].
    rw mapu_prim_equation_4 test_prim_equation_4.
    cbn [map_array_model array_value array_default array_type].
    rw forallb_map. apply/andP. split; [apply/andP; split|].
    + eapply array_trace_scoped; [|exact values_ok].
      clear t e values_ok. induction a as [|r arg raws args traced tail ih]; [constructor|].
      constructor; [apply box; exact (descend _ traced)|exact ih].
    + exact (descend _ trace2 depth width default_ok).
    + exact (descend _ trace1 depth width type_ok).
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    cbn [annotation_skeleton on_free_vars].
    exact (descend _ trace depth width ltac:(now rw /= scoped)).
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [domain body].
    cbn [annotation_skeleton on_free_vars].
    rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)).
    apply/andP. split; [exact (descend _ trace1 depth width domain)|exact (descend _ trace2 (S depth) width body)].
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [domain body].
    cbn [annotation_skeleton on_free_vars].
    rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)).
    apply/and3P. split; [exact (descend _ trace1 depth width domain)|reflexivity|exact (descend _ trace2 (S depth) width body)].
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [/andP [value domain] body].
    cbn [annotation_skeleton on_free_vars].
    rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)).
    apply/and4P. split; [exact (descend _ trace2 depth width value)|exact (descend _ trace1 depth width domain)
      |exact (descend _ trace3 (S depth) width body)|reflexivity].
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [value _]. exact (descend _ trace2 depth width value).
  - intros depth width scoped. rw noccur_between_mkApps /= andb_true_r in scoped.
    move/andP: scoped => [function argument].
    cbn [annotation_skeleton on_free_vars].
    apply/and4P. split; try reflexivity.
    + exact (descend _ trace1 depth width function).
    + exact (descend _ trace2 depth width argument).
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [_ args_scope].
    destruct d; cbn [annotation_skeleton on_free_vars]; rw forallb_map.
    all: eapply argument_trace_scoped; [|exact args_scope].
    all: match goal with
    | children : direct_argument_trace _ _ _ _ |- _ =>
      exact (scope_argument_children _ _ _ _ (fun r a A child => descend _ child) children)
    end.
  - intros depth width scoped; reflexivity.
  - intros depth width scoped. cbn in scoped |- *.
    move/andP: scoped => [head tail].
    unfold scoped_trace_branch.
    have count := f_equal (@length aname) e.
    unfold forget_types in count. rw length_map in count.
    rw count in head.
    apply/andP. split; [exact (descend _ trace1 _ _ head)|exact (descend _ trace2 _ _ tail)].
  - intros depth width scoped. cbn [Ast.noccur_between] in scoped.
    move/andP: scoped => [/andP [motive_and_args subject] branches].
    unfold Ast.test_predicate in motive_and_args.
    move/andP: motive_and_args => [/andP [params motive] indices].
    pose proof (count := f_equal (@length aname) e).
    unfold forget_types in count. rw length_map in count.
    rw count in motive.
    have argument_scope : forallb (Ast.noccur_between depth width)
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
    { cbn [andb] in params. rw forallb_app params /=. now destruct (Ast.pinvert rawp). }
    have scoped_args : forallb (fun a =>
       on_free_vars (entry_prefix_scope depth width) (annotation_skeleton a))
       (p.(pparams) ++ p.(pindices)) = true.
    { eapply argument_trace_scoped; [|exact argument_scope].
      match goal with
      | children : direct_argument_trace _ _ _ _ |- _ =>
        exact (scope_argument_children _ _ _ _ (fun r a A child => descend _ child) children)
      end. }
    rw forallb_app in scoped_args.
    cbn [annotation_skeleton on_free_vars PCUICAst.pparams PCUICAst.pindices
      PCUICAst.pcontext PCUICAst.preturn].
    apply/and5P. split.
    + now rw !forallb_map.
    + unfold erased_context. rw length_map (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)).
      exact (descend _ trace1 _ _ motive).
    + apply ScopeDescent.guard_erased_context_free.
    + exact (descend _ trace2 depth width subject).
    + have all_branches := descend _ trace3 depth width branches.
      rw forallb_map. eapply forallb_impl; [|exact all_branches].
      intros br member checked. cbn [PCUICAst.bcontext PCUICAst.bbody].
      rw ScopeDescent.guard_erased_context_free /=.
      unfold erased_context. rw length_map (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)).
      exact checked.
  - exact (descend _ trace).
  - destruct s as [->|[cache [target ->]]]; [exact (descend _ trace)|].
    destruct cache; exact (descend _ trace).
  - split; [reflexivity|intros; reflexivity].
  - destruct (descend _ trace3) as [same tail].
    split; [cbn; now rw same|].
    intros depth width count scoped. cbn [forallb TemplateBasicAst.test_def] in scoped.
    move/andP: scoped => [/andP [dtype body] rest].
    apply/andP. split; [|exact (tail _ _ _ rest)].
    apply/andP. split; [exact (descend _ trace1 _ _ dtype)|exact (descend _ trace2 _ _ body)].
  - intros depth width scoped. destruct (descend _ trace) as [count bodies].
    destruct co; cbn [Ast.noccur_between] in scoped;
      cbn [annotation_skeleton on_free_vars]; rw length_map forallb_map.
    all: eapply forallb_impl; [|exact (bodies depth width #|ds| ltac:(now rw -count))].
    all: intros definition member ok; cbn [test_def map_def_su dtype dbody].
    all: apply/andP; split;
      [exact (proj1 (andb_prop _ _ ok))|
       rw (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _));
       exact (proj2 (andb_prop _ _ ok))].
Qed.

End CastTargetScope.

Section AnnotationScope.
Context {pc : PositivityCriterion} {pst : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    {signatures_backend : direct_signature_backend declarations}
    {valid_instance : universes_decl -> Instance.t -> bool}
    (disabled : use_cumulativity = false).
Local Abbreviation derives :=
    (@R.annotation_derivation cf gc Σ declarations signatures_backend valid_instance).

Import TemplateConversionReduction.
Local Lemma scoped_head_exposure Γ X A scope :
  R.head_exposure (Σ := Σ) Γ X A ->
  on_ctx_free_vars scope Γ ->
  on_free_vars scope X ->
  on_free_vars scope A.
Proof.
  intros [H [step core]] ctx_ok scoped. subst A.
  have exposed := scoped_whred (pst := pst) (gcc := gcc) wfΣ Γ scope _ _ ctx_ok step scoped.
  clear step ctx_ok scoped.
  induction H; cbn [source_surface_core on_free_vars] in *; try exact exposed.
  - now apply IHterm.
  - apply andb_prop in exposed as [_ exposed]. now apply IHterm2.
Qed.
(** The local context of a recursive block is determined by the
    signatures. The body scope invariant can be established after the
    context scope invariant. *)
Local Lemma scoped_fix_context_types scope Γ defs :
  on_ctx_free_vars scope Γ ->
  All (fun (d : def sort term) => on_free_vars scope d.(dtype)) defs ->
  on_ctx_free_vars (shiftnP #|defs| scope) (Γ ,,, fix_context defs).
Proof.
  intros ctx_ok signatures.
  set (scoped_defs := map (fun d : def sort term =>
    map_def id (fun _ => lift0 #|defs| d.(dtype)) d) defs).
  have same_ctx : fix_context scoped_defs = fix_context defs.
  { unfold fix_context, scoped_defs. now rw mapi_map. }
  have same_length : #|scoped_defs| = #|defs| by apply length_map.
  rw -same_ctx -same_length.
  apply on_ctx_free_vars_fix_context; [|exact ctx_ok].
  unfold scoped_defs. apply All_map.
  eapply All_impl; [exact signatures|].
  intros d scoped. change (on_free_vars scope d.(dtype) && on_free_vars (shiftnP #|scoped_defs| scope) (lift0 #|defs| d.(dtype))).
  rw same_length scoped. cbn. apply on_free_vars_lift0. now rw addnP_shiftnP.
Qed.

Local Lemma scoped_closed_context_subst scope ctx args values :
  context_subst ctx args values ->
  closedn_ctx 0 ctx ->
  forallb (on_free_vars scope) args ->
  forallb (on_free_vars scope) values.
Proof.
  induction 1 as [|older args values na sT A arg generated IH|
    older args values na sT body A generated IH];
    intros ctx_ok args_ok; [reflexivity| |].
  - move: ctx_ok. rw closedn_ctx_cons => /andP [older_ok _].
    rw forallb_app /= andb_true_r in args_ok.
    move/andP: args_ok => [args_ok arg_ok].
    cbn [forallb]. now rw arg_ok (IH older_ok args_ok).
  - move: ctx_ok. rw closedn_ctx_cons => /andP [older_ok /andP [body_ok _]].
    have values_ok := IH older_ok args_ok.
    cbn [forallb]. rw values_ok andb_true_r.
    apply on_free_vars_subst; [exact values_ok|].
    apply closedn_on_free_vars.
    now rw -(context_subst_length generated).
Qed.

Local Lemma scoped_constructor_type Γ ind i u md id cd args scope :
  declared_constructor Σ (ind, i) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)) ->
  forallb (on_free_vars scope) args ->
  on_free_vars scope (cstr_node_type ind md cd u args).
Proof.
  intros declared instance_ok typed_args args_ok.
  have empty_wf : wf_local Σ [] by constructor.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) empty_wf declared instance_ok).
  have local := typing_wf_local conclusion.
  rw app_context_nil_l in local.
  have closed_tel := closed_wf_local wfΣ local.
  have generated := PCUICCtxInst.ctx_inst_context_subst typed_args.
  have scoped_values := scoped_closed_context_subst scope _ _ _ generated closed_tel args_ok.
  have closed_conclusion := subject_closed (wfΣ := wfΣ) conclusion.
  rw app_context_nil_l (context_subst_length generated) in closed_conclusion.
  rw -(PCUICConversionBoundary.cstr_concl_subst instance_ok generated).
  apply on_free_vars_subst; [exact scoped_values|].
  now apply closedn_on_free_vars.
Qed.
Local Lemma direct_global_eta_closed raw subject signature :
  direct_global_eta_trace (Σ := Σ) raw subject signature ->
  closed subject * closed signature.
Proof.
  intros eta.
  destruct eta as [ind u md body declared instance_ok|ind ctor u md body cd declared instance_ok].
  - pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := [])
      localenv_nil declared instance_ok).
    pose proof boundary.1 as closed_telescope. rw app_context_nil_l in closed_telescope.
    have walk := ctx_inst_closed_self (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have core := type_Ind Σ _ ind u _ md body boundary.1 declared instance_ok walk.
    have sort_typed := type_Sort Σ _ _ boundary.1 boundary.2.
    destruct (type_annotated_lambda (wfΣ := wfΣ) core sort_typed) as [closed_term closed_type].
    exact (subject_closed (wfΣ := wfΣ) closed_term, subject_closed (wfΣ := wfΣ) closed_type).
  - pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
      localenv_nil declared instance_ok).
    pose proof boundary as closed_telescope. rw app_context_nil_l in closed_telescope.
    have walk := ctx_inst_closed_self (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have sorted := conv_boundary_cstr_type_sorting (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) boundary declared instance_ok walk.
    have core := type_Construct Σ _ ind ctor u _ md body cd boundary declared instance_ok walk.
    destruct (type_annotated_lambda (wfΣ := wfΣ) core sorted) as [closed_term closed_type].
    exact (subject_closed (wfΣ := wfΣ) closed_term, subject_closed (wfΣ := wfΣ) closed_type).
Qed.

Local Lemma direct_global_empty_closed Γ raw subject signature :
  Σ ⨾ Γ ⊢ subject : signature ->
  direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] subject signature ->
  closed subject * closed signature.
Proof.
  intros typed saturated.
  have no_values sources values telescope :
      direct_argument_trace (fun _ _ _ => unit) sources values telescope ->
      sources = [] -> values = [].
  { induction 1; intro no_sources; try discriminate; auto. }
  have move_empty_arguments Ξ : ctx_inst (typing Σ) Γ [] Ξ -> ctx_inst (typing Σ) [] [] Ξ.
  { intros walk. remember (@nil term) as arguments eqn:no_arguments in walk.
    induction walk; try discriminate no_arguments; constructor; auto. }
  remember (@nil Ast.term) as raw_arguments eqn:empty in saturated.
  destruct saturated as [ind u md body raw_args args declared walk|
    ind ctor u md body cd raw_args args declared walk].
  - pose proof (no_values _ _ _ walk empty) as ->.
    split; reflexivity.
  - pose proof (no_values _ _ _ walk empty) as ->.
    destruct (inversion_tConstruct typed) as [actual_md [actual_body [actual_cd
      [_ [actual_declared [instance_ok typed_args]]]]]].
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared) as declared_gen.
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
    destruct (declared_constructor_inj declared_gen actual_declared_gen) as [-> [-> ->]].
    have core := type_Construct Σ [] ind ctor u [] _ _ _
      localenv_nil actual_declared instance_ok (move_empty_arguments _ typed_args).
    exact (subject_closed (wfΣ := wfΣ) core, type_closed (wfΣ := wfΣ) core).
Qed.

Local Lemma scoped_telescope_product scope Δ s T :
  on_free_vars_ctx scope Δ ->
  on_free_vars (shiftnP #|Δ| scope) T ->
  on_free_vars scope (it_mkProd_or_LetIn Δ s T).
Proof.
  induction Δ as [|d Δ IH] in s, T |- *.
  - cbn [it_mkProd_or_LetIn length]. now rw shiftnP0.
  - change (on_free_vars_ctx scope (d :: Δ) ->
      on_free_vars (shiftnP (S #|Δ|) scope) T ->
      on_free_vars scope (it_mkProd_or_LetIn Δ
      (it_sort_of_prod [d] s) (mkProd_or_LetIn d s T))).
    rw on_free_vars_ctx_snoc.
    move/andP => [ctx decl] type.
    apply IH; [exact ctx|].
    rw on_free_vars_mkProd_or_LetIn decl /=.
    rw (on_free_vars_ext _ _ _ (shiftnP_add 1 #|Δ| scope)).
    exact type.
Qed.

Local Lemma scoped_telescope_lambda scope Δ s T t :
  on_free_vars_ctx scope Δ ->
  on_free_vars (shiftnP #|Δ| scope) T ->
  on_free_vars (shiftnP #|Δ| scope) t ->
  on_free_vars scope (it_mkLambda_or_LetIn Δ T s t).
Proof.
  induction Δ as [|[name [value|] A sA] Δ IH] in s, T, t |- *.
  all: try solve [cbn [it_mkLambda_or_LetIn length]; now rw shiftnP0].
  all: rw on_free_vars_ctx_snoc it_mkLambda_or_LetIn_cons;
    move/andP => [ctx decl] type body.
  all: apply IH; [exact ctx| |].
  all: cbn [mkLambda_or_LetIn type_of_lambda_or_LetIn on_free_vars on_free_vars_decl test_decl decl_name decl_sort decl_body decl_type fst snd] in *.
  all: try solve [move/andP: decl => [value_ok _]; apply on_free_vars_subst1; [exact value_ok|];
    rw (on_free_vars_ext _ _ _ (shiftnP_add 1 #|Δ| scope)); exact type].
  all: try solve [rw !(on_free_vars_ext _ _ _ (shiftnP_add 1 #|Δ| scope)) ?type ?body !andb_true_r;
    exact decl].
Qed.

Local Lemma scoped_subst_under_binder scope values t :
  forallb (on_free_vars scope) values = true ->
  on_free_vars (shiftnP 1 (shiftnP #|values| scope)) t ->
  on_free_vars (shiftnP 1 scope) (subst values 1 t).
Proof.
  intros values_ok term_ok.
  have scoped := on_free_vars_subst_gen _ _ values 1 t values_ok term_ok.
  have equality :
    substP 1 #|values| scope (shiftnP 1 (shiftnP #|values| scope)) ≐1 shiftnP 1 scope.
  { intros i. have step := shiftnP_substP 1 0 #|values| scope (shiftnP #|values| scope) i.
    change (shiftnP 1 (substP 0 #|values| scope (shiftnP #|values| scope)) i =
      substP 1 #|values| scope (shiftnP 1 (shiftnP #|values| scope)) i) in step.
    rw -step. unfold shiftnP. now rw substP_shiftnP. }
  now rw (on_free_vars_ext _ _ _ equality) in scoped.
Qed.

Local Lemma scoped_app_spine_tel scope tel s T values args :
  forallb (on_free_vars scope) values ->
  on_free_vars_ctx (shiftnP #|values| scope) (List.rev tel) ->
  on_free_vars (shiftnP (#|values| + #|tel|) scope) T ->
  forallb (on_free_vars scope) args ->
  forallb (on_free_vars_annot scope) (app_spine_tel tel s T values args).
Proof.
  induction tel as [|[name [value|] A sA] tel IH] in values, args |- *; [easy| |].
  all: intros values_ok tel_ok type_ok args_ok.
  all: cbn [List.rev] in tel_ok; rewrite on_free_vars_ctx_app in tel_ok.
  all: move/andP: tel_ok => [decl rest].
  all: cbn [on_free_vars_ctx] in decl.
  all: move/andP: decl => [decl _]; rw shiftnP0 in decl.
  all: cbn [on_free_vars_decl test_decl decl_body decl_type] in decl.
  all: rw (on_free_vars_ctx_proper _ _ (shiftnP_add 1 #|values| scope)) in rest.
  - cbn [app_spine_tel]. apply IH; cbn [forallb length].
    + move/andP: decl => [value_ok _]. now rw values_ok andb_true_r (on_free_vars_subst _ _ _ values_ok value_ok).
    + exact rest.
    + now replace (S #|values| + #|tel|) with (#|values| + #|(vdef name sA value A :: tel)|) by (cbn; lia).
    + exact args_ok.
  - destruct args as [|a args]; [reflexivity|].
    cbn [forallb app_spine_tel] in args_ok |- *. move/andP: args_ok => [a_ok args_ok].
    apply/andP. split.
    + unfold on_free_vars_annot. cbn [aa_dom aa_cod aa_arg].
      apply/and3P. split; [now apply on_free_vars_subst| |exact a_ok].
      apply scoped_subst_under_binder.
      * exact values_ok.
      * apply scoped_telescope_product; [now rw (on_free_vars_ctx_proper _ _ (shiftnP_add 1 #|values| scope))|].
        rw List.length_rev
          (on_free_vars_ext _ _ _ (shiftnP_add #|tel| 1 (shiftnP #|values| scope)))
          (on_free_vars_ext _ _ _ (shiftnP_add (#|tel| + 1) #|values| scope)).
        replace ((#|tel| + 1) + #|values|) with (#|values| + #|(vass name sA A :: tel)|) by (cbn; lia).
        exact type_ok.
    + apply IH; cbn [forallb length]; try assumption.
      * now rw a_ok values_ok.
      * now replace (S #|values| + #|tel|) with (#|values| + #|(vass name sA A :: tel)|) by (cbn; lia).
Qed.

Local Lemma scoped_case_type scope predctx (p : predicate term) indices c :
  on_free_vars_ctx scope predctx ->
  on_free_vars (shiftnP #|predctx| scope) p.(preturn) ->
  forallb (on_free_vars scope) indices ->
  on_free_vars scope c ->
  on_free_vars scope (case_type predctx p indices c).
Proof.
  intros ctx_ok motive_ok indices_ok subject_ok.
  unfold case_type. rw on_free_vars_mkApps.
  apply/andP. split.
  - unfold case_motive. now apply scoped_telescope_lambda.
  - unfold app_spine. apply scoped_app_spine_tel; cbn [length].
    + reflexivity.
    + rw List.rev_involutive shiftnP0. exact ctx_ok.
    + reflexivity.
    + now rw forallb_app /= indices_ok subject_ok.
Qed.
Local Definition reconstructed_scope depth width Γ raw t :=
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  Ast.noccur_between depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) t.

Local Definition reconstruction_scope_goal judgment : Prop :=
  match judgment with
  | ej_infer Γ raw t T => forall depth width,
      (Σ ⨾ Γ ⊢ t : T) ->
      on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
      Ast.noccur_between depth width raw = true ->
      on_free_vars (entry_prefix_scope depth width) t /\
      on_free_vars (entry_prefix_scope depth width) T
  | ej_check Γ raw t _ | ej_sort Γ raw t _ =>
      forall depth width, reconstructed_scope depth width Γ raw t
    | ej_mfix Γ Ξ raw defs =>
      (forall depth width,
        on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
        forallb (fun d => Ast.noccur_between depth width d.(TemplateBasicAst.dtype)) raw = true ->
        forallb (fun d => on_free_vars (entry_prefix_scope depth width) d.(dtype)) defs = true) /\
      (forall depth width,
        on_ctx_free_vars (entry_prefix_scope depth width) (Γ ,,, Ξ) ->
        forallb (fun d => Ast.noccur_between depth width d.(TemplateBasicAst.dbody)) raw = true ->
        forallb (fun d => on_free_vars (entry_prefix_scope depth width) d.(dbody)) defs = true)
  | ej_branches Γ ci p _ md _ _ n cds raw chosen =>
      forall depth width,
        on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
        forallb (on_free_vars (entry_prefix_scope depth width)) p.(pparams) ->
        All2i (fun _ cd br =>
          eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
          Box (closedn_ctx #|p.(pparams)| br.(bcontext))) n cds chosen ->
        Ast.test_branches_k (fun k => Ast.noccur_between k width) depth raw = true ->
        forallb (fun br =>
          test_context_k (fun k => on_free_vars (closedP k xpredT))
            #|p.(pparams)| br.(bcontext) &&
          on_free_vars (shiftnP #|br.(bcontext)| (entry_prefix_scope depth width)) br.(bbody))
          chosen = true
  | _ => True
  end.

Local Lemma empty_scope_term t scope : closedn 0 t -> on_free_vars scope t.
Proof. intros closed. rw -(on_free_vars_ext _ _ _ (shiftnP0 scope)). now apply closedn_on_free_vars. Qed.

Local Definition scope_argument_traces Γ depth width raw args tel
    (select : forall r a A, derives (ej_check Γ r a A) ->
      Ast.noccur_between depth width r = true ->
      on_free_vars (entry_prefix_scope depth width) a)
    (trace : direct_argument_trace (fun r a A => derives (ej_check Γ r a A)) raw args tel) :
    forallb (Ast.noccur_between depth width) raw = true ->
    forallb (on_free_vars (entry_prefix_scope depth width)) args = true.
Proof.
  induction trace as [|na s A r rs a args Δ child tail IH|na s A b rs args Δ tail IH].
  - reflexivity.
  - cbn [forallb]. move/andP => [head rest].
    apply/andP. split; [exact (select r a A child head)|exact (IH rest)].
  - exact IH.
Defined.

Local Lemma reconstructed_scope_trace judgment :
  derives judgment -> reconstruction_scope_goal judgment.
Proof.
  revert judgment. fix descend 2. intros judgment trace.
  destruct trace; cbn [reconstruction_scope_goal reconstructed_scope] in *.
  all: try solve [exact I].
  - (* Global heads. *)
    intros depth width typed ctx_ok raw_ok.
    destruct s as [eta|saturated].
    + destruct (direct_global_eta_closed _ _ _ eta) as [subject_closed type_closed].
      split; now apply empty_scope_term.
    + destruct (direct_global_empty_closed _ _ _ _ typed saturated) as [subject_closed type_closed].
      split; now apply empty_scope_term.
  - (* Leaves. *)
    intros depth width typed ctx_ok raw_ok.
    destruct d; split; try reflexivity.
    apply empty_scope_term. cbn. rw closedn_subst_instance.
    exact (declared_constant_closed_type (wfΣ := wfΣ) d).
  - (* Relative variable. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    split; [exact raw_ok|]. eapply scoped_relative_type; eassumption.
  - (* Universe. *) intros. split; reflexivity.
  - (* Projection. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    destruct (inversion_tProj typed) as
      (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
    have subject_exact := direct_inference_trace_typing valid_instance wfΣ _ _ _ _ trace _ subject.
    destruct (descend _ trace depth width subject_exact ctx_ok raw_ok) as [subject_ok inferred].
    match goal with
    | H : R.head_exposure _ _ _ |- _ =>
      have exposed := scoped_head_exposure _ _ _ _ H ctx_ok inferred; rename exposed into pars_ok
    end.
    cbn [on_free_vars] in pars_ok.
    split; [cbn [on_free_vars]; now rw pars_ok subject_ok|].
    pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
    apply declared_projection_lookup_gen in found.
    change (lookup_projection Σ p = Some (md, id, cd, pd)) in found.
    match goal with
    | computed : TemplateAnnotationSearch.principal_type _ _ _ = _ |- _ =>
      cbn [TemplateAnnotationSearch.principal_type] in computed;
      rw found in computed; injection computed as <-
    end.
    apply on_free_vars_subst.
    + cbn [forallb]. now rw subject_ok forallb_rev pars_ok.
    + apply closedn_on_free_vars.
      cbn [length]. now rw closedn_subst_instance List.length_rev count
        (declared_projection_closed (wfΣ := wfΣ) declared).
  - (* Array. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [/andP [raw_items raw_default_ok] raw_type_ok].
    have element := descend _ trace1 depth width ctx_ok raw_type_ok.
    have default := descend _ trace2 depth width ctx_ok raw_default_ok.
    split.
    + cbn [array_node on_free_vars]. rw test_prim_equation_4.
      cbn [array_value array_default array_type]. rw default element !andb_true_r.
      clear -descend a ctx_ok raw_items. induction a as [|r arg raws args traced tail ih]; [reflexivity|].
      cbn [forallb] in raw_items |- *. move/andP: raw_items => [scope_head scope_tail].
      apply/andP. split; [exact (descend _ traced depth width ctx_ok scope_head)|now apply ih].
    + match goal with
      | computed : TemplateAnnotationSearch.principal_type _ _ _ = _ |- _ =>
        change (option_map (prim_type (primArray; primArrayModel
          {| array_universe := u; array_type := A; array_default := d; array_value := xs |}))
          (primitive_constant Σ primArray) = Some T) in computed;
        destruct (primitive_constant Σ primArray) as [constant|] eqn:declared;
          [cbn [option_map] in computed; injection computed as <-|discriminate computed]
      end.
      rw prim_type_equation_4. cbn [array_type on_free_vars]. now rw element.
  - (* String. *)
    intros depth width typed ctx_ok raw_ok. split; [|reflexivity].
    cbn [on_free_vars]. cbn [Ast.noccur_between] in raw_ok.
    have expanded := (inversion_tStr typed).1.
    have typed_trace := direct_inference_trace_typing valid_instance wfΣ _ _ _ _ trace _ expanded.
    have source_scope : Ast.noccur_between depth width
      (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) = true.
    { cbn [Ast.noccur_between]. now rw raw_ok. }
    exact (proj1 (descend _ trace depth width typed_trace ctx_ok source_scope)).
  - (* Product. *)
    intros depth width typed ctx_ok raw_ok. split; [|reflexivity].
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [raw_domain raw_codomain].
    have domain := descend _ trace1 depth width ctx_ok raw_domain.
    cbn [on_free_vars].
    apply/andP. split; [exact domain|].
    rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)).
    eapply (descend _ trace2 _ _); [|exact raw_codomain].
    rw -(on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift 1 depth width)).
    now apply on_ctx_free_vars_snoc_ass.
  - (* Lambda. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [raw_domain raw_body].
    have domain := descend _ trace1 depth width ctx_ok raw_domain.
    have typed_body := (inversion_tLambda (wfΣ := wfΣ) (positivity_stable := pst) (gcc := gcc) typed).2.2.
    have extended := on_ctx_free_vars_snoc_ass _ _ na sa A ctx_ok domain.
    rw (on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift 1 depth width)) in extended.
    destruct (descend _ trace2 (S depth) width typed_body extended raw_body) as [body codomain].
    split; cbn [on_free_vars];
      rw !(on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)) domain;
      simpl in *; now rewrite ?body ?codomain.
  - (* Local binding. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [/andP [raw_value raw_type] raw_body].
    have type_scope := descend _ trace1 depth width ctx_ok raw_type.
    have value_scope := descend _ trace2 depth width ctx_ok raw_value.
    destruct (inversion_tLetIn typed) as [s [binding [result body]]].
    have extended := on_ctx_free_vars_snoc_def _ _ na sa a A ctx_ok type_scope value_scope.
    rw (on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift 1 depth width)) in extended.
    destruct (descend _ trace3 (S depth) width body extended raw_body) as [body_scope codomain].
    split.
    + cbn [on_free_vars]. now rw !(on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width))
        value_scope type_scope body_scope codomain.
    + apply on_free_vars_subst1; [exact value_scope|].
      now rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 depth width)).
  - (* Cast. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [raw_argument raw_target].
    split.
    + exact (descend _ trace2 depth width ctx_ok raw_argument).
    + exact (descend _ trace1 depth width ctx_ok raw_target).
  - (* Application. *)
    intros depth width typed ctx_ok raw_ok.
    rw noccur_between_mkApps /= andb_true_r in raw_ok.
    move/andP: raw_ok => [raw_fun raw_arg].
    have fun_typed := (inversion_tApp (wfΣ := wfΣ) (positivity_stable := pst) (gcc := gcc) typed).2.2.1.
    have exact_typed := direct_inference_trace_typing valid_instance wfΣ _ _ _ _ trace1 _ fun_typed.
    destruct (descend _ trace1 depth width exact_typed ctx_ok raw_fun) as [fn inferred].
    have exposed := scoped_head_exposure _ _ _ _ h ctx_ok inferred.
    cbn [on_free_vars] in exposed.
    move/andP: exposed => [domain codomain].
    have arg := descend _ trace2 depth width ctx_ok raw_arg.
    split.
    + cbn [on_free_vars]. now rw fn arg domain codomain.
    + now apply on_free_vars_subst1.
  - (* Saturated global applications. *)
    intros depth width typed ctx_ok raw_ok. cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [_ args_scope].
    match goal with
    | H : direct_global_application_trace _ _ _ _ _ |- _ =>
      destruct H as [ind u md id raw args declared children
                    |ind i u md id cd raw args declared children]
    end.
    all: have scoped_args := scope_argument_traces _ depth width _ _ _
      (fun r a A child scoped => descend _ child depth width ctx_ok scoped) children args_scope.
    + split; [exact scoped_args|reflexivity].
    + split; [exact scoped_args|].
      destruct (inversion_tConstruct typed) as [md' [id' [cd'
        [_ [actual [instance_ok typed_args]]]]]].
      pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared) as declared_gen.
      pose proof (declared_constructor_to_gen (wfΣ := wfΣ) actual) as actual_gen.
      destruct (declared_constructor_inj declared_gen actual_gen) as [-> [-> ->]].
      eapply scoped_constructor_type; eassumption.
  - (* End of branch list. *) intros. reflexivity.
  - (* Branch. *)
    intros depth width ctx_ok pars_ok caches raw_ok.
    depelim caches. destruct p0 as [cache [schema]].
    cbn [Ast.test_branches_k] in raw_ok.
    move/andP: raw_ok => [raw_head raw_tail].
    have names_count := f_equal (@length aname) e.
    unfold forget_types in names_count. rw length_map in names_count.
    rw names_count in raw_head.
    have schema_ok : test_context_k (fun k => on_free_vars (closedP k xpredT))
      #|p.(pparams)| br.(bcontext).
    { now rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars. }
    have ext := on_ctx_free_vars_inst_case_context _ _ _ p.(puinst)
      br.(bcontext) pars_ok schema_ok ctx_ok.
    fold (inst_case_branch_context p br) in ext.
    rw -(case_branch_context_eq cache) -(case_branch_type_fst ci.(ci_ind) md id p br ptm n cd) in ext.
    rw (on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift #|br.(bcontext)| depth width)) in ext.
    have head := descend _ trace1 _ _ ext raw_head.
    cbn [forallb]. apply/andP. split.
    + apply/andP. split; [exact schema_ok|].
      now rw (on_free_vars_ext _ _ _ (entry_scope_shift #|br.(bcontext)| depth width)).
    + exact (descend _ trace2 depth width ctx_ok pars_ok caches raw_tail).
  - (* Elimination. *)
    intros depth width typed ctx_ok raw_ok.
    cbn [Ast.noccur_between] in raw_ok.
    move/andP: raw_ok => [/andP [motive_and_args subject] branches].
    unfold Ast.test_predicate in motive_and_args.
    move/andP: motive_and_args => [/andP [params motive] indices].
    have count := f_equal (@length aname) e.
    unfold forget_types in count. rw length_map in count.
    rw count in motive.
    have argument_scope : forallb (Ast.noccur_between depth width)
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
    { cbn [andb] in params. rw forallb_app params /=. now destruct (Ast.pinvert rawp). }
    have scoped_args : forallb (on_free_vars (entry_prefix_scope depth width))
       (p.(pparams) ++ p.(pindices)) = true.
    { match goal with
      | children : direct_argument_trace _ _ _ _ |- _ =>
        exact (scope_argument_traces _ depth width _ _ _
          (fun r a A child scoped => descend _ child depth width ctx_ok scoped)
          children argument_scope)
      end. }
    move: scoped_args. rw forallb_app => /andP [params_ok indices_ok].
    have subject_ok := descend _ trace2 _ _ ctx_ok subject.
    destruct (inversion_tCase typed)
      as [md' [id' [indices' [ps [declared' [_ [_ [side [typed_branches _]]]]]]]]].
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) d) as expected_decl.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared') as read_decl.
    destruct (declared_inductive_inj expected_decl read_decl) as [same_md same_id].
    subst md' id'.
    destruct side as [_ wf_pred instance_ok local_pred same_pred _ _ _ _ _ _ _].
    have schema_ok : test_context_k (fun k => on_free_vars (closedP k xpredT))
      #|p.(pparams)| p.(pcontext).
    { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        (closedn_ctx_alpha same_pred) (wf_predicate_length_pars wf_pred).
      rw (declared_minductive_ind_npars (proj1 d)).
      exact (PCUICClosed.closed_ind_predicate_context d (declared_minductive_closed (wfΣ := wfΣ) (proj1 d))). }
    have pred_ctx_eq := case_predicate_context_eq same_pred.
    have extended := on_ctx_free_vars_inst_case_context _ _ _ p.(puinst)
      p.(pcontext) params_ok schema_ok ctx_ok.
    fold (inst_case_predicate_context p) in extended.
    rw -pred_ctx_eq in extended.
    have pred_scope := PCUICOnFreeVars.on_free_vars_ctx_inst_case_context _ _ _ p.(puinst) _ eq_refl params_ok schema_ok.
    fold (inst_case_predicate_context p) in pred_scope.
    rw -pred_ctx_eq in pred_scope.
    have motive_ok : on_free_vars
      (shiftnP #|p.(pcontext)| (entry_prefix_scope depth width)) p.(preturn).
    { rw (on_free_vars_ext _ _ _ (entry_scope_shift #|p.(pcontext)| depth width)).
      eapply (descend _ trace1 _ _); [|exact motive].
      now rw -(on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift #|p.(pcontext)| depth width)). }
    destruct typed_branches as [_ typed_branches].
    have caches : All2i (fun _ cd br =>
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
      Box (closedn_ctx #|p.(pparams)| br.(bcontext))) 0 id.(ind_ctors) brs.
    { eapply (All2i_impl (All2i_nth_hyp _ _ _ typed_branches)).
      intros i cd br [at_ctor [shape _]]. split; [exact shape|]. constructor.
      rw (closedn_ctx_alpha shape) (wf_predicate_length_pars wf_pred).
      apply (closed_cstr_branch_context_npars (wfΣ := wfΣ) (idecl := id) (i := i)); now split. }
    have branches_ok := descend _ trace3 _ _ ctx_ok params_ok caches branches.
    split.
    + cbn [on_free_vars]. now rw params_ok indices_ok motive_ok schema_ok subject_ok branches_ok.
    + apply scoped_case_type; try assumption.
      now rw (case_predicate_context_length wf_pred).
  - (* Sort. *)
    intros depth width ctx_ok raw_ok.
    have exact_type := direct_inference_trace_typing valid_instance wfΣ _ _ _ _ trace _ t0.
    exact (proj1 (descend _ trace depth width exact_type ctx_ok raw_ok)).
  - (* Checking. *)
    intros depth width ctx_ok raw_ok.
    destruct s as [->|[cache [target ->]]].
    + have exact_type := direct_inference_trace_typing valid_instance wfΣ _ _ _ _ trace _ t0.
      exact (proj1 (descend _ trace depth width exact_type ctx_ok raw_ok)).
    + exfalso. destruct cache; cbn [up_at] in t0;
        first [have cumulative := typing_tUpA_cumulative t0
              |have cumulative := typing_tUp_cumulative t0];
        congruence.
  - split; intros; reflexivity.
  - split; intros depth width ctx_ok raw_ok;
      cbn [forallb TemplateBasicAst.test_def] in raw_ok;
      move/andP: raw_ok => [raw_head raw_tail]; cbn [forallb]; apply/andP; split.
    + exact (descend _ trace1 depth width ctx_ok raw_head).
    + exact (proj1 (descend _ trace3) depth width ctx_ok raw_tail).
    + exact (descend _ trace2 depth width ctx_ok raw_head).
    + exact (proj2 (descend _ trace3) depth width ctx_ok raw_tail).
  - (* Recursion. *)
    intros depth width typed ctx_ok raw_ok.
    have count : #|rs| = #|ds|.
    { exact (proj1 (annotation_trace_scoped wfΣ (ej_mfix Γ (fix_context ds) rs ds) trace)). }
    destruct co; cbn [Ast.noccur_between] in raw_ok.
    all: have raw_sig : forallb (fun d => Ast.noccur_between depth width d.(TemplateBasicAst.dtype)) rs = true.
    all: try solve [eapply forallb_impl; [|exact raw_ok]; intros member _ checked;
      exact (proj1 (andb_prop _ _ checked))].
    all: have raw_bod : forallb (fun d => Ast.noccur_between (#|ds| + depth) width d.(TemplateBasicAst.dbody)) rs = true.
    all: try solve [rw -count; eapply forallb_impl; [|exact raw_ok]; intros member _ checked;
      exact (proj2 (andb_prop _ _ checked))].
    all: have signature := proj1 (descend _ trace) depth width ctx_ok raw_sig.
    all: have ext := scoped_fix_context_types _ _ _ ctx_ok (forallb_All _ _ signature).
    all: rw (on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift #|ds| depth width)) in ext.
    all: have bodies := proj2 (descend _ trace) _ _ ext raw_bod.
    all: split.
    all: try solve [exact (nth_error_forallb e signature)].
    all: cbn [on_free_vars]; apply forallb_forall; intros member appears.
    all: cbn [test_def]; apply/andP; split;
      [exact (proj1 (forallb_forall _ _) signature _ appears)|].
    all: rw (on_free_vars_ext _ _ _ (entry_scope_shift #|ds| depth width)).
    all: exact (proj1 (forallb_forall _ _) bodies _ appears).
Qed.

Lemma reconstructed_check_scope Γ raw t T depth width :
  derives (ej_check Γ raw t T) ->
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  Ast.noccur_between depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) t.
Proof. intros trace. exact (reconstructed_scope_trace _ trace depth width). Qed.

Lemma reconstructed_sort_scope Γ raw t s depth width :
  derives (ej_sort Γ raw t s) ->
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  Ast.noccur_between depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) t.
Proof. intros trace. exact (reconstructed_scope_trace _ trace depth width). Qed.

End AnnotationScope.

End ReconstructionScope.

Module UniformParameters.

Import TemplateAnnotationDerivation.
(** Uniform arguments remain in scope when the checker reconstructs a signature. *)
Import ssreflect ssrbool Lia.
Import utils MROption.
Import config BasicAst Universes Reflect.

Import PCUICToTemplate.
Import PCUICAst PCUICTyping PCUICCases PCUICOnFreeVars PCUICPrimitive PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst PCUICAnnotatedSpine PCUICGlobalEnv
  PCUICAnnotationSkeleton PCUICGuardSpecification PCUICConversionBoundary PCUICPrimitiveFree
  PCUICRecursionSyntax PCUICReflect PCUICWfUniverses PCUICCtxInst PCUICWeakeningEnv
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICCaseInstantiation
  PCUICEquality PCUICNamelessDef PCUICAstUtils PCUICSigmaCalculus PCUICCumulativitySpec
  PCUICWfUniverses.
Import PCUICNormalCertificate PCUICAlphaCase PCUICNormalInjectivity PCUICClosedConv.
Import PCUICSyntacticPositivityUniformParametersLemmas.

Import TemplateStaged TemplateGuardSpecification TemplateConversion TemplateDirectUniverseLevels
  TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateConversionFoundations TemplateConversionTwoContexts
  TemplateConversionSimulations TemplateConversionVerdicts TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace TemplateDirectCheckEliminationsTrace TemplateBidirectional
  TemplateRecursiveTyping.

Import TemplateFixPremGuardNoCumul.
Import VariableScope ReconstructionScope.
Import PCUICEnvironment TemplateConversionReduction RecursionSyntax OptionMonadNotation.
Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module Uniform := PCUICSyntacticPositivityUniformParameters.

Section UniformScope.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (ds : template_staged_declarations)
    (wfΣ : wf Σ) (disabled : use_cumulativity = false)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).
Local Abbreviation derives :=
  (@R.annotation_derivation cf gc Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).
Local Abbreviation view := (template_guard_view Σ ds).

Section UniformSignatureReconstruction.
Local Set Default Goal Selector "1".

Local Abbreviation nameless := TemplateFixElimGuard.erase_binder_names.
Local Abbreviation anon := TemplateFixElimGuard.erase_binder_name.
Import TypingCertificates RecursionSyntax TemplateConversionErasureCoherence.


Local Lemma template_nonoccurrence_nameless raw : forall depth width,
  Ast.noccur_between depth width (nameless raw) = Ast.noccur_between depth width raw.
Proof.
  revert raw. fix ih 1. intros raw depth width.
  destruct raw as [n|var|ev args|s|body kind target|name A B|name A body
    |name b A body|f args|kn u|ind u|ind c u|ci p c branches|pr t
    |defs idx|defs idx|i|fl|str|u items default A|ind value|names payload expansion];
    cbn [TemplateFixElimGuard.erase_binder_names Ast.noccur_between]; try reflexivity.
  - induction args as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw (ih x depth width) rest.
  - now rw (ih body depth width) (ih target depth width).
  - now rw (ih A depth width) (ih B (S depth) width).
  - now rw (ih A depth width) (ih body (S depth) width).
  - now rw (ih b depth width) (ih A depth width) (ih body (S depth) width).
  - rw (ih f depth width). f_equal.
    induction args as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw (ih x depth width) rest.
  - destruct p as [univ params binders pred indices].
    assert (pars : forallb (Ast.noccur_between depth width) (map nameless params) =
      forallb (Ast.noccur_between depth width) params).
    { induction params as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw (ih x depth width) rest. }
    assert (idx : option_default (forallb (Ast.noccur_between depth width))
      (option_map (map nameless) indices) true =
      option_default (forallb (Ast.noccur_between depth width)) indices true).
    { destruct indices as [xs|]; [|reflexivity]. cbn.
      induction xs as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw (ih x depth width) rest. }
    assert (branch_scope :
      Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
        (map (fun b => {| Ast.bcontext := map anon b.(Ast.bcontext);
                          Ast.bbody := nameless b.(Ast.bbody) |}) branches) =
      Ast.test_branches_k (fun k => Ast.noccur_between k width) depth branches).
    { induction branches as [|[context body] tail rest]; [reflexivity|].
      change ((Ast.noccur_between (#|map anon context| + depth) width (nameless body) &&
        Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
          (map (fun b => {| Ast.bcontext := map anon b.(Ast.bcontext);
                            Ast.bbody := nameless b.(Ast.bbody) |}) tail)) =
        (Ast.noccur_between (#|context| + depth) width body &&
          Ast.test_branches_k (fun k => Ast.noccur_between k width) depth tail)).
      now rw length_map (ih body (#|context| + depth) width) rest. }
    change (((true && forallb (Ast.noccur_between depth width) (map nameless params) &&
      Ast.noccur_between (#|map anon binders| + depth) width (nameless pred) &&
      option_default (forallb (Ast.noccur_between depth width))
        (option_map (map nameless) indices) true) &&
      Ast.noccur_between depth width (nameless c) &&
      Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
        (map (fun b => {| Ast.bcontext := map anon b.(Ast.bcontext);
                          Ast.bbody := nameless b.(Ast.bbody) |}) branches)) =
      ((true && forallb (Ast.noccur_between depth width) params &&
        Ast.noccur_between (#|binders| + depth) width pred &&
        option_default (forallb (Ast.noccur_between depth width)) indices true) &&
        Ast.noccur_between depth width c &&
        Ast.test_branches_k (fun k => Ast.noccur_between k width) depth branches)).
    now rw length_map pars (ih pred (#|binders| + depth) width) idx (ih c depth width) branch_scope.
  - exact (ih t depth width).
  - rw length_map.
    set (body_depth := #|defs| + depth). clearbody body_depth.
    induction defs as [|[name ty body rarg] tail rest]; [reflexivity|].
    change (((Ast.noccur_between depth width (nameless ty) &&
      Ast.noccur_between body_depth width (nameless body)) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width))
        (map (fun d => {| TemplateBasicAst.dname := anon d.(TemplateBasicAst.dname);
                          TemplateBasicAst.dtype := nameless d.(TemplateBasicAst.dtype);
                          TemplateBasicAst.dbody := nameless d.(TemplateBasicAst.dbody);
                          TemplateBasicAst.rarg := d.(TemplateBasicAst.rarg) |}) tail)) =
      ((Ast.noccur_between depth width ty && Ast.noccur_between body_depth width body) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width)) tail)).
    now rw (ih ty depth width) (ih body body_depth width) rest.
  - rw length_map.
    set (body_depth := #|defs| + depth). clearbody body_depth.
    induction defs as [|[name ty body rarg] tail rest]; [reflexivity|].
    change (((Ast.noccur_between depth width (nameless ty) &&
      Ast.noccur_between body_depth width (nameless body)) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width))
        (map (fun d => {| TemplateBasicAst.dname := anon d.(TemplateBasicAst.dname);
                          TemplateBasicAst.dtype := nameless d.(TemplateBasicAst.dtype);
                          TemplateBasicAst.dbody := nameless d.(TemplateBasicAst.dbody);
                          TemplateBasicAst.rarg := d.(TemplateBasicAst.rarg) |}) tail)) =
      ((Ast.noccur_between depth width ty && Ast.noccur_between body_depth width body) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width)) tail)).
    now rw (ih ty depth width) (ih body body_depth width) rest.
  - rw (ih default depth width) (ih A depth width). do 2 f_equal.
    induction items as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw (ih x depth width) rest.
  - exact (ih expansion depth width).
Qed.

Local Lemma template_lift_avoids_gap raw : forall depth width,
  Ast.noccur_between depth width (Ast.lift width depth raw) = true.
Proof.
  revert raw. fix ih 1. intros raw depth width.
  destruct raw as [n|var|ev args|s|body kind target|name A B|name A body
    |name b A body|f args|kn u|ind u|ind c u|ci p c branches|pr t
    |defs idx|defs idx|i|fl|str|u items default A|ind value|names payload expansion];
    cbn [Ast.lift Ast.noccur_between]; try reflexivity;
    try solve [now rw ?ih].
  - destruct (depth <=? n) eqn:bound; apply/orP.
    + right. apply Nat.leb_le in bound. apply Nat.leb_le. lia.
    + left. now apply Nat.ltb_lt, Nat.leb_gt.
  - induction args as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw ih rest.
  - rw ih. induction args as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw ih rest.
  - destruct p as [univ params binders pred indices].
    assert (pars : forallb (Ast.noccur_between depth width) (map (Ast.lift width depth) params) = true).
    { induction params as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw ih rest. }
    assert (motive : Ast.noccur_between (#|binders| + depth) width
      (Ast.lift width (#|binders| + depth) pred) = true) by apply ih.
    assert (idx : option_default (forallb (Ast.noccur_between depth width))
      (option_map (map (Ast.lift width depth)) indices) true = true).
    { destruct indices as [xs|]; [|reflexivity]. cbn.
      induction xs as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw ih rest. }
    assert (branch_scope : Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
      (Ast.map_branches_k (Ast.lift width) depth branches) = true).
    { induction branches as [|[context body] tail rest]; [reflexivity|].
      change (Ast.noccur_between (#|context| + depth) width
        (Ast.lift width (#|context| + depth) body) &&
        Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
          (Ast.map_branches_k (Ast.lift width) depth tail) = true).
      now rw ih rest. }
    change ((true && forallb (Ast.noccur_between depth width) (map (Ast.lift width depth) params) &&
      Ast.noccur_between (#|binders| + depth) width (Ast.lift width (#|binders| + depth) pred) &&
      option_default (forallb (Ast.noccur_between depth width))
        (option_map (map (Ast.lift width depth)) indices) true) &&
      Ast.noccur_between depth width (Ast.lift width depth c) &&
      Ast.test_branches_k (fun k => Ast.noccur_between k width) depth
        (Ast.map_branches_k (Ast.lift width) depth branches) = true).
    now rw pars motive idx ih branch_scope.
  - rw length_map.
    set (body_depth := #|defs| + depth). clearbody body_depth.
    induction defs as [|[name ty body rarg] tail rest]; [reflexivity|].
    change ((Ast.noccur_between depth width (Ast.lift width depth ty) &&
      Ast.noccur_between body_depth width (Ast.lift width body_depth body)) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width))
        (map (TemplateBasicAst.map_def (Ast.lift width depth) (Ast.lift width body_depth)) tail) = true).
    now rw !ih rest.
  - rw length_map.
    set (body_depth := #|defs| + depth). clearbody body_depth.
    induction defs as [|[name ty body rarg] tail rest]; [reflexivity|].
    change ((Ast.noccur_between depth width (Ast.lift width depth ty) &&
      Ast.noccur_between body_depth width (Ast.lift width body_depth body)) &&
      forallb (TemplateBasicAst.test_def (Ast.noccur_between depth width)
        (Ast.noccur_between body_depth width))
        (map (TemplateBasicAst.map_def (Ast.lift width depth) (Ast.lift width body_depth)) tail) = true).
    now rw !ih rest.
  - rw !ih !andb_true_r.
    induction items as [|x xs rest]; [reflexivity|]. cbn [map forallb]. now rw ih rest.
Qed.

Local Lemma erased_prefix_has_uniform_scope npars nuniform nindices rarg tele args prefix :
  P.read_prefix_data npars nuniform nindices rarg tele args = Some prefix ->
  forallb (fun arg => Ast.noccur_between 0 (rarg - prefix.(P.prefix_nfixed)) (trans arg))
    (firstn nuniform args) = true.
Proof.
  unfold P.read_prefix_data.
  set (width := npars - nuniform + nindices).
  set (uniform := firstn nuniform args).
  set (lowered := map (rename (fun i => i - width)) uniform).
  destruct ((width <=? rarg) && (#|args| == npars + nindices) &&
    (skipn nuniform args == map tRel (List.rev (seq 0 width))) &&
    (map (lift0 width) lowered == uniform)) eqn:accepted; [|discriminate].
  intros [= <-]. cbn [P.prefix_nfixed].
  apply Bool.andb_true_iff in accepted as [prefix_checked roundtrip].
  apply Bool.andb_true_iff in prefix_checked as [prefix_fits _].
  apply Bool.andb_true_iff in prefix_fits as [fits _].
  apply Nat.leb_le in fits.
  apply eqb_eq in roundtrip.
  replace (rarg - (rarg - width)) with width by lia.
  rw -roundtrip forallb_map.
  apply forallb_forall. intros arg _.
  rw trans_lift. apply template_lift_avoids_gap.
Qed.

Local Lemma uniform_scope_before_cast_erasure (view : Ast.term -> Ast.term) casts
    raw erased limit width :
  map view raw = map trans erased ->
  forallb (fun arg => Ast.noccur_between 0 width (trans arg)) (firstn limit erased) = true ->
  forallb casts (firstn limit raw) = true ->
  (forall arg, casts arg = true -> Ast.noccur_between 0 width (view arg) = true ->
    Ast.noccur_between 0 width arg = true) ->
  forallb (Ast.noccur_between 0 width) (firstn limit raw) = true.
Proof.
  intros erased_eq visible cast_targets restore.
  have viewed : forallb (fun arg => Ast.noccur_between 0 width (view arg)) (firstn limit raw) = true.
  { now rw -forallb_map -firstn_map erased_eq firstn_map forallb_map. }
  apply forallb_forall. intros arg appears.
  exact (restore arg (proj1 (forallb_forall _ _) cast_targets arg appears)
    (proj1 (forallb_forall _ _) viewed arg appears)).
Qed.

Local Abbreviation Strip := PCUICCumulativitySpec.strip_up.
Fixpoint raw_domain_at preceding (dtype : Ast.term) : option Ast.term :=
  match dtype with
  | Ast.tProd _ domain codomain =>
      match preceding with
      | 0 => Some domain
      | S preceding => raw_domain_at preceding codomain
      end
  | _ => None
  end.

Local Lemma trans_applied_inductive_view t :
  forall ind u args,
    P.view_appplied_tInd t = Some (ind, u, args) ->
    trans t = Ast.mkApps (Ast.tInd ind u) (map trans args).
Proof.
  induction t; intros read_ind read_inst read_args found; cbn [P.view_appplied_tInd] in found;
    try discriminate.
  - destruct (P.view_appplied_tInd t3) as [[[head inst] indices]|] eqn:head_view;
      [|cbn [obind] in found; discriminate found].
    cbn [obind] in found. injection found as <- <- <-.
    cbn [trans]. rw (IHt3 _ _ _ eq_refl) AstUtils.mkApps_app map_app. reflexivity.
  - now injection found as <- <- <-.
Qed.

Local Lemma trans_strip_universe_sort_lifts t : trans (Strip t) = trans t.
Proof. induction t; cbn [PCUICCumulativitySpec.strip_up trans]; auto. Qed.

Local Lemma trans_structural_type_view preceding t tele ind u args :
  P.structural_type_view preceding t = Some (tele, ind, u, args) ->
  raw_domain_at preceding (trans t) = Some (Ast.mkApps (Ast.tInd ind u) (map trans args)).
Proof.
  induction preceding in t, tele |- *.
  - intros found. unfold P.structural_type_view in found.
    cbn [strip_prods obind] in found.
    destruct t; try discriminate found.
    lazymatch type of found with
    | context [P.view_appplied_tInd ?domain] =>
      destruct (P.view_appplied_tInd domain) as [[[head inst] indices]|] eqn:domain_view;
        [|cbn [obind] in found; discriminate found]
    end.
    cbn [obind] in found. injection found as <- <- <- <-.
    cbn [raw_domain_at trans]. f_equal. now apply trans_applied_inductive_view.
  - unfold P.structural_type_view at 1. cbn [strip_prods].
    rw -trans_strip_universe_sort_lifts.
    destruct (Strip t); try discriminate.
    lazymatch goal with
    | |- context [strip_prods preceding ?codomain] =>
      destruct (strip_prods preceding codomain) as [[remaining tail]|] eqn:rest;
        [|discriminate];
      intros found;
      apply (IHpreceding codomain remaining);
      unfold P.structural_type_view; rw rest;
      destruct tail; cbn [obind] in found |- *; try discriminate
    end.
    lazymatch type of found with
    | context [P.view_appplied_tInd ?domain] =>
      destruct (P.view_appplied_tInd domain) as [[[head inst] indices]|] eqn:domain_view;
        [|cbn [obind] in found; discriminate found]
    end.
    inversion found. reflexivity.
Qed.

Local Lemma raw_domain_at_erase_names preceding raw :
  raw_domain_at preceding (nameless raw) =
  option_map nameless (raw_domain_at preceding raw).
Proof.
  revert raw preceding. fix ih 1. intros raw [|preceding].
  all: destruct raw as [n|var|ev args|s|body kind target|name A B|name A body
    |name b A body|f args|kn u|ind u|ind c u|ci p c branches|pr t
    |defs idx|defs idx|i|fl|str|u items default A|ind value|names payload expansion];
    cbn [raw_domain_at TemplateFixElimGuard.erase_binder_names]; try reflexivity.
  exact (ih B preceding).
Qed.

Local Lemma erased_structural_type_view preceding full tele ind u args :
  P.structural_type_view preceding (nl (annotation_skeleton full)) = Some (tele, ind, u, args) ->
  forall domain,
    raw_domain_at preceding (trans full) = Some domain ->
    AstUtils.decompose_app (nameless domain) = (Ast.tInd ind u, map trans args).
Proof.
  intros recovered domain selected.
  pose proof (view := trans_structural_type_view _ _ _ _ _ _ recovered).
  rw TemplateFixElimGuardCorrect.Completeness.trans_nl TemplateFixElimGuardCorrect.Completeness.trans_annotation_skeleton
    raw_domain_at_erase_names selected in view.
  injection view as erased.
  rw erased. now apply AstUtils.decompose_app_mkApps.
Qed.

Local Lemma decompose_app_erase_names raw :
  AstUtils.decompose_app (nameless raw) =
  (nameless (AstUtils.decompose_app raw).1, map nameless (AstUtils.decompose_app raw).2).
Proof. now destruct raw. Qed.

Local Lemma scoped_structural_domain_view (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ) Γ domain s ind u erased_args :
  Σ ⨾ Γ ⊢ domain : tSort s ->
  AstUtils.decompose_app (nameless (trans domain)) = (Ast.tInd ind u, map trans erased_args) ->
  ∑ args,
    (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core domain = tInd ind u args) *
    (map (fun arg => nameless (trans arg)) args = map trans erased_args).
Proof.
  intros typed visible.
  rw decompose_app_erase_names in visible.
  destruct (AstUtils.decompose_app (trans domain)) as [head raw_args] eqn:decomposed.
  have head_eq : nameless head = Ast.tInd ind u := f_equal fst visible.
  have args_eq : map nameless raw_args = map trans erased_args := f_equal snd visible.
  assert (head_visible : head = Ast.tInd ind u).
  { destruct head; cbn [TemplateFixElimGuard.erase_binder_names] in head_eq;
      try discriminate head_eq; exact head_eq. }
  subst head.
  destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_inductive_inv
    wfΣ inj norm typed decomposed) as [args [core erased]].
  exists args. split; [exact core|].
  rw -map_map erased. exact args_eq.
Qed.

End UniformSignatureReconstruction.

Local Abbreviation uniform_term_view :=
  (@direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Local Lemma saturated_inductive_sort_origin Γ ind u raw args s :
  derives (ej_sort Γ (Ast.tApp (Ast.tInd ind u) raw) (tInd ind u args) s) ->
  (@direct_saturated (staged_completed_view ds) (staged_direct_signatures ds) (Ast.tInd ind u) #|raw| = true) *
  (∑ md id, declared_inductive Σ ind md id *
    direct_argument_trace (fun r a A => derives (ej_check Γ r a A))
      raw args (List.rev (ind_telescope md id u))).
Proof.
  intros sorting. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ (ej_infer _ (Ast.tApp (Ast.tInd _ _) _) (tInd _ _ _) _) |- _ =>
    inversion traced; subst
  end.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : tInd _ _ _ = (if ?b then _ else _) |- _ => destruct b; discriminate H
    | H : (if ?b then _ else _) = tInd _ _ _ |- _ => destruct b; discriminate H
    end].
  split; [assumption|].
  match goal with
  | H : direct_global_application_trace _ (Ast.tInd _ _) _ (tInd _ _ _) _ |- _ => inversion H; subst
  end.
  do 2 eexists. split; eassumption.
Qed.

Local Lemma saturated_view_argument_alignment ind u raw args :
  @direct_saturated (staged_completed_view ds) (staged_direct_signatures ds) (Ast.tInd ind u) #|raw| = true ->
  uniform_term_view (Ast.tApp (Ast.tInd ind u) raw) =
    trans (tInd ind u args) ->
  map (uniform_term_view) raw = map trans args.
Proof.
  destruct raw as [|r raw]; destruct args as [|a args]; intros saturated shape; try reflexivity.
  - cbn [template_guard_view direct_cast_view trans Ast.isApp map Ast.mkApps] in shape.
    discriminate shape.
  - cbn [template_guard_view direct_cast_view trans Ast.isApp map Ast.mkApps] in shape.
    rw saturated in shape. discriminate shape.
  - cbn [template_guard_view direct_cast_view trans Ast.isApp map Ast.mkApps] in shape.
    rw saturated in shape.
    exact (f_equal (fun t => match t with Ast.tApp _ args => args | _ => [] end) shape).
Qed.

Local Lemma saturated_inductive_sort_bare Γ ind u raw subject s args :
  derives (ej_sort Γ (Ast.tApp (Ast.tInd ind u) raw) subject s) ->
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core subject =
    tInd ind u args ->
  subject = tInd ind u args.
Proof.
  intros sorting core. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ (ej_infer _ (Ast.tApp (Ast.tInd _ _) _) _ _) |- _ =>
    inversion traced; subst
  end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : Ast.tApp _ _ = (if ?b then _ else _) |- _ => destruct b; discriminate H
    | H : (if ?b then _ else _) = Ast.tApp _ _ |- _ => destruct b; discriminate H
    end].
  match goal with
  | H : direct_global_application_trace _ (Ast.tInd _ _) _ _ _ |- _ => inversion H; subst
  end.
  exact core.
Qed.

Local Lemma direct_trace_no_raw_arguments check args tel :
  direct_argument_trace check [] args tel -> args = [].
Proof.
  intros traced. remember [] as raw eqn:empty in traced.
  induction traced; [reflexivity|discriminate empty|now apply IHtraced].
Qed.

Local Lemma empty_telescope_of_inductive_core telescope sort_type sorted_at body ind u args :
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core
    (it_mkLambda_or_LetIn telescope sort_type sorted_at body) = tInd ind u args ->
  telescope = [].
Proof.
  induction telescope as [|[name [let_body|] dtype s] rest ih] using List.rev_ind;
    [reflexivity| |].
  all: rw it_mkLambda_or_LetIn_app.
  all: cbn [it_mkLambda_or_LetIn mkLambda_or_LetIn
       TemplateConversionSimulations.TemplateConversionReduction.source_surface_core].
  all: discriminate.
Qed.

Local Lemma inductive_domain_source_shape Γ raw subject s ind u args :
  derives (ej_sort Γ raw subject s) ->
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core subject =
    tInd ind u args ->
  (∑ head,
     ((raw = Ast.tInd ind u) * (args = [])) + (raw = Ast.tApp (Ast.tInd ind u) head)) +
  (∑ inner cast_kind target, raw = Ast.tCast inner cast_kind target).
Proof.
  intros sorting core. inversion sorting; subst.
  match goal with traced : R.annotation_derivation _ (ej_infer _ _ _ _) |- _ => inversion traced; subst end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_leaf_origin _ _ _ |- _ => inversion H; subst; discriminate core
    | H : TemplateConversionSimulations.TemplateConversionReduction.source_surface_core (if ?b then _ else _) = _
      |- _ => destruct b; discriminate H
    end].
  - match goal with H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]
    end.
    + inversion eta; subst.
      all: pose proof (empty := empty_telescope_of_inductive_core _ _ _ _ _ _ _ core).
      all: rw empty in core; cbn [it_mkLambda_or_LetIn to_extended_list
        TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
      all: try discriminate core.
      all: inversion core; subst; left; exists []; left; now split.
    + inversion saturated; subst; cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core;
        try discriminate core.
      inversion core; subst. left. exists []. left. split; [reflexivity|].
      now eapply direct_trace_no_raw_arguments.
  - right. now repeat eexists.
  - match goal with H : direct_global_application_trace _ _ _ _ _ |- _ => inversion H; subst end;
      cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core;
      try discriminate core.
    inversion core; subst. left. eexists. now right.
Qed.

Local Lemma inductive_cast_sort_origin Γ raw target ck chosen s ind u args :
  derives (ej_sort Γ (Ast.tCast raw ck target) chosen s) ->
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core chosen = tInd ind u args ->
  ∑ A target_sort, derives (ej_sort Γ target A target_sort) *
    derives (ej_check Γ raw chosen A) *
    (Σ ⨾ Γ ⊢ chosen : tSort s).
Proof.
  intros sorting core. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ (ej_infer _ (Ast.tCast _ _ _) _ _) |- _ => inversion traced; subst
  end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : Ast.tCast _ _ _ = (if ?b then _ else _) |- _ => destruct b; discriminate H
    | H : (if ?b then _ else _) = Ast.tCast _ _ _ |- _ => destruct b; discriminate H
    end].
  do 2 eexists. split; [split|]; eassumption.
Qed.
Local Definition literal_product_trace Γ raw subject : Prop :=
  match raw with
  | Ast.tProd name raw_A raw_B =>
      ∥ ∑ A B sA sB, (subject = tProd name sA sB A B) *
        derives (ej_sort Γ raw_A A sA) *
        derives (ej_sort (Γ ,, vass name sA A) raw_B B sB) ∥
  | _ => True
  end.

Local Definition signature_product_trace (j : elaboration_judgment) : Prop :=
  match j with
  | ej_infer Γ raw subject _ | ej_sort Γ raw subject _ => literal_product_trace Γ raw subject
  | _ => True
  end.

Local Lemma reconstruct_product_trace j :
  derives j -> signature_product_trace j.
Proof.
  intros trace. induction trace; cbn [signature_product_trace literal_product_trace] in *; try exact I.
  all: try solve
    [destruct src; cbn [literal_product_trace] in *; try exact I;
     repeat match goal with h : ∥ _ ∥ |- _ => destruct h as [[? [? [? [? [[bad _] _]]]]]] end;
     discriminate].
  - destruct src; cbn [literal_product_trace] in *; try exact I;
      match goal with
      | h : _ + _ |- _ => destruct h as [eta|saturated]; [inversion eta|inversion saturated]
      end.
  - inversion d; exact I.
  - apply sq. exists A, B, sa, sb. now repeat split.
  - destruct x; exact I.
  - assumption.
  - destruct co; exact I.
Qed.

Local Lemma literal_product_sort Γ name raw_A raw_B subject s :
  derives (ej_sort Γ (Ast.tProd name raw_A raw_B) subject s) ->
  ∥ ∑ A B sA sB, (subject = tProd name sA sB A B) *
    derives (ej_sort Γ raw_A A sA) *
    derives (ej_sort (Γ ,, vass name sA A) raw_B B sB) ∥.
Proof. exact (reconstruct_product_trace _). Qed.

Local Lemma literal_product_cast_trace Γ raw target ck chosen s name raw_A raw_B :
  derives (ej_sort Γ (Ast.tCast raw ck target) chosen s) ->
  trans chosen = Ast.tProd name raw_A raw_B ->
  ∑ A target_sort, derives (ej_sort Γ target A target_sort) *
    derives (ej_check Γ raw chosen A) *
    (Σ ⨾ Γ ⊢ chosen : tSort s).
Proof.
  intros sorting erased. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ (ej_infer _ (Ast.tCast _ _ _) _ _) |- _ => inversion traced; subst
  end.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : Ast.tCast _ _ _ = Ast.mkApps ?f [_] |- _ => destruct f; discriminate H
    | H : Ast.mkApps ?f [_] = Ast.tCast _ _ _ |- _ => destruct f; discriminate H
    | H : Ast.tCast _ _ _ = (if ?b then _ else _) |- _ => destruct b; discriminate H
    | H : (if ?b then _ else _) = Ast.tCast _ _ _ |- _ => destruct b; discriminate H
    end].
  all: try solve [cbn [trans] in erased; match type of erased with
    | context [trans ?f] => destruct (trans f); discriminate erased
    end].
  do 2 eexists. split; [split|]; eassumption.
Qed.

(** The declaration telescope can contain lets, which do not consume
    any arguments. Transport scope through the actual argument trace. *)
Local Lemma scope_argument_trace_prefix Γ depth width raw args tel count :
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  direct_argument_trace (fun r a A => derives (ej_check Γ r a A)) raw args tel ->
  forallb (Ast.noccur_between depth width) (firstn count raw) = true ->
  forallb (on_free_vars (entry_prefix_scope depth width)) (firstn count args) = true.
Proof.
  intros ctx_ok trace. induction trace as
    [|na s A r rs a args Δ child tail IH|na s A b rs args Δ tail IH]
    in count |- *.
  - now destruct count.
  - destruct count as [|count]; [reflexivity|].
    cbn [firstn forallb]. move/andP => [head tail_scope].
    apply/andP. split; [|exact (IH _ tail_scope)].
    exact (reconstructed_check_scope wfΣ disabled _ _ _ _ _ _ child ctx_ok head).
  - exact (IH count).
Qed.

Local Lemma sorted_cast_operand Γ raw chosen A s :
  derives (ej_check Γ raw chosen A) ->
  Σ ⨾ Γ ⊢ chosen : tSort s ->
  ∥ ∑ operand operand_sort, derives (ej_sort Γ raw operand operand_sort) *
    (Σ ⨾ Γ ⊢ operand : tSort operand_sort) *
    (PCUICCumulativitySpec.strip_up operand = PCUICCumulativitySpec.strip_up chosen) *
    (trans operand = trans chosen) ∥.
Proof.
  intros checked sorted. inversion checked; subst.
  match goal with H : (_ = _) + _ |- _ => destruct H as [->|[cache [target ->]]] end.
  - apply sq. match goal with H : R.annotation_derivation _ (ej_infer _ _ ?t _) |- _ => exists t, s end.
    split; [split; [split|]|]; try reflexivity; try assumption.
    now eapply R.sorting.
  - exfalso. destruct cache; cbn [up_at] in sorted;
      first [have cumulative := typing_tUpA_cumulative sorted
            |have cumulative := typing_tUp_cumulative sorted];
      congruence.
Qed.

Local Lemma strip_lifts_surface_core t :
  strip_lifts t = source_surface_core t.
Proof. induction t; cbn [strip_lifts source_surface_core]; auto. Qed.

Local Lemma uniform_domain_args_scope width count raw :
  forall Γ domain s target_ind inst struct_args,
    derives (ej_sort Γ raw domain s) ->
    Σ ⨾ Γ ⊢ domain : tSort s ->
    source_surface_core domain = tInd target_ind inst struct_args ->
    uniform_term_view raw = trans domain ->
    forallb (fun a => Ast.noccur_between 0 width (trans a)) (firstn count struct_args) = true ->
    forallb (cast_targets_avoid 0 width) (firstn count (raw_application_arguments raw)) = true ->
    forallb (on_free_vars (Nat.leb width)) (firstn count struct_args) = true.
Proof.
  induction raw; intros Γ domain rs target_ind inst struct_args traced sorted core erased visible castles.
  all: destruct (inductive_domain_source_shape _ _ _ _ _ _ _ traced core)
    as [[heads [[literal empty]|saturated]]|[inner [cast_kind [target cast]]]]; try discriminate.
  - injection cast as <- <- <-.
    destruct (inductive_cast_sort_origin _ _ _ _ _ _ _ _ _ traced core)
      as [type [type_sort [[target_trace check] _]]].
    destruct (sorted_cast_operand _ _ _ _ _ check sorted)
      as [[operand [operand_sort [[[operand_trace operand_typed] operand_core] operand_trans]]]].
    eapply IHraw1; [exact operand_trace|exact operand_typed| | |exact visible|exact castles].
      rw (source_surface_core_sorted_strip_up wfΣ hInj hNorm operand_typed) operand_core.
      now rw -(source_surface_core_sorted_strip_up wfΣ hInj hNorm sorted).
    + exact (eq_trans erased (eq_sym operand_trans)).
  - injection saturated as ? ?. subst raw heads.
    have bare := saturated_inductive_sort_bare _ _ _ _ _ _ _ traced core. subst domain.
    destruct (saturated_inductive_sort_origin _ _ _ _ _ _ traced)
      as [saturated_ok [md [id [declared arguments]]]].
    have arg_views := saturated_view_argument_alignment _ _ _ _ saturated_ok erased.
    cbn [raw_application_arguments] in castles.
    have raw_scope := uniform_scope_before_cast_erasure _ _ _ _ _ _
      arg_views visible castles (fun r => @cast_targets_restore_scope (staged_completed_view ds)
        (staged_direct_signatures ds) (direct_instanceb (global_ext_levels Σ) Σ) r 0 width).
    have ctx_ok : on_ctx_free_vars (Nat.leb width) Γ.
    { apply context_avoids_initial_interval. exact (typing_closed_context (wfΣ := wfΣ) sorted). }
    have scope_zero : entry_prefix_scope 0 width ≐1 Nat.leb width.
    { intros [|j]; reflexivity. }
    rewrite <-(forallb_ext _ _ (fun t => on_free_vars_ext _ _ _ scope_zero)).
    eapply scope_argument_trace_prefix; [|exact arguments|exact raw_scope].
    now rw (on_ctx_free_vars_proper_pointwise _ _ scope_zero).
  - now subst struct_args; destruct count.
Qed.

Local Lemma structural_arguments_remove_type_lifts position t :
  P.structural_arguments position (PCUICCumulativitySpec.strip_up t) =
  P.structural_arguments position t.
Proof.
  induction t; cbn [PCUICCumulativitySpec.strip_up]; try reflexivity.
  rw IHt. now destruct position.
Qed.

Local Lemma structural_arguments_product_tail position na sa sb A B :
  P.structural_arguments (S position) (tProd na sa sb A B) =
  P.structural_arguments position B.
Proof.
  unfold P.structural_arguments. cbn [RecursionSyntax.strip_prods PCUICCumulativitySpec.strip_up].
  now destruct (RecursionSyntax.strip_prods position B) as [[ctx tail]|].
Qed.

Local Lemma uniform_signature_domain_read raw :
  forall position raw_args,
  raw_structural_arguments position raw = Some raw_args ->
  ∑ domain, raw_domain_at position (uniform_term_view raw) = Some domain.
Proof.
  induction raw; intros position raw_args found;
    cbn [raw_structural_arguments] in found; try discriminate.
  - exact (IHraw1 _ _ found).
  - destruct position; [eexists; reflexivity|exact (IHraw2 _ _ found)].
Qed.

Local Lemma uniform_signature_product_view raw :
  forall position raw_args,
  raw_structural_arguments position raw = Some raw_args ->
  ∑ name domain codomain, uniform_term_view raw = Ast.tProd name domain codomain.
Proof.
  induction raw; intros position raw_args found;
    cbn [raw_structural_arguments] in found; try discriminate.
  - exact (IHraw1 _ _ found).
  - do 3 eexists. reflexivity.
Qed.

Local Lemma uniform_signature_scope width count raw :
  forall Γ position dtype s raw_args visible_domain target_ind inst erased_args,
  derives (ej_sort Γ raw dtype s) ->
  Σ ⨾ Γ ⊢ dtype : tSort s ->
  uniform_term_view raw = trans dtype ->
  raw_structural_arguments position raw = Some raw_args ->
  raw_domain_at position (uniform_term_view raw) = Some visible_domain ->
  AstUtils.decompose_app (TemplateFixElimGuard.erase_binder_names visible_domain) =
    (Ast.tInd target_ind inst, map trans erased_args) ->
  forallb (fun a => Ast.noccur_between 0 width (trans a)) (firstn count erased_args) = true ->
  forallb (cast_targets_avoid 0 width) (firstn count raw_args) = true ->
  exists args,
    P.structural_arguments position dtype = Some args /\
    forallb (on_free_vars (Nat.leb width)) (firstn count args) = true.
Proof.
  induction raw; intros Γ position dtype sorted_sort raw_args visible_domain target_ind inst erased_args
    trace sorted erased read domain_read domain_shape visible cast_scope;
    cbn [raw_structural_arguments] in read; try discriminate.
  - destruct (uniform_signature_product_view _ _ _ read)
      as [name [domain [codomain prod]]].
    have reads_prod : trans dtype = Ast.tProd name domain codomain by now rw -erased.
    destruct (literal_product_cast_trace _ _ _ _ _ _ _ _ _ trace reads_prod)
      as [target [target_sort [[target_trace check] _]]].
    destruct (sorted_cast_operand _ _ _ _ _ check sorted)
      as [[operand [operand_sort [[[operand_trace operand_typed] operand_core] operand_trans]]]].
    destruct (IHraw1 Γ position operand operand_sort raw_args visible_domain target_ind inst erased_args
      operand_trace operand_typed (eq_trans erased (eq_sym operand_trans))
      read domain_read domain_shape visible cast_scope) as [args [arguments scope]].
    exists args. split; [|exact scope].
    now rw -structural_arguments_remove_type_lifts -operand_core structural_arguments_remove_type_lifts.
  - destruct (literal_product_sort _ _ _ _ _ _ trace)
      as [[A [B [sa [sb [[-> domain_trace] codomain_trace]]]]]].
    destruct (inversion_tProd sorted) as [domain_typed codomain_typed].
    cbn [uniform_term_view direct_cast_view trans] in erased.
    injection erased as erased_domain erased_codomain.
    destruct position as [|position].
    + cbn [raw_domain_at uniform_term_view direct_cast_view] in domain_read.
      injection domain_read as <-. injection read as <-.
      have domain_typed' := unlift_TypUniv domain_typed.
      rw erased_domain in domain_shape.
      destruct (scoped_structural_domain_view hNorm hInj _ _ _ _ _ _ domain_typed' domain_shape)
        as [args [head args_view]].
      exists args. split.
      * unfold P.structural_arguments. cbn [RecursionSyntax.strip_prods PCUICCumulativitySpec.strip_up].
        now rw strip_lifts_surface_core head.
      * have visible_args : forallb (fun a => Ast.noccur_between 0 width (trans a))
          (firstn count args) = true.
        { rw -forallb_map -firstn_map -args_view firstn_map forallb_map in visible.
          eapply forallb_impl; [|exact visible]. intros a _ scoped.
          now rw template_nonoccurrence_nameless in scoped. }
        exact (uniform_domain_args_scope _ _ _ _ _ _ _ _ _
          domain_trace domain_typed' head erased_domain visible_args cast_scope).
    + rw structural_arguments_product_tail.
      exact (IHraw2 _ position _ _ _ _ _ _ _
        codomain_trace codomain_typed erased_codomain read domain_read domain_shape visible cast_scope).
Qed.


(** The reconstructed uniform arguments must stay outside the scope of
    the varying parameters and indices, including in their caches. *)
Lemma reconstructed_uniform_scope Γ raw defs kn mib u prefix i r d component :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  derives (ej_sort Γ r.(TemplateBasicAst.dtype) d.(dtype) d.(dsort)) ->
  view raw = map template_erased_definition defs ->
  uniform_cast_targets_avoid #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed) r = true ->
  nth_error raw i = Some r ->
  nth_error defs i = Some d ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  nth_error mib.(ind_bodies) i = Some component ->
  P.check_fixpoint_prefix mib component kn u prefix i (skeleton_def d) = true ->
  P.check_uniform_arguments #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed) d = true.
Proof.
  intros typed traced erased scope_r raw_at pcuic_at recovered component_at prefix_checked.
  change (map (TemplateBasicAst.map_def uniform_term_view uniform_term_view) raw =
    map template_erased_definition defs) in erased.
  have member_eq := f_equal (fun defs => nth_error defs i) erased.
  rw !nth_error_map raw_at pcuic_at in member_eq.
  have type_view : uniform_term_view r.(TemplateBasicAst.dtype) = trans d.(dtype).
  { now injection member_eq as ? ? ? ?. }
  have rarg_eq : r.(TemplateBasicAst.rarg) = d.(rarg).
  { now injection member_eq as ? ? ? ?. }
  unfold P.check_fixpoint_prefix, P.read_prefix in prefix_checked.
  destruct (P.structural_view (skeleton_def d))
    as [[[[tele ind] instance] arguments]|] eqn:structural; [|discriminate].
  change (P.structural_type_view d.(rarg) (nl (annotation_skeleton d.(dtype))) =
    Some (tele, ind, instance, arguments)) in structural.
  cbn [skeleton_def map_def_su rarg] in prefix_checked.
  set (nuniform := Uniform.count_uniform_parameters kn (guard_block_skeleton mib)) in *.
  set (nindices := context_assumptions component.(ind_indices)) in *.
  destruct (P.read_prefix_data mib.(ind_npars) nuniform nindices d.(rarg) tele arguments)
    as [[actual_nfixed actual_fixed actual_uniform]|] eqn:prefix_read; [|discriminate].
  destruct prefix as [nfixed fixed uniform].
  cbn in prefix_checked.
  destruct (andb_prop _ _ prefix_checked) as [checked_fixed uniform_args].
  destruct (andb_prop _ _ checked_fixed) as [checked_count fixed_context].
  destruct (andb_prop _ _ checked_count) as [_ fixed_count].
  apply eqb_eq in fixed_count, fixed_context, uniform_args.
  subst actual_nfixed actual_fixed actual_uniform.
  set (width := d.(rarg) - nfixed).
  have count : nuniform = #|uniform|.
  { unfold P.read_prefix_data in prefix_read.
    match type of prefix_read with
    | context [if ?checked then _ else _] =>
        destruct checked eqn:accepted; [|discriminate]
    end.
    injection prefix_read as _ _ <-.
    destruct (andb_prop _ _ accepted) as [checked_indices _].
    destruct (andb_prop _ _ checked_indices) as [checked_lengths _].
    destruct (andb_prop _ _ checked_lengths) as [_ args_length].
    apply eqb_eq in args_length.
    rw !length_map firstn_length args_length.
    have bounded : nuniform <= mib.(ind_npars).
    { exact (PCUICSyntacticPositivityUniformParametersLemmas.count_uniform_parameters_bound
        kn (guard_block_skeleton mib)). }
    lia. }
  unfold uniform_cast_targets_avoid in scope_r.
  rw rarg_eq in scope_r.
  destruct (raw_structural_arguments d.(rarg) r.(TemplateBasicAst.dtype))
    as [raw_args|] eqn:located; [|discriminate].
  destruct (andb_prop _ _ scope_r) as [_ raw_scope].
  change (forallb (cast_targets_avoid 0 width) (firstn #|uniform| raw_args) = true) in raw_scope.
  rw -count in raw_scope.
  destruct (uniform_signature_domain_read _ _ _ located) as [visible_domain visible_at].
  have at_domain := visible_at.
  rw type_view in at_domain.
  have domain_shape := erased_structural_type_view _ _ _ _ _ _ structural _ at_domain.
  have visible := erased_prefix_has_uniform_scope _ _ _ _ _ _ _ prefix_read.
  have sorted := TemplateRecursiveTyping.recursive_declaration_type typed.
  destruct (uniform_signature_scope width nuniform _ Γ _ _ _ _ _ _ _ _
    traced sorted type_view located visible_at domain_shape visible raw_scope)
    as [args [arguments_ok scope_ok]].
  apply (check_uniform_arguments_from_scope _ _ _ args); [exact arguments_ok|].
  now rw -count.
Qed.

End UniformScope.

End UniformParameters.

(** * Guardedness of re-annotated terms *)

Module ReconstructionInvariants.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICGuardSpecification PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICLiftSubst PCUICWfUniverses
  PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import TemplateFixPremGuardNoCumul.
Import GuardShape ReconstructionTyping BodyGuard.
Import ssreflect ssrbool Lia.

Module P := PCUICFixPremGuardNoCumul.

(** The classifications drive structural descent. Types and values come
    from the annotated local context. *)
Record reconstructed_guard_context ambient defs fixed (tags : P.subterm_context)
    (locals : context) : Prop := {
  reconstruction_tag_depth : #|locals| = #|tags|;
  reconstruction_fixed_depth : fixed <= #|tags|;
  reconstruction_relative_types : guarded_relative_types #|defs| defs fixed tags
    ((ambient ,,, fix_context defs) ,,, locals);
  reconstruction_relative_values : guarded_relative_values #|defs| defs fixed tags
    ((ambient ,,, fix_context defs) ,,, locals)
}.

Lemma reconstructed_guard_context_cons ambient defs fixed tags locals decl tag :
  reconstructed_guard_context ambient defs fixed tags locals ->
  P.check_annotated_body #|defs| defs fixed tags decl.(decl_type) [] = true ->
  (forall value, decl.(decl_body) = Some value ->
    P.check_annotated_body #|defs| defs fixed tags value [] = true) ->
  reconstructed_guard_context ambient defs fixed (tags ,, (decl, tag)) (locals ,, decl).
Proof.
  intros [depth fixed_depth types values] type_ok value_ok.
  constructor.
  - cbn. now rw depth.
  - cbn. lia.
  - now apply guarded_relative_types_cons.
  - now apply guarded_relative_values_cons.
Qed.

Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool)
  (disabled : use_cumulativity = false).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (signature_agrees : map rarg source_skeleton = map rarg defs)
  (context_ok : context -> P.subterm_context -> Prop).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

(** The raw tags and the PCUIC tags can carry different declaration types,
    but classify the same variables. An application spine belongs to the
    operand of a cast. The target starts with an empty spine. *)
Definition reconstruction_head_guard locals tags raw_tags raw t : Prop :=
  forall (frames : list app_annot) final_type,
    Σ ⨾ body_context locals ⊢ mkApps t frames : final_type ->
    check_shape tags (annotation_skeleton t) (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags raw = true ->
    check tags t (args frames) = true.

Definition reconstruction_inference_guard Γ raw t T : Prop :=
  forall locals tags raw_tags,
    Γ = body_context locals ->
    context_ok locals tags ->
    map snd raw_tags = map snd tags ->
    Σ ⨾ Γ ⊢ t : T ->
    (forall frames final_type,
      Σ ⨾ Γ ⊢ mkApps t frames : final_type ->
      check_shape tags (annotation_skeleton t) (map annotation_skeleton (args frames)) = true ->
      check_casts raw_tags raw = true ->
      check tags T [] = true) /\
    reconstruction_head_guard locals tags raw_tags raw t.

Definition reconstruction_checking_guard Γ raw t : Prop :=
  forall locals tags raw_tags,
    Γ = body_context locals ->
    context_ok locals tags ->
    map snd raw_tags = map snd tags ->
    reconstruction_head_guard locals tags raw_tags raw t.

Definition reconstruction_sorting_guard Γ raw t : Prop :=
  forall locals tags raw_tags,
    Γ = body_context locals ->
    context_ok locals tags ->
    map snd raw_tags = map snd tags ->
    check_shape tags (annotation_skeleton t) [] = true ->
    check_casts raw_tags raw = true ->
    check tags t [] = true.

Lemma reconstructed_checked_term Γ raw t T :
  reconstruction_checking_guard Γ raw t ->
  Σ ⨾ Γ ⊢ t : T ->
  reconstruction_sorting_guard Γ raw t.
Proof.
  intros check_term typed locals tags raw_tags -> ctx agrees shape casts.
  exact (check_term locals tags raw_tags eq_refl ctx agrees [] T typed shape casts).
Qed.

Lemma reconstructed_sorting_from_inference Γ raw t T s :
  reconstruct (ej_infer Γ raw t T) ->
  Σ ⨾ Γ ⊢ t : tSort s ->
  reconstruction_inference_guard Γ raw t T ->
  reconstruction_sorting_guard Γ raw t.
Proof.
  intros inferred typed previous locals tags raw_tags -> ctx agrees shape casts.
  have typed_t := direct_inference_trace_typing valid_instance wfΣ
    _ _ _ _ inferred _ typed.
  exact ((proj2 (previous locals tags raw_tags eq_refl ctx agrees typed_t)) [] _ typed shape casts).
Qed.

Lemma reconstructed_checking_from_inference Γ raw t T chosen A :
  reconstruct (ej_infer Γ raw t T) ->
  reconstruction_inference_guard Γ raw t T ->
  ((chosen = t) + (∑ P b, chosen = up_at P b t)) ->
  Σ ⨾ Γ ⊢ chosen : A ->
  reconstruction_checking_guard Γ raw chosen.
Proof.
  intros inferred previous [->|[P [b ->]]] typed locals tags raw_tags -> ctx agrees.
  - have typed_t := direct_inference_trace_typing valid_instance wfΣ
      _ _ _ _ inferred _ typed.
    exact (proj2 (previous locals tags raw_tags eq_refl ctx agrees typed_t)).
  - exfalso. destruct P; cbn [up_at] in typed;
      first [pose proof (typing_tUp_cumulative typed)
            |pose proof (typing_tUpA_cumulative typed)]; congruence.
Qed.

Lemma reconstructed_inference_cast Γ raw kind target a A s :
  reconstruct (ej_sort Γ target A s) ->
  trans A = view target ->
  reconstruction_sorting_guard Γ target A ->
  reconstruction_checking_guard Γ raw a ->
  reconstruction_inference_guard Γ (Ast.tCast raw kind target) a A.
Proof.
  intros trace erased guarded_target guarded_operand locals tags raw_tags -> ctx agrees typed.
  split.
  - intros frames final_type applied shape casts.
    cbn [check_body_casts] in casts. move/andP: casts => [/andP [shape_target targets] _].
    have sorted := direct_trace_typing valid_instance wfΣ _ trace.
    have checked_target := check_target_sound (pst := pst) (gcc := gcc) Σ wfΣ injectivity heads normalization
      view target A (tSort s) _ defs source_skeleton fixed tags raw_tags
      sorted erased signature_agrees agrees shape_target.
    exact (guarded_target locals tags raw_tags eq_refl ctx agrees checked_target targets).
  - intros frames final_type applied shape casts.
    cbn [check_body_casts] in casts. move/andP: casts => [_ operand].
    exact (guarded_operand locals tags raw_tags eq_refl ctx agrees frames final_type applied shape operand).
Qed.
Lemma reconstructed_inference_universe Γ s :
  reconstruction_inference_guard Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)).
Proof. intros locals tags raw_tags _ _ _ _. split; cbv beta delta [reconstruction_head_guard]; intros; reflexivity. Qed.

Lemma reconstructed_inference_leaf Γ raw t T :
  direct_leaf_origin (Σ := Σ) raw t T ->
  reconstruction_inference_guard Γ raw t T.
Proof.
  intros origin locals tags raw_tags -> ctx agrees typed. split.
  - intros frames final_type applied shape casts.
    destruct origin; try reflexivity.
    apply check_annotated_body_closed.
    change (closedn 0 (subst_instance inst cb.(cst_type)) = true).
    rw closedn_subst_instance. exact (declared_constant_closed_type (wfΣ := wfΣ) d).
  - intros frames final_type applied shape casts.
    now destruct origin.
Qed.

Lemma typed_non_cumulative_skeleton_rel Γ t T n :
  Σ ⨾ Γ ⊢ t : T ->
  annotation_skeleton t = tRel n ->
  t = tRel n.
Proof.
  intros typed skeleton.
  destruct t; cbn [annotation_skeleton] in skeleton; try discriminate; try congruence.
  all: first [pose proof (typing_tUp_cumulative typed)
             |pose proof (typing_tUpA_cumulative typed)]; congruence.
Qed.

Lemma typed_non_cumulative_skeleton_subterm Γ t T tags :
  Σ ⨾ Γ ⊢ t : T ->
  P.direct_subterm_spec tags (annotation_skeleton t) = P.direct_subterm_spec tags t.
Proof.
  induction t in T |- *; intros typed;
    cbn [annotation_skeleton P.direct_subterm_spec]; try reflexivity.
  all: try solve [pose proof (typing_tUp_cumulative typed); congruence
                 |pose proof (typing_tUpA_cumulative typed); congruence].
  eapply IHt3. exact (annotated_app_head typed).
Qed.

Lemma typed_mkApps_argument Γ t frames result j x :
  Σ ⨾ Γ ⊢ mkApps t frames : result ->
  nth_error (args frames) j = Some x ->
  ∑ A, Σ ⨾ Γ ⊢ x : A.
Proof.
  induction frames as [|frame frames ih] in t, result, j |- *;
    intros applied picked; [now destruct j|].
  destruct j as [|j].
  - cbn in picked. injection picked as <-.
    change (Σ ⨾ Γ ⊢ mkApps (tApp frame.(aa_name) frame.(aa_sdom) frame.(aa_scod)
      frame.(aa_dom) frame.(aa_cod) t frame.(aa_arg)) frames : result) in applied.
    destruct (annotated_mkApps_head applied) as [U sub].
    eexists. exact (annotated_app_argument sub).
  - cbn in picked, applied. exact (ih _ _ j applied picked).
Qed.

Lemma typed_non_cumulative_fixed_prefix Γ t frames T depth :
  Σ ⨾ Γ ⊢ mkApps t frames : T ->
  P.check_fixed_prefix depth fixed (map annotation_skeleton (args frames)) = true ->
  P.check_fixed_prefix depth fixed (args frames) = true.
Proof.
  intros typed checked. unfold P.check_fixed_prefix in *.
  move/forallb_forall: checked => checked. apply/forallb_forall.
  intros k at_fixed. specialize (checked k at_fixed).
  rw nth_error_map in checked.
  destruct (nth_error (args frames) k) as [arg|] eqn:chosen; [|discriminate].
  cbn [option_map] in checked.
  destruct (annotation_skeleton arg) eqn:shape; try discriminate.
  destruct (typed_mkApps_argument _ _ _ _ _ _ typed chosen) as [A typed_arg].
  apply (typed_non_cumulative_skeleton_rel _ _ _ _ typed_arg) in shape.
  now subst arg.
Qed.

Section OrdinaryContexts.
Context (context_fixed_depth : forall locals tags, context_ok locals tags -> fixed <= #|tags|)
  (context_types : forall locals tags, context_ok locals tags ->
    guarded_relative_types #|defs| defs fixed tags (body_context locals))
  (context_values : forall locals tags, context_ok locals tags ->
    guarded_relative_values #|defs| defs fixed tags (body_context locals))
  (context_cons : forall locals tags decl tag, context_ok locals tags ->
    check tags decl.(decl_type) [] = true ->
    (forall value, decl.(decl_body) = Some value -> check tags value [] = true) ->
    context_ok (locals ,, decl) (tags ,, (decl, tag))).

Lemma reconstructed_inference_relative Γ index decl :
  nth_error Γ index = Some decl ->
  reconstruction_inference_guard Γ (Ast.tRel index) (tRel index) (lift0 (S index) decl.(decl_type)).
Proof.
  intros lookup locals tags raw_tags -> ctx agrees typed. split.
  - intros frames final_type applied shape casts.
    exact (context_types _ _ ctx _ _ lookup).
  - intros frames final_type applied shape casts.
    cbn [P.check_annotated_body annotation_skeleton] in shape |- *.
    destruct (P.is_fix_struct #|defs| defs tags index) as [rarg|]; [|reflexivity].
    unfold P.check_recursive_call in shape |- *. rw nth_error_map in shape.
    destruct (nth_error (args frames) rarg) as [argument|] eqn:chosen; [|discriminate shape].
    cbn [option_map] in shape. move/andP: shape => [fixed_prefix smaller].
    apply/andP; split.
    + exact (typed_non_cumulative_fixed_prefix _ _ _ _ _ applied fixed_prefix).
    + destruct (typed_mkApps_argument _ _ _ _ _ _ applied chosen) as [Targ typed_arg].
      now rw -(typed_non_cumulative_skeleton_subterm _ _ _ _ typed_arg).
Qed.

Lemma check_body_casts_one_app tags f a :
  check_casts tags (Ast.mkApps f [a]) = (check_casts tags f && check_casts tags a).
Proof.
  destruct f; cbn [Ast.mkApps check_body_casts forallb];
    try now rw andb_true_r.
  rw forallb_app. cbn [forallb]. now rw andb_true_r andb_assoc.
Qed.

Lemma reconstructed_inference_application Γ raw_fun raw_arg f a F name sa sb A B :
  reconstruct (ej_infer Γ raw_fun f F) ->
  reconstruction_inference_guard Γ raw_fun f F ->
  reconstruction_checking_guard Γ raw_arg a ->
  head_exposure (Σ := Σ) Γ F (tProd name sa sb A B) ->
  reconstruction_inference_guard Γ (Ast.mkApps raw_fun [raw_arg])
    (tApp name sa sb A B f a) (subst0 [a] B).
Proof.
  intros trace_f ih_f ih_arg exposed locals tags raw_tags -> ctx agrees typed.
  destruct (inversion_tApp typed) as [domain [codomain [typed_f typed_a]]].
  have inferred_f := direct_inference_trace_typing valid_instance wfΣ
    _ _ _ _ trace_f _ typed_f.
  destruct (ih_f locals tags raw_tags eq_refl ctx agrees inferred_f) as [f_type f_head].
  have application_guard frames result :
    Σ ⨾ body_context locals ⊢ mkApps (tApp name sa sb A B f a) frames : result ->
    check_shape tags (annotation_skeleton (tApp name sa sb A B f a))
      (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.mkApps raw_fun [raw_arg]) = true ->
    check tags (tApp name sa sb A B f a) (args frames) = true /\
    check tags (subst0 [a] B) [] = true.
  { intros applied shape casts.
    cbn [P.check_annotated_body annotation_skeleton andb] in shape.
    move/andP: shape => [arg_shape fun_shape].
    rw check_body_casts_one_app in casts.
    move/andP: casts => [fun_casts arg_casts].
    have guarded_arg := reconstructed_checked_term _ _ _ _ ih_arg typed_a locals tags raw_tags
      eq_refl ctx agrees arg_shape arg_casts.
    pose frame := mk_app_annot name sa sb A B a.
    have pending : Σ ⨾ body_context locals ⊢ mkApps f (frame :: frames) : result := applied.
    have guarded_F := f_type (frame :: frames) result pending fun_shape fun_casts.
    have guarded_head := f_head (frame :: frames) result pending fun_shape fun_casts.
    have fixed_scope := context_fixed_depth _ _ ctx.
    have guarded_product := check_annotated_body_head_exposure
      (pst := pst) (gcc := gcc) wfΣ #|defs| defs fixed tags fixed_scope _ (context_values _ _ ctx)
      F (tProd name sa sb A B) [] exposed guarded_F.
    change (check tags A [] && check (tags ,, (vass name sa A, P.NotSubterm)) B [] = true)
      in guarded_product.
    move/andP: guarded_product => [guarded_A guarded_B].
    split.
    - change (check tags A [] && check (tags ,, (vass name sa A, P.NotSubterm)) B [] &&
        check tags a [] && check tags f (a :: args frames) = true).
      now rw guarded_A guarded_B guarded_arg guarded_head.
    - exact (check_annotated_body_subst_local #|defs| defs fixed B tags
        (vass name sa A) a fixed_scope guarded_arg [] [] [] eq_refl guarded_B). }
  split.
  - intros frames result applied shape casts.
    exact (proj2 (application_guard _ _ applied shape casts)).
  - intros frames result applied shape casts.
    exact (proj1 (application_guard _ _ applied shape casts)).
Qed.
End OrdinaryContexts.
End Soundness.

End ReconstructionInvariants.

Module Contexts.

Import TemplateDirectCheckTrace TemplateDirectCheckApplicationTrace.
Import DepElim.
Import PCUICContextConversionTyp.
Import PCUICSubstCongr.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction PCUICWfUniverses PCUICOnFreeVars
  PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.

Import Kernames.



Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectDeclarationCheck TemplateConversionSimulations.
Import PCUICSafeConversionElChains.

Import PCUICRaiseInterpolation TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionSplitTypes TemplateConversionVerdicts.


Import TemplateStructuralGuard TemplateStructuralGuardTyping.
Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.


Import Util Partial.
Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst
  PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp PCUICAnnotatedTypingUnique PCUICSubstitution
  PCUICAnnotatedCumulTyping PCUICSubslet PCUICAnnotatedTypingBoundary PCUICInductiveRenaming
  PCUICEraseAnnotations.
Import Reflect.
Import PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuardNoCumul.



Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

Import TemplateFixPremGuardNoCumul.
Import TemplateConversionBinderNames.


Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.


Import BodyGuard.

Import ReconstructionInvariants ConstructorTypes ReconstructionTyping.

Section ReconstructionContexts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reconstructed_guard_context_branch Γ defs fixed tags locals ci p br k md id cd
    branch_tags :
  reconstructed_guard_context Γ defs fixed tags locals ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  #|branch_tags| = #|br.(bcontext)| ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed tags t [])
    p.(pparams) = true ->
  reconstructed_guard_context Γ defs fixed (branch_tags ++ tags)
    (locals ,,, inst_case_branch_context p br).
Proof.
  intros [depth fixed_depth types values] declared predicate cache count pars.
  destruct (guarded_case_branch_locals wfΣ #|defs| defs fixed tags
    ((Γ ,,, fix_context defs) ,,, locals) ci p br k md id cd branch_tags
    declared predicate cache count fixed_depth values types pars) as [branch_values branch_types].
  constructor.
  - now rw /app_context !length_app inst_case_branch_context_length count depth.
  - rw length_app. lia.
  - now rw app_context_assoc.
  - now rw app_context_assoc.
Qed.

Context (ambient : context) (defs : mfixpoint) (fixed : nat).
Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).

Lemma reconstructed_guard_context_predicate locals tags ind p md id :
  reconstructed_guard_context ambient defs fixed tags locals ->
  declared_inductive Σ ind md id ->
  wf_predicate md id p ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id) ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed tags t []) p.(pparams) = true ->
  reconstructed_guard_context ambient defs fixed (P.tag_context P.NotSubterm p.(pcontext) ++ tags)
    (locals ,,, case_predicate_context ind md id p).
Proof.
  intros [depth fixed_depth types values] declared predicate cache params.
  have closed_cache : closedn_ctx #|p.(pparams)| p.(pcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars predicate).
    rw (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    apply (closed_ind_predicate_context (Σ := Σ.1) declared).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)). }
  have closed_inst : closedn_ctx #|List.rev p.(pparams)| p.(pcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have checked : All (fun t => P.check_annotated_body #|defs| defs fixed tags t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  rw (case_predicate_context_eq cache).
  have count : #|P.tag_context P.NotSubterm p.(pcontext)| = #|inst_case_predicate_context p|
    by now rw Descent.tag_context_length inst_case_predicate_context_length.
  destruct (guarded_relative_tagged_prefix #|defs| defs fixed tags (body_context locals)
    (inst_case_predicate_context p) _ fixed_depth count values types
    (guarded_context_definitions_closed_instantiation _ _ _ _ _ _ fixed_depth closed_inst checked)
    (guarded_context_types_closed_instantiation _ _ _ _ _ _ fixed_depth closed_inst checked))
    as [pred_values pred_types].
  constructor.
  - now rw /app_context !length_app count depth.
  - rw length_app. lia.
  - now rw app_context_assoc.
  - now rw app_context_assoc.
Qed.

Lemma reconstructed_guard_context_fix tags locals nested :
  reconstructed_guard_context ambient defs fixed tags locals ->
  forallb (fun d => P.check_annotated_body #|defs| defs fixed tags d.(dtype) []) nested = true ->
  reconstructed_guard_context ambient defs fixed (P.tag_context P.NotSubterm (fix_context nested) ++ tags)
    (locals ,,, fix_context nested).
Proof.
  intros ctx. induction nested as [|d prefix ih] using List.rev_ind; [exact (fun _ => ctx)|].
  rw forallb_app. cbn [forallb]. rw andb_true_r.
  move/andP => [previous signature].
  have extend : fix_context (prefix ++ [d]) =
      fix_context prefix ,, vass d.(dname) d.(dsort) (lift0 #|prefix| d.(dtype)).
  { unfold fix_context. rw mapi_app rev_app_distr.
    cbn [mapi mapi_rec rev app]. now rw Nat.add_0_r. }
  rw extend.
  have lifted := check_annotated_body_lift_prefix #|defs| defs fixed tags
    (fix_context prefix) d.(dtype) (reconstruction_fixed_depth _ _ _ _ _ ctx) signature.
  rw fix_context_length in lifted.
  exact (reconstructed_guard_context_cons ambient defs fixed _ _
    (vass d.(dname) d.(dsort) (lift0 #|prefix| d.(dtype))) P.NotSubterm
    (ih previous) lifted ltac:(discriminate)).
Qed.

End ReconstructionContexts.

End Contexts.

Module Ordinary.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICGuardSpecification PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICLiftSubst PCUICWfUniverses
  PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import TemplateFixPremGuardNoCumul.
Import GuardShape ReconstructionTyping BodyGuard.
Import ssreflect ssrbool Lia.

Module P := PCUICFixPremGuardNoCumul.

Import ReconstructionInvariants.
Import TemplateAnnotationSearch.
Import PCUICGlobalEnv.
Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (context_ok : context -> P.subterm_context -> Prop).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Local Abbreviation inf_guard :=
  (@reconstruction_inference_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation sort_guard :=
  (@reconstruction_sorting_guard declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation check_guard :=
  (@reconstruction_checking_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).

Context (context_fixed_depth : forall locals tags, context_ok locals tags -> fixed <= #|tags|)
  (context_values : forall locals tags, context_ok locals tags ->
    guarded_relative_values #|defs| defs fixed tags (body_context locals))
  (context_cons : forall locals tags decl tag, context_ok locals tags ->
    check tags decl.(decl_type) [] = true ->
    (forall value, decl.(decl_body) = Some value -> check tags value [] = true) ->
    context_ok (locals ,, decl) (tags ,, (decl, tag))).

Local Abbreviation same_tags raw_tags tags := (map snd raw_tags = map snd tags).
Local Abbreviation push tags decl := (tags ,, (decl, P.NotSubterm)).

Lemma reconstructed_inference_product Γ name raw_A raw_B A B sa sb :
  sort_guard Γ raw_A A ->
  sort_guard (Γ ,, vass name sa A) raw_B B ->
  inf_guard Γ (Ast.tProd name raw_A raw_B)
    (tProd name sa sb A B) (tSort (Sort.sort_of_product sa sb)).
Proof.
  intros IH_A IH_B locals tags raw_tags -> ctx agrees typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts.
    cbn [P.check_annotated_body annotation_skeleton] in shape.
    move/andP: shape => [shape_A shape_B].
    cbn [check_body_casts] in casts. move/andP: casts => [casts_A casts_B].
    have domain := IH_A locals tags raw_tags eq_refl ctx agrees shape_A casts_A.
    pose binder := vass name sa A.
    pose tags' := push tags binder.
    pose raw_tags' := push raw_tags (raw_binder name).
    have ctx' := context_cons locals tags binder P.NotSubterm ctx domain ltac:(discriminate).
    have agrees' : same_tags raw_tags' tags' by cbn; now rw agrees.
    have shape' : check_shape tags' (annotation_skeleton B) [] = true.
    { eapply eq_trans; [|exact shape_B].
      now apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context. }
    have codomain := IH_B (locals ,, binder) tags' raw_tags' eq_refl ctx' agrees' shape' casts_B.
    change (check tags A [] && check tags' B [] = true).
    now rw domain codomain.
Qed.

Lemma reconstructed_inference_lambda Γ name raw_A raw_body A body B sa sb :
  sort_guard Γ raw_A A ->
  inf_guard (Γ ,, vass name sa A) raw_body body B ->
  inf_guard Γ (Ast.tLambda name raw_A raw_body)
    (tLambda name sa sb A B body) (tProd name sa sb A B).
Proof.
  intros IH_A IH_body locals tags raw_tags -> ctx agrees typed.
  destruct (inversion_tLambda typed) as [_ [_ typed_body]].
  have body_parts frames :
    check_shape tags (annotation_skeleton (tLambda name sa sb A B body))
      (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.tLambda name raw_A raw_body) = true ->
    check tags (tLambda name sa sb A B body) (args frames) = true /\
    check tags (tProd name sa sb A B) [] = true.
  { intros shape casts.
    cbn [P.check_annotated_body annotation_skeleton] in shape.
    rw andb_true_r in shape.
    move/andP: shape => [shape_A shape_body].
    cbn [check_body_casts] in casts. move/andP: casts => [casts_A casts_body].
    have domain := IH_A locals tags raw_tags eq_refl ctx agrees shape_A casts_A.
    pose binder := vass name sa A.
    pose tags' := push tags binder.
    pose raw_tags' := push raw_tags (raw_binder name).
    have ctx' := context_cons locals tags binder P.NotSubterm ctx domain ltac:(discriminate).
    have agrees' : same_tags raw_tags' tags' by cbn; now rw agrees.
    have shape' : check_shape tags' (annotation_skeleton body) [] = true.
    { eapply eq_trans; [|exact shape_body].
      now apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context. }
    destruct (IH_body (locals ,, binder) tags' raw_tags' eq_refl ctx' agrees' typed_body)
      as [inferred head].
    have codomain := inferred [] B typed_body shape' casts_body.
    have body_guard := head [] B typed_body shape' casts_body.
    change ((check tags A [] && check tags' B [] && check tags' body [] = true) /\
      (check tags A [] && check tags' B [] = true)).
    now rw domain codomain body_guard. }
  split.
  - intros frames result applied shape casts. exact (proj2 (body_parts _ shape casts)).
  - intros frames result applied shape casts. exact (proj1 (body_parts _ shape casts)).
Qed.

Lemma reconstructed_inference_let Γ name raw_value raw_A raw_body value A body B sa :
  sort_guard Γ raw_A A ->
  check_guard Γ raw_value value ->
  inf_guard (Γ ,, vdef name sa value A) raw_body body B ->
  inf_guard Γ (Ast.tLetIn name raw_value raw_A raw_body)
    (tLetIn name sa value A body B) (subst0 [value] B).
Proof.
  intros IH_A IH_value IH_body locals tags raw_tags -> ctx agrees typed.
  destruct (inversion_tLetIn typed) as [_ [value_typed [_ body_typed]]].
  have body_parts frames :
    check_shape tags (annotation_skeleton (tLetIn name sa value A body B))
      (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.tLetIn name raw_value raw_A raw_body) = true ->
    check tags (tLetIn name sa value A body B) (args frames) = true /\
    check tags (subst0 [value] B) [] = true.
  { intros shape casts.
    cbn [P.check_annotated_body annotation_skeleton] in shape.
    rw andb_true_r in shape.
    move/andP: shape => [/andP [shape_value shape_A] shape_body].
    cbn [check_body_casts] in casts. move/andP: casts => [/andP [casts_value casts_A] casts_body].
    have dtype := IH_A locals tags raw_tags eq_refl ctx agrees shape_A casts_A.
    have definition := IH_value locals tags raw_tags eq_refl ctx agrees [] A
      (unlift_TermTyp value_typed) shape_value casts_value.
    pose binder := vdef name sa value A.
    pose tags' := push tags binder.
    pose raw_tags' := push raw_tags (raw_binder name).
    have ctx' := context_cons locals tags binder P.NotSubterm ctx dtype ltac:(now intros _ [= <-]).
    have agrees' : same_tags raw_tags' tags' by cbn; now rw agrees.
    have shape' : check_shape tags' (annotation_skeleton body) [] = true.
    { eapply eq_trans; [|exact shape_body].
      now apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context. }
    destruct (IH_body (locals ,, binder) tags' raw_tags' eq_refl ctx' agrees' body_typed)
      as [inferred head].
    have codomain := inferred [] B body_typed shape' casts_body.
    have body_guard := head [] B body_typed shape' casts_body.
    split.
    - change (check tags value [] && check tags A [] && check tags' B [] && check tags' body [] = true).
      now rw dtype definition codomain body_guard.
    - exact (check_annotated_body_subst_local #|defs| defs fixed B tags binder value
        (context_fixed_depth _ _ ctx) definition [] [] [] eq_refl codomain). }
  split.
  - intros frames result applied shape casts. exact (proj2 (body_parts _ shape casts)).
  - intros frames result applied shape casts. exact (proj1 (body_parts _ shape casts)).
Qed.

Lemma reconstructed_projection_guarded Γ p c u pars s T tags :
  Σ ⨾ Γ ⊢ tProj p u pars s c : T ->
  TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
  fixed <= #|tags| ->
  P.check_annotated_body #|defs| defs fixed tags c [] = true ->
  forallb (fun arg => P.check_annotated_body #|defs| defs fixed tags arg []) pars = true ->
  P.check_annotated_body #|defs| defs fixed tags T [] = true.
Proof.
  intros typed computed fixed_scope subject_ok pars_ok.
  destruct (inversion_tProj typed) as
    (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
  pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  apply declared_projection_lookup_gen in found.
  change (lookup_projection Σ p = Some (md, id, cd, pd)) in found.
  cbn [TemplateAnnotationSearch.principal_type] in computed.
  rw found in computed. injection computed as <-.
  exact (check_annotated_projection_type wfΣ #|defs| defs fixed tags
    p md id cd pd u pars c declared count fixed_scope subject_ok pars_ok).
Qed.

Lemma reconstructed_inference_projection Γ p raw c F u pars s T :
  reconstruct (ej_infer Γ raw c F) ->
  inf_guard Γ raw c F ->
  head_exposure (Σ := Σ) Γ F (tInd p.(proj_ind) u pars) ->
  TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
  inf_guard Γ (Ast.tProj p raw) (tProj p u pars s c) T.
Proof.
  intros trace_c ih_c exposed principal locals tags raw_tags -> ctx agrees typed.
  destruct (inversion_tProj typed) as
    (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
  have inferred_c := direct_inference_trace_typing valid_instance wfΣ
    _ _ _ _ trace_c _ subject.
  destruct (ih_c locals tags raw_tags eq_refl ctx agrees inferred_c) as [c_type c_head].
  have projection_guard frames :
    check_shape tags (annotation_skeleton (tProj p u pars s c))
      (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.tProj p raw) = true ->
    check tags (tProj p u pars s c) (args frames) = true /\ check tags T [] = true.
  { intros shape casts.
    have guarded_F := c_type [] F inferred_c shape casts.
    have guarded_c := c_head [] F inferred_c shape casts.
    have fixed_scope := context_fixed_depth _ _ ctx.
    have guarded_record := check_annotated_body_head_exposure (pst := pst) (gcc := gcc) wfΣ
      #|defs| defs fixed tags fixed_scope _ (context_values _ _ ctx) F _ [] exposed guarded_F.
    change (forallb (fun arg => check tags arg []) pars = true) in guarded_record.
    split.
    - change (forallb (fun arg => check tags arg []) pars && check tags c [] = true).
      now rw guarded_record guarded_c.
    - exact (reconstructed_projection_guarded _ p c u pars s T tags typed principal
        fixed_scope guarded_c guarded_record). }
  split.
  - intros frames result applied shape casts. exact (proj2 (projection_guard _ shape casts)).
  - intros frames result applied shape casts. exact (proj1 (projection_guard _ shape casts)).
Qed.

End Soundness.

End Ordinary.

Module Aggregate.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICGuardSpecification PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICLiftSubst PCUICWfUniverses
  PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import TemplateFixPremGuardNoCumul.
Import GuardShape ReconstructionTyping BodyGuard.
Import ssreflect ssrbool Lia.

Module P := PCUICFixPremGuardNoCumul.

Import ReconstructionInvariants.
Import TemplateAnnotationSearch.
Import PCUICGlobalEnv PCUICPrimitive PCUICCases PCUICInstDef PCUICEraseAnnotations.
Import ConstructorTypes.
Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (context_ok : context -> P.subterm_context -> Prop).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Local Abbreviation inf_guard :=
  (@reconstruction_inference_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation sort_guard :=
  (@reconstruction_sorting_guard declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation check_guard :=
  (@reconstruction_checking_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).

Context (context_fixed_depth : forall locals tags, context_ok locals tags -> fixed <= #|tags|)
  (context_values : forall locals tags, context_ok locals tags ->
    guarded_relative_values #|defs| defs fixed tags (body_context locals))
  (context_cons : forall locals tags decl tag, context_ok locals tags ->
    check tags decl.(decl_type) [] = true ->
    (forall value, decl.(decl_body) = Some value -> check tags value [] = true) ->
    context_ok (locals ,, decl) (tags ,, (decl, tag))).

Local Abbreviation same_tags raw_tags tags := (map snd raw_tags = map snd tags).
Local Abbreviation push tags decl := (tags ,, (decl, P.NotSubterm)).

Lemma reconstructed_array_type_guarded Γ u A default values T tags :
  TemplateAnnotationSearch.principal_type Σ Γ (array_node u A default values) = Some T ->
  check tags A [] = true ->
  check tags T [] = true.
Proof.
  intros computed element_ok.
  change (option_map (prim_type (primArray; primArrayModel
    {| array_universe := u; array_type := A; array_default := default; array_value := values |}))
    (primitive_constant Σ primArray) = Some T) in computed.
  destruct (primitive_constant Σ primArray) as [constant|] eqn:declared.
  - cbn [option_map] in computed.
    injection computed as <-.
    rw prim_type_equation_4. cbn [array_type P.check_annotated_body]. now rw element_ok.
  - discriminate computed.
Qed.

Lemma reconstructed_inference_array Γ u raw_values raw_default raw_type values default A T :
  reconstruct (ej_check Γ raw_type A (tSort (sType u))) ->
  reconstruct (ej_check Γ raw_default default A) ->
  check_guard Γ raw_type A ->
  check_guard Γ raw_default default ->
  All2 (fun r v => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw_values values ->
  TemplateAnnotationSearch.principal_type Σ Γ (array_node u A default values) = Some T ->
  inf_guard Γ (Ast.tArray u raw_values raw_default raw_type)
    (array_node u A default values) T.
Proof.
  intros trace_type trace_default ih_type ih_default ih_values principal locals tags raw_tags -> ctx agrees typed.
  have guarded_values rs xs :
    All2 (fun r v => reconstruct (ej_check (body_context locals) r v A) *
      Box (check_guard (body_context locals) r v)) rs xs ->
    forallb (fun v => check_shape tags
      (annotation_skeleton v) []) xs = true ->
    forallb (check_casts raw_tags) rs = true ->
    forallb (fun v => check tags v []) xs = true.
  { induction 1 as [|r v rs xs [trace [ih]] traces IH]; cbn [forallb].
    - reflexivity.
    - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
      have typed_v := direct_trace_typing valid_instance wfΣ _ trace.
      rw (ih locals tags raw_tags eq_refl ctx agrees [] A typed_v shape casts).
      exact (IH tail_shape tail_casts). }
  have array_guard frames :
    check_shape tags
      (annotation_skeleton (array_node u A default values)) (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.tArray u raw_values raw_default raw_type) = true ->
    check tags (array_node u A default values)
      (args frames) = true /\
    check tags T [] = true.
  { intros shape casts.
    cbn [array_node annotation_skeleton P.check_annotated_body] in shape.
    rw mapu_prim_equation_4 test_prim_equation_4 in shape.
    cbn [mapu_array_model array_value array_default array_type] in shape.
    rw forallb_map in shape.
    move/andP: shape => [/andP [values_shape default_shape] type_shape].
    cbn [check_body_casts] in casts.
    move/andP: casts => [/andP [values_casts default_casts] type_casts].
    have A_ok := ih_type locals tags raw_tags eq_refl ctx agrees [] (tSort (sType u))
      (direct_trace_typing valid_instance wfΣ _ trace_type) type_shape type_casts.
    have default_ok := ih_default locals tags raw_tags eq_refl ctx agrees [] A
      (direct_trace_typing valid_instance wfΣ _ trace_default) default_shape default_casts.
    have values_ok := guarded_values _ _ ih_values values_shape values_casts.
    split.
    - cbn [P.check_annotated_body array_node].
      rw test_prim_equation_4. now rw values_ok default_ok A_ok.
    - exact (reconstructed_array_type_guarded _ u A default values T tags principal A_ok). }
  split.
  - intros frames result applied shape casts. exact (proj2 (array_guard _ shape casts)).
  - intros frames result applied shape casts. exact (proj1 (array_guard _ shape casts)).
Qed.

Lemma reconstructed_inference_global Γ raw t T :
  (direct_global_eta_trace (Σ := Σ) raw t T +
    direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] t T)%type ->
  inf_guard Γ raw t T.
Proof.
  intros origin locals tags raw_tags -> ctx agrees typed.
  destruct origin as [eta|superposed].
  - destruct (direct_global_eta_closed (pst := pst) (gcc := gcc) wfΣ _ _ _ eta)
      as [closed_t closed_T].
    split; intros frames result applied shape casts; now apply check_annotated_body_closed.
  - destruct (direct_global_empty_closed (pst := pst) (gcc := gcc) wfΣ _ _ _ _ typed superposed)
      as [closed_t closed_T].
    split; intros frames result applied shape casts; now apply check_annotated_body_closed.
Qed.

Lemma reconstructed_argument_guards Γ raw values telescope :
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw values telescope ->
  forall locals tags raw_tags,
    Γ = body_context locals ->
    context_ok locals tags ->
    same_tags raw_tags tags ->
    forallb (fun v => check_shape tags
      (annotation_skeleton v) []) values = true ->
    forallb (check_casts raw_tags) raw = true ->
    forallb (fun v => check tags v []) values = true.
Proof.
  induction 1 as [|na s A r rs v values Ξ [trace [ih]] traces IH|na s A b rs values Ξ traces IH];
    intros locals tags raw_tags -> ctx agrees; cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    have typed_v := direct_trace_typing valid_instance wfΣ _ trace.
    rw (ih locals tags raw_tags eq_refl ctx agrees [] A typed_v shape casts).
    now apply (IH locals tags raw_tags eq_refl ctx agrees).
  - exact (IH locals tags raw_tags eq_refl ctx agrees).
Qed.

Lemma reconstructed_inference_saturated_ind Γ ind u md id raw argv :
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw argv (List.rev (ind_telescope md id u)) ->
  inf_guard Γ (Ast.tApp (Ast.tInd ind u) raw) (tInd ind u argv)
    (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros traces locals tags raw_tags -> ctx agrees typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts.
    cbn [annotation_skeleton P.check_annotated_body] in shape. rw forallb_map in shape.
    cbn [check_body_casts] in casts. move/andP: casts => [_ casts].
    exact (reconstructed_argument_guards _ _ _ _ traces locals tags raw_tags eq_refl ctx agrees shape casts).
Qed.

Lemma reconstructed_inference_saturated_construct Γ ind k u md id cd raw argv :
  declared_constructor Σ (ind, k) md id cd ->
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw argv (List.rev (cstr_telescope ind md cd u)) ->
  inf_guard Γ (Ast.tApp (Ast.tConstruct ind k u) raw)
    (tConstruct ind k u argv) (cstr_node_type ind md cd u argv).
Proof.
  intros declared traces locals tags raw_tags -> ctx agrees typed.
  have guarded_args frames :
    check_shape tags (annotation_skeleton (tConstruct ind k u argv))
      (map annotation_skeleton (args frames)) = true ->
    check_casts raw_tags (Ast.tApp (Ast.tConstruct ind k u) raw) = true ->
    forallb (fun v => check tags v []) argv = true.
  { intros shape casts.
    cbn [annotation_skeleton P.check_annotated_body] in shape. rw forallb_map in shape.
    cbn [check_body_casts] in casts. move/andP: casts => [_ casts].
    exact (reconstructed_argument_guards _ _ _ _ traces locals tags raw_tags eq_refl ctx agrees shape casts). }
  split; intros frames result applied shape casts.
  - have args_ok := guarded_args _ shape casts.
    destruct (inversion_tConstruct typed) as [md' [id' [cd' [_ [declared' [instance_ok typed_args]]]]]].
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared) as declared_gen.
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared') as declared_gen'.
    destruct (declared_constructor_inj declared_gen declared_gen') as [-> [-> ->]].
    eapply (guarded_constructor_result (pst := pst) (gcc := gcc) wfΣ); [exact declared'|exact instance_ok|exact typed_args|
      exact (context_fixed_depth _ _ ctx)|now apply forallb_All].
  - exact (guarded_args _ shape casts).
Qed.


Lemma reconstructed_inference_string Γ n p raw x T :
  reconstruct (ej_infer Γ (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T) ->
  view (Ast.tInd n.(sn_string) []) = Ast.tInd n.(sn_string) [] ->
  inf_guard Γ (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T ->
  inf_guard Γ (Ast.tStr n p raw) (tStr n p x) (PCUICEraseAnnotations.string_type n).
Proof.
  intros trace opaque_target ih locals tags raw_tags -> ctx agrees typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts.
    destruct (inversion_tStr typed) as [typed_x _].
    have inferred := direct_inference_trace_typing valid_instance wfΣ
      _ _ _ _ trace _ typed_x.
    destruct (ih locals tags raw_tags eq_refl ctx agrees inferred) as [_ head].
    have cast_ok : check_casts raw_tags (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) = true.
    { cbn [check_body_casts]. unfold check_target. now rw opaque_target. }
    exact (head [] T inferred shape cast_ok).
Qed.

End Soundness.

End Aggregate.

Module CaseTrace.

Import TemplateAnnotationDerivation.
Import TemplateDirectCheckTrace TemplateDirectCheckApplicationTrace.
Import DepElim.
Import PCUICContextConversionTyp.
Import PCUICSubstCongr.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction PCUICWfUniverses PCUICOnFreeVars
  PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.

Import Kernames.



Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectDeclarationCheck TemplateConversionSimulations.
Import PCUICSafeConversionElChains.

Import PCUICRaiseInterpolation TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionSplitTypes TemplateConversionVerdicts.


Import TemplateStructuralGuard TemplateStructuralGuardTyping.
Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.


Import Util Partial.
Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst
  PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp PCUICAnnotatedTypingUnique PCUICSubstitution
  PCUICAnnotatedCumulTyping PCUICSubslet PCUICAnnotatedTypingBoundary PCUICInductiveRenaming
  PCUICEraseAnnotations.
Import Reflect.
Import PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.


Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

Import TemplateFixPremGuardNoCumul.
Import TemplateConversionBinderNames.


Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.


Import BodyGuard.

Import ReconstructionInvariants ConstructorTypes ReconstructionTyping.
Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool)
  (disabled : use_cumulativity = false).

Local Abbreviation reconstruct :=
  (@R.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (signature_agrees : map rarg source_skeleton = map rarg defs)
  (context_ok : context -> P.subterm_context -> Prop).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Local Abbreviation inf_guard :=
  (@reconstruction_inference_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation sort_guard :=
  (@reconstruction_sorting_guard declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation check_guard :=
  (@reconstruction_checking_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).

Definition reconstruction_branches_guard Γ ci p md id motive offset
    (constructors : list constructor_body) (raw : list (Ast.branch Ast.term)) (branches : list (branch term)) : Prop :=
  forall k br, nth_error branches k = Some br ->
  exists r cd, nth_error raw k = Some r /\ nth_error constructors k = Some cd /\
  Ast.bcontext r = forget_types br.(bcontext) /\
  let branch_context := (case_branch_type ci.(ci_ind) md id p br motive (offset + k) cd).1 in
  check_guard (Γ ,,, branch_context) r.(Ast.bbody) br.(bbody).

Lemma reconstructed_argument_guards Γ raw values telescope :
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw values telescope ->
  forall locals tags raw_context,
    Γ = body_context locals ->
    context_ok locals tags ->
    map snd raw_context = map snd tags ->
    forallb (fun v => check_shape tags (annotation_skeleton v) []) values = true ->
    forallb (check_casts raw_context) raw = true ->
    forallb (fun v => check tags v []) values = true.
Proof.
  induction 1 as [|na s A r rs v values Ξ [trace [ih]] traces IH|na s A b rs values Ξ traces IH];
    intros locals tags raw_context -> ctx agrees; cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    have typed_v := direct_trace_typing valid_instance wfΣ _ trace.
    rw (ih locals tags raw_context eq_refl ctx agrees [] A typed_v shape casts).
    now apply (IH locals tags raw_context eq_refl ctx agrees).
  - exact (IH locals tags raw_context eq_refl ctx agrees).
Qed.

Local Lemma ordinary_case_skeleton_tags tags ctx body :
  check_shape (P.tag_context P.NotSubterm ctx ++ tags) (annotation_skeleton body) [] =
  check_shape (P.tag_context P.NotSubterm (erased_context ctx) ++ tags) (annotation_skeleton body) [].
Proof.
  apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context.
  now rw !map_app !Descent.tag_context_tags /erased_context length_map.
Qed.
Context
  (fixed_depth : forall locals tags, context_ok locals tags -> fixed <= #|tags|)
  (pred_context : forall locals tags ind p md id, context_ok locals tags ->
    declared_inductive Σ ind md id -> wf_predicate md id p ->
    eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id) ->
    forallb (fun t => check tags t []) p.(pparams) = true ->
    context_ok (locals ,,, case_predicate_context ind md id p)
      (P.tag_context P.NotSubterm p.(pcontext) ++ tags))
  (branch_context : forall locals tags ci p br k md id cd, context_ok locals tags ->
    declared_constructor Σ (ci.(ci_ind), k) md id cd -> wf_predicate md id p ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
    forallb (fun t => check tags t []) p.(pparams) = true ->
    context_ok (locals ,,, inst_case_branch_context p br)
      (P.tag_context P.NotSubterm br.(bcontext) ++ tags)).

Lemma guarded_reconstructed_case Γ ci rawp rawc rawbrs p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  let motive_context := case_predicate_context ci.(ci_ind) md id p in
  sort_guard (Γ ,,, motive_context) rawp.(Ast.preturn) p.(preturn) ->
  check_guard Γ rawc c ->
  reconstruction_branches_guard Γ ci p md id (case_motive motive_context p)
    0 id.(ind_ctors) rawbrs brs ->
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    (rawp.(Ast.pparams) ++ option_default (fun args => args) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
  inf_guard Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
    (case_type motive_context p p.(pindices) c).
Proof.
  cbv zeta.
  intros declared names motive subject branches args locals tags raw_context -> ctx agrees typed.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      typed_motive & typed_subject & side & [_ typed_branches] & result).
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as declared_gen.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  try rename actual_md into md. try rename actual_id into id.
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  subst indices ps.
  have guarded_case spine :
    check_shape tags (annotation_skeleton (tCase ci p c brs)) spine = true ->
    check_casts raw_context (Ast.tCase ci rawp rawc rawbrs) = true ->
    check tags (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) [] = true /\
    check tags (tCase ci p c brs) spine = true.
  { intros shape casts.
    cbn [annotation_skeleton P.check_annotated_body pparams pindices pcontext preturn] in shape.
    rw !forallb_map in shape.
    move/andP: shape => [/andP [/andP [/andP [shape_params shape_indices] shape_c] shape_return] shape_branches].
    cbn [check_body_casts Ast.test_predicate] in casts.
    move/andP: casts => [/andP [/andP [/andP [casts_params casts_return] casts_indices] casts_c] casts_branches].
    have args_ok := reconstructed_argument_guards _ _ _ _ args locals tags raw_context eq_refl ctx agrees.
    rw !forallb_app in args_ok.
    have casts_args : forallb (check_casts raw_context)
        (option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
    { destruct rawp.(Ast.pinvert); cbn in *; assumption || reflexivity. }
    have params_indices := args_ok (andb_true_intro (conj shape_params shape_indices))
      (andb_true_intro (conj casts_params casts_args)).
    move/andP: params_indices => [params_ok indices_ok].
    have subject_ok := subject locals tags raw_context eq_refl ctx agrees [] _
      typed_subject shape_c casts_c.
    have return_ctx := pred_context locals tags _ p md id ctx declared pred_wf cache params_ok.
    have return_ok : check (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true.
    { rw -app_context_assoc in motive.
      apply (motive _ _ (raw_tags rawp.(Ast.pcontext) ++ raw_context) eq_refl return_ctx).
      - now rw !map_app /raw_tags !Descent.tag_context_tags length_map names /forget_types length_map agrees.
      - now rw ordinary_case_skeleton_tags.
      - exact casts_return. }
    split.
    - exact (check_inferred_case_type wfΣ _ ci p c brs md id #|defs| defs fixed tags
        declared typed (fixed_depth _ _ ctx) params_ok indices_ok subject_ok return_ok).
    - cbn [P.check_annotated_body].
      rw params_ok indices_ok subject_ok return_ok.
      apply forallb_forall. intros br member.
      apply In_nth_error in member as [k selected].
      destruct (branches k br selected)
        as [r [cd [raw_found [ctor_found [branch_names checked]]]]].
      destruct (All2i_nth_error typed_branches ctor_found selected)
        as [branch_cache [_ [typed_body _]]].
      have ctor : declared_constructor Σ (ci.(ci_ind), k) md id cd by
        (unfold declared_constructor; cbn; now split).
      have branch_ctx := branch_context locals tags ci p br k md id cd ctx ctor pred_wf branch_cache params_ok.
      cbn [Nat.add] in checked.
      rw case_branch_type_fst (case_branch_context_eq branch_cache) -app_context_assoc in checked typed_body.
      refine (checked _ _ (raw_tags r.(Ast.bcontext) ++ raw_context) eq_refl branch_ctx _ [] _ typed_body _ _).
      + now rw !map_app /raw_tags !Descent.tag_context_tags length_map branch_names /forget_types length_map agrees.
      + rw ordinary_case_skeleton_tags. exact (nth_error_forallb selected shape_branches).
      + exact (nth_error_forallb raw_found casts_branches). }
  split; intros frames result_type applied shape casts.
  - exact (proj1 (guarded_case _ shape casts)).
  - exact (proj2 (guarded_case _ shape casts)).
Qed.
End Soundness.

End CaseTrace.

Module Nested.

Import TemplateAnnotationDerivation.
Import TemplateDirectCheckTrace TemplateDirectCheckApplicationTrace.
Import DepElim.
Import PCUICContextConversionTyp.
Import PCUICSubstCongr.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction PCUICWfUniverses PCUICOnFreeVars
  PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.

Import Kernames.



Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectDeclarationCheck TemplateConversionSimulations.
Import PCUICSafeConversionElChains.

Import PCUICRaiseInterpolation TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionSplitTypes TemplateConversionVerdicts.


Import TemplateStructuralGuard TemplateStructuralGuardTyping.
Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.


Import Util Partial.
Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst
  PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp PCUICAnnotatedTypingUnique PCUICSubstitution
  PCUICAnnotatedCumulTyping PCUICSubslet PCUICAnnotatedTypingBoundary PCUICInductiveRenaming
  PCUICEraseAnnotations.
Import Reflect.
Import PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.


Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

Import TemplateFixPremGuardNoCumul.
Import TemplateConversionBinderNames.


Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.


Import BodyGuard.

Import ReconstructionInvariants ConstructorTypes ReconstructionTyping.
Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool)
  (disabled : use_cumulativity = false).

Local Abbreviation reconstruct :=
  (@R.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (signature_agrees : map rarg source_skeleton = map rarg defs)
  (context_ok : context -> P.subterm_context -> Prop).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Local Abbreviation inf_guard :=
  (@reconstruction_inference_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation sort_guard :=
  (@reconstruction_sorting_guard declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation check_guard :=
  (@reconstruction_checking_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).

Definition reconstruction_block_guard Γ Ξ raw (nested : mfixpoint) : Prop :=
  forall k d, nth_error nested k = Some d ->
  exists r, nth_error raw k = Some r /\
    sort_guard Γ r.(TemplateBasicAst.dtype) d.(dtype) /\
    check_guard (Γ ,,, Ξ) r.(TemplateBasicAst.dbody) d.(dbody).

Lemma guarded_reconstructed_fixpoint Γ (co : bool) rs nested n d :
  (forall locals tags, context_ok locals tags ->
    forallb (fun d => check tags d.(dtype) []) nested = true ->
    context_ok (locals ,,, fix_context nested)
      (P.tag_context P.NotSubterm (fix_context nested) ++ tags)) ->
  reconstruct (ej_mfix Γ (fix_context nested) rs nested) ->
  reconstruction_block_guard Γ (fix_context nested) rs nested ->
  nth_error nested n = Some d ->
  Σ ⨾ Γ ⊢ (if co then tCoFix nested n else tFix nested n) : d.(dtype) ->
  inf_guard Γ (if co then Ast.tCoFix rs n else Ast.tFix rs n)
    (if co then tCoFix nested n else tFix nested n) d.(dtype).
Proof.
  intros extend trace children selected _ locals tags raw_context -> ctx agrees _.
  have members := split_block_derivation _ _ _ _ _ trace.
  have count := All2_length members.
  (* Both fixpoint constructors check the same signatures and bodies,
     independently of the pending application spine. *)
  have block :
    P.check_annotated_body #|defs| defs fixed tags (annotation_skeleton (tFix nested n)) [] = true ->
    check_casts raw_context (Ast.tFix rs n) = true ->
    forallb (fun e => P.check_annotated_body #|defs| defs fixed tags e.(dtype) [] &&
      P.check_annotated_body #|defs| defs fixed (P.tag_context P.NotSubterm (fix_context nested) ++ tags) e.(dbody) []) nested = true.
  { intros shape casts.
    cbn [annotation_skeleton P.check_annotated_body] in shape. rw forallb_map in shape.
    cbn [check_body_casts] in casts.
    have signatures_ok : forallb (fun e =>
      P.check_annotated_body #|defs| defs fixed tags e.(dtype) []) nested = true.
    { apply forallb_forall. intros e member.
      destruct (In_nth_error _ _ member) as [k found].
      destruct (children k e found) as [r [raw_at [domain _]]].
      exact (domain locals tags raw_context eq_refl ctx agrees
        (proj1 (andb_prop _ _ (nth_error_forallb found shape)))
        (proj1 (andb_prop _ _ (nth_error_forallb raw_at casts)))). }
    have extended := extend locals tags ctx signatures_ok.
    apply forallb_forall. intros e member.
    destruct (In_nth_error _ _ member) as [k found].
    apply/andP. split; [exact (nth_error_forallb found signatures_ok)|].
    destruct (children k e found) as [r [raw_at [_ body]]].
    destruct (All2_nth_error_Some_r _ _ members found) as [r' [raw_at' rec]].
    rw raw_at in raw_at'. injection raw_at' as <-.
    have typed := direct_trace_typing valid_instance wfΣ _ (raw_body_trace _ _ _ _ _ rec).
    rw -app_context_assoc in body, typed.
    refine (body (locals ,,, fix_context nested)
      (P.tag_context P.NotSubterm (fix_context nested) ++ tags)
      (raw_tags (map TemplateBasicAst.dname rs) ++ raw_context)
      eq_refl extended _ [] _ typed _ _).
    - now rw !map_app /raw_tags !Descent.tag_context_tags !length_map fix_context_length count agrees.
    - eapply eq_trans; [|exact (proj2 (andb_prop _ _ (nth_error_forallb found shape)))].
      apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context.
      now rw !map_app !Descent.tag_context_tags !fix_context_length length_map.
    - exact (proj2 (andb_prop _ _ (nth_error_forallb raw_at casts))).
 }
  split; intros frames result applied shape casts; destruct co.
  1,2: exact (proj1 (andb_prop _ _ (nth_error_forallb selected (block shape casts)))).
  all: exact (block shape casts).
Qed.

End Soundness.

End Nested.

Module Induction.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICGuardSpecification PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICLiftSubst PCUICWfUniverses
  PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import TemplateFixPremGuardNoCumul.
Import GuardShape ReconstructionTyping BodyGuard.
Import ssreflect ssrbool Lia.

Module P := PCUICFixPremGuardNoCumul.

Import ReconstructionInvariants.
Import TemplateAnnotationSearch.
Import PCUICGlobalEnv PCUICPrimitive PCUICCases PCUICInstDef PCUICEraseAnnotations.
Import ConstructorTypes.
Import Aggregate Ordinary CaseTrace Nested Contexts.

Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool)
  (disabled : use_cumulativity = false).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (signature_agrees : map rarg source_skeleton = map rarg defs).

Local Abbreviation context_ok :=
  (fun locals tags => reconstructed_guard_context ambient defs fixed tags locals).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Local Abbreviation inf_guard :=
  (@reconstruction_inference_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation sort_guard :=
  (@reconstruction_sorting_guard declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).
Local Abbreviation check_guard :=
  (@reconstruction_checking_guard cf gc Σ declarations signatures valid_instance ambient defs source_skeleton fixed context_ok).

Local Abbreviation block_guard :=
  (@reconstruction_block_guard cf gc Σ declarations signatures valid_instance
    ambient defs source_skeleton fixed context_ok).
Local Abbreviation branch_guard :=
  (@reconstruction_branches_guard cf gc Σ declarations signatures valid_instance
    ambient defs source_skeleton fixed context_ok).

Definition reconstruction_guarded_judgment (j : elaboration_judgment) : Prop :=
  match j with
  | ej_infer Γ raw t T => inf_guard Γ raw t T
  | ej_sort Γ raw t _ => sort_guard Γ raw t
  | ej_check Γ raw t _ => check_guard Γ raw t
  | ej_mfix Γ Ξ raw defs => block_guard Γ Ξ raw defs
  | ej_branches Γ ci p _ md id motive offset constructors raw branches =>
      branch_guard Γ ci p md id motive offset constructors raw branches
  | _ => True
  end.

Local Definition reconstruction_array_guards Γ A raw values
    (recurse : forall r v, reconstruct (ej_check Γ r v A) ->
      check_guard Γ r v)
    (trace : All2 (fun r v => reconstruct (ej_check Γ r v A)) raw values) :
  All2 (fun r v => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v)) raw values.
Proof.
  induction trace as [|r v raw values checked tail rest]; constructor.
  - exact (checked, box (recurse r v checked)).
  - exact rest.
Defined.

Local Definition reconstruction_telescope_guards Γ raw values telescope
    (recurse : forall r v A, reconstruct (ej_check Γ r v A) ->
      check_guard Γ r v)
    (trace : direct_argument_trace (fun r v A => reconstruct (ej_check Γ r v A)) raw values telescope) :
  direct_argument_trace
    (fun r v A => reconstruct (ej_check Γ r v A) * Box (check_guard Γ r v))
    raw values telescope.
Proof.
  induction trace as [|na sa A r raw v values Ξ checked tail rest|na sa A b raw values Ξ tail rest].
  - constructor.
  - constructor; [exact (checked, box (recurse r v A checked))|exact rest].
  - now constructor.
Defined.


Local Ltac solve_context :=
  first [eassumption
        | intros; now eapply reconstruction_fixed_depth
        | intros; now eapply reconstruction_relative_types
        | intros; now eapply reconstruction_relative_values
        | intros; now eapply reconstructed_guard_context_cons
        | intros; now eapply reconstructed_guard_context_fix
        | intros; now eapply (reconstructed_guard_context_predicate wfΣ)
        | intros; now eapply (reconstructed_guard_context_branch wfΣ)].

Lemma guarded_reconstruction_trace judgment :
  reconstruct judgment -> reconstruction_guarded_judgment judgment.
Proof.
  revert judgment. fix descend 2. intros judgment trace.
  destruct trace; cbn [reconstruction_guarded_judgment] in *.
  - now eapply (reconstructed_inference_global (pst := pst) (gcc := gcc) wfΣ).
  - now eapply (reconstructed_inference_leaf wfΣ).
  - eapply (reconstructed_inference_relative valid_instance disabled); solve_context.
  - exact  (reconstructed_inference_universe valid_instance ambient defs source_skeleton fixed context_ok _ _).
  - eapply (reconstructed_inference_projection (pst := pst) (gcc := gcc) wfΣ);
      [solve_context|solve_context|exact trace|exact (descend _ trace)|eassumption|assumption].
  - eapply (reconstructed_inference_array wfΣ);
      [exact trace1|exact trace2|exact (descend _ trace1)|exact (descend _ trace2)| |assumption].
    eapply reconstruction_array_guards; [|eassumption].
    intros r v checked. exact (descend _ checked).
  - eapply (reconstructed_inference_string wfΣ); [exact trace|eassumption|exact (descend _ trace)].
  - eapply reconstructed_inference_product; [solve_context|exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply (reconstructed_inference_lambda (pst := pst) (gcc := gcc) wfΣ valid_instance);
      [solve_context|exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply reconstructed_inference_let;
      [solve_context|solve_context|exact (descend _ trace1)|exact (descend _ trace2)|exact (descend _ trace3)].
  - eapply (reconstructed_inference_cast (pst := pst) (gcc := gcc) wfΣ injectivity heads normalization);
      [exact signature_agrees|exact trace1|eassumption|exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply (reconstructed_inference_application (pst := pst) (gcc := gcc) wfΣ);
      [solve_context|solve_context|exact trace1|exact (descend _ trace1)|exact (descend _ trace2)|assumption].
  - lazymatch goal with h : context [@direct_global_application_trace] |- _ => destruct h end.
    + eapply (reconstructed_inference_saturated_ind wfΣ).
      eapply reconstruction_telescope_guards; [|eassumption].
      intros r v A child. exact (descend _ child).
    + eapply (reconstructed_inference_saturated_construct (pst := pst) (gcc := gcc) wfΣ);
        [solve_context|eassumption|].
      eapply reconstruction_telescope_guards; [|eassumption].
      intros r v A child. exact (descend _ child).
  - intros [|k] br found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [assumption|]. rw Nat.add_0_r. exact (descend _ trace1).
    + destruct (descend _ trace2 k selected found) as [r [ctor [raw_at [ctor_at child]]]].
      exists r, ctor. split; [exact raw_at|]. split; [exact ctor_at|].
      now rewrite Nat.add_succ_r.
  - eapply (guarded_reconstructed_case (pst := pst) (gcc := gcc) wfΣ
      valid_instance ambient defs source_skeleton fixed context_ok).
    + solve_context.
    + exact (reconstructed_guard_context_predicate wfΣ ambient defs fixed).
    + intros locals tags ind p' br index md' id' cd ctx declared predicate cache pars.
      eapply (reconstructed_guard_context_branch wfΣ ambient defs fixed
        tags locals ind p' br index md' id' cd); try eassumption.
      apply PCUICFixPremGuardNoCumulLemmas.Descent.tag_context_length.
    + eassumption.
    + eassumption.
    + exact (descend _ trace1).
    + exact (descend _ trace2).
    + exact (descend _ trace3).
    + eapply reconstruction_telescope_guards; [|eassumption].
      intros r v A child. exact (descend _ child).
  - eapply (reconstructed_sorting_from_inference wfΣ);
      [exact trace|eassumption|exact (descend _ trace)].
  - eapply (reconstructed_checking_from_inference wfΣ valid_instance disabled);
      [exact trace|exact (descend _ trace)|eassumption|eassumption].
  - intros [|k] d found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. eexists. split; [reflexivity|].
      split; [exact (descend _ trace1)|exact (descend _ trace2)].
    + destruct (descend _ trace3 k selected found) as [raw_member [raw_at [domain body]]].
      exists raw_member. split; [exact raw_at|]. now split.
  - eapply (guarded_reconstructed_fixpoint wfΣ);
      [solve_context|exact trace|exact (descend _ trace)|eassumption|assumption].
Qed.
End Soundness.

End Induction.

Module TraceConsequences.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICGuardSpecification PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICLiftSubst PCUICWfUniverses
  PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import TemplateFixPremGuardNoCumul.
Import GuardShape ReconstructionTyping BodyGuard.
Import ssreflect ssrbool Lia.

Module P := PCUICFixPremGuardNoCumul.

Import ReconstructionInvariants.
Import TemplateAnnotationSearch.
Import PCUICGlobalEnv PCUICPrimitive PCUICCases PCUICInstDef PCUICEraseAnnotations.
Import ConstructorTypes.
Import Aggregate Ordinary CaseTrace Nested Contexts.

Import Induction.

Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool)
  (disabled : use_cumulativity = false).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Context (ambient : context) (defs source_skeleton : mfixpoint) (fixed : nat)
  (signature_agrees : map rarg source_skeleton = map rarg defs).

Local Abbreviation context_ok :=
  (fun locals tags => reconstructed_guard_context ambient defs fixed tags locals).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation args frames := (map aa_arg frames).
Local Abbreviation check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_shape := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation check_casts := (check_body_casts view source_skeleton fixed).

Lemma reconstructed_check_guard Γ raw t T :
  reconstruct (ej_check Γ raw t T) ->
  forall tags locals tags_raw, Γ = body_context locals ->
  context_ok locals tags -> map snd tags_raw = map snd tags ->
  Σ ⨾ Γ ⊢ t : T ->
  check_shape tags (annotation_skeleton t) [] = true ->
  check_casts tags_raw raw = true ->
  check tags t [] = true.
Proof.
  intros trace tags locals tags_raw -> ctx agreed typed shape casts.
  pose proof (@guarded_reconstruction_trace cf pc pst gc gcc Σ wfΣ injectivity heads normalization
    declarations signatures valid_instance disabled
    ambient defs source_skeleton fixed signature_agrees (ej_check (body_context locals) raw t T) trace) as guarded.
  exact (guarded locals tags tags_raw eq_refl ctx agreed [] T typed shape casts).
Qed.

Lemma reconstructed_sort_guard Γ raw t s :
  reconstruct (ej_sort Γ raw t s) ->
  forall tags locals tags_raw, Γ = body_context locals ->
  context_ok locals tags -> map snd tags_raw = map snd tags ->
  check_shape tags (annotation_skeleton t) [] = true ->
  check_casts tags_raw raw = true ->
  check tags t [] = true.
Proof.
  intros trace tags locals tags_raw same ctx agreed shape casts.
  pose proof (@guarded_reconstruction_trace cf pc pst gc gcc Σ wfΣ injectivity heads normalization
    declarations signatures valid_instance disabled
    ambient defs source_skeleton fixed signature_agrees (ej_sort Γ raw t s) trace) as guarded.
  exact (guarded locals tags tags_raw same ctx agreed shape casts).
Qed.
End Soundness.

End TraceConsequences.

(** * Correspondence for mutual blocks *)

Module BlockCorrespondence.

Import TemplateAnnotationDerivation.
Import utils.
Import config BasicAst Universes Reflect.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateRecursiveWellformed TemplateBidirectional TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts.
Import PCUICFixPremGuardNoCumulCorrect.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Local Definition premguard_members_guarded (Σ : global_env) (defs : mfixpoint) : Type :=
  forall kn mib u prefix,
    P.recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
    All (fun '(i, d) =>
      P.check_uniform_arguments #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed) d = true /\
      P.check_annotated_definition #|defs| defs prefix.(P.prefix_nfixed)
        Σ (mkInd kn i) [] (S d.(rarg)) d.(dbody) = true)
      (mapi (fun i d => (i,d)) defs).

Local Lemma check_annotated_block_from_shape Σ defs :
  P.check_fix_shape Σ defs = true ->
  premguard_members_guarded Σ defs ->
  P.check_annotated_block Σ defs = true.
Proof.
  unfold premguard_members_guarded, P.check_fix_shape, P.check_annotated_block.
  have recovery :
    P.recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) =
    P.recover_fixpoint_block Σ (map skeleton_def defs).
  { destruct defs as [|[na ty s body rarg] defs]; reflexivity. }
  rw recovery.
  destruct (P.recover_fixpoint_block Σ (map skeleton_def defs)) as [[[[kn mib] u] prefix]|];
    [|discriminate].
  intros shape annotated.
  specialize (annotated kn mib u prefix eq_refl).
  cbn [andb].
  set (size := #|defs|) in *. clearbody size.
  set (block := defs) in shape at 1 2. clearbody block.
  set (annotated_block := defs) in annotated at 1 |- * at 1. clearbody annotated_block.
  unfold mapi in *.
  revert shape annotated. generalize 0. intros offset shape annotated.
  revert shape. generalize mib.(ind_bodies) as components. intros components shape.
  induction defs as [|head rest IH] in offset, components, shape, annotated |- *;
    destruct components as [|component components]; cbn [mapi_rec map forallb2] in *;
    try discriminate; try reflexivity.
  move/andP: shape => [/andP [prefix_ok _] tail_ok].
  inversion annotated as [|first tail first_ok tail_ok']; subst first tail.
  destruct first_ok as [uniform checked].
  apply/andP. split.
  - rw checked uniform !andb_true_r.
    destruct head. exact prefix_ok.
  - now apply IH.
Qed.

Local Lemma accepted_member_shape Σ defs kn mib u prefix i member :
  P.recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  P.check_fix_shape Σ defs = true ->
  nth_error defs i = Some member ->
  ∑ component, (nth_error mib.(ind_bodies) i = Some component) ×
  (P.check_fixpoint_prefix mib component kn u prefix i (skeleton_def member) = true) ×
  (P.check_one_fix_with_prefix Σ #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) member.(rarg) (annotation_skeleton member.(dbody)) = true).
Proof.
  intros recovered checked selected.
  unfold P.check_fix_shape in checked. rw recovered in checked.
  have entry : nth_error (mapi (fun n d => (n,d)) (map skeleton_def defs)) i =
    Some (i, skeleton_def member) by now rw nth_error_mapi nth_error_map selected.
  destruct (All2_nth_error_Some _ _ (forallb2_All2 checked) entry) as [component [selected_component [shape]]].
  move/andP: shape => [prefix_ok body_ok].
  exists component. split; [exact selected_component|]. split; [exact prefix_ok|].
  now rw length_map in body_ok.
Qed.

Local Lemma checked_prefix_fixed_bound mib component kn u prefix i d :
  P.check_fixpoint_prefix mib component kn u prefix i d = true ->
  prefix.(P.prefix_nfixed) <= d.(rarg).
Proof.
  unfold P.check_fixpoint_prefix, P.read_prefix.
  destruct (P.structural_view d) as [[[[Δ ind] inst] args]|]; cbn; [|discriminate].
  unfold P.read_prefix_data.
  match goal with
  | |- context [if ?b then _ else _] => destruct b
  end; cbn; [|discriminate].
  move/andP => [/andP [/andP [_ equal] _] _].
  apply eqb_eq in equal. rw -equal. lia.
Qed.

Section Assembly.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance pst.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (assumptions : direct_kernel_assumptions)
  (disabled : use_cumulativity = false).

Local Existing Instance TemplateFixPremGuardNoCumul.prem_guard_checker.
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Local Abbreviation source_environment kn mib :=
  (add_global_decl empty_global_env (kn, InductiveDecl
    (guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton mib))))).

(** Once the annotation argument has been proved for each entry body,
    the uniform-scope and shape theorems complete the guard proof. *)
Definition entry_annotations_sound :=
  forall Γ defs kn mib prefix i r d,
  wf_local Σ Γ ->
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  nth_error defs i = Some d ->
  prefix.(P.prefix_nfixed) <= d.(rarg) ->
  B.rarg r = d.(rarg) ->
  view r.(B.dbody) = trans d.(dbody) ->
  derives (ej_check (Γ ,,, fix_context defs) r.(B.dbody)
    d.(dbody) (lift0 #|defs| d.(dtype))) ->
  P.check_one_fix_with_prefix Σ.1 #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true ->
  check_entry_casts view (source_environment kn mib) (map FixShape.guard_skeleton_def defs)
    prefix.(P.prefix_nfixed) [] (S r.(B.rarg)) r.(B.dbody) = true ->
  P.check_annotated_definition #|defs| defs prefix.(P.prefix_nfixed)
    Σ.1 (mkInd kn i) [] (S d.(rarg)) d.(dbody) = true.

Lemma template_premguard_sound_from_entries (entry : entry_annotations_sound)
    Γ raw defs :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  derives (ej_mfix Γ (fix_context defs) raw defs) ->
  template_guard_view Σ ds raw = map template_erased_definition defs ->
  check_raw_fix Σ.1.(universes) Σ.2 ds raw = true ->
  wf_fixpoint Σ defs ->
  P.check_fix Σ Γ defs = true.
Proof.
  intros local types bodies trace erased accepted formed.
  have shape : P.check_fix_shape Σ.1 defs = true := @template_premguard_shape cf pc pst P.prem_guard_checker prem_guard_checker_correct Σ ds wfΣ assumptions translated _ _ _
    types bodies erased accepted.
  destruct (@template_premguard_casts cf pc pst P.prem_guard_checker prem_guard_checker_correct Σ ds wfΣ assumptions translated _ _ _
    types bodies erased accepted) as [kn [mib [inst [prefix [declared [recovered casts]]]]]].
  have members := trace. apply split_block_derivation in members.
  apply check_annotated_block_from_shape; [exact shape|].
  intros kn' mib' u' prefix' same. rw recovered in same.
  injection same as <- <- <- <-.
  apply forall_nth_error_All. intros i [index d] found.
  rw nth_error_mapi in found.
  destruct (nth_error defs i) as [selected|] eqn:selected_at; [|discriminate].
  injection found as <- <-.
  destruct (All2_nth_error_Some_r _ _ members selected_at) as [r [raw_at member]].
  destruct member as [name_equal rarg_equal signature_trace body_trace].
  destruct (accepted_member_shape Σ.1 defs kn mib inst prefix i selected recovered shape selected_at)
    as [component [component_at [prefix_ok body_ok]]].
  unfold check_casts in casts.
  have [uniform_scope cast_check] := andb_prop _ _ (nth_error_forallb raw_at casts).
  have body_view : view r.(B.dbody) = trans selected.(dbody).
  { have E := f_equal (fun members => nth_error members i) erased.
    unfold template_guard_view in E. rw !nth_error_map raw_at selected_at in E.
    apply (f_equal (option_map (fun member : B.def Ast.term => member.(B.dbody)))) in E.
    now injection E. }
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  split.
  - eapply (reconstructed_uniform_scope Σ ds wfΣ disabled normalization injectivity);
      try eassumption. exact (All_nth_error _ _ _ _ _ types selected_at).
  - have fixed_bound := checked_prefix_fixed_bound _ _ _ _ _ _ _ prefix_ok.
    eapply entry; try eassumption.
    now rw fix_context_length in body_trace.
Qed.

End Assembly.

End BlockCorrespondence.

Module GuardSoundness.

Import TemplateAnnotationDerivation.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateDirectReconstruction TemplateRecursiveWellformed
  TemplateBidirectional TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts.
Import PCUICFixPremGuardNoCumulCorrect.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Import BlockCorrespondence.

Section Assembly.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance pst.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (assumptions : direct_kernel_assumptions)
  (disabled : use_cumulativity = false).

Local Existing Instance TemplateFixPremGuardNoCumul.prem_guard_checker.
Local Abbreviation oracle :=
  (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Lemma reconstruction_guard_sound_from_entries
    (entries : entry_annotations_sound Σ ds) :
  @TemplateDirectReconstruction.DirectReconstruction.guard_spec cf P.prem_guard_checker Σ (staged_completed_view ds)
    (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ) oracle.
Proof.
  intros co Γ raw defs _ local types bodies trace erased accepted.
  destruct co; [discriminate accepted|].
  change (template_guard_view Σ ds raw = map template_erased_definition defs) in erased.
  change (check_raw_fix Σ.1.(universes) Σ.2 ds raw &&
    direct_wf_fixpoint ds (template_guard_view Σ ds raw) = true) in accepted.
  move/andP: accepted => [guarded shape].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  have formed : wf_fixpoint Σ defs.
  { rw erased in shape. exact (direct_wf_fixpoint_sound wfΣ injectivity
      normalization translated types bodies shape). }
  split; [|split; [exact formed|]].
  - exact (template_premguard_sound_from_entries Σ ds wfΣ translated assumptions disabled
      entries Γ raw defs local types bodies trace erased guarded formed).
  - apply sq. constructor.
Qed.
End Assembly.

End GuardSoundness.

(** * Initial telescope and structural match *)

Module EntrySupport.

Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef PCUICInduction PCUICOnFreeVars PCUICEquality PCUICCases
  PCUICClosedTyp PCUICConversionBoundary.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateRecursiveWellformed TemplateBidirectional TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts.
Import PCUICFixPremGuardNoCumulCorrect PCUICFixPremGuardNoCumulLemmas.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape BodyGuard VariableScope.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.

Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Lemma entry_prefix_scope_cons depth width :
  entry_prefix_scope (S depth) width ≐1 shiftnP 1 (entry_prefix_scope depth width).
Proof.
  intros [|index]; [reflexivity|].
  unfold entry_prefix_scope, shiftnP.
  have shift : S index - 1 = index by lia.
  have enough : (S index <? 1) = false by apply Nat.ltb_ge; lia.
  rw shift enough /=. f_equal.
Qed.

Lemma entry_prefix_context_cons Γ depth width name sort A :
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  on_free_vars (entry_prefix_scope depth width) A ->
  on_ctx_free_vars (entry_prefix_scope (S depth) width) (Γ ,, vass name sort A).
Proof.
  intros old domain.
  rw (on_ctx_free_vars_proper_pointwise _ _ (entry_prefix_scope_cons depth width)).
  now apply on_ctx_free_vars_snoc_ass.
Qed.

Definition no_strict_entry_binder (tags : P.subterm_context) :=
  forall index decl, nth_error tags index <> Some (decl, P.StrictSubterm).

Lemma no_strict_entry_binder_snoc tags decl tag :
  tag <> P.StrictSubterm ->
  no_strict_entry_binder tags ->
  no_strict_entry_binder (tags ,, (decl, tag)).
Proof.
  intros not_strict old [|index] body found.
  - now injection found as _ ->.
  - exact (old index body found).
Qed.

Lemma no_strict_entry_binder_context Δ tags :
  no_strict_entry_binder tags ->
  no_strict_entry_binder (P.tag_context P.NotSubterm Δ ++ tags).
Proof.
  intros above. induction Δ as [|[name [value|] A s] Δ ih]; [exact above| |].
  all: cbn [P.tag_context P.tag_var_only map app decl_body].
  all: exact (no_strict_entry_binder_snoc _ _ P.NotSubterm ltac:(discriminate) ih).
Qed.

Lemma no_strict_entry_argument tags t :
  no_strict_entry_binder tags ->
  P.is_spec_strictly_smaller (P.direct_subterm_spec tags t) = false.
Proof.
  induction t; cbn [P.direct_subterm_spec]; intros no_strict; try reflexivity.
  - destruct (nth_error tags n) as [[d []]|] eqn:found; try reflexivity.
    exfalso. exact (no_strict n d found).
  - exact (IHt3 no_strict).
Qed.

Lemma no_strict_entry_relative defs fixed tags index spine :
  no_strict_entry_binder tags ->
  P.check_annotated_body #|defs| defs fixed tags (tRel index) spine = true ->
  entry_prefix_scope #|tags| #|defs| index.
Proof.
  intros no_strict guarded.
  destruct (lt_dec index #|tags|) as [local|not_local].
  - unfold entry_prefix_scope. apply/orP. left. now apply Nat.ltb_lt.
  - destruct (le_dec (#|tags| + #|defs|) index) as [older|not_older].
    + unfold entry_prefix_scope. apply/orP. right. now apply Nat.leb_le.
    + exfalso. cbn [P.check_annotated_body] in guarded.
      have inside_lower : (#|tags| <=? index) = true by apply Nat.leb_le; lia.
      have inside_upper : (index <? #|tags| + #|defs|) = true by apply Nat.ltb_lt; lia.
      unfold P.is_fix_struct in guarded. rw inside_lower inside_upper /= in guarded.
      have available : #|defs| - 1 - (index - #|tags|) < #|defs| by lia.
      destruct (nth_error defs (#|defs| - 1 - (index - #|tags|))) as [d|] eqn:selected.
      * unfold P.check_recursive_call in guarded.
        destruct (nth_error spine d.(rarg)) as [argument|]; [|discriminate].
        move/andP: guarded => [_ calls].
        now rw (no_strict_entry_argument tags argument no_strict) in calls.
      * apply nth_error_None in selected. lia.
Qed.

Lemma annotation_guard_before_branches nfix defs fixed fixed' t :
  forall tags tags' spine,
    no_strict_entry_binder tags ->
    no_strict_entry_binder tags' ->
    #|tags| = #|tags'| ->
    P.check_annotated_body nfix defs fixed tags t spine =
    P.check_annotated_body nfix defs fixed' tags' t spine.
Proof.
  have under tags tags' left right :
    no_strict_entry_binder tags ->
    no_strict_entry_binder tags' ->
    #|tags| = #|tags'| ->
    #|left| = #|right| ->
    no_strict_entry_binder (P.tag_context P.NotSubterm left ++ tags) /\
    no_strict_entry_binder (P.tag_context P.NotSubterm right ++ tags') /\
    #|P.tag_context P.NotSubterm left ++ tags| = #|P.tag_context P.NotSubterm right ++ tags'|.
  { intros h h' count same. split; [now apply no_strict_entry_binder_context|].
    split; [now apply no_strict_entry_binder_context|].
    now rw !length_app !PCUICFixPremGuardNoCumulLemmas.Descent.tag_context_length count same. }
  induction t using term_forall_list_ind; intros tags tags' spine no_strict no_strict' depth; cbn [P.check_annotated_body];
    try reflexivity.
  all: try solve [now apply IHt].
  all: try solve [
    let local_context := ltac:(first
      [ assumption
      | apply no_strict_entry_binder_snoc; [discriminate|assumption]
      | cbn; now rw depth ]) in
    repeat first
      [ solve [eapply IHt1; local_context]
      | solve [eapply IHt2; local_context]
      | solve [eapply IHt3; local_context]
      | solve [eapply IHt4; local_context]
      | progress f_equal ] ].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; intros x ih; now apply ih].
  - unfold P.is_fix_struct. rw depth.
    destruct (_ && _); [|reflexivity].
    destruct (nth_error _ _); [|reflexivity].
    unfold P.check_recursive_call. destruct (nth_error spine _) as [arg|]; [|reflexivity].
    now rw (no_strict_entry_argument _ _ no_strict)
      (no_strict_entry_argument _ _ no_strict') !andb_false_r.
  - destruct X as [hpars [hindices [_ hreturn]]].
    assert (pars : forallb (fun t => P.check_annotated_body nfix defs fixed tags t []) p.(pparams) =
      forallb (fun t => P.check_annotated_body nfix defs fixed' tags' t []) p.(pparams)).
    { eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. now apply ih. }
    assert (indices : forallb (fun t => P.check_annotated_body nfix defs fixed tags t []) p.(pindices) =
      forallb (fun t => P.check_annotated_body nfix defs fixed' tags' t []) p.(pindices)).
    { eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. now apply ih. }
    destruct (under tags tags' p.(pcontext) p.(pcontext) no_strict no_strict' depth eq_refl)
      as [mine [yours lens]].
    rw pars indices (IHt tags tags' [] no_strict no_strict' depth)
      (hreturn _ _ [] mine yours lens). f_equal.
    eapply All_forallb_eq_forallb; [exact X0|]. intros br [_ ih].
    destruct (under tags tags' br.(bcontext) br.(bcontext) no_strict no_strict' depth eq_refl)
      as [mine' [yours' lens']]. now apply ih.
  - rw (IHt tags tags' [] no_strict no_strict' depth). f_equal.
    eapply All_forallb_eq_forallb; [exact X|]. intros x ih. now apply ih.
  - destruct (under tags tags' (fix_context m) (fix_context m) no_strict no_strict' depth eq_refl)
      as [mine [yours lens]].
    eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw (ht _ _ [] no_strict no_strict' depth) (hb _ _ [] mine yours lens).
  - destruct (under tags tags' (fix_context m) (fix_context m) no_strict no_strict' depth eq_refl)
      as [mine [yours lens]].
    eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw (ht _ _ [] no_strict no_strict' depth) (hb _ _ [] mine yours lens).
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]].
    rw (hd _ _ [] no_strict no_strict' depth) (ht _ _ [] no_strict no_strict' depth). f_equal. f_equal.
    eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. now apply ih.
Qed.

Lemma entry_skeleton_branch_guard Σguard defs_skel fixed tags tags'
    ci p c brs :
  map snd tags = map snd tags' ->
  P.check_elim_case Σguard #|defs_skel| defs_skel fixed tags
    (annotation_skeleton (tCase ci p c brs)) = true ->
  forall k br, nth_error brs k = Some br ->
  P.check_annotated_body #|defs_skel| defs_skel fixed
    (P.tag_branch_context Σguard ci k P.StrictSubterm br.(bcontext) ++ tags')
    (annotation_skeleton br.(bbody)) [] = true.
Proof.
  intros aligned checked k br selected.
  cbn [annotation_skeleton P.check_elim_case] in checked.
  destruct (annotation_skeleton c); try discriminate.
  move/andP: checked => [_ branches].
  have at_branch :
     nth_error (mapi
       (P.check_branch (fun Δ t => P.check_annotated_body #|defs_skel| defs_skel fixed Δ t [])
         Σguard tags ci P.StrictSubterm)
       (map (fun b => {| bcontext := erased_context b.(bcontext);
          bbody := annotation_skeleton b.(bbody) |}) brs)) k =
     Some (P.check_annotated_body #|defs_skel| defs_skel fixed
       (P.tag_branch_context Σguard ci k P.StrictSubterm (erased_context br.(bcontext)) ++ tags)
       (annotation_skeleton br.(bbody)) []).
  { now rw nth_error_mapi nth_error_map selected. }
  have passed := nth_error_forallb at_branch branches.
  eapply eq_trans; [|exact passed].
  apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context.
  rw !map_app aligned. f_equal.
  apply PCUICFixPremGuardNoCumulLemmas.Descent.tag_branch_context_tags.
  now unfold erased_context; rw length_map.
Qed.

Lemma entry_match_from_members Σguard defs fixed expected tags ci p brs :
  ci.(ci_ind) = expected ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed tags t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed tags t []) p.(pindices) = true ->
  P.check_annotated_body #|defs| defs fixed (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true ->
  (forall k br, nth_error brs k = Some br ->
    P.check_annotated_body #|defs| defs fixed (P.tag_branch_context Σguard ci k P.StrictSubterm br.(bcontext) ++ tags)
      br.(bbody) [] = true) ->
  P.check_entry_case #|defs| defs fixed Σguard expected tags (tCase ci p (tRel 0) brs) = true.
Proof.
  intros matches params indices motive branches.
  have passed : forallb id (mapi
    (P.check_branch (fun Δ t => P.check_annotated_body #|defs| defs fixed Δ t [])
      Σguard tags ci P.StrictSubterm) brs) = true.
  { apply forallb_forall. intros checked member.
    apply In_nth_error in member as [k selected].
    rw nth_error_mapi in selected.
    destruct (nth_error brs k) as [br|] eqn:branch; [|discriminate].
    injection selected as <-. exact (branches k br branch). }
  subst expected. cbn [P.check_entry_case].
  now rw eqb_refl params indices motive passed.
Qed.

End EntrySupport.

Module EntryTelescope.

Import TemplateAnnotationDerivation.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef PCUICOnFreeVars PCUICLiftSubst PCUICClosedTyp
  PCUICConversionBoundary PCUICAlphaAdmissible.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateRecursiveWellformed TemplateBidirectional TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import PCUICFixPremGuardNoCumulCorrect.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters BlockCorrespondence ReconstructionInvariants ReconstructionTyping EntrySupport BodyGuard VariableScope ReconstructionScope.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Section Entry.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ) (disabled : use_cumulativity = false)
  (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ).
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf gc Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Context (source_environment : global_env) (ambient : context)
  (defs : mfixpoint) (fixed : nat) (expected : inductive).

Local Abbreviation source_skeleton := (map FixShape.guard_skeleton_def defs).
Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation scope tags := (entry_prefix_scope #|tags| #|defs|).
Local Abbreviation zero_guard tags t := (P.check_annotated_body #|defs| defs 0 tags t [] = true).
Local Abbreviation entry_guard tags count t :=
  (P.check_annotated_definition #|defs| defs fixed Σ.1 expected tags count t = true).

Definition entry_skeleton_shape (tags : P.subterm_context) count body :=
  let check_core tags core :=
    match core with
    | tCase ci _ _ _ => (ci.(ci_ind) == expected) &&
      P.check_elim_case Σ.1 #|defs| (map skeleton_def defs) fixed tags core
    | _ => false
    end in
  match count with
  | 0 => check_core tags (annotation_skeleton body)
  | S remaining =>
    match P.decompose_fix_body #|defs| #|tags| remaining tags (annotation_skeleton body) with
    | Some (new_tags, core) => check_core new_tags core
    | None => false
    end
  end.

Record entry_inputs Γ raw t tags locals tags_skel tags_raw count : Prop := {
  entry_context : Γ = body_context locals;
  entry_guard_context : reconstructed_guard_context ambient defs 0 tags locals;
  entry_skeleton_tags : map snd tags = map snd tags_skel;
  entry_raw_tags : map snd tags_raw = map snd tags;
  entry_no_strict : no_strict_entry_binder tags;
  entry_scope : on_ctx_free_vars (scope tags) Γ;
  entry_fixed_fits : fixed < #|tags| + count;
  entry_shape : entry_skeleton_shape tags_skel count t = true;
  entry_casts : check_entry_casts view source_environment source_skeleton
    fixed tags_raw count raw = true
}.

Definition reconstruction_entry_goal j : Prop :=
  match j with
  | ej_infer Γ raw t T =>
      forall C, Σ ⨾ Γ ⊢ t : C ->
      forall tags locals tags_skel tags_raw count,
      entry_inputs Γ raw t tags locals tags_skel tags_raw count ->
      entry_guard tags count t /\ zero_guard tags T
  | ej_check Γ raw t _ =>
      forall tags locals tags_skel tags_raw count,
      entry_inputs Γ raw t tags locals tags_skel tags_raw count ->
      entry_guard tags count t
  | _ => True
  end.

Lemma entry_skeleton_shape_lambda tags count na sa sb A B t :
  entry_skeleton_shape tags (S count) (tLambda na sa sb A B t) = true ->
  entry_skeleton_shape
    (tags ,, (vass na Sort.type0 (annotation_skeleton A),
      if count is 0 then P.LargeSubterm else P.NotSubterm)) count t = true.
Proof.
  unfold entry_skeleton_shape.
  destruct count; cbn [annotation_skeleton P.decompose_fix_body];
    rw annotation_skeleton_idempotent;
    destruct (on_free_vars _ _ ); discriminate || trivial.
Qed.

Lemma reconstructed_entry_lambda Γ tags locals count name sa sb A B body :
  let tag := match count with 0 => P.LargeSubterm | S _ => P.NotSubterm end in
  no_strict_entry_binder tags ->
  reconstructed_guard_context Γ defs 0 tags locals ->
  on_free_vars (scope tags) A = true ->
  (reconstructed_guard_context Γ defs 0 (tags ,, (vass name sa A, tag))
      (locals ,, vass name sa A) ->
    entry_guard (tags ,, (vass name sa A, tag)) count body /\ zero_guard (tags ,, (vass name sa A, tag)) B) ->
  entry_guard tags (S count) (tLambda name sa sb A B body) /\ zero_guard tags (tProd name sa sb A B).
Proof.
  cbv zeta.
  intros before ctx domain step.
  have domain_guard : zero_guard tags A by now apply annotation_without_recursive_references.
  destruct (step (reconstructed_guard_context_cons Γ defs 0 tags locals
    (vass name sa A) (if count is 0 then P.LargeSubterm else P.NotSubterm)
    ctx domain_guard ltac:(discriminate)))
    as [body_guard codomain_guard].
  have under : forall tag, tag <> P.StrictSubterm ->
    no_strict_entry_binder (tags ,, (vass name sa A, tag)).
  { intros tag ordinary. now apply no_strict_entry_binder_snoc. }
  have before_body : no_strict_entry_binder
    (tags ,, (vass name sa A, if count is 0 then P.LargeSubterm else P.NotSubterm)).
  { apply under. now destruct count. }
  have before_type := under P.NotSubterm ltac:(discriminate).
  have codomain_fixed :
    P.check_annotated_body #|defs| defs fixed (tags ,, (vass name sa A, P.NotSubterm)) B [] = true.
  { rw (annotation_guard_before_branches _ _ _ 0 _ _ _ _ before_type before_body eq_refl).
    exact codomain_guard. }
  have codomain_zero : zero_guard (tags ,, (vass name sa A, P.NotSubterm)) B.
  { rw (annotation_guard_before_branches _ _ _ 0 _ _ _ _ before_type before_body eq_refl).
    exact codomain_guard. }
  split; cbn [P.check_annotated_definition P.check_annotated_body].
  - now rw (annotation_free_vars_of_scope _ _ true domain) codomain_fixed body_guard.
  - now rw domain_guard codomain_zero.
Qed.

Context (entry_case :
  forall Γ ci rawp rawc rawbrs p c brs md id,
    declared_inductive Σ ci.(ci_ind) md id ->
    rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
    let Δ := case_predicate_context ci.(ci_ind) md id p in
    derives (ej_sort (Γ ,,, Δ) rawp.(Ast.preturn) p.(preturn) p.(psort)) ->
    derives (ej_check Γ rawc c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) ->
    derives (ej_branches Γ ci p p.(psort) md id (case_motive Δ p)
      0 id.(ind_ctors) rawbrs brs) ->
    direct_argument_trace (fun r a A => derives (ej_check Γ r a A))
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) [])
      (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
    reconstruction_entry_goal (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
      (case_type Δ p p.(pindices) c))).

Local Ltac non_entry_source :=
  intros actual_type typed tags locals skel raw_tags count inputs;
  destruct inputs as [ctx tags_ok aligned aligned_raw before local_scope fits shape casts];
  cbn [check_entry_casts] in casts; discriminate casts.

Lemma reconstruction_entry_telescope j :
  derives j -> reconstruction_entry_goal j.
Proof.
  intros trace.
  induction trace; cbn [reconstruction_entry_goal] in *; try exact I;
    try solve [non_entry_source].
  - match goal with
    | origin : (_ + _)%type |- _ => destruct origin as [eta|saturated]; [inversion eta|inversion saturated]; subst
    end. all: non_entry_source.
  - match goal with
    | origin : context [@direct_leaf_origin] |- _ => inversion origin; subst
    end. all: non_entry_source.
  - intros actual_type typed tags locals skel raw_tags [|count] inputs;
      destruct inputs as [ctx tags_ok aligned aligned_raw before local_scope fits shape casts];
      [discriminate casts|].
    have next_shape := entry_skeleton_shape_lambda _ _ _ _ _ _ _ _ shape.
    cbn [check_entry_casts] in casts.
    move/andP: casts => [domain_raw casts].
    have lengths := PCUICFixPremGuardNoCumulLemmas.Descent.context_tags_length _ _ aligned_raw.
    have num_defs : #|source_skeleton| = #|defs| by rw length_map.
    rw lengths num_defs in domain_raw.
    have domain_scope : on_free_vars (scope tags) A = true.
    { exact (@reconstructed_sort_scope pc pst cf gc gcc Σ wfΣ _ _ _ disabled
        Γ X A sa #|tags| #|defs| trace1 local_scope domain_raw). }
    destruct (inversion_tLambda typed) as [_ [_ typed_body]].
    eapply (reconstructed_entry_lambda ambient tags locals); try eassumption.
    intros child_ctx.
    set (local := vass na sa A).
    set (tag := if count is 0 then P.LargeSubterm else P.NotSubterm).
    set (child_tags := tags ,, (local, tag)).
    set (child_skel := skel ,, (vass na Sort.type0 (annotation_skeleton A), tag)).
    set (child_raw := (raw_binder na, tag) :: raw_tags).
    apply (IHtrace2 _ typed_body child_tags (locals ,, local) child_skel child_raw count).
    constructor.
    + now rw ctx.
    + exact child_ctx.
    + now cbn; rw aligned.
    + now cbn; rw aligned_raw.
    + apply no_strict_entry_binder_snoc; [now destruct count|exact before].
    + exact (entry_prefix_context_cons Γ #|tags| #|defs| na sa A local_scope domain_scope).
    + change (fixed < S #|tags| + count). lia.
    + exact next_shape.
    + exact casts.
  - intros actual_type typed tags locals skel raw_tags count inputs.
    destruct inputs as [ctx tags_ok aligned aligned_raw before local_scope fits shape casts].
    cbn [check_entry_casts] in casts.
    move/andP: casts => [target_scope casts].
    split.
    + apply (IHtrace2 tags locals skel raw_tags count). now constructor.
    + apply annotation_without_recursive_references.
      have lengths := PCUICFixPremGuardNoCumulLemmas.Descent.context_tags_length _ _ aligned_raw.
      rw lengths length_map in target_scope.
      exact (@reconstructed_sort_scope pc pst cf gc gcc Σ wfΣ _ _ _ disabled
        Γ X A s #|tags| #|defs| trace1 local_scope target_scope).
  - destruct x; non_entry_source.
  - eapply entry_case; eassumption.
  - intros tags locals skel raw_tags count inputs.
    match goal with
    | origin : (_ + _)%type |- _ =>
      destruct origin as [->|[P0 [u lifted]]]
    end.
    + exact (proj1 (IHtrace _ t0 _ _ _ _ _ inputs)).
    + subst. exfalso.
      match goal with
      | [typed : _ ⨾ _ ⊢ up_at P0 u _ : _ |- _] =>
        destruct P0; cbn [up_at] in typed;
        first [pose proof (typing_tUp_cumulative typed)
              |pose proof (typing_tUpA_cumulative typed)]; congruence
      end.
  - destruct co; non_entry_source.
Qed.

End Entry.

End EntryTelescope.

Module StructuralMatch.

Import TemplateAnnotationDerivation.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef PCUICOnFreeVars PCUICLiftSubst PCUICClosedTyp
  PCUICConversionBoundary PCUICEquality PCUICGlobalEnv PCUICAnnotatedTypingBoundary
  PCUICCaseInstantiation.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateRecursiveWellformed TemplateBidirectional TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import PCUICFixPremGuardNoCumulCorrect PCUICFixPremGuardNoCumulLemmas.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters BlockCorrespondence ReconstructionInvariants ReconstructionTyping EntrySupport BodyGuard VariableScope ReconstructionScope EntryTelescope Contexts.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import PCUICRenameTyp.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction PCUICAlphaCase.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.
Section EntryCase.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ) (disabled : use_cumulativity = false)
  (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ).
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf gc Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Context (source_environment : global_env) (ambient : context)
  (defs : mfixpoint) (fixed : nat) (expected : inductive).

Local Abbreviation source_skeleton := (map FixShape.guard_skeleton_def defs).
Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation scope tags := (entry_prefix_scope #|tags| #|defs|).
Local Abbreviation zero_guard tags t := (P.check_annotated_body #|defs| defs 0 tags t [] = true).
Local Abbreviation entry_guard tags count t :=
  (P.check_annotated_definition #|defs| defs fixed Σ.1 expected tags count t = true).


Local Abbreviation cast_check := (check_body_casts view source_skeleton fixed).
Local Abbreviation shape_check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation body_check := (P.check_annotated_body #|defs| defs fixed).
Local Abbreviation context_ok := (fun locals tags => reconstructed_guard_context ambient defs fixed tags locals).

Context (branch_selection : forall ci k, ci.(ci_ind) = expected ->
  P.recursive_branch_selection source_environment ci k = P.recursive_branch_selection Σ.1 ci k).
Context (ordinary_checked : forall Γ raw t T,
  derives (ej_check Γ raw t T) ->
  forall tags locals tags_raw, Γ = body_context locals ->
  context_ok locals tags -> map snd tags_raw = map snd tags ->
  Σ ⨾ Γ ⊢ t : T ->
  shape_check tags (annotation_skeleton t) [] = true ->
  cast_check tags_raw raw = true ->
  body_check tags t [] = true).
Context (ordinary_sorted : forall Γ raw t s,
  derives (ej_sort Γ raw t s) ->
  forall tags locals tags_raw, Γ = body_context locals ->
  context_ok locals tags -> map snd tags_raw = map snd tags ->
  shape_check tags (annotation_skeleton t) [] = true ->
  cast_check tags_raw raw = true ->
  body_check tags t [] = true).

Local Lemma enable_fixed tags locals :
  no_strict_entry_binder tags ->
  fixed <= #|tags| ->
  reconstructed_guard_context ambient defs 0 tags locals ->
  context_ok locals tags.
Proof.
  intros before fits [depth _ types values].
  constructor; try assumption.
  - intros index d found.
    rw (annotation_guard_before_branches _ _ _ 0 _ _ _ _ before before eq_refl).
    exact (types _ _ found).
  - intros index body found.
    rw (annotation_guard_before_branches _ _ _ 0 _ _ _ _ before before eq_refl).
    exact (values _ _ found).
Qed.

Local Lemma entry_branch_trace Γ ci p ps md ind motive offset cds raw brs :
  derives (ej_branches Γ ci p ps md ind motive offset cds raw brs) ->
  forall k br, nth_error brs k = Some br ->
  ∑ r cd,
    ((nth_error raw k = Some r × nth_error cds k = Some cd) ×
      Ast.bcontext r = forget_types br.(bcontext)) ×
    let cbty := case_branch_type ci.(ci_ind) md ind p br motive (offset + k) cd in
    derives (ej_check (Γ ,,, cbty.1) r.(Ast.bbody) br.(bbody) cbty.2).
Proof.
  intros trace.
  induction k as [|k IH] in offset, cds, raw, brs, trace |- *.
  - intros br selected. inversion trace; subst; [discriminate|].
    cbn [nth_error] in selected. injection selected as <-.
    do 2 eexists. split; [split; [split; reflexivity|assumption]|].
    now rw Nat.add_0_r.
  - intros br selected. inversion trace; subst; [discriminate|].
    cbn [nth_error] in selected |- *.
    destruct (IH (S offset) _ _ _ X0 _ selected) as [r [chosen_ctor [located child]]].
    exists r, chosen_ctor. split; [exact located|].
    replace (offset + S k) with (S offset + k) by lia. exact child.
Qed.

Local Lemma checked_entry_args Γ raw values telescope :
  direct_argument_trace (fun r v A => derives (ej_check Γ r v A)) raw values telescope ->
  forall locals tags raw_context,
    Γ = body_context locals ->
    context_ok locals tags ->
    map snd raw_context = map snd tags ->
    forallb (fun v => shape_check tags (annotation_skeleton v) []) values = true ->
    forallb (cast_check raw_context) raw = true ->
    forallb (fun v => body_check tags v []) values = true.
Proof.
  induction 1 as [|na s A r rs v values Ξ trace traces IH|na s A b rs values Ξ traces IH];
    intros locals tags raw_context -> ctx agrees; cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    have typed_v := direct_trace_typing _ wfΣ _ trace.
    rw (ordinary_checked _ _ _ _ trace tags locals raw_context eq_refl ctx agrees typed_v shape casts).
    now apply (IH locals tags raw_context eq_refl ctx agrees).
  - exact (IH locals tags raw_context eq_refl ctx agrees).
Qed.

Lemma reconstructed_entry_case Γ ci rawp rawc rawbrs p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  let Δ := case_predicate_context ci.(ci_ind) md id p in
  derives (ej_sort (Γ ,,, Δ) rawp.(Ast.preturn) p.(preturn) p.(psort)) ->
  derives (ej_check Γ rawc c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) ->
  derives (ej_branches Γ ci p p.(psort) md id (case_motive Δ p)
    0 id.(ind_ctors) rawbrs brs) ->
  direct_argument_trace (fun r a A => derives (ej_check Γ r a A))
    (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
  reconstruction_entry_goal Σ ds source_environment ambient defs fixed expected
    (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
      (case_type Δ p p.(pindices) c)).
Proof.
  cbv zeta.
  intros declared names motive subject branches args C typed tags locals skel raw_context [|count]
    [-> zero_ctx aligned agrees before context_scope enough shape casts]; [|discriminate casts].
  have ctx := enable_fixed tags locals before ltac:(lia) zero_ctx.
  cbn [entry_skeleton_shape annotation_skeleton] in shape.
  move/andP: shape => [same_ind shape]. apply eqb_eq in same_ind.
  have shape' := shape.
  have literal : annotation_skeleton c = tRel 0.
  { cbn [P.check_elim_case] in shape'.
    destruct (annotation_skeleton c); try discriminate.
    move/andP: shape' => [/andP [/andP [/andP [/andP [_ at_zero] _] _] _] _].
    now apply eqb_eq in at_zero as ->. }
  have typed_subject := direct_trace_typing _ wfΣ _ subject.
  have canonical_subject := typed_non_cumulative_skeleton_rel disabled _ _ _ _ typed_subject literal.
  subst c.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      typed_motive & typed_subject' & side & typed_all_branches & result).
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as declared_gen.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  try rename actual_md into md. try rename actual_id into id.
  have canonical := type_Case _ _ _ _ _ _ _ _ _ _ declared typed_motive typed_subject'
    (case_side_conditions_c_of side) (case_branch_typing_c_of typed_all_branches) result.
  destruct typed_all_branches as [_ typed_branches].
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  subst indices ps.
  have pos : map rarg (map skeleton_def defs) = map rarg defs by now rw map_map.
  have full_shape : P.check_elim_case Σ.1 #|map skeleton_def defs|
    (map skeleton_def defs) fixed skel (annotation_skeleton (tCase ci p (tRel 0) brs)) = true
    by now rw length_map.
  cbn [P.check_elim_case annotation_skeleton] in shape.
  move/andP: shape => [/andP [/andP [/andP [_ shape_params] shape_indices] shape_return] _].
  cbn [check_entry_casts Ast.test_predicate] in casts.
  move/andP: casts => [/andP [/andP [/andP [cast_params cast_return] cast_indices] _] cast_branches].
  have shape_args :
    forallb (fun v => shape_check tags (annotation_skeleton v) []) (p.(pparams) ++ p.(pindices)) = true.
  { cbn [pparams pindices] in shape_params, shape_indices.
    rw forallb_app. apply/andP. split.
    - eapply eq_trans; [|exact shape_params].
      rw forallb_map. apply forallb_ext. intro v.
      rw -(PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_signature _ _ _ _ _ pos).
      now apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context.
    - eapply eq_trans; [|exact shape_indices].
      rw forallb_map. apply forallb_ext. intro v.
      rw -(PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_signature _ _ _ _ _ pos).
      now apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context. }
  have cast_args :
    forallb (cast_check raw_context)
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
  { cbn in cast_params. rw forallb_app cast_params. cbn. now destruct rawp.(Ast.pinvert). }
  have args_ok := checked_entry_args _ _ _ _ args locals tags raw_context eq_refl ctx agrees
    shape_args cast_args.
  rw forallb_app in args_ok. move/andP: args_ok => [params_ok indices_ok].
  have pred_ctx := reconstructed_guard_context_predicate wfΣ ambient defs fixed
    locals tags _ p md id ctx declared pred_wf cache params_ok.
  have returned : body_check (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true.
  { rw -app_context_assoc in motive.
    eapply (ordinary_sorted _ _ _ _ motive _ _ (raw_tags rawp.(Ast.pcontext) ++ raw_context));
      try eassumption; [reflexivity| |].
    - now rw !map_app /raw_tags !Descent.tag_context_tags length_map names /forget_types length_map agrees.
    - eapply eq_trans; [|exact shape_return].
      rw -(PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_signature _ _ _ _ _ pos).
      apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_context.
      now rw !map_app !Descent.tag_context_tags /erased_context length_map aligned. }
  split.
  - cbn [P.check_annotated_definition].
    eapply entry_match_from_members; try eassumption.
    intros k br selected.
    destruct (entry_branch_trace _ _ _ _ _ _ _ _ _ _ _ branches k br selected)
      as [r [cd [[[raw_found ctor_found] branch_names] child]]].
    destruct (All2i_nth_error typed_branches ctor_found selected)
      as [branch_cache [_ [typed_body _]]].
    have ctor : declared_constructor Σ (ci.(ci_ind), k) md id cd by
      (unfold declared_constructor; cbn; now split).
    set (branch_tags := P.tag_branch_context Σ.1 ci k P.StrictSubterm br.(bcontext)).
    set (source_tags := P.tag_branch_context source_environment ci k P.StrictSubterm
      (map raw_binder r.(Ast.bcontext))).
    have count : #|branch_tags| = #|br.(bcontext)| by apply Descent.tag_branch_context_length.
    have branch_ctx := reconstructed_guard_context_branch wfΣ ambient defs fixed tags locals ci p br k md id cd
      branch_tags ctx ctor pred_wf branch_cache count params_ok.
    cbn [Nat.add] in child.
    rw case_branch_type_fst (case_branch_context_eq branch_cache) -app_context_assoc in child typed_body.
    eapply (ordinary_checked _ _ _ _ child _ _ (source_tags ++ raw_context)); try eassumption.
    + reflexivity.
    + rw !map_app agrees. f_equal.
      unfold source_tags, branch_tags, P.tag_branch_context.
      rw (branch_selection ci k same_ind) length_map branch_names /forget_types length_map.
      apply Descent.tag_selected_context_tags.
      now rw ?length_map.
    + have ok := entry_skeleton_branch_guard Σ.1 _ fixed _ _ ci p _ _ (eq_sym aligned) full_shape k br selected.
      rw length_map in ok.
      now rw -(PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_signature _ _ _ _ _ pos).
    + have raw_branch :
        nth_error (mapi (fun n raw =>
          cast_check (P.tag_branch_context source_environment ci n P.StrictSubterm
            (map raw_binder raw.(Ast.bcontext)) ++ raw_context) raw.(Ast.bbody)) rawbrs) k =
        Some (cast_check (source_tags ++ raw_context) r.(Ast.bbody)).
      { now rw nth_error_mapi raw_found. }
      exact (nth_error_forallb raw_branch cast_branches).
  - rw (annotation_guard_before_branches _ _ _ fixed _ _ _ _ before before eq_refl).
    eapply (check_inferred_case_type wfΣ); try eassumption; [lia|].
    cbn [P.check_annotated_body P.is_fix_struct].
    destruct tags as [|tag rest]; cbn in enough |- *; [lia|reflexivity].
Qed.
End EntryCase.

End StructuralMatch.

Module InitialContext.

Import TemplateAnnotationDerivation.
Import utils.
Import config BasicAst Universes Reflect.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateRecursiveWellformed TemplateBidirectional TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts.
Import PCUICFixPremGuardNoCumulCorrect.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Import PCUICClosedTyp PCUICOnFreeVars.
Import BlockCorrespondence BodyGuard EntryTelescope EntrySupport VariableScope ReconstructionTyping ReconstructionInvariants TraceConsequences GuardSoundness.

Section Assembly.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance pst.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (assumptions : direct_kernel_assumptions)
  (disabled : use_cumulativity = false).

Local Existing Instance TemplateFixPremGuardNoCumul.prem_guard_checker.
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Local Abbreviation source_environment kn mib :=
  (add_global_decl empty_global_env (kn, InductiveDecl
    (guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton mib))))).

Local Lemma entry_prefix_context_initial Γ Ξ :
  is_closed_context (Γ ,,, Ξ) ->
  on_ctx_free_vars (entry_prefix_scope 0 #|Ξ|) (Γ ,,, Ξ).
Proof.
  intro closed.
  have scope : entry_prefix_scope 0 #|Ξ| ≐1 Nat.leb #|Ξ|.
  { intros i. unfold entry_prefix_scope.
    have below : (i <? 0) = false by apply Nat.ltb_ge; lia.
    now rw below. }
  rw (on_ctx_free_vars_proper_pointwise _ _ scope).
  exact (context_avoids_initial_interval _ _ closed).
Qed.

Lemma initial_entry_inputs Γ defs kn mib prefix i r (d : def sort term) :
  prefix.(P.prefix_nfixed) <= d.(rarg) ->
  B.rarg r = d.(rarg) ->
  derives (ej_check (Γ ,,, fix_context defs) r.(B.dbody)
    d.(dbody) (lift0 #|defs| d.(dtype))) ->
  P.check_one_fix_with_prefix Σ.1 #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true ->
  check_entry_casts view (source_environment kn mib) (map FixShape.guard_skeleton_def defs)
    prefix.(P.prefix_nfixed) [] (S r.(B.rarg)) r.(B.dbody) = true ->
  entry_inputs Σ ds (source_environment kn mib) Γ defs prefix.(P.prefix_nfixed) (mkInd kn i)
    (Γ ,,, fix_context defs) r.(B.dbody) d.(dbody) [] [] [] [] (S d.(rarg)).
Proof.
  intros bound rarg trace shape casted.
  have [values types] := guarded_initial_fix_context Γ defs 0.
  constructor.
  - reflexivity.
  - constructor; [reflexivity|lia|exact types|exact values].
  - reflexivity.
  - reflexivity.
  - intros [|index] declaration; discriminate.
  - rw -fix_context_length. apply entry_prefix_context_initial.
    exact (typing_closed_context (wfΣ := wfΣ) (direct_trace_typing _ wfΣ _ trace)).
  - cbn. lia.
  - exact shape.
  - now rw rarg in casted.
Qed.
End Assembly.

End InitialContext.

(** * Guard correctness *)

Import TemplateAnnotationDerivation.
Import PCUICNormalComparisonInduction.
Import utils.
Import config BasicAst Universes Reflect.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICRecursionSyntax PCUICNamelessDef.
Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateDirectReconstruction TemplateRecursiveWellformed
  TemplateBidirectional TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts.
Import PCUICFixPremGuardNoCumulCorrect.
Import TemplateFixPremGuardNoCumul.
Import ConstructorTypes GuardShape UniformParameters.
Import TemplateStructuralGuard PCUICFixShape.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

Import PCUICClosedTyp PCUICOnFreeVars.
Import BlockCorrespondence BodyGuard EntryTelescope EntrySupport VariableScope ReconstructionTyping ReconstructionInvariants TraceConsequences GuardSoundness.

Import InitialContext StructuralMatch.

Section Assembly.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance pst.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (assumptions : direct_kernel_assumptions)
  (disabled : use_cumulativity = false).

Local Existing Instance TemplateFixPremGuardNoCumul.prem_guard_checker.
Local Abbreviation oracle :=
  (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Local Abbreviation view := (staged_term_guard_view Σ.1.(universes) Σ.2 ds).
Local Abbreviation derives :=
  (@R.annotation_derivation cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Local Abbreviation source_environment kn mib :=
  (add_global_decl empty_global_env (kn, InductiveDecl
    (guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton mib))))).

Lemma premise_entry_annotations_sound : entry_annotations_sound Σ ds.
Proof.
  intros Γ defs kn mib prefix i r d local formed types lookup selected fixed_bound
    rarg_equal body_view trace shape casted.
  have initial := initial_entry_inputs Σ ds wfΣ Γ defs kn mib prefix i r d
    fixed_bound rarg_equal trace shape casted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  have heads := comparison_neutral_injectivity comparison.
  have signature : map rarg (map FixShape.guard_skeleton_def defs) = map rarg defs
    by now rw map_map.
  refine (@reconstruction_entry_telescope cf pc pst P.prem_guard_checker
    PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct Σ ds wfΣ disabled
    (source_environment kn mib) Γ defs prefix.(P.prefix_nfixed) (mkInd kn i)
    _ (ej_check (Γ ,,, fix_context defs) r.(B.dbody) d.(dbody) (lift0 #|defs| d.(dtype)))
    trace [] [] [] [] (S d.(rarg)) initial).
  eapply (@reconstructed_entry_case cf pc pst P.prem_guard_checker
    PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct Σ ds wfΣ disabled
    (source_environment kn mib) Γ defs prefix.(P.prefix_nfixed) (mkInd kn i));
    try eassumption.
  - intros ci k same. eapply (singleton_branch_selection_named Σ assumptions); try eassumption.
    now rw same.
  - exact (@reconstructed_check_guard cf pc pst P.prem_guard_checker
      PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct Σ wfΣ injectivity heads normalization
      (staged_completed_view ds) (staged_direct_signatures ds)
      (direct_instanceb (global_ext_levels Σ) Σ) disabled
      Γ defs (map FixShape.guard_skeleton_def defs) prefix.(P.prefix_nfixed) signature).
  - exact (@reconstructed_sort_guard cf pc pst P.prem_guard_checker
      PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct Σ wfΣ injectivity heads normalization
      (staged_completed_view ds) (staged_direct_signatures ds)
      (direct_instanceb (global_ext_levels Σ) Σ) disabled
      Γ defs (map FixShape.guard_skeleton_def defs) prefix.(P.prefix_nfixed) signature).
Qed.

Theorem template_premguard_sound Γ raw defs :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  derives (ej_mfix Γ (fix_context defs) raw defs) ->
  template_guard_view Σ ds raw = map template_erased_definition defs ->
  check_raw_fix Σ.1.(universes) Σ.2 ds raw = true ->
  wf_fixpoint Σ defs ->
  P.check_fix Σ Γ defs = true.
Proof.
  exact (template_premguard_sound_from_entries Σ ds wfΣ translated assumptions disabled
    premise_entry_annotations_sound Γ raw defs).
Qed.

Corollary reconstruction_guard_sound :
  @TemplateDirectReconstruction.DirectReconstruction.guard_spec cf P.prem_guard_checker Σ (staged_completed_view ds)
    (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ) oracle.
Proof.
  exact (reconstruction_guard_sound_from_entries Σ ds wfΣ translated assumptions disabled
    premise_entry_annotations_sound).
Qed.
End Assembly.
