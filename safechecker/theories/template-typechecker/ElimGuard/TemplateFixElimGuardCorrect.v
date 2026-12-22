(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils MROption.
From MetaRocq.Common Require BasicAst Universes config.
From MetaRocq.PCUIC Require PCUICAst PCUICAnnotationSkeleton PCUICClosed PCUICInduction PCUICAstUtils
  PCUICNamelessDef PCUICTyping PCUICAnnotatedTerm PCUICWeakeningEnvTyp PCUICGuardSpecification
  PCUICConversionBoundary PCUICGlobalEnv PCUICUnivSubst PCUICAlphaAdmissible PCUICTelescopeWf
  PCUICWeakeningEnv PCUICReflect PCUICGuard PCUICSubstCongr PCUICWeakeningTyp PCUICClosedTyp
  PCUICLiftSubst PCUICSigmaCalculus PCUICConversionChain PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary
  PCUICCtxInst PCUICContextSubst PCUICEraseAnnotations PCUICSubstitution PCUICAnnotatedProjection
  PCUICEquality PCUICCases PCUICRenameTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateNestedPositivitySoundness
  TemplateStaged TemplateRecursiveWellformed TemplateGuardSpecification TemplateGuardReadback
  TemplateDirectCheckCompleteness TemplateConversionSimulations PCUICCertifiedNormalComputation
  TemplateConversionSplitMovable TemplateDirectInductive TemplateCaseContextTransport
  PCUICConversionCongruence TemplateConversionSplitNeutrals TemplateConversionBinderNames
  TemplateConversionVerdicts TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuard.
From Stdlib Require ssreflect ssrbool Lia PeanoNat.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivity
  PCUICSyntacticPositivityEliminatorsCorrect PCUICSyntacticPositivityEliminators
  PCUICEliminatorsSpecification.
From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityEliminatorsCorrect
  TemplateSyntacticPositivityEliminators TemplateSyntacticPositivityUniformParameters.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv PCUICNormalComparisonInduction PCUICComputationalNormalSound
  PCUICChainCollapse PCUICAlphaCase PCUICNormalSound PCUICErasureSimulation
  PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC.Typing Require PCUICUnivSubstitutionTyp.
From Equations.Prop Require DepElim.

(** Completeness reads the generated header. Soundness recovers the layout, motive and model views from typed declarations. The two instances follow at the end. *)

(** * Completeness of the Template guard *)
Module Completeness.
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICAnnotationSkeleton PCUICClosed PCUICInduction PCUICAstUtils PCUICNamelessDef.
Import PCUICToTemplate TemplateSyntaxEquality.
Import TemplateConversionFoundations TemplateNestedPositivitySoundness.
Import ssreflect ssrbool.
Import TemplateConversionContexts.

Lemma erased_context_names Γ :
  map BasicAst.decl_name (erased_context Γ) = map BasicAst.decl_name Γ.
Proof. unfold erased_context. now rw map_map. Qed.

Lemma trans_annotation_skeleton t :
  trans (annotation_skeleton t) = trans t.
Proof.
  induction t using term_forall_list_ind;
    try match goal with p : predicate term |- _ => destruct p end;
    try match goal with p : prim_val |- _ => destruct p as [tag []] end;
    try match goal with a : array_model _ |- _ => destruct a end;
    cbn [annotation_skeleton trans trans_prim map_prim erased_context map_def_su
      P.pparams P.pindices P.pcontext P.puinst P.preturn P.bcontext P.bbody BasicAst.decl_name];
    rw ?erased_context_names; cbn in *;
    try match goal with H : _ * (_ * _) |- _ => destruct H as [? [? ?]] end;
    repeat match goal with H : ?x = ?y |- context[?x] => progress rw H end;
    autorewrite with map; try reflexivity;
    repeat (progress (f_equal; solve_all;
      cbn [P.bcontext P.bbody BasicAst.decl_name]; rw ?erased_context_names; autorewrite with map)).
Qed.

Lemma erase_binder_names_mkApps f args :
  TemplateFixElimGuard.erase_binder_names (Ast.mkApps f args) =
  Ast.mkApps (TemplateFixElimGuard.erase_binder_names f)
    (map TemplateFixElimGuard.erase_binder_names args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn [Ast.mkApps TemplateFixElimGuard.erase_binder_names];
    try reflexivity.
  now rw map_app.
Qed.

Lemma trans_nl t :
  trans (nl t) = TemplateFixElimGuard.erase_binder_names (trans t).
Proof.
  induction t using term_forall_list_ind;
    try match goal with p : predicate term |- _ => destruct p end;
    try match goal with p : prim_val |- _ => destruct p as [tag []] end;
    try match goal with a : array_model _ |- _ => destruct a end;
    cbn [nl trans trans_prim map_prim TemplateFixElimGuard.erase_binder_names
      nl_predicate nl_branch P.pparams P.pindices P.pcontext P.puinst P.preturn
      P.bcontext P.bbody BasicAst.decl_name];
    rw ?erase_binder_names_mkApps;
    cbn in *;
    try match goal with H : _ * (_ * _) |- _ => destruct H as [? [? ?]] end;
    repeat match goal with H : ?x = ?y |- context[?x] => progress rw H end;
    autorewrite with map; try reflexivity;
    repeat (progress (f_equal; solve_all;
      cbn [P.bcontext P.bbody BasicAst.decl_name]; autorewrite with map)).
Qed.

(** A selected generated term exposes exactly the block used by the guard. *)
Lemma generated_block_of_term raw ind u target defs :
  TemplateSyntacticPositivityEliminators.gen_elim_term raw ind u target =
    Some (Ast.tFix defs ind.(inductive_ind)) ->
  TemplateFixElimGuard.generate_block raw ind u target = Some defs.
Proof.
  unfold TemplateSyntacticPositivityEliminators.gen_elim_term, TemplateFixElimGuard.generate_block.
  destruct (nth_error _ _); [|discriminate].
  destruct (TemplateSyntacticPositivityEliminators.gen_elim_block _ _ _ _);
    congruence.
Qed.

(** A Template reference that erases the PCUIC reference accepts the same
    closed shape. *)
Lemma template_layout_complete ds Γ defs canonical raw ind u target
    (closed : closedn 0 (tFix (map skeleton_def defs) 0))
    (shape : nl (tFix (map skeleton_def defs) 0) =
      nl (annotation_skeleton (tFix canonical 0)))
    (header : TemplateFixElimGuard.recover_eliminator_header ds (map template_erased_definition defs) =
      Some (raw, ind, u, target))
    (generated : TemplateFixElimGuard.generate_block raw ind u target =
      Some (map template_erased_definition canonical)) :
  TemplateFixElimGuard.check_fix ds Γ (map template_erased_definition defs) = true.
Proof.
  change (closedn 0 (annotation_skeleton (tFix defs 0)) = true) in closed.
  change (nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix canonical 0))) in shape.
  pose proof (nested_trans_closed _ _ closed) as erased_closed.
  rw trans_annotation_skeleton in erased_closed.
  pose proof (f_equal trans shape) as erased_shape.
  rw !trans_nl !trans_annotation_skeleton in erased_shape.
  change (TemplateFixElimGuard.erase_binder_names
    (Ast.tFix (map template_erased_definition defs) 0) =
    TemplateFixElimGuard.erase_binder_names
      (Ast.tFix (map template_erased_definition canonical) 0)) in erased_shape.
  change (Ast.closedn 0 (Ast.tFix (map template_erased_definition defs) 0) = true)
    in erased_closed.
  unfold TemplateFixElimGuard.check_fix.
  rw erased_closed header generated.
  exact (ReflectEq.introP (eqb_template_term_spec _ _) erased_shape).
Qed.
Import ssreflect ssrbool.
Import utils MROption.
Import BasicAst Universes config.
Import PCUICAst PCUICTyping PCUICAnnotationSkeleton PCUICAnnotatedTerm PCUICWeakeningEnvTyp
  PCUICGuardSpecification.
Import PCUICFixElimGuard.
Import PCUICFixElimGuardCorrect.PCUICFixElimGuardRegeneration.
Import PCUICSyntacticPositivityCorrect.
Import PCUICToTemplate.
Import TemplateStaged TemplateRecursiveWellformed TemplateConversionFoundations.
Import TemplateFixElimGuard.
Import TemplateSyntacticPositivityEliminatorsCorrect.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

Module Header.
Module P := PCUICFixElimGuard.
Module T := TemplateFixElimGuard.
Module PG := PCUICAnnotatedTerm.
Module TU := TemplateSyntacticPositivityUniformParameters.
Module PU := PCUICSyntacticPositivityUniformParameters.

Lemma template_structural_domain_trans rarg ty :
  T.get_structural_domain rarg (trans ty) =
  option_map trans (P.get_structural_domain rarg ty).
Proof.
  induction ty in rarg |- *; cbn [trans T.get_structural_domain P.get_structural_domain];
    try reflexivity; try apply IHty; try apply IHty2.
  - destruct rarg; cbn; auto.
  - exact (IHty3 rarg).
  - destruct (trans ty3); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct (map trans args); reflexivity.
  - match goal with p : prim_val |- _ => destruct p as [tag []]; reflexivity end.
Qed.

Lemma skeleton_spine_without_arity_lifts ty :
  Coincide.type_spine_without_arity_lifts (annotation_skeleton ty).
Proof.
  induction ty; cbn [annotation_skeleton Coincide.type_spine_without_arity_lifts];
    try exact I; assumption.
Qed.

Lemma skeleton_telescope_types ty s Γ head r :
  PG.decompose_prod_decls (annotation_skeleton ty) s = (Γ, head, r) ->
  Forall (fun d => Coincide.type_spine_without_arity_lifts (decl_type d)) Γ.
Proof.
  induction ty in s, Γ, head, r |- *;
    cbn [annotation_skeleton PG.decompose_prod_decls]; intro decomp;
    try solve [injection decomp as <- <- <-; constructor];
    try solve [eapply IHty; exact decomp]; try solve [eapply IHty2; exact decomp].
  - destruct (PG.decompose_prod_decls (annotation_skeleton ty2) Sort.type0)
      as [[ctx result] sd] eqn:codom.
    injection decomp as <- <- <-. apply List.Forall_app. split.
    + eapply IHty2; exact codom.
    + constructor; [apply skeleton_spine_without_arity_lifts|constructor].
  - destruct (PG.decompose_prod_decls (annotation_skeleton ty3) s)
      as [[ctx result] sd] eqn:body.
    injection decomp as <- <- <-. apply List.Forall_app. split.
    + eapply IHty3; exact body.
    + constructor; [apply skeleton_spine_without_arity_lifts|constructor].
Qed.

Lemma template_eliminator_sort_skeleton nuniform definition :
  T.recover_eliminator_sort nuniform (template_erased_definition (skeleton_def definition)) =
  P.recover_eliminator_sort nuniform (skeleton_def definition).
Proof.
  unfold T.recover_eliminator_sort, P.recover_eliminator_sort.
  cbn [template_erased_definition skeleton_def map_def_su TemplateBasicAst.dtype dtype dsort].
  pose proof (Coincide.Syntax.trans_decompose_prod_decls
    (annotation_skeleton (dtype definition)) Sort.type0
    (skeleton_spine_without_arity_lifts _)) as decomposition.
  destruct (PG.decompose_prod_decls (annotation_skeleton (dtype definition)) Sort.type0)
    as [[telescope result] target] eqn:spine. cbn in decomposition.
  rw decomposition. cbn.
  unfold trans_local. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev telescope) nuniform) as [motive|] eqn:selected;
    cbn; [|reflexivity].
  have valid : Coincide.type_spine_without_arity_lifts (decl_type motive).
  { apply (List.Forall_forall (fun d => Coincide.type_spine_without_arity_lifts (decl_type d))
      (List.rev telescope)).
    - apply List.Forall_rev. eapply skeleton_telescope_types; exact spine.
    - eapply nth_error_In; eassumption. }
  pose proof (Coincide.Syntax.trans_decompose_prod_decls
    (decl_type motive) (decl_sort motive) valid) as motive_decomposition.
  destruct (PG.decompose_prod_decls (decl_type motive) (decl_sort motive))
    as [[parameters body] body_sort] eqn:motive_spine. cbn in motive_decomposition.
  rw motive_decomposition. cbn.
  pose proof (Coincide.RecursiveArguments.decompose_type_spine_head
    (decl_type motive) (decl_sort motive) valid) as terminal.
  rw motive_spine in terminal.
  destruct body; cbn [trans] in *; try reflexivity; try contradiction.
  - destruct (trans body3); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct (map trans args); reflexivity.
  - match goal with p : prim_val |- _ => destruct p as [tag []]; reflexivity end.
Qed.

#[local] Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.

Lemma template_uniform_prefix_length kn mib raw
    {cf : checker_flags} {gc : GuardChecker} Σ :
  on_inductive (lift_typing typing) Σ kn mib ->
  trans_minductive_body kn mib = Some raw ->
  #|(TU.split_parameter_prefix (TU.count_uniform_parameters kn raw)
      (List.rev raw.(Ast.Env.ind_params))).1| =
  #|(PU.split_parameter_prefix (PU.count_uniform_parameters kn (guard_block_skeleton mib))
      (List.rev (guard_block_skeleton mib).(ind_params))).1|.
Proof.
  intros formed translated.
  rw (Coincide.Declarations.count_uniform_parameters_trans _ _ _ _ formed translated).
  have trans_rev Γ : trans_local (List.rev Γ) = List.rev (trans_local Γ)
    by apply map_rev.
  rw (template_translated_parameters _ _ _ translated) -trans_rev.
  pose proof (Coincide.Syntax.trans_split_parameter_prefix
    (PU.count_uniform_parameters kn mib) (List.rev mib.(ind_params))) as same.
  cbn [guard_block_skeleton ind_params].
  rw count_uniform_parameters_skeleton -recursive_skeleton_context_rev split_parameter_prefix_skeleton.
  destruct (PU.split_parameter_prefix _ _) as [uniform nonuniform].
  rw same. cbn.
  rw trans_local_length. symmetry. apply length_map.
Qed.

(** A staged arities-only entry clears the elimination permissions. *)
Lemma staged_inductive_with_elimination ds raw kn mib first permission :
  staged_declarations_translation ds raw ->
  lookup_global ds kn = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) 0 = Some first ->
  first.(ind_kelim) = Some permission ->
  exists raw_mib,
    staged_completed_lookup raw kn = Some (Ast.Env.InductiveDecl raw_mib) /\
    trans_minductive_body kn mib = Some raw_mib.
Proof.
  intros staged found component kelim.
  pose proof (related := staged_lookup_translation _ _ kn staged).
  rw found in related. unfold staged_completed_lookup.
  destruct (staged_lookup raw kn) as [decl|]; [|contradiction].
  inversion related; subst.
  - match goal with erased : trans_global_decl _ _ = _ |- _ =>
      cbn [trans_global_decl] in erased;
      destruct (trans_minductive_body kn mib) eqn:trans_mib in erased;
      cbn [option_map] in erased; [injection erased as <-|discriminate]
    end.
    eexists. split; [reflexivity|exact trans_mib].
  - cbn [arities_decl ind_bodies] in component.
    rw nth_error_map in component.
    destruct (nth_error _ 0) as [body|]; [|discriminate].
    injection component as <-. discriminate.
Qed.

Section Transfer.
Context (trans_annotation_skeleton :
  forall t, trans (annotation_skeleton t) = trans t).

Lemma template_eliminator_header_trans
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) ds defs mib kn u s :
  wf Σ ->
  staged_declarations_translation Σ.1.(declarations) ds ->
  P.recover_eliminator_header Σ.1 (map skeleton_def defs) = Some (mib, kn, u, s) ->
  exists raw ind d tail domain args,
    T.recover_eliminator_header ds (map template_erased_definition defs) = Some (raw, ind, u, s) /\
    ind.(inductive_mind) = kn /\
    lookup_env Σ.1 kn = Some (InductiveDecl mib) /\
    trans_minductive_body kn mib = Some raw /\
    defs = d :: tail /\
    P.get_structural_domain d.(rarg) d.(dtype) = Some domain /\
    annotation_skeleton domain = tInd ind u args.
Proof.
  intros wfΣ staged header.
  destruct defs as [|d tail]; [discriminate|].
  unfold P.recover_eliminator_header in header.
  cbn [map skeleton_def map_def_su rarg dtype dsort] in header.
  rw structural_domain_skeleton in header.
  destruct (P.get_structural_domain d.(rarg) d.(dtype)) as [domain|] eqn:source;
    cbn [option_map] in header; [|discriminate].
  destruct (annotation_skeleton domain) eqn:head;
    cbn beta iota zeta in header; try discriminate.
  destruct (lookup_env Σ.1 ind.(inductive_mind)) as [[cb|block]|] eqn:lookup;
    try discriminate.
  cbn [guard_block_skeleton ind_bodies] in header.
  rw nth_error_map in header.
  destruct (nth_error block.(ind_bodies) 0) as [first|] eqn:component;
    cbn [option_map guard_inductive_skeleton ind_kelim] in header; [|discriminate].
  destruct first.(ind_kelim) as [permission|] eqn:kelim; [|discriminate].
  cbn beta iota zeta in header.
  match type of header with context [P.recover_eliminator_sort ?n ?d] =>
    destruct (P.recover_eliminator_sort n d) as [target|] eqn:motive
  end; [|discriminate].
  injection header as <- <- <- <-.
  destruct (staged_inductive_with_elimination _ _ _ _ _ _ staged lookup component kelim)
    as (raw & completed & erased).
  have formed : on_inductive (lift_typing typing) (Σ.1, ind_universes block)
      ind.(inductive_mind) block.
  { eapply on_declared_minductive; [exact wfΣ|now apply declared_minductive_from_gen]. }
  exists raw, ind, d, tail, domain, args.
  repeat split; try assumption.
  unfold T.recover_eliminator_header.
  cbn [map template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dtype].
  rw template_structural_domain_trans source.
  cbn [option_map]. rw -(trans_annotation_skeleton domain) head.
  cbn [trans]. rw direct_destInd_mkApps.
  cbn [direct_destInd].
  rw completed (template_uniform_prefix_length _ _ _ _ formed erased).
  have sort_same : forall n, T.recover_eliminator_sort n (template_erased_definition d) =
      T.recover_eliminator_sort n (template_erased_definition (skeleton_def d)).
  { intros n. unfold T.recover_eliminator_sort.
    cbn [template_erased_definition skeleton_def map_def_su TemplateBasicAst.dtype dtype].
    now rw trans_annotation_skeleton. }
  rw sort_same template_eliminator_sort_skeleton motive.
  reflexivity.
Qed.
End Transfer.
End Header.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICConversionBoundary
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICUnivSubst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv.
Import PCUICUnivSubstitutionTyp.
Import PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityEliminatorsCorrect.
Import PCUICToTemplate.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Module PG := PCUICSyntacticPositivityEliminators.
Module TG := TemplateSyntacticPositivityEliminators.
Import TemplateSyntacticPositivityEliminatorsCorrect.

(** Translating a completed block records an elimination permission for every
    component. This excludes the arities-only staged entries from the lookup. *)
Lemma translated_block_completed kn mib raw :
  trans_minductive_body kn mib = Some raw ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies).
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; intro found; try discriminate.
  apply forall_nth_error_All. intros index component selected.
  destruct (sequence_options_spec _ _ translated) as [_ contents].
  specialize (contents index).
  rw nth_error_map selected /= in contents.
  destruct (nth_error bodies index) as [raw_component|]; [|discriminate].
  unfold trans_one_ind_body in contents.
  destruct (ind_kelim component); try discriminate; congruence.
Qed.

(** Compare the reference blocks at the universe instance of the structural argument. *)
Lemma template_generation_at_instance
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) mib raw ind u target canonical
    (wfΣ : wf Σ)
    (normalize : TypingCertificates.DeepNormalizationIn Σ)
    (injective_types : DeepTypeCtorInjStatement Σ) :
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  trans_minductive_body ind.(inductive_mind) mib = Some raw ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  ind.(inductive_ind) < #|mib.(ind_bodies)| ->
  PG.gen_elim_block mib ind.(inductive_mind) u target = Some canonical ->
  TemplateFixElimGuard.generate_block raw ind u target = Some (map template_erased_definition canonical).
Proof.
  intros lookup translated instance selected generated.
  have declared : declared_minductive Σ ind.(inductive_mind) mib :=
    declared_minductive_from_gen lookup.
  have formed : on_inductive (lift_typing typing)
    (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib.
  { eapply on_declared_minductive; eassumption. }
  assert (valid : forall i j ctor, In (i, j, ctor) (PG.constructors mib) ->
    forallb Coincide.method_field_type_spineb ctor.(cstr_args)).
  { intros i j ctor member.
    destruct (constructors_member mib i j ctor member) as [component [component_at ctor_at]].
    assert (found : declared_constructor Σ (mkInd ind.(inductive_mind) i, j) mib component ctor).
    { split; [split|]; assumption. }
    pose proof (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) found) as telescope.
    pose proof (wf_local_subst_instance_decl Σ _ _ _ u wfΣ lookup telescope instance) as local.
    change (wf_local Σ (subst_instance u (mib.(ind_params) ,,, ctor.(cstr_args)))) in local.
    rw /app_context subst_instance_app in local.
    rw -(Coincide.RecursiveArguments.method_field_type_spines_instance ctor.(cstr_args) u).
    exact (Coincide.local_method_field_type_spines wfΣ normalize injective_types _ _ local). }
  assert (generated_term :
    PG.gen_elim_term mib ind u target = Some (tFix canonical ind.(inductive_ind))).
  { unfold PG.gen_elim_term. destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) eqn:body.
    - now rw generated.
    - apply nth_error_None in body. lia. }
  destruct (Coincide.eliminator_coincide_success Σ mib ind u target
    (tFix canonical ind.(inductive_ind)) formed
    (translated_block_completed _ _ _ translated) valid
    (subst_instance_id_mdecl Σ u mib instance) generated_term)
    as [raw' [erased template_generated]].
  rw translated in erased. injection erased as <-.
  apply generated_block_of_term. exact template_generated.
Qed.
Import ssreflect.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton PCUICAlphaAdmissible
  PCUICConversionBoundary PCUICTelescopeWf PCUICGlobalEnv.
Import PCUICEnvironment.

Section TypedDomain.
Context {cf : checker_flags} {gc : GuardChecker}.

(** The structural argument read from a typed declaration still has typing
    evidence after skipping leading products, lets, and explicit lifts. *)
Lemma elim_structural_domain_typed {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ) Γ ty Ty rarg domain :
  typing Σ Γ ty Ty ->
  PCUICFixElimGuard.get_structural_domain rarg ty = Some domain ->
  ∑ Δ A, typing Σ Δ domain A.
Proof.
  induction ty in Γ, Ty, rarg, domain |- *;
    cbn [PCUICFixElimGuard.get_structural_domain]; intros typed found; try discriminate.
  all: try solve [exact (IHty _ _ _ _ (PCUICConversionBoundary.inversion_tUp typed).1 found)].
  all: try solve [
    destruct (PCUICAlphaAdmissible.inversion_tUpA typed)
      as [na [sa [sb [A [B [s [sT [sU [_ [inner _]]]]]]]]]];
    first [eapply IHty; eassumption | eapply IHty2; eassumption]].
  - destruct (PCUICAlphaAdmissible.inversion_tProd typed) as [dom codom].
    destruct rarg; cbn in found.
    + injection found as <-. exists Γ, (tSort sA). exact (unlift_TypUniv dom).
    + exact (IHty2 _ _ _ _ codom found).
  - destruct (PCUICTelescopeWf.inversion_LetIn_body (wfΣ := wfΣ) typed) as [A body].
    exact (IHty3 _ _ _ _ body found).
Qed.

(** Erasure can hide lifts over an inductive application, but its instance
    comes from the same typed inductive node. *)
Lemma elim_typed_domain_instance (Σ : global_env_ext) Γ ty Ty ind u args :
  typing Σ Γ ty Ty ->
  annotation_skeleton ty = tInd ind u args ->
  exists mib component, declared_inductive Σ ind mib component /\
    consistent_instance_ext Σ mib.(ind_universes) u.
Proof.
  induction ty in Ty |- *; intros typed shape; cbn [annotation_skeleton] in shape;
    try discriminate.
  all: try solve [exact (IHty _ (PCUICConversionBoundary.inversion_tUp typed).1 shape)].
  all: try solve [
    destruct (PCUICAlphaAdmissible.inversion_tUpA typed)
      as [na [sa [sb [A [B [s [sT [sU [_ [inner _]]]]]]]]]];
    first [eapply IHty; eassumption | eapply IHty2; eassumption]].
  - injection shape as <- <- _.
    destruct (PCUICAlphaAdmissible.inversion_tInd typed)
      as [mib [component [_ [declared [instance _]]]]].
    now exists mib, component.
Qed.
End TypedDomain.
Import TemplateGuardSpecification TemplateRecursiveWellformed TemplateDirectCheckCompleteness.
Import PCUICWeakeningEnv PCUICReflect PCUICGuard.
Import PCUICNormalComparisonInduction.

Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.

(** PCUIC acceptance implies that Template accepts the erased block. The
    closedness and syntactic comparisons transfer to the erased reference. *)
Theorem template_elim_guard_complete {cf : checker_flags}
    (Σ : global_env_ext) ds Γ defs
    (wfΣ : wf (gc := PCUICFixElimGuard.elim_guard_checker) Σ)
    (staged : staged_declarations_translation Σ.1.(declarations) ds)
    (hInj : @DeepTypeCtorInjStatement cf PCUICFixElimGuard.elim_guard_checker Σ)
    (hNorm : @TypingCertificates.DeepNormalizationIn cf PCUICFixElimGuard.elim_guard_checker Σ) :
  All (on_def_type (lift_typing1 (@typing cf PCUICFixElimGuard.elim_guard_checker Σ)) Γ) defs ->
  PCUICFixElimGuard.check_fix Σ Γ defs = true ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition defs) = true.
Proof.
  intros types accepted.
  unfold PCUICFixElimGuard.check_fix in accepted.
  apply andb_true_iff in accepted as [closed accepted].
  destruct (PCUICFixElimGuard.recover_eliminator_header Σ.1 (map skeleton_def defs))
    as [[[[mib kn] u] target]|] eqn:head; [|discriminate].
  destruct (PG.gen_elim_block mib kn u target) as [canonical|] eqn:generated;
    [|discriminate].
  apply andb_true_iff in accepted as [accepted _].
  apply andb_true_iff in accepted as [accepted _].
  pose proof (ReflectEq.elimP (PCUICReflect.eqb_term_spec _ _) accepted) as shape.
  destruct (Header.template_eliminator_header_trans trans_annotation_skeleton Σ ds defs mib kn u target wfΣ staged head)
    as (raw & ind & d & tail & domain & args & template_header & name & lookup & erased &
      -> & source & domain_shape).
  inversion types; subst.
  match goal with
  | typed : on_def_type _ _ d |- _ =>
      destruct (elim_structural_domain_typed Σ wfΣ _ _ _ _ _ (direct_def_typed typed) source)
        as [Δ [A domain_typed]]
  end.
  destruct (elim_typed_domain_instance Σ Δ domain A ind u args domain_typed domain_shape)
    as [block [component [[declared selected] instance]]].
  pose proof (declared_minductive_to_gen (wfΣ := wfΣ) declared) as found.
  unfold declared_minductive_gen in found.
  rw lookup in found. injection found as <-.
  pose proof (template_generation_at_instance Σ mib raw ind u target canonical
    wfΣ hNorm hInj lookup erased instance (nth_error_Some_length selected) generated)
    as template_generated.
  exact (template_layout_complete ds _ _ canonical _ _ _ _ closed shape template_header template_generated).
Qed.

(** The completeness half of the typed correspondence, including CoFix. *)
Theorem elim_guard_acceptance_complete {cf : checker_flags}
    (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
  wf (gc := PCUICFixElimGuard.elim_guard_checker) Σ ->
  staged_declarations_translation Σ.1.(declarations) ds ->
  @DeepTypeCtorInjStatement cf PCUICFixElimGuard.elim_guard_checker Σ ->
  @TypingCertificates.DeepNormalizationIn cf PCUICFixElimGuard.elim_guard_checker Σ ->
  @DeclarativeComparisonInjectivity cf PCUICFixElimGuard.elim_guard_checker Σ ->
  All_local_env (lift_typing1 (@typing cf PCUICFixElimGuard.elim_guard_checker Σ)) Γ ->
  All (on_def_type (lift_typing1 (@typing cf PCUICFixElimGuard.elim_guard_checker Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (@typing cf PCUICFixElimGuard.elim_guard_checker Σ))
    (fix_context mfix) Γ) mfix ->
  (if is_cofix then wf_cofixpoint Σ mfix else wf_fixpoint Σ mfix) ->
  (if is_cofix then @cofix_guard PCUICFixElimGuard.elim_guard_checker Σ Γ mfix
   else @fix_guard PCUICFixElimGuard.elim_guard_checker Σ Γ mfix) ->
  template_guard (TemplateGuardChecker := TemplateFixElimGuard.elim_guard_checker)
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
    (trans_local Γ) (map template_erased_definition mfix) = true.
Proof.
  intros wfΣ translated injective_types normalize _ _ types _ _ accepted.
  destruct is_cofix.
  - contradiction.
  - exact (template_elim_guard_complete Σ ds Γ mfix wfΣ translated
      injective_types normalize types accepted).
Qed.

End Completeness.

(** * Recovery of the typed layout *)
Module TemplateFixElimGuardLayout.
Import ssreflect ssrbool Lia.
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICNamelessDef PCUICReflect PCUICClosed PCUICInduction
  PCUICAlphaAdmissible PCUICSubstCongr PCUICConversionBoundary.
Import PCUICNormalInjectivity PCUICNormalCertificate.
Import PCUICFixElimGuardCorrect.
Import PCUICFixElimGuardCorrect.PCUICFixElimGuardRegeneration.
Import PCUICSyntacticPositivityCorrect PCUICSyntacticPositivityEliminatorsCorrect.
Import PCUICToTemplate TemplateSyntaxEquality.
Import TemplateStaged TemplateRecursiveWellformed TemplateConversionFoundations.
Import Completeness.
Import DepElim.
Import TemplateConversionSimulations.
Import PCUICComputationalNormalSound.
Import PCUICEnvironment.

Module P := PCUICFixElimGuard.
Module T := TemplateFixElimGuard.
Module G := PCUICSyntacticPositivityEliminators.
Local Existing Instance P.elim_guard_checker.
Local Existing Instance elim_guard_checker_correct.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Reference.
Context {cf : checker_flags} (Σ : global_env_ext) ds
  (wfΣ : wf Σ)
  (staged : staged_declarations_translation Σ.1.(declarations) ds)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Recover the retained inductive head from the structural domain of a typed
    declaration. A binary application cannot be a disguised inductive node. *)
Local Lemma typed_inductive_skeleton Γ t A ind u :
  typing Σ Γ t A -> direct_destInd (trans t) = Some (ind, u) ->
  exists args, annotation_skeleton t = tInd ind u args.
Proof.
  intros typed erased.
  have retained := direct_typed_destInd (pst := syntactic_positivity_stable)
    (gcc := elim_guard_checker_correct) wfΣ hInj hNorm typed erased.
  clear typed erased.
  induction t; cbn [strip_up destInd annotation_skeleton] in *; try discriminate.
  all: first [now apply IHt | now injection retained as <- <-; eexists].
Qed.

(** Template and PCUIC regenerate the same reference block at the recovered
    inductive instance and target sort. The statement exposes only the raw
    layout here, so recovering elimination permissions can precede typing
    the regenerated definitions. *)
Lemma template_acceptance_reference Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  T.check_fix ds (trans_local Γ) (map template_erased_definition defs) = true ->
  exists mib ind u target canonical,
    P.recover_eliminator_header Σ.1 (map skeleton_def defs) =
      Some (mib, ind.(inductive_mind), u, target) /\
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) /\
    consistent_instance_ext Σ mib.(ind_universes) u /\
    (forall component, In component mib.(ind_bodies) -> component.(ind_kelim) <> None) /\
    G.gen_elim_block mib ind.(inductive_mind) u target = Some canonical /\
    Ast.closedn 0 (trans (tFix defs 0)) = true /\
    T.erase_binder_names (trans (tFix defs 0)) =
      T.erase_binder_names (trans (tFix canonical 0)) /\
    (exists first rest domain,
      defs = first :: rest /\
      P.get_structural_domain first.(rarg) first.(dtype) = Some domain /\
      destInd (strip_up domain) = Some (ind, u)).
Proof.
  intros types accepted.
  unfold T.check_fix in accepted.
  apply andb_true_iff in accepted as [closed accepted].
  destruct (T.recover_eliminator_header ds (map template_erased_definition defs))
    as [[[[raw ind] u] target]|] eqn:head; [|discriminate].
  destruct defs as [|d tail]; [discriminate|].
  pose proof head as head'.
  unfold T.recover_eliminator_header in head'.
  cbn [map template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dtype] in head'.
  rw Header.template_structural_domain_trans in head'.
  destruct (P.get_structural_domain d.(rarg) d.(dtype)) as [domain|] eqn:source;
    cbn [option_map] in head'; [|discriminate].
  destruct (direct_destInd (trans domain)) as [[ind' u']|] eqn:spine;
    cbn in head'; [|discriminate].
  destruct (staged_completed_lookup ds ind'.(inductive_mind))
    as [[cb|raw']|] eqn:completed; [discriminate| |discriminate].
  cbn in head'.
  match type of head' with context [T.recover_eliminator_sort ?n ?d] =>
    destruct (T.recover_eliminator_sort n d) as [target'|] eqn:motive
  end; [|discriminate].
  injection head' as <- <- <- <-.
  inversion types; subst.
  match goal with
  | typed : on_def_type _ _ d |- _ =>
      destruct (elim_structural_domain_typed Σ wfΣ _ _ _ _ _ (direct_def_typed typed) source)
        as [Δ [A domain_typed]]
  end.
  destruct (typed_inductive_skeleton _ _ _ _ _ domain_typed spine) as [args domain_shape].
  destruct (elim_typed_domain_instance Σ Δ domain A ind' u' args domain_typed domain_shape)
    as [mib [component [[declared selected] instance]]].
  pose proof (declared_minductive_to_gen (wfΣ := wfΣ) declared) as found.
  change (lookup_env Σ ind'.(inductive_mind) = Some (InductiveDecl mib)) in found.
  destruct (staged_completed_lookup_translation _ _ _ _ staged completed)
    as [decl [lookup erased]].
  change (lookup_env Σ ind'.(inductive_mind) = Some decl) in lookup.
  rw found in lookup. injection lookup as <-.
  cbn [trans_global_decl] in erased.
  destruct (trans_minductive_body _ _) as [erased_mib|] eqn:translated;
    cbn [option_map] in erased; [injection erased as <-|discriminate].
  have formed := on_declared_minductive (positivity_stable := syntactic_positivity_stable)
    (gcc := elim_guard_checker_correct) wfΣ declared.
  have complete := translated_block_completed _ _ _ translated.
  pose proof (nth_error_Some_length selected) as range.
  destruct (Generation.eliminator_body_generation_success_with_lets Σ mib ind' u' target'
    wfΣ declared formed range) as [canonical generated].
  have rawgen := PCUICFixElimGuardEliminators.Regeneration.gen_elim_term_block _ _ _ _ _ generated.
  pose proof (template_generation_at_instance Σ mib erased_mib ind' u' target' canonical
    wfΣ hNorm hInj found translated instance range rawgen) as template_generated.
  rw template_generated in accepted.
  cbn [trans] in accepted.
  have shape := ReflectEq.elimP (eqb_template_term_spec _ _) accepted.
  exists mib, ind', u', target', canonical.
  repeat split; try assumption.
  2: { intros entry member. now destruct (All_In _ _ _ member complete). }
  2: { exists d, tail, domain. repeat split; try assumption.
       exact (direct_typed_destInd (pst := syntactic_positivity_stable)
         (gcc := elim_guard_checker_correct) wfΣ hInj hNorm domain_typed spine). }
  unfold P.recover_eliminator_header.
  cbn [map skeleton_def map_def_su rarg dtype dsort].
  rw structural_domain_skeleton source /= domain_shape found.
  cbn [guard_block_skeleton ind_bodies].
  destruct mib.(ind_bodies) as [|first rest] eqn:members.
  { cbn in range; lia. }
  cbn [List.map nth_error option_map guard_inductive_skeleton ind_kelim].
  have first_complete : first.(ind_kelim) <> None.
  { now inversion complete. }
  destruct first.(ind_kelim) eqn:permission; [|contradiction].
  have sort_same : forall n, T.recover_eliminator_sort n (template_erased_definition d) =
      T.recover_eliminator_sort n (template_erased_definition (skeleton_def d)).
  { intros n. unfold T.recover_eliminator_sort.
    cbn [template_erased_definition skeleton_def map_def_su TemplateBasicAst.dtype dtype].
    now rw trans_annotation_skeleton. }
  rw (Header.template_uniform_prefix_length _ _ _ _ formed translated) sort_same
    Header.template_eliminator_sort_skeleton in motive.
  now rw motive.
Qed.

End Reference.

Module SyntaxReadback.
Import ssrbool PCUICClosed PCUICInduction.

Local Definition placeholder := tSort Sort.type0.

Local Definition skeleton_app (head arg : term) :=
  tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 placeholder placeholder head arg.

Local Definition skeleton_context (names : list aname) : context :=
  map (fun binder => vass binder Sort.type0 placeholder) names.

(** Recover PCUIC's annotation skeleton from flattened Template syntax.
    Inductive and constructor spines become saturated nodes, while other
    spines become a sequence of ordinary applications. *)
Fixpoint recover_skeleton (t : Ast.term) : term :=
  let recover_def (definition : TemplateBasicAst.def Ast.term) : def sort term :=
    {| dname := definition.(TemplateBasicAst.dname);
       dtype := recover_skeleton definition.(TemplateBasicAst.dtype);
       dbody := recover_skeleton definition.(TemplateBasicAst.dbody);
       dsort := Sort.type0;
       rarg := definition.(TemplateBasicAst.rarg) |} in
  match t with
  | Ast.tRel n => tRel n
  | Ast.tVar id => tVar id
  | Ast.tEvar e args => tEvar e (map recover_skeleton args)
  | Ast.tSort s => tSort s
  | Ast.tCast value _ _ => recover_skeleton value
  | Ast.tProd binder domain codomain =>
      tProd binder Sort.type0 Sort.type0
        (recover_skeleton domain) (recover_skeleton codomain)
  | Ast.tLambda binder domain body =>
      tLambda binder Sort.type0 Sort.type0
        (recover_skeleton domain) placeholder (recover_skeleton body)
  | Ast.tLetIn binder value ty body =>
      tLetIn binder Sort.type0 (recover_skeleton value) (recover_skeleton ty)
        (recover_skeleton body) placeholder
  | Ast.tApp (Ast.tInd ind u) args =>
      tInd ind u (map recover_skeleton args)
  | Ast.tApp (Ast.tConstruct ind k u) args =>
      tConstruct ind k u (map recover_skeleton args)
  | Ast.tApp head args =>
      fold_left skeleton_app (map recover_skeleton args) (recover_skeleton head)
  | Ast.tConst kn u => tConst kn u
  | Ast.tInd ind u => tInd ind u []
  | Ast.tConstruct ind k u => tConstruct ind k u []
  | Ast.tCase info pred scrutinee branches =>
      let recovered_pred :=
        {| puinst := pred.(Ast.puinst);
           psort := Sort.type0;
           pparams := map recover_skeleton pred.(Ast.pparams);
           pindices := option_default (map recover_skeleton) pred.(Ast.pinvert) [];
           pcontext := skeleton_context pred.(Ast.pcontext);
           preturn := recover_skeleton pred.(Ast.preturn) |} in
      let recovered_branches := map (fun branch =>
        {| bcontext := skeleton_context branch.(Ast.bcontext);
           bbody := recover_skeleton branch.(Ast.bbody) |}) branches in
      tCase info recovered_pred (recover_skeleton scrutinee) recovered_branches
  | Ast.tProj p value =>
      tProj p Instance.empty [] Sort.type0 (recover_skeleton value)
  | Ast.tFix defs focus => tFix (map recover_def defs) focus
  | Ast.tCoFix defs focus => tCoFix (map recover_def defs) focus
  | Ast.tInt i => tInt i
  | Ast.tFloat f => tFloat f
  | Ast.tString s => tString s
  | Ast.tNat ind value => tNat ind value
  | Ast.tStr n payload expansion => tStr n payload (recover_skeleton expansion)
  | Ast.tArray u values default ty =>
      tPrim (prim_array {| array_universe := u; array_value := map recover_skeleton values;
        array_default := recover_skeleton default; array_type := recover_skeleton ty |})
  end.

(** The Template application head indicates whether the arguments belong to
    a saturated global node. *)
Definition is_global_spine (t : Ast.term) : bool :=
  match t with
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ |
    Ast.tApp (Ast.tInd _ _) _ | Ast.tApp (Ast.tConstruct _ _ _) _ => true
  | _ => false
  end.

Lemma recover_skeleton_mkApp head arg :
  is_global_spine head = false ->
  recover_skeleton (Ast.mkApps head [arg]) =
  skeleton_app (recover_skeleton head) (recover_skeleton arg).
Proof.
  destruct head; try reflexivity; try discriminate.
  destruct head; try discriminate; cbn [Ast.mkApps recover_skeleton];
    now rw map_app fold_left_app.
Qed.

Fixpoint global_application_head (t : term) : bool :=
  match t with
  | tInd _ _ _ | tConstruct _ _ _ _ => true
  | tApp _ _ _ _ _ head _ => global_application_head head
  | tUp _ _ A | tUpA _ _ A => global_application_head A
  | _ => false
  end.

Lemma is_global_spine_mkApp head arg :
  is_global_spine (Ast.mkApps head [arg]) = is_global_spine head.
Proof.
  destruct head; reflexivity.
Qed.

Lemma global_application_head_trans t :
  is_global_spine (trans t) = global_application_head t.
Proof.
  induction t; cbn [trans global_application_head];
    try reflexivity; try assumption; try now rw is_global_spine_mkApp.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

(** Ordinary applications must have a head distinct from the inductive and
    constructor nodes that already contain their arguments. The predicate
    examines just the fields retained by annotation erasure. *)
Fixpoint recoverable_spines (t : term) : bool :=
  let recoverable_def := test_def recoverable_spines recoverable_spines in
  match t with
  | tEvar _ args | tInd _ _ args | tConstruct _ _ _ args =>
      forallb recoverable_spines args
  | tProd _ _ _ A B | tLambda _ _ _ A _ B =>
      recoverable_spines A && recoverable_spines B
  | tLetIn _ _ value A body _ =>
      recoverable_spines value && recoverable_spines A && recoverable_spines body
  | tApp _ _ _ _ _ head arg =>
      negb (global_application_head head) &&
      recoverable_spines head && recoverable_spines arg
  | tCase _ pred scrutinee branches =>
      forallb recoverable_spines pred.(pparams) &&
      forallb recoverable_spines pred.(pindices) &&
      recoverable_spines pred.(preturn) &&
      recoverable_spines scrutinee &&
      forallb (fun branch => recoverable_spines branch.(bbody)) branches
  | tProj _ _ _ _ value | tUp _ _ value | tUpA _ _ value
  | tStr _ _ value => recoverable_spines value
  | tFix defs _ | tCoFix defs _ => forallb recoverable_def defs
  | tPrim p => test_prim recoverable_spines p
  | _ => true
  end.

Local Lemma map_agrees {A B} (f g : A -> B) values :
  All (fun x => f x = g x) values -> map f values = map g values.
Proof. induction 1; cbn; congruence. Qed.

Lemma recover_skeleton_trans t :
  recoverable_spines t ->
  recover_skeleton (trans t) = annotation_skeleton t.
Proof.
  induction t using term_forall_list_ind;
    cbn [recoverable_spines recover_skeleton trans annotation_skeleton];
    try reflexivity; try assumption.
  - intro args_ok. f_equal.
    rw map_map. apply map_agrees. solve_all.
  - move/andP => [domain codomain]. now rw (IHt1 domain) (IHt2 codomain).
  - move/andP => [domain body]. now rw (IHt1 domain) (IHt3 body).
  - move/andP => [/andP [value domain] body]. now rw (IHt1 value) (IHt2 domain) (IHt3 body).
  - move/andP => [/andP [head_kind head] arg].
    have raw_head : is_global_spine (trans t3) = false by
      now rw global_application_head_trans (negbTE head_kind).
    rw (recover_skeleton_mkApp _ _ raw_head).
    now rw (IHt3 head) (IHt4 arg).
  - intro args_ok. destruct args as [|arg args]; [reflexivity|].
    cbn [map Ast.mkApps recover_skeleton trans]. f_equal.
    change (map recover_skeleton (map trans (arg :: args)) =
      map annotation_skeleton (arg :: args)).
    rw map_map. apply map_agrees. solve_all.
  - intro args_ok. destruct args as [|arg args]; [reflexivity|].
    cbn [map Ast.mkApps recover_skeleton trans]. f_equal.
    change (map recover_skeleton (map trans (arg :: args)) =
      map annotation_skeleton (arg :: args)).
    rw map_map. apply map_agrees. solve_all.
  - move/andP => [/andP [/andP [/andP [params indices] return_ok] discr] branch_ok].
    rw IHt //.
    destruct X as [IHparams [IHindices [_ IHreturn]]].
    rw IHreturn //.
    assert (params' : map recover_skeleton (map trans p.(pparams)) = map annotation_skeleton p.(pparams)).
    { rw map_map. apply map_agrees. solve_all. }
    assert (indices' : map recover_skeleton (map trans p.(pindices)) = map annotation_skeleton p.(pindices)).
    { rw map_map. apply map_agrees. solve_all. }
    cbn [Ast.pinvert option_default]. rw params' indices'.
    unfold skeleton_context, erased_context. rw !map_map.
    f_equal. apply map_agrees. solve_all.
  - intro value. now rw IHt.
  - intro defs_ok. f_equal. rw map_map. apply map_agrees. solve_all.
    move/andP: b => [type_ok body_ok].
    unfold map_def_su. now rw (a0 type_ok) (b0 body_ok).
  - intro defs_ok. f_equal. rw map_map. apply map_agrees. solve_all.
    move/andP: b => [type_ok body_ok].
    unfold map_def_su. now rw (a0 type_ok) (b0 body_ok).
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [type_ih [default_ih values_ih]].
    move/andP => [/andP [values_ok default_ok] type_ok].
    change (tPrim (prim_array {| array_universe := u;
      array_type := recover_skeleton (trans ty);
      array_default := recover_skeleton (trans default);
      array_value := map recover_skeleton (map trans values) |}) =
      tPrim (prim_array {| array_universe := u;
        array_type := annotation_skeleton ty;
        array_default := annotation_skeleton default;
        array_value := map annotation_skeleton values |})).
    rw (type_ih type_ok) (default_ih default_ok). f_equal. f_equal. f_equal.
    rw map_map. apply map_agrees. solve_all.
  - intro expansion. now rw (IHt expansion).
Qed.

Lemma global_application_head_nl t :
  global_application_head (nl t) = global_application_head t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Local Lemma forallb_agrees {A} (f g : A -> bool) values :
  All (fun x => f x = g x) values -> forallb f values = forallb g values.
Proof. induction 1; cbn; congruence. Qed.

Lemma recoverable_spines_nl t :
  recoverable_spines (nl t) = recoverable_spines t.
Proof.
  induction t using term_forall_list_ind;
    cbn [nl recoverable_spines nl_predicate nl_branch];
    rw ?global_application_head_nl;
    autorewrite with map; try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now apply forallb_agrees.
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    cbn [nl_predicate nl_branch pparams pindices preturn bbody] in *.
    autorewrite with map.
    rw (forallb_agrees _ _ _ IHparams) (forallb_agrees _ _ _ IHindices) IHreturn IHt.
    f_equal. apply forallb_agrees. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_anon. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_anon. now solve_all.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => recoverable_spines (nl x)) values &&
      recoverable_spines (nl default) && recoverable_spines (nl ty) =
      forallb recoverable_spines values && recoverable_spines default && recoverable_spines ty).
    cbn in IHtype, IHdefault, IHvalues.
    now rw (forallb_agrees _ _ _ IHvalues) IHtype IHdefault.
Qed.

Lemma annotation_skeleton_nl t :
  annotation_skeleton (nl t) = nl (annotation_skeleton t).
Proof.
  have erase_context_nl Γ :
    erased_context (map (map_decl_anon nl) Γ) =
    map (map_decl_anon nl) (erased_context Γ).
  { unfold erased_context. now rw !map_map. }
  induction t using term_forall_list_ind;
    cbn [annotation_skeleton nl];
    try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now (rw !map_map; f_equal; apply map_agrees).
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    unfold nl_predicate. cbn [pparams pindices psort puinst pcontext preturn].
    rw IHt IHreturn erase_context_nl !map_map.
    pose proof (map_agrees _ _ _ IHparams) as params.
    pose proof (map_agrees _ _ _ IHindices) as indices.
    cbn in params, indices. rw params indices.
    f_equal. apply map_agrees. solve_all.
    unfold nl_branch. cbn [bcontext bbody]. now rw erase_context_nl b.
  - rw !map_map. f_equal. apply map_agrees. solve_all.
    unfold map_def_su, map_def_anon. cbn. now rw a b.
  - rw !map_map. f_equal. apply map_agrees. solve_all.
    unfold map_def_su, map_def_anon. cbn. now rw a b.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (tPrim (prim_array {| array_universe := u;
      array_type := annotation_skeleton (nl ty);
      array_default := annotation_skeleton (nl default);
      array_value := map annotation_skeleton (map nl values) |}) =
      tPrim (prim_array {| array_universe := u;
        array_type := nl (annotation_skeleton ty);
        array_default := nl (annotation_skeleton default);
        array_value := map nl (map annotation_skeleton values) |})).
    cbn in IHtype, IHdefault, IHvalues.
    rw IHtype IHdefault !map_map. now rw (map_agrees _ _ _ IHvalues).
Qed.

Local Lemma closed_template_apps depth head args :
  Ast.closedn depth (Ast.mkApps head args) =
  Ast.closedn depth head && forallb (Ast.closedn depth) args.
Proof.
  destruct args as [|arg args]; [cbn; now rw Bool.andb_true_r|].
  destruct head; cbn; try reflexivity.
  now rw forallb_app Bool.andb_assoc.
Qed.

Local Lemma closed_erased_context depth Γ :
  closedn_ctx depth (erased_context Γ) = true.
Proof.
  induction Γ as [|decl Γ ih]; [reflexivity|].
  cbn [erased_context map]. now rw closedn_ctx_cons ih.
Qed.

Local Lemma erased_context_length Γ : #|erased_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma closed_skeleton_trans t depth :
  closedn depth (annotation_skeleton t) = Ast.closedn depth (trans t).
Proof.
  induction t using term_forall_list_ind in depth |- *;
    cbn [annotation_skeleton trans];
    rw ?closed_template_apps;
    cbn [closedn Ast.closedn test_predicate_k Ast.test_predicate test_branch_k Ast.test_branch
      test_def TemplateBasicAst.test_def];
    rw ?closed_erased_context ?erased_context_length;
    autorewrite with map; try reflexivity;
    repeat (progress rw ?Bool.andb_true_r ?Bool.andb_true_l);
    try (now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4);
    try now (apply forallb_agrees; solve_all).
  - cbn [forallb]. now rw Bool.andb_true_r IHt3 IHt4.
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    unfold test_predicate_k, Ast.test_predicate.
    cbn [pparams pindices preturn pcontext Ast.pparams Ast.preturn Ast.pcontext Ast.pinvert option_default].
    autorewrite with map. rw erased_context_length closed_erased_context !Bool.andb_true_r IHreturn IHt.
    have params : forallb (fun x => closedn depth (annotation_skeleton x)) p.(pparams) =
        forallb (fun x => Ast.closedn depth (trans x)) p.(pparams).
    { apply forallb_agrees. now solve_all. }
    have indices : forallb (fun x => closedn depth (annotation_skeleton x)) p.(pindices) =
        forallb (fun x => Ast.closedn depth (trans x)) p.(pindices).
    { apply forallb_agrees. now solve_all. }
    rw params indices -!Bool.andb_assoc.
    rw (andbCA (forallb (fun x => Ast.closedn depth (trans x)) p.(pindices))
      (Ast.closedn (#|p.(pcontext)| + depth) (trans p.(preturn)))).
    do 5 f_equal. apply forallb_agrees. solve_all.
    unfold test_branch_k, Ast.test_branch. cbn [pparams bcontext bbody Ast.bcontext Ast.bbody].
    rw length_map erased_context_length closed_erased_context. exact (b _).
  - apply forallb_agrees. solve_all.
    unfold test_def, TemplateBasicAst.test_def, map_def_su. cbn. now rw a b.
  - apply forallb_agrees. solve_all.
    unfold test_def, TemplateBasicAst.test_def, map_def_su. cbn. now rw a b.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => closedn depth (annotation_skeleton x)) values &&
      closedn depth (annotation_skeleton default) && closedn depth (annotation_skeleton ty) =
      forallb (Ast.closedn depth) (map trans values) &&
      Ast.closedn depth (trans default) && Ast.closedn depth (trans ty)).
    rw IHtype IHdefault forallb_map. f_equal. f_equal.
    apply forallb_agrees. now solve_all.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Local Definition recoverable_judgment (Σ : global_env_ext) (_ : context) (j : judgment) :=
  DeepTypeCtorInjStatement Σ -> TypingCertificates.DeepNormalizationIn Σ -> lift_wfb_term recoverable_spines j.

Local Definition recoverable_typing (Σ : global_env_ext) (_ : context) (t _ : term) :=
  DeepTypeCtorInjStatement Σ -> TypingCertificates.DeepNormalizationIn Σ -> recoverable_spines t.

Local Lemma recoverable_application_head (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalize : TypingCertificates.DeepNormalizationIn Σ) Γ t na sa sb A B :
  typing Σ Γ t (tProd na sa sb A B) ->
  global_application_head t = false.
Proof.
  intro typed. pose proof (immediate := template_product_head_not_saturated wfΣ injectivity normalize typed).
  induction t in Γ, na, sa, sb, A, B, typed, immediate |- *;
    cbn [global_application_head] in *; try reflexivity; try contradiction.
  - destruct (PCUICAlphaAdmissible.inversion_tApp (wfΣ := wfΣ) typed) as [_ [_ [head _]]].
    exact (IHt3 _ _ _ _ _ _ head
      (template_product_head_not_saturated wfΣ injectivity normalize head)).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (n' & sa' & sb' & A' & B' & s & sT & sU & arity & head & _).
    subst t1.
    exact (IHt2 _ _ _ _ _ _ head
      (template_product_head_not_saturated wfΣ injectivity normalize head)).
Qed.

Local Lemma recoverable_ctx_inst (Σ : global_env_ext) Γ args Δ (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) :
  ctx_inst (Prop_conj typing recoverable_typing Σ) Γ args Δ ->
  forallb recoverable_spines args.
Proof.
  intro typed. apply ctx_inst_All in typed. apply All_forallb.
  eapply All_impl; [exact typed|]. intros x [T [_ ih]]. exact (ih hInj hNorm).
Qed.

Local Lemma recoverable_typed_defs (Σ : global_env_ext) Γ Δ defs (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) :
  All (on_def_type (recoverable_judgment Σ) Γ) defs ->
  All (on_def_body (recoverable_judgment Σ) Δ Γ) defs ->
  forallb (test_def recoverable_spines recoverable_spines) defs.
Proof.
  intros types bodies. apply All_forallb.
  eapply All_impl; [exact (All_prod _ _ _ _ types bodies)|].
  intros d [type_ok body_ok].
  unfold recoverable_judgment, on_def_type, on_def_body, lift_wfb_term in type_ok, body_ok.
  specialize (type_ok hInj hNorm). specialize (body_ok hInj hNorm).
  unfold test_def. apply/andP. split.
  - exact type_ok.
  - now move/andP: body_ok => [body_ok _].
Qed.

Local Lemma recoverable_typing_environment :
  env_prop recoverable_typing recoverable_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env; intros; unfold recoverable_typing, recoverable_judgment in *;
    try exact tt; try (intros; reflexivity).
  - destruct X as [term_ok [s [[_ type_ok] _]]].
    intros injective normalize. unfold lift_wfb_term.
    apply/andP. split; [|exact (type_ok injective normalize)].
    destruct j.(j_term); [exact (term_ok.2 injective normalize)|reflexivity].
  - intros injective normalize. cbn [recoverable_spines]. apply/andP; split.
    + exact (H0 injective normalize).
    + exact (H1 injective normalize).
  - intros injective normalize. cbn [recoverable_spines]. apply/andP; split.
    + exact (H0 injective normalize).
    + auto.
  - intros injective normalize.
    pose proof (decl := H0 injective normalize).
    cbn [recoverable_spines]. apply/andP; split; [exact decl|auto].
  - intros injective normalize. cbn [recoverable_spines]. apply/andP; split; [|auto].
    apply/andP. split; [|auto].
    apply Bool.negb_true_iff.
    eapply recoverable_application_head; [exact wfΣ|exact injective|exact normalize|eassumption].
  - intros injective normalize. now eapply recoverable_ctx_inst.
  - intros injective normalize. now eapply recoverable_ctx_inst.
  - intros injective normalize. cbn [recoverable_spines].
    match goal with H : p.(pindices) = indices |- _ => rw H end.
    have arguments_ok : forallb recoverable_spines (p.(pparams) ++ indices)
      by eapply recoverable_ctx_inst; eassumption.
    rw forallb_app in arguments_ok.
    rw arguments_ok /=. clear arguments_ok.
    rw (H3 injective normalize) (H7 injective normalize).
    cbn. apply All_forallb.
    eapply All2i_All_right; [eassumption|].
    intros q source branch [_ [_ [[_ branch_ih] _]]].
    exact (branch_ih injective normalize).
  - auto.
  - intros injective normalize. eapply recoverable_typed_defs; eassumption.
  - intros injective normalize. eapply recoverable_typed_defs; eassumption.
  - intros injective normalize.
    rename X0 into parts.
    destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    depelim parts.
    cbn [recoverable_spines]. change ((forallb recoverable_spines values &&
      recoverable_spines default && recoverable_spines ty) = true).
    rw (hty injective normalize) (hdef injective normalize) !Bool.andb_true_r.
    apply All_forallb. eapply All_impl; [exact hvalue|].
    intros arg ih. exact (ih injective normalize).
  - cbn [recoverable_spines]; auto.
  - cbn [recoverable_spines]; auto.
  - cbn [recoverable_spines]; auto.
  - cbn [recoverable_spines]; auto.
  - cbn [recoverable_spines]; auto.
  - cbn [recoverable_spines]; auto.
Qed.

(** A derivation determines application boundaries in the erased syntax.
    The definition types and bodies suffice for a fixpoint block. *)
Lemma typed_recoverable_spines (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalize : TypingCertificates.DeepNormalizationIn Σ) Γ t T :
  typing Σ Γ t T -> recoverable_spines t.
Proof.
  intro typed. exact ((recoverable_typing_environment Σ wfΣ Γ t T typed).2.2 injectivity normalize).
Qed.

Lemma typed_definitions_recoverable_spines (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalize : TypingCertificates.DeepNormalizationIn Σ) Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  recoverable_spines (tFix defs 0).
Proof.
  intros types bodies. apply All_forallb.
  eapply All_impl; [exact (All_prod _ _ _ _ types bodies)|].
  intros d [type_ok body_ok].
  unfold on_def_type, on_def_body, lift_typing0, lift_sorting in *.
  destruct type_ok as [_ [r [sorted _]]].
  destruct body_ok as [typed _].
  unfold test_def. apply/andP.
  split.
  - exact (typed_recoverable_spines Σ wfΣ injectivity normalize _ _ _ sorted).
  - exact (typed_recoverable_spines Σ wfΣ injectivity normalize _ _ _ typed).
Qed.
End Typing.

End SyntaxReadback.

(** The two typed references recover identical PCUIC skeletons from their
    nameless Template erasures. Use the declaration and body derivations
    directly, before typing the supplied whole fixpoint. *)
Lemma template_typed_layout {cf : checker_flags}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    Γ defs Δ canonical :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) canonical ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context canonical) Δ) canonical ->
  Ast.closedn 0 (trans (tFix defs 0)) = true ->
  T.erase_binder_names (trans (tFix defs 0)) =
    T.erase_binder_names (trans (tFix canonical 0)) ->
  closedn 0 (annotation_skeleton (tFix defs 0)) = true /\
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix canonical 0)).
Proof.
  intros types bodies canonical_types canonical_bodies closed shape.
  split; [now rw SyntaxReadback.closed_skeleton_trans|].
  pose proof (SyntaxReadback.typed_definitions_recoverable_spines
    (pst := syntactic_positivity_stable) (gcc := elim_guard_checker_correct)
    Σ wfΣ hInj hNorm Γ defs types bodies) as admissible.
  pose proof (SyntaxReadback.typed_definitions_recoverable_spines
    (pst := syntactic_positivity_stable) (gcc := elim_guard_checker_correct)
    Σ wfΣ hInj hNorm Δ canonical canonical_types canonical_bodies) as canonical_admissible.
  rw -!trans_nl in shape.
  pose proof (f_equal SyntaxReadback.recover_skeleton shape) as decoded.
  assert (spines : SyntaxReadback.recoverable_spines (nl (tFix defs 0))) by
    now rw SyntaxReadback.recoverable_spines_nl.
  assert (canonical_spines : SyntaxReadback.recoverable_spines (nl (tFix canonical 0))) by
    now rw SyntaxReadback.recoverable_spines_nl.
  rw (SyntaxReadback.recover_skeleton_trans _ spines)
    (SyntaxReadback.recover_skeleton_trans _ canonical_spines)
    !SyntaxReadback.annotation_skeleton_nl in decoded.
  exact decoded.
Qed.
End TemplateFixElimGuardLayout.

(** * Typing the generated reference and checking result sorts *)
Module TemplateFixElimGuardReference.
Import ssreflect ssrbool Lia.
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICAlphaAdmissible
  PCUICWeakeningTyp PCUICClosedTyp PCUICClosed PCUICLiftSubst PCUICSigmaCalculus PCUICInduction
  PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICAnnotatedTerm PCUICAnnotationSkeleton.
Import PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses
  PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedTypingBoundary.
Import PCUICChainCollapse PCUICNormalInjectivity PCUICNormalCertificate PCUICAlphaCase
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICNormalSound.
Import TemplateRecursiveWellformed.
Import PCUICToTemplate.
Import PCUICEliminatorsSpecification PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityEliminatorsCorrect.
Import PCUICSyntacticPositivityUniformParameters.
Import PCUICEnvironment.
Module Gen := PCUICSyntacticPositivityEliminators.

Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Local Existing Instance PCUICFixElimGuard.elim_guard_checker.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_accepts_eliminators.

(** The generated eliminator is closed in its ambient context. Weakening
    therefore adds context without shifting its syntax. *)
Local Lemma closed_reference_typing_in_context {cf : checker_flags}
    (Σ : global_env_ext) Γ t T :
  wf Σ -> wf_local Σ Γ -> typing Σ [] t T -> typing Σ Γ t T.
Proof.
  intros wfΣ local typed.
  pose proof (@weakening _ cf _ _ Σ [] Γ t T wfΣ ltac:(now rw app_context_nil_l) typed) as weakened.
  rw (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) typed))
    (lift_closed _ _ _ (type_closed (wfΣ := wfΣ) typed)) in weakened.
  now rw app_context_nil_l in weakened.
Qed.

(** Type the generated declarations and bodies using eliminator correctness
    and acceptance of the generated block. No typing of the candidate block
    is needed here. *)
Lemma generated_reference_typing {cf : checker_flags}
    (Σ : global_env_ext) Γ kn mib u target defs :
  wf Σ ->
  wf_local Σ Γ ->
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  mib.(ind_bodies) <> [] ->
  mib.(ind_finite) = Finite ->
  forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ target ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) target)
    mib.(ind_bodies) = true ->
  Gen.gen_elim_block mib kn u target = Some defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs.
Proof.
  intros wfΣ local lookup nonempty finite no_eta instance sorted permitted generated.
  have declared : declared_minductive Σ kn mib.
  { now apply declared_minductive_from_gen. }
  set (ind := mkInd kn 0).
  assert (selected : 0 < #|mib.(ind_bodies)|).
  { destruct mib.(ind_bodies); [contradiction|cbn; lia]. }
  have spec := @eliminator_intermediate_specification cf
    PCUICFixElimGuard.elim_guard_checker
    PCUICFixElimGuardCorrect.elim_guard_checker_correct
    PCUICFixElimGuardCorrect.elim_guard_accepts_eliminators.
  destruct (Generation.eliminator_type_generation_success_with_lets Σ mib ind u target
    wfΣ declared (on_declared_minductive wfΣ declared) selected) as [ty ty_generated].
  assert (body_generated : Gen.gen_elim_term mib ind u target = Some (tFix defs 0)).
  { unfold Gen.gen_elim_term, ind. cbn [inductive_ind inductive_mind].
    destruct mib.(ind_bodies); [contradiction|]. cbn. now rewrite generated. }
  pose proof (eliminator_body_checks _ _ _ spec Σ mib ind u target ty (tFix defs 0)
    wfΣ declared finite no_eta instance sorted permitted ty_generated body_generated) as typed.
  destruct (inversion_tFix (closed_reference_typing_in_context Σ Γ _ _ wfΣ local typed))
    as [d [_ [_ [_ [types [bodies _]]]]]].
  exact (types, bodies).
Qed.

(** Compare sort classes, including the distinction between Prop and SProp
    used when a constructor elimination is restricted. *)
Local Lemma sort_family_leq φ s s' :
  leq_sort φ s s' -> Sort.to_family s = Sort.to_family s'.
Proof. destruct s, s'; cbn; intuition. Qed.

Local Lemma sort_family_eq φ s s' :
  eq_sort φ s s' -> Sort.to_family s = Sort.to_family s'.
Proof. destruct s, s'; cbn; intuition. Qed.

Section TypedSorts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** Type changes allowed along a conversion chain preserve the kind of
    universe. Its numeric level can change at an explicit lift. *)

(** The cached case sort is the sort of the case's result type. Compare the
    type assigned to the case with its principal result type. *)

End TypedSorts.

(** Selecting a structural inductive domain gives the same block name
    before and after the kernel smashes let binders. *)
Local Lemma structural_domain_smashed_type ty rarg domain ind u :
  telescope_plain ty ->
  PCUICFixElimGuard.get_structural_domain rarg ty = Some domain ->
  destInd (strip_up domain) = Some (ind, u) ->
  ∑ decl,
    (nth_error (List.rev (smash_context [] (decompose_prod_assum_up [] ty).1)) rarg =
      Some decl) ×
    (destInd (strip_up decl.(decl_type)) = Some (ind, u)).
Proof.
  induction ty in rarg, domain |- *;
    cbn [PCUICFixElimGuard.get_structural_domain telescope_plain]; intros plain selected headed;
    try discriminate selected; try contradiction.
  - exact (IHty _ _ plain selected headed).
  - cbn [decompose_prod_assum_up].
    rw decompose_prod_assum_up_ctx.
    destruct (decompose_prod_assum_up [] ty2) as [Δ terminal] eqn:decomposed.
    destruct rarg as [|rarg].
    + injection selected as <-. exists (vass na sA ty1).
      cbn [fst]. rw smash_context_app_ass List.rev_app_distr.
      split; [reflexivity|exact headed].
    + destruct (IHty2 _ _ plain selected headed) as [decl [at_decl ind_decl]].
      exists decl. split; [|exact ind_decl].
      cbn [fst]. rw smash_context_app_ass List.rev_app_distr.
      exact at_decl.
  - destruct (IHty3 _ _ plain selected headed) as [decl [at_decl ind_decl]].
    cbn [decompose_prod_assum_up]. rw decompose_prod_assum_up_ctx.
    destruct (decompose_prod_assum_up [] ty3) as [Δ terminal] eqn:decomposed.
    change (∑ d,
      (nth_error (List.rev (smash_context [] (Δ ++ [vdef na sB ty1 ty2]))) rarg =
        Some d) × (destInd (strip_up d.(decl_type)) = Some (ind, u))).
    rw smash_context_app_def comparison_smash_subst.
    exists (subst_decl [ty1] rarg decl).
    split; [exact (comparison_rev_subst_context_lookup _ _ _ _ at_decl)|].
    change (destInd (strip_up (subst [ty1] rarg decl.(decl_type))) = Some (ind, u)).
    now apply comparison_strip_up_subst_destInd.
Qed.

(** The kernel's recursive-block restrictions supply the finite and non-eta
    conditions required when typing a generated eliminator. *)
Lemma structural_domain_source_metadata {cf : checker_flags}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) Γ d defs ind u domain mib :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  PCUICFixElimGuard.get_structural_domain d.(rarg) d.(dtype) = Some domain ->
  destInd (strip_up domain) = Some (ind, u) ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  wf_fixpoint Σ (d :: defs) ->
  (mib.(ind_finite) = Finite) ×
  (forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true).
Proof.
  intros typed selected headed found wellformed.
  assert (plain : telescope_plain d.(dtype)) by exact (direct_def_plain wfΣ hInj hNorm typed).
  destruct (@structural_domain_smashed_type _ _ _ _ _ plain selected headed)
    as [decl [at_arg inductive_head]].
  have checked := comparison_check_one_fix_domain at_arg inductive_head.
  destruct (comparison_wf_fixpoint_selected_checks (idx := 0) wellformed eq_refl checked) as [finite no_eta].
  unfold check_recursivity_kind in finite. unfold check_no_projections in no_eta.
  rw found in finite, no_eta. move/andP: finite => [finite _].
  split; [now apply ReflectEq.eqb_eq|exact no_eta].
Qed.

Section TargetUniverse.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Opening the erased telescope still exposes a copy of the original
    well-formed term for each binder domain and for the final type. *)
Local Lemma retained_telescope_universes t s Δ terminal sd :
  wf_universes Σ t ->
  PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t) s = (Δ, terminal, sd) ->
  (forall d, In d Δ -> exists A, annotation_skeleton A = d.(decl_type) /\ wf_universes Σ A) /\
  (exists A, annotation_skeleton A = terminal /\ wf_universes Σ A).
Proof.
  induction t in s, Δ, terminal, sd |- *; intros wfT decomposed;
    cbn [annotation_skeleton PCUICAnnotatedTerm.decompose_prod_decls] in decomposed;
    try solve [
      injection decomposed as <- <- <-;
      split; [intros ? []|eexists; split; [|exact wfT]; reflexivity]].
  - cbn [wf_universes on_universes] in wfT. rtoProp. eapply IHt; eassumption.
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t2) Sort.type0)
      as [[inner term] sort] eqn:body.
    injection decomposed as <- <- <-.
    cbn [wf_universes on_universes] in wfT.
    move/and4P: wfT => [_ _ domain codomain].
    destruct (IHt2 _ _ _ _ codomain body) as [entries last].
    split; [|exact last]. intros d member.
    apply in_app_or in member as [inside|[<-|[]]]; [now apply entries|].
    exists t1. now split.
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t3) s)
      as [[inner term] sort] eqn:body.
    injection decomposed as <- <- <-.
    cbn [wf_universes on_universes] in wfT.
    move/and5P: wfT => [_ _ domain codomain _].
    destruct (IHt3 _ _ _ _ codomain body) as [entries last].
    split; [|exact last]. intros d member.
    apply in_app_or in member as [inside|[<-|[]]]; [now apply entries|].
    exists t2. now split.
  - cbn [wf_universes on_universes] in wfT. rtoProp. eapply IHt2; eassumption.
Qed.

Local Lemma retained_sort_wf t s :
  wf_universes Σ t -> annotation_skeleton t = tSort s -> wf_sort Σ s.
Proof.
  induction t; cbn [annotation_skeleton]; intros valid equality; try discriminate equality.
  - injection equality as <-.
    apply/(wf_sort_reflect Σ). exact valid.
  - cbn [wf_universes on_universes] in valid. rtoProp. eapply IHt; eassumption.
  - cbn [wf_universes on_universes] in valid. rtoProp. eapply IHt2; eassumption.
Qed.

(** The target read from the erased motive is an explicit sort of a typed
    declaration, so the current universe constraints validate it. *)
Lemma eliminator_target_wellformed Γ def n target :
  wf Σ ->
  on_def_type (lift_typing1 (typing Σ)) Γ def ->
  PCUICFixElimGuard.recover_eliminator_sort n (skeleton_def def) = Some target ->
  wf_sort Σ target.
Proof.
  intros wfΣ typed read.
  destruct (andb_prop _ _ (typing_wf_universes wfΣ (direct_def_typed typed))) as [original _].
  unfold PCUICFixElimGuard.recover_eliminator_sort in read.
  cbn [skeleton_def map_def_su dtype dsort] in read.
  destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton def.(dtype)) Sort.type0)
    as [[Δ terminal] sd] eqn:telescope.
  destruct (nth_error (List.rev Δ) n) as [motive|] eqn:selected; cbn in read; [|discriminate].
  destruct (retained_telescope_universes _ _ _ _ _ original telescope) as [entries _].
  assert (member : In motive Δ).
  { apply (proj2 (in_rev _ _)). exact (nth_error_In _ _ selected). }
  destruct (entries _ member) as [A [erased valid]].
  destruct (PCUICAnnotatedTerm.decompose_prod_decls (decl_type motive) (decl_sort motive))
    as [[params result] s] eqn:motives; cbn in read.
  rewrite <- erased in motives.
  destruct (retained_telescope_universes _ _ _ _ _ valid motives) as [_ [last [retained last_valid]]].
  destruct result; try discriminate read.
  injection read as <-. exact (retained_sort_wf _ _ last_valid retained).
Qed.
End TargetUniverse.

(** Recover the target sort's well-formedness directly from the accepted
    header and typings of the candidate declarations. *)
Local Lemma eliminator_header_metadata {cf : checker_flags}
    (Σ : global_env_ext) Γ defs mib kn u target :
  wf Σ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  PCUICFixElimGuard.recover_eliminator_header Σ.1 (map skeleton_def defs) = Some (mib, kn, u, target) ->
  wf_sort Σ target × (mib.(ind_bodies) <> []).
Proof.
  intros wfΣ [|d rest typed _] header; [discriminate header|].
  cbn [map PCUICFixElimGuard.recover_eliminator_header] in header.
  destruct (PCUICFixElimGuard.get_structural_domain (rarg (skeleton_def d)) (dtype (skeleton_def d)))
    as [domain|]; [|discriminate header].
  destruct domain; try discriminate header.
  destruct (lookup_env Σ.1 (inductive_mind ind)) as [[|block]|]; try discriminate header.
  destruct (nth_error (guard_block_skeleton block).(ind_bodies) 0) as [first|] eqn:body; [|discriminate header].
  destruct first.(ind_kelim); [|discriminate header].
  destruct (PCUICFixElimGuard.recover_eliminator_sort
    #|(split_parameter_prefix
       (count_uniform_parameters (inductive_mind ind) (guard_block_skeleton block))
       (List.rev (guard_block_skeleton block).(ind_params))).1| (skeleton_def d))
    as [read|] eqn:read_target; [|discriminate header].
  injection header as <- <- <- <-.
  split; [exact (eliminator_target_wellformed Σ Γ d _ _ wfΣ typed read_target)|].
  intro empty. cbn [guard_block_skeleton ind_bodies] in body.
  rw empty in body. discriminate body.
Qed.

(** Once the terminal matches give elimination permission, the remaining
    premises of reference typing follow from the checker inputs. *)
Lemma generated_reference_typing_of_header {cf : checker_flags}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) Γ defs first rest domain
    mib ind u target canonical :
  defs = first :: rest ->
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  wf_fixpoint Σ defs ->
  PCUICFixElimGuard.recover_eliminator_header Σ.1 (map skeleton_def defs) =
    Some (mib, ind.(inductive_mind), u, target) ->
  PCUICFixElimGuard.get_structural_domain first.(rarg) first.(dtype) = Some domain ->
  destInd (strip_up domain) = Some (ind, u) ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  Gen.gen_elim_block mib ind.(inductive_mind) u target = Some canonical ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) target)
    mib.(ind_bodies) = true ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) canonical ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context canonical) Γ) canonical.
Proof.
  intros -> local types formed header selected headed lookup instance generated permitted.
  destruct (eliminator_header_metadata Σ Γ _ _ _ _ _ wfΣ types header) as [sorted nonempty].
  inversion types; subst.
  match goal with
  | typed : on_def_type _ _ first |- _ =>
      destruct (structural_domain_source_metadata Σ wfΣ hNorm hInj Γ
        first rest ind u domain mib typed selected headed lookup formed) as [finite no_eta]
  end.
  exact (generated_reference_typing Σ Γ _ _ _ _ _ wfΣ local lookup nonempty finite no_eta
    instance sorted permitted generated).
Qed.

(** A motive's type has a fixed terminal sort and a fixed number of
    arguments. Lets and lifts in its type do not consume arguments. *)
Inductive motive_arity (target : sort) : term -> nat -> nat -> Type :=
| motive_arity_sort : motive_arity target (tSort target) 0 0
| motive_arity_product na sa sb A B size n :
    motive_arity target B size n -> motive_arity target (tProd na sa sb A B) (S size) (S n)
| motive_arity_let na sa b A B T size n :
    motive_arity target B size n -> motive_arity target (tLetIn na sa b A B T) (S size) n
| motive_arity_up s s' A size n :
    motive_arity target A size n -> motive_arity target (tUp s s' A) (S size) n.

Local Lemma motive_arity_subst target A size n args offset :
  motive_arity target A size n -> motive_arity target (subst args offset A) size n.
Proof. induction 1 in offset |- *; cbn; now constructor. Qed.

Section MotiveApplications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** In a typed application, the cached product and the function's known
    type are related by a chain. Instantiating their codomains therefore
    gives a valid retyping even when universe annotations differ. *)
Local Lemma retype_motive_application Γ f arg T na sa sb A B :
  typing Σ Γ (mkApp arg f) T ->
  typing Σ Γ f (tProd na sa sb A B) ->
  typing Σ Γ (mkApp arg f) (B{0 := arg.(aa_arg)}).
Proof.
  destruct arg as [ann sort_dom sort_cod dom cod arg].
  cbn [mkApp aa_arg]. intros applied known.
  destruct (inversion_App_parts applied) as [domain [codomain [head value]]].
  pose proof (type_Prod Σ Γ _ _ _ _ _ domain codomain) as product.
  pose proof (typing_unique wfΣ _ _ _ _ head known) as products.
  destruct (chain_product_collapse wfΣ hNorm hInj product products) as [_ result].
  exact (chain_retype wfΣ (result _ value)
    (type_App _ _ _ _ _ _ _ _ _ domain codomain head value)).
Qed.

(** Applying every argument of the motive yields a term at its terminal
    sort. This proof works with the actual application annotations. *)

End MotiveApplications.

Section TerminalSorts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Walk the actual declaration telescope. Generated signatures have no
    definitions in this outer telescope, though copied domains may use lets. *)
Local Lemma sorted_terminal_product Γ t s Δ terminal sd :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  assumption_context Δ ->
  typing Σ Γ t (tSort s) ->
  typing Σ (Γ ,,, Δ) terminal (tSort sd).
Proof.
  induction t in Γ, s, Δ, terminal, sd |- *;
    intros decomp assumptions typed;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls] in decomp;
    try solve [injection decomp as <- <- <-; exact typed].
  - exact (IHt _ _ _ _ _ decomp assumptions (inversion_tUp typed).1).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx term] sort] eqn:body.
    injection decomp as <- <- <-.
    apply PCUICSigmaCalculus.assumption_context_app in assumptions as [ctxAssumptions _].
    rewrite app_context_assoc.
    exact (IHt2 _ _ _ _ _ body ctxAssumptions (inversion_Prod_codom typed)).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx term] sort] eqn:body.
    injection decomp as <- <- <-.
    apply PCUICSigmaCalculus.assumption_context_app in assumptions as [_ definition].
    exfalso. inversion definition.
Qed.

(** The type of a stored match is available when the surrounding definition
    and lambda binders have been opened. Lifts do not change the match node
    selected by the guard. *)
Fixpoint open_eliminator_body (body : term) : context * term :=
  match body with
  | tUp _ _ A => open_eliminator_body A
  | tUpA _ _ f => open_eliminator_body f
  | tLambda na sa _ A _ tail =>
      let '(Δ, terminal) := open_eliminator_body tail in
      (Δ ++ [vass na sa A], terminal)
  | tLetIn na sa b A tail _ =>
      let '(Δ, terminal) := open_eliminator_body tail in
      (Δ ++ [vdef na sa b A], terminal)
  | terminal => ([], terminal)
  end.

Local Lemma open_eliminator_body_typed Γ body T Δ terminal :
  open_eliminator_body body = (Δ, terminal) ->
  typing Σ Γ body T ->
  ∑ terminalType, typing Σ (Γ ,,, Δ) terminal terminalType.
Proof.
  induction body in Γ, T, Δ, terminal |- *;
    intros opened typed; cbn [open_eliminator_body] in opened;
    try solve [injection opened as <- <-; exists T; exact typed].
  - exact (IHbody _ _ _ _ opened (inversion_tUp typed).1).
  - destruct (open_eliminator_body body3) as [inner last] eqn:bodyShape.
    injection opened as <- <-.
    rewrite app_context_assoc.
    exact (IHbody3 _ _ _ _ eq_refl (inversion_tLambda typed).2.2).
  - destruct (open_eliminator_body body3) as [inner last] eqn:bodyShape.
    injection opened as <- <-.
    rewrite app_context_assoc.
    destruct (inversion_LetIn_body (wfΣ := wfΣ) typed) as [bodyType bodyTyping].
    exact (IHbody3 _ _ _ _ eq_refl bodyTyping).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & bodyTyping & _).
    exact (IHbody2 _ _ _ _ opened bodyTyping).
Qed.

End TerminalSorts.

(** Read only the number of assumptions and the final sort of a Template
    motive. Binder names and the domains of the assumptions are irrelevant
    to this readback. *)
Fixpoint read_template_motive (t : Ast.term) : option (nat * sort) :=
  match t with
  | Ast.tSort s => Some (0, s)
  | Ast.tProd _ _ B => option_map (fun '(n, s) => (S n, s)) (read_template_motive B)
  | Ast.tLetIn _ _ _ B => read_template_motive B
  | _ => None
  end.

Local Lemma read_template_motive_correct t n s :
  telescope_plain t ->
  read_template_motive (trans t) = Some (n, s) ->
  ∑ size, motive_arity s t size n.
Proof.
  induction t in n, s |- *; intros plain read;
    cbn [telescope_plain trans read_template_motive] in *; try discriminate read.
  all: try solve [destruct (trans t3); reflexivity || discriminate read].
  all: try solve [destruct (map trans args); discriminate read].
  all: try solve [destruct prim as [? p]; destruct p; discriminate read].
  - injection read as <- <-. exists 0. constructor.
  - destruct (IHt _ _ plain read) as [size motive].
    exists (S size). now constructor.
  - destruct (read_template_motive (trans t2)) as [[arity sort]|] eqn:body; [|discriminate read].
    injection read as <- <-.
    destruct (IHt2 _ _ plain eq_refl) as [size motive].
    exists (S size). now constructor.
  - destruct (IHt3 _ _ plain read) as [size motive].
    exists (S size). now constructor.
  - contradiction.
Qed.

Section ArityConversion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** If two products are chain related, compare their bodies by weakening
    under the first binder and instantiating the weakened chain with rel 0. *)
Local Lemma chain_product_codomains Γ na sa sb A B na' sa' sb' A' B' r r' :
  typing Σ Γ (tProd na sa sb A B) (tSort r) ->
  typing Σ Γ (tProd na' sa' sb' A' B') (tSort r') ->
  Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  Chain Σ (Γ ,, vass na sa A) B B'.
Proof.
  intros left right chain.
  have local := typing_wf_local (inversion_Prod_codom left).
  pose proof (@chain_weakening_0 _ _ _ _ _ _ wfΣ Γ [vass na sa A] _ _ local chain) as extended.
  pose proof (@weakening _ cf _ _ Σ Γ [vass na sa A] _ _ wfΣ local left) as product.
  cbn [length lift] in extended, product.
  destruct (chain_product_collapse wfΣ hNorm hInj product extended) as [_ bodies].
  specialize (bodies (tRel 0) (type_Rel _ _ 0 _ local eq_refl)).
  now rw !normal_lift_subst_rel0 in bodies.
Qed.

(** The codomain of the second product can be sorted in the context of
    the first by transporting through the chain of domain types. *)
Local Lemma moved_product_codomain Γ na sa sb A B na' sa' sb' A' B' r r' :
  typing Σ Γ (tProd na sa sb A B) (tSort r) ->
  typing Σ Γ (tProd na' sa' sb' A' B') (tSort r') ->
  Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  typing Σ (Γ ,, vass na sa A) B' (tSort sb').
Proof.
  intros left right chain.
  destruct (chain_product_collapse wfΣ hNorm hInj left chain) as [domains _].
  have local := typing_wf_local (inversion_Prod_codom left).
  have local' := typing_wf_local (inversion_Prod_codom right).
  exact (normal_swap_typing wfΣ (Θ := []) local domains (inversion_Prod_codom right)).
Qed.

(** A cached arity related to a motive's type has the same number of
    arguments and the same terminal sort family. A stored arity on [tUpA]
    is such an arity, although its domain annotations can differ from the
    type declared in the context. *)
Local Lemma chain_motive_arity size target :
  forall Γ T U n sT sU sortU,
    motive_arity target T size n ->
    PCUICAst.arity_concl U = Some sortU ->
    typing Σ Γ T (tSort sT) ->
    typing Σ Γ U (tSort sU) ->
    Chain Σ Γ T U ->
    (∑ sizeU, motive_arity sortU U sizeU n) ×
    (Sort.to_family target = Sort.to_family sortU).
Proof.
  induction size as [|size IH]; intros Γ T U n sT sU sortU arity observed left right chain.
  - inversion arity; subst T n.
    destruct U; cbn in observed; try discriminate observed.
    + injection observed as <-. split; [exists 0; constructor|].
      apply sort_family_eq with (φ := global_ext_constraints Σ).
      eapply chain_sorts_collapse; [exact wfΣ|exact hNorm|exact hInj| | |exact chain].
      * exact (typing_wf_local left).
      * exact (typing_sort_wf wfΣ left).
    + exfalso. exact (chain_prod_sort_absurd wfΣ hNorm hInj right (chain_sym chain)).
  - inversion arity as [|na sa sb A B size' n' inner
      |na sa value A B cache size' n' inner|s s' A size' n' inner];
      subst T n; try subst size'; clear arity.
    + destruct U; cbn in observed; try discriminate observed.
      * exfalso. exact (chain_prod_sort_absurd wfΣ hNorm hInj left chain).
      * pose proof (chain_product_codomains _ _ _ _ _ _ _ _ _ _ _ _ _ left right chain) as cods.
        pose proof (moved_product_codomain _ _ _ _ _ _ _ _ _ _ _ _ _ left right chain) as moved.
        destruct (IH _ _ _ _ _ _ _ inner observed (inversion_Prod_codom left) moved cods)
          as [[next arity] same].
        split; [exists (S next); now constructor|exact same].
    + pose proof (ComputationalSoundness.let_step_comparison_sound wfΣ left) as zeta.
      pose proof (conv_typing wfΣ _ _ _ _ zeta).2 as sorted.
      eapply IH.
      * exact (motive_arity_subst _ _ _ _ [value] 0 inner).
      * exact observed.
      * exact sorted.
      * exact right.
      * exact (chain_cons (_; conv_Sym _ _ _ _ _ _ zeta) chain).
    + destruct (inversion_tUp left) as [code [ws cmp]].
      eapply IH; [exact inner|exact observed|exact code|exact right|].
      exact (chain_raise (typing_tUp_cumulative left) code ws cmp chain).
Qed.

End ArityConversion.

(** Recognition of a relative head and its argument count. Differences in
    application annotations and explicit lifts are transparent here. *)
Inductive motive_application : term -> nat -> nat -> Type :=
| ma_rel k : motive_application (tRel k) k 0
| ma_app na sa sb A B f arg k n :
    motive_application f k n -> motive_application (tApp na sa sb A B f arg) k (S n)
| ma_up s s' t k n :
    motive_application t k n -> motive_application (tUp s s' t) k n
| ma_upA T s' t k n :
    motive_application t k n -> motive_application (tUpA T s' t) k n.

Local Lemma arity_up_motive target t size n s' :
  motive_arity target t size n -> PCUICAst.arity_concl t = Some target ->
  motive_arity s' (PCUICAst.arity_up t s') size n.
Proof. induction 1; cbn; intro conclusion; try discriminate; constructor; auto. Qed.

Section MotiveApplicationTyping.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

Local Lemma typed_motive_apply_one Γ target size n T f arg Actual :
  motive_arity target T size (S n) ->
  typing Σ Γ f T ->
  typing Σ Γ (mkApp arg f) Actual ->
  ∑ R size', motive_arity target R size' n × typing Σ Γ (mkApp arg f) R.
Proof.
  revert T f arg Actual.
  induction size as [|size IH]; intros T f arg Actual arity head applied; [inversion arity|].
  inversion arity as [|na sa sb A B size' n' inner
      |na sa value A B cache size' n' inner|s s' A size' n' inner];
    subst T; try subst size'; clear arity.
  - subst n'. exists (B{0 := arg.(aa_arg)}), size. split.
    + exact (motive_arity_subst _ _ _ _ [_] 0 inner).
    + exact (retype_motive_application wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ applied head).
  - pose proof (annotated_typing_boundary (wfΣ := wfΣ) head) as [s sorted].
    pose proof (ComputationalSoundness.let_step_comparison_sound wfΣ sorted) as zeta.
    pose proof (chain_retype wfΣ (chain_cons (_; zeta) (chain_nil _ _ _)) head) as next.
    exact (IH _ _ _ _ (motive_arity_subst _ _ _ _ [value] 0 inner) next applied).
  - pose proof (annotated_typing_boundary (wfΣ := wfΣ) head) as [r sorted].
    destruct (inversion_tUp sorted) as [code [ws cmp]].
    eapply IH; [exact inner|eapply type_Lower; [exact (typing_tUp_cumulative sorted)|eassumption..]|exact applied].
Qed.

(** Infer the residual arity of an application of an actual local motive.
    Repeated applications consume its binders, and [tUpA] can only raise
    the terminal sort within the same sort family. *)
Local Lemma typed_motive_application Γ t k n :
  motive_application t k n ->
  forall Actual decl target size rest,
    nth_error Γ k = Some decl ->
    motive_arity target (lift0 (S k) decl.(decl_type)) size (n + rest) ->
    typing Σ Γ t Actual ->
    ∑ R sizeR result,
      motive_arity result R sizeR rest ×
      typing Σ Γ t R ×
      (Sort.to_family target = Sort.to_family result).
Proof.
  intro view.
  induction view; intros Actual decl target size rest selected arity typed.
  - exists (lift0 (S k) decl.(decl_type)), size, target. split; [exact arity|].
    split; [exact (type_Rel _ _ _ _ (typing_wf_local typed) selected)|reflexivity].
  - destruct (inversion_App_parts typed) as [_ [_ [head value]]].
    have arity' : motive_arity target (lift0 (S k) decl.(decl_type)) size (n + S rest).
    { now rw Nat.add_succ_r. }
    destruct (IHview _ _ _ _ _ selected arity' head) as [Fn [sizeFn [result [remaining [headTyping family]]]]].
    assert (applied : typing Σ Γ (mkApp {| aa_name := na; aa_sdom := sa; aa_scod := sb;
        aa_dom := A; aa_cod := B; aa_arg := arg |} f) Actual) by exact typed.
    destruct (typed_motive_apply_one _ _ _ _ _ _ _ _ remaining headTyping applied)
      as [R [sizeR [arityR resultTyping]]].
    exists R, sizeR, result. split; [exact arityR|]. now split.
  - destruct (inversion_tUp typed) as [source [ws le]].
    destruct (IHview _ _ _ _ _ selected arity source) as [R [sizeR [result [arityR [typedR family]]]]].
    pose proof (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [r sorted].
    pose proof (type_Sort _ _ _ (typing_wf_local source) (typing_wf_sort wfΣ source)) as sortTyping.
    pose proof (typing_unique wfΣ _ _ _ _ typedR source) as chain.
    destruct (chain_motive_arity wfΣ hNorm hInj sizeR result _ _ (tSort s) _ _ _ _
      arityR eq_refl sorted sortTyping chain) as [[m final] resultSource].
    inversion final; subst rest.
    exists (tSort s'), 0, s'. split; [constructor|].
    split; [exact (type_Up _ _ _ _ _ (typing_tUp_cumulative typed) source ws le)|].
    exact (eq_trans family (eq_trans resultSource (sort_family_leq _ _ _ le))).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na & sa & sb & A & B & source & sT & sU & -> & head & sorted & final & ws & le & raised).
    destruct (IHview _ _ _ _ _ selected arity head) as [R [sizeR [result [arityR [typedR family]]]]].
    pose proof (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [r sortedR].
    pose proof (typing_unique wfΣ _ _ _ _ typedR head) as chain.
    assert (observed : PCUICAst.arity_concl (tProd na sa sb A B) = Some source) by exact final.
    destruct (chain_motive_arity wfΣ hNorm hInj sizeR result _ _ (tProd na sa sb A B) _ _ _ _
      arityR observed sortedR sorted chain) as [[m arityOriginal] resultSource].
    pose proof (arity_up_motive _ _ _ _ s' arityOriginal observed) as arityRaised.
    exists (PCUICAst.arity_up (tProd na sa sb A B) s'), m, s'.
    split; [exact arityRaised|].
    split.
    + exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative typed)
        head sorted final (typing_tUpA_relevant typed) ws le raised).
    + exact (eq_trans family (eq_trans resultSource (sort_family_leq _ _ _ le))).
Qed.

(** A saturated application of the declared motive has its terminal sort
    family. This recovers the flags used by the guard while allowing all
    explicit universe lifts of that motive. *)
Lemma motive_application_sort_family Γ t k n decl target size actual :
  motive_application t k n ->
  nth_error Γ k = Some decl ->
  motive_arity target (lift0 (S k) decl.(decl_type)) size n ->
  typing Σ Γ t (tSort actual) ->
  Sort.to_family target = Sort.to_family actual.
Proof.
  intros application selected arity typed.
  assert (arity' : motive_arity target (lift0 (S k) decl.(decl_type)) size (n + 0)).
  { now rw Nat.add_0_r. }
  destruct (typed_motive_application _ _ _ _ application _ _ _ _ 0 selected arity' typed)
    as [T [sizeT [result [shape [retyped family]]]]].
  pose proof (annotated_typing_boundary (wfΣ := wfΣ) retyped) as [sT sorted].
  pose proof (type_Sort _ _ _ (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sortedActual.
  pose proof (typing_unique wfΣ _ _ _ _ retyped typed) as chain.
  destruct (chain_motive_arity wfΣ hNorm hInj sizeT result _ _ (tSort actual) _ _ _ _
    shape eq_refl sorted sortedActual chain) as [_ resultActual].
  exact (eq_trans family resultActual).
Qed.

End MotiveApplicationTyping.

(** Compute the head and argument count of a Template motive application.
    Application erasure may flatten an arbitrarily long PCUIC application
    into a single list of arguments. *)
Fixpoint read_template_motive_application (t : Ast.term) : option (nat * nat) :=
  match t with
  | Ast.tRel k => Some (k, 0)
  | Ast.tApp f args =>
      option_map (fun '(k, n) => (k, n + #|args|)) (read_template_motive_application f)
  | _ => None
  end.

Local Lemma read_template_motive_mkApps f args :
  read_template_motive_application (Ast.mkApps f args) =
  option_map (fun '(k, n) => (k, n + #|args|)) (read_template_motive_application f).
Proof.
  destruct args as [|a args].
  - cbn [Ast.mkApps length].
    destruct (read_template_motive_application f) as [[k n]|]; cbn; now rw ?Nat.add_0_r.
  - destruct f; cbn [Ast.mkApps read_template_motive_application]; try reflexivity.
    destruct (read_template_motive_application f) as [[k n]|]; cbn; [|reflexivity].
    now rw length_app Nat.add_assoc.
Qed.

Local Lemma read_template_motive_application_correct t k n :
  read_template_motive_application (trans t) = Some (k, n) ->
  motive_application t k n.
Proof.
  induction t in k, n |- *; intro read; cbn [trans] in read;
    try rewrite read_template_motive_mkApps in read;
    cbn [read_template_motive_application option_map] in read; try discriminate read.
  - injection read as <- <-. constructor.
  - exact (ma_up _ _ _ _ _ (IHt _ _ read)).
  - destruct (read_template_motive_application (trans t3)) as [[head arity]|] eqn:decoded;
      [|discriminate read].
    cbn [option_map length] in read. rewrite Nat.add_1_r in read.
    injection read as <- <-. constructor. exact (IHt3 _ _ eq_refl).
  - destruct prim as [? p]; destruct p; discriminate read.
  - exact (ma_upA _ _ _ _ _ (IHt2 _ _ read)).
Qed.

Module T := TemplateFixElimGuard.

Local Definition retained_decl (d : context_decl) : Ast.term * option Ast.term :=
  (T.erase_binder_names (trans d.(decl_type)),
   option_map (fun v => T.erase_binder_names (trans v)) d.(decl_body)).

(** Both guard views open the declaration telescope before comparing its
    terminal node. The same operation on Template keeps the types and
    whether each binder was a local definition. *)
Fixpoint open_template_telescope (lambdas : bool) (t : Ast.term)
    : list (Ast.term * option Ast.term) * Ast.term :=
  match t with
  | Ast.tProd _ A B =>
      if lambdas then ([], t) else
      let '(Δ, terminal) := open_template_telescope lambdas B in
      (Δ ++ [(A, None)], terminal)
  | Ast.tLambda _ A B =>
      if lambdas then
      let '(Δ, terminal) := open_template_telescope lambdas B in
      (Δ ++ [(A, None)], terminal) else ([], t)
  | Ast.tLetIn _ v A B =>
      let '(Δ, terminal) := open_template_telescope lambdas B in
      (Δ ++ [(A, Some v)], terminal)
  | _ => ([], t)
  end.

Local Lemma open_template_type_trans t s Δ terminal sd :
  telescope_plain t ->
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  open_template_telescope false (T.erase_binder_names (trans t)) =
  (map retained_decl Δ, T.erase_binder_names (trans terminal)).
Proof.
  induction t in s, Δ, terminal, sd |- *; intros plain decomposed;
    cbn [telescope_plain PCUICAnnotatedTerm.decompose_prod_decls] in *; try contradiction;
    try solve [
      injection decomposed as <- <- <-;
      cbn [trans T.erase_binder_names open_template_telescope];
      reflexivity].
  all: try solve [
      injection decomposed as <- <- <-;
      cbn [trans T.erase_binder_names open_template_telescope];
      unfold Ast.mkApps;
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
      reflexivity].
  - exact (IHt _ _ _ _ plain decomposed).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection decomposed as <- <- <-.
    cbn [trans T.erase_binder_names open_template_telescope].
    rw (IHt2 _ _ _ _ plain body) map_app. reflexivity.
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection decomposed as <- <- <-.
    cbn [trans T.erase_binder_names open_template_telescope].
    rw (IHt3 _ _ _ _ plain body) map_app. reflexivity.
  - injection decomposed as <- <- <-. destruct prim as [? p]; destruct p; reflexivity.
Qed.

Local Lemma open_template_body_trans t Δ terminal :
  open_eliminator_body t = (Δ, terminal) ->
  open_template_telescope true (T.erase_binder_names (trans t)) =
  (map retained_decl Δ, T.erase_binder_names (trans terminal)).
Proof.
  induction t in Δ, terminal |- *; intros decomposed;
    cbn [open_eliminator_body] in decomposed;
    try solve [
      injection decomposed as <- <-;
      cbn [trans T.erase_binder_names open_template_telescope];
      reflexivity].
  all: try solve [
      injection decomposed as <- <-;
      cbn [trans T.erase_binder_names open_template_telescope];
      unfold Ast.mkApps;
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
      reflexivity].
  - exact (IHt _ _ decomposed).
  - destruct (open_eliminator_body t3) as [inner term].
    injection decomposed as <- <-.
    cbn [trans T.erase_binder_names open_template_telescope].
    rw (IHt3 _ _ eq_refl) map_app. reflexivity.
  - destruct (open_eliminator_body t3) as [inner term].
    injection decomposed as <- <-.
    cbn [trans T.erase_binder_names open_template_telescope].
    rw (IHt3 _ _ eq_refl) map_app. reflexivity.
  - injection decomposed as <- <-. destruct prim as [? p]; destruct p; reflexivity.
  - exact (IHt2 _ _ decomposed).
Qed.

Local Lemma read_motive_erase t :
  read_template_motive (T.erase_binder_names t) = read_template_motive t.
Proof. induction t; cbn [read_template_motive T.erase_binder_names]; try reflexivity; now rw ?IHt2 ?IHt3. Qed.

Local Lemma read_motive_application_erase t :
  read_template_motive_application (T.erase_binder_names t) = read_template_motive_application t.
Proof.
  induction t; cbn [read_template_motive_application T.erase_binder_names]; auto.
  now rw IHt length_map.
Qed.

Local Lemma read_motive_lift t n k :
  read_template_motive (trans (lift n k t)) = read_template_motive (trans t).
Proof.
  induction t in k |- *; cbn [trans lift read_template_motive]; try reflexivity;
    try solve [now rw ?IHt ?IHt2 ?IHt3].
  - destruct (trans (lift n k t3)), (trans t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [? p]; destruct p; reflexivity.
Qed.

(** The two Template observations suffice to recover the sort family of the
    typed PCUIC motive. This lemma does not need typing of the reference. *)
Local Lemma typed_observed_motive_sort {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) Γ term k n decl target actual :
  read_template_motive_application (trans term) = Some (k, n) ->
  nth_error Γ k = Some decl ->
  read_template_motive (trans decl.(decl_type)) = Some (n, target) ->
  typing Σ Γ term (tSort actual) ->
  Sort.to_family target = Sort.to_family actual.
Proof.
  intros application selected motive typed.
  pose proof (type_Rel _ _ _ _ (typing_wf_local typed) selected) as variable.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) variable) as [s sorted].
  assert (plain : telescope_plain (lift0 (S k) decl.(decl_type))).
  { eapply (direct_telescope_plain_typed wfΣ hInj hNorm _ _ _ _ s).
    - apply telescope_same_refl.
    - exact sorted.
    - constructor.
    - exact (typing_wf_sort wfΣ sorted). }
  pose proof (read_template_motive_application_correct _ _ _ application) as view.
  destruct (read_template_motive_correct (lift0 (S k) decl.(decl_type)) n target plain
    ltac:(now rw read_motive_lift)) as [size arity].
  exact (motive_application_sort_family wfΣ hNorm hInj _ _ _ _ _ _ _ _
    view selected arity typed).
Qed.

(** Facts to read from the erased shape of one generated component. The
    candidate's own annotations supply the types when interpreting them. *)
Record declared_motive_readback (target : sort) (d : BasicAst.def sort term) : Type := {
  dmr_telescope : context;
  dmr_term : term;
  dmr_sort : sort;
  dmr_index : nat;
  dmr_arity : nat;
  dmr_motive : context_decl;
  dmr_open : PCUICAnnotatedTerm.decompose_prod_decls d.(dtype) d.(dsort) =
    (dmr_telescope, dmr_term, dmr_sort);
  dmr_is_app : isApp dmr_term = true;
  dmr_selected : nth_error dmr_telescope dmr_index = Some dmr_motive;
  dmr_application :
    read_template_motive_application (trans dmr_term) = Some (dmr_index, dmr_arity);
  dmr_type :
    read_template_motive (trans dmr_motive.(decl_type)) = Some (dmr_arity, target)
}.

Record case_motive_readback (target : sort) (d : BasicAst.def sort term) : Type := {
  cmr_telescope : context;
  cmr_inductive : case_info;
  cmr_predicate : predicate term;
  cmr_scrutinee : term;
  cmr_branches : list (branch term);
  cmr_index : nat;
  cmr_arity : nat;
  cmr_motive : context_decl;
  cmr_open : open_eliminator_body d.(dbody) =
    (cmr_telescope, tCase cmr_inductive cmr_predicate cmr_scrutinee cmr_branches);
  cmr_selected : nth_error cmr_telescope cmr_index = Some cmr_motive;
  cmr_application :
    read_template_motive_application (trans cmr_predicate.(preturn)) =
    Some (#|cmr_predicate.(pcontext)| + cmr_index, cmr_arity);
  cmr_type :
    read_template_motive (trans cmr_motive.(decl_type)) = Some (cmr_arity, target)
}.

Local Lemma decomposed_result_sort t s Δ terminal sd :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  isApp terminal = true ->
  PCUICFixElimGuard.eliminator_result_sort t s = Some sd.
Proof.
  induction t in s, Δ, terminal, sd |- *;
    intros decomp app; cbn [PCUICAnnotatedTerm.decompose_prod_decls
      PCUICFixElimGuard.eliminator_result_sort] in *;
    try solve [injection decomp as <- <- <-; reflexivity || discriminate app].
  - exact (IHt _ _ _ _ decomp app).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt2 _ _ _ _ body app).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt3 _ _ _ _ body app).
Qed.

Local Lemma opened_match_result_sort t Δ ci p c brs :
  open_eliminator_body t = (Δ, tCase ci p c brs) ->
  PCUICFixElimGuard.match_result_sort t = Some p.(psort).
Proof.
  induction t in Δ |- *; intro opened;
    cbn [open_eliminator_body PCUICFixElimGuard.match_result_sort] in *;
    try solve [injection opened; intros; subst; reflexivity || discriminate opened].
  - now apply (IHt _ opened).
  - destruct (open_eliminator_body t3) as [inner last].
    inversion opened; subst.
    now apply (IHt3 _ eq_refl).
  - destruct (open_eliminator_body t3) as [inner last].
    inversion opened; subst.
    now apply (IHt3 _ eq_refl).
  - now apply (IHt2 _ opened).
Qed.

Section CandidateResults.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** Recover the result sort stored on a candidate declaration from its own
    checked motive application. *)
Local Lemma declared_motive_cached_family Γ target d
    (view : declared_motive_readback target d) :
  assumption_context (dmr_telescope _ _ view) ->
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  Sort.to_family target = Sort.to_family (dmr_sort _ _ view).
Proof.
  destruct view as [Δ terminal sort k n decl opened isApp selected application motive].
  cbn. intros assumptions typed.
  pose proof (sorted_terminal_product Γ _ _ _ _ _ opened assumptions (direct_def_typed typed)) as result.
  eapply (typed_observed_motive_sort wfΣ hNorm hInj (Γ,,, Δ)); try eassumption.
  unfold app_context. now apply nth_error_app_left.
Qed.

(** The terminal match checks elimination in its cached sort. The observed
    application of the declared motive puts that sort in the target family. *)
Local Lemma case_motive_cached_family Γ Ξ target d (view : case_motive_readback target d) :
  on_def_body (lift_typing1 (typing Σ)) Ξ Γ d ->
  (Sort.to_family target = Sort.to_family (cmr_predicate _ _ view).(psort)) ×
  (∑ mib component,
    declared_inductive Σ (cmr_inductive _ _ view).(ci_ind) mib component ×
    is_allowed_ind_elimination component.(ind_kelim) target).
Proof.
  destruct view as [Δ ci p c brs k n decl opened selected application motive].
  cbn. intros [body _].
  destruct (open_eliminator_body_typed wfΣ _ _ _ _ _ opened body) as [result typedCase].
  destruct (inversion_tCase (wfΣ := wfΣ) typedCase)
    as [mib [component [indices [ps [declared [returns [scrut [side [branch_types result_type]]]]]]]]].
  pose proof side as side'.
  destruct side' as [npars predicateWF instance local context allowed relevant inst rec eta index <-].
  assert (slot : nth_error ((Γ,,, Ξ,,, Δ),,, case_predicate_context ci mib component p)
      (#|p.(pcontext)| + k) = Some decl).
  { unfold app_context.
    rw -(case_predicate_context_length (ci := ci) predicateWF).
    rw nth_error_app_ge; [lia|].
    replace (#|case_predicate_context ci mib component p| + k - #|case_predicate_context ci mib component p|)%nat with k by lia.
    now apply nth_error_app_left. }
  pose proof (typed_observed_motive_sort wfΣ hNorm hInj _ _ _ _ _ _ _ application slot motive returns) as family.
  split; [exact family|].
  exists mib, component. split; [exact declared|].
  destruct target, p.(psort), component.(ind_kelim) as [[| |]|]; cbn in family; try discriminate family; exact allowed.
Qed.

(** Once the syntax readbacks have been checked, both flags and the
    elimination permission follow from the candidate's typing alone. *)
Lemma checked_component_result_sorts Γ Ξ target d
    (signature : declared_motive_readback target d)
    (matching : case_motive_readback target d) :
  assumption_context (dmr_telescope _ _ signature) ->
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  on_def_body (lift_typing1 (typing Σ)) Ξ Γ d ->
  (PCUICFixElimGuard.check_result_sorts target d = true) ×
  (∑ mib component,
    declared_inductive Σ (cmr_inductive _ _ matching).(ci_ind) mib component ×
    is_allowed_ind_elimination component.(ind_kelim) target).
Proof.
  intros noLets defined bodied.
  pose proof (declared_motive_cached_family Γ target _ signature noLets defined) as resultFamily.
  destruct (case_motive_cached_family Γ Ξ target _ matching bodied) as [caseFamily permission].
  split; [|exact permission].
  unfold PCUICFixElimGuard.check_result_sorts.
  rewrite (decomposed_result_sort _ _ _ _ _ (dmr_open _ _ signature) (dmr_is_app _ _ signature)).
  rewrite (opened_match_result_sort _ _ _ _ _ _ (cmr_open _ _ matching)).
  destruct target, (dmr_sort _ _ signature), (cmr_predicate _ _ matching).(psort);
    cbn in resultFamily, caseFamily |- *; try discriminate; reflexivity.
Qed.

End CandidateResults.

Local Lemma retained_decl_at Δ Δ' k decl :
  map retained_decl Δ = map retained_decl Δ' ->
  nth_error Δ' k = Some decl ->
  ∑ actual, nth_error Δ k = Some actual × retained_decl actual = retained_decl decl.
Proof.
  intros same found.
  pose proof (f_equal (fun ctx => nth_error ctx k) same) as atSlot.
  rw !nth_error_map found in atSlot.
  destruct (nth_error Δ k) as [actual|]; cbn in atSlot; [|discriminate atSlot].
  exists actual. split; [reflexivity|now injection atSlot].
Qed.

Local Lemma retained_assumptions Δ Δ' :
  map retained_decl Δ = map retained_decl Δ' ->
  assumption_context Δ' -> assumption_context Δ.
Proof.
  intros same assumptions.
  induction assumptions in Δ, same |- *; destruct Δ as [|[actualName [actualValue|] actualType actualSort] Δ];
    cbn [map retained_decl decl_type decl_body option_map vass] in same; try discriminate same;
    [constructor|].
  injection same as _ tail. constructor. now apply IHassumptions.
Qed.

Local Lemma result_spine_plain t s Δ terminal sd :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  telescope_plain terminal -> telescope_plain t.
Proof.
  induction t in s, Δ, terminal, sd |- *; intros decomp plain;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls telescope_plain] in *;
    try solve [injection decomp as <- <- <-; exact plain].
  - exact (IHt _ _ _ _ decomp plain).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt2 _ _ _ _ body plain).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt3 _ _ _ _ body plain).
Qed.

Local Lemma terminal_type_plain t s Δ terminal sd :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  telescope_plain t -> telescope_plain terminal.
Proof.
  induction t in s, Δ, terminal, sd |- *; intros decomp plain;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls telescope_plain] in *;
    try solve [injection decomp as <- <- <-; exact plain].
  - exact (IHt _ _ _ _ decomp plain).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt2 _ _ _ _ body plain).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt3 _ _ _ _ body plain).
Qed.

Local Lemma terminal_not_tUp t s Δ terminal sd :
  PCUICAnnotatedTerm.decompose_prod_decls t s = (Δ, terminal, sd) ->
  match terminal with tUp _ _ _ => False | _ => True end.
Proof.
  induction t in s, Δ, terminal, sd |- *; intros decomp;
    cbn [PCUICAnnotatedTerm.decompose_prod_decls] in decomp;
    try solve [injection decomp as <- <- <-; exact I].
  - exact (IHt _ _ _ _ decomp).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt2 _ _ _ _ body).
  - destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection decomp as <- <- <-. exact (IHt3 _ _ _ _ body).
Qed.

(** The erased signature preserves the selected binder and the saturated
    application at the end of the declared type. *)
Lemma transfer_declared_motive target reference actual
    (expected : declared_motive_readback target reference) :
  T.erase_binder_names (trans actual.(dtype)) =
    T.erase_binder_names (trans reference.(dtype)) ->
  telescope_plain actual.(dtype) ->
  ∑ observed : declared_motive_readback target actual,
    dmr_telescope _ _ observed =
      (PCUICAnnotatedTerm.decompose_prod_decls actual.(dtype) actual.(dsort)).1.1 ×
    (assumption_context (dmr_telescope _ _ expected) -> assumption_context (dmr_telescope _ _ observed)).
Proof.
  destruct expected as [Δ' terminal' sd' k n decl' opened' isApp' selected' applic' motive'].
  cbn. intros same plain.
  assert (plain' : telescope_plain reference.(dtype)).
  { eapply result_spine_plain; [exact opened'|].
    destruct terminal'; cbn in isApp'; try discriminate isApp'; exact I. }
  destruct (PCUICAnnotatedTerm.decompose_prod_decls actual.(dtype) actual.(dsort))
    as [[Δ terminal] sd] eqn:opened.
  pose proof (open_template_type_trans _ _ _ _ _ plain opened) as observed.
  rw same (open_template_type_trans _ _ _ _ _ plain' opened') in observed.
  injection observed as contexts terminalEq.
  assert (application : read_template_motive_application (trans terminal) = Some (k, n)).
  { now rw -(read_motive_application_erase (trans terminal)) -terminalEq read_motive_application_erase. }
  pose proof (read_template_motive_application_correct _ _ _ applic') as sourceApp.
  assert (positive : 0 < n).
  { destruct sourceApp; cbn in isApp'; try discriminate isApp'. lia. }
  assert (isApp : isApp terminal = true).
  { pose proof (read_template_motive_application_correct _ _ _ application) as view.
    have core := terminal_not_tUp _ _ _ _ _ opened.
    have typedCore := terminal_type_plain _ _ _ _ _ opened plain.
    destruct view; cbn in *; try contradiction; [lia|reflexivity]. }
  destruct (retained_decl_at _ _ _ _ (eq_sym contexts) selected') as [decl [selected sameDecl]].
  assert (motive : read_template_motive (trans decl.(decl_type)) = Some (n, target)).
  { pose proof (f_equal fst sameDecl) as domain.
    cbn [retained_decl fst] in domain.
    now rw -(read_motive_erase (trans (decl_type decl))) domain read_motive_erase. }
  exists {| dmr_telescope := Δ; dmr_term := terminal; dmr_sort := sd;
           dmr_index := k; dmr_arity := n; dmr_motive := decl;
           dmr_open := opened; dmr_is_app := isApp; dmr_selected := selected;
           dmr_application := application; dmr_type := motive |}.
  cbn. split; [reflexivity|]. exact (retained_assumptions _ _ (eq_sym contexts)).
Qed.

Local Lemma opened_case_of_erased_case t Δ terminal ci p c brs :
  open_eliminator_body t = (Δ, terminal) ->
  T.erase_binder_names (trans terminal) = T.erase_binder_names (trans (tCase ci p c brs)) ->
  ∑ p' c' brs', terminal = tCase ci p' c' brs'.
Proof.
  induction t in Δ, terminal |- *; intros opened same;
    cbn [open_eliminator_body] in opened;
    try solve [
      injection opened as <- <-;
      cbn [trans T.erase_binder_names] in same;
      discriminate same].
  all: try solve [
      injection opened as <- <-;
      cbn [trans T.erase_binder_names] in same;
      unfold Ast.mkApps in same;
      repeat match type of same with context [match ?x with _ => _ end] => destruct x end;
      discriminate same].
  - exact (IHt _ _ opened same).
  - destruct (open_eliminator_body t3) as [inner last].
    injection opened as <- <-. exact (IHt3 _ _ eq_refl same).
  - destruct (open_eliminator_body t3) as [inner last].
    injection opened as <- <-. exact (IHt3 _ _ eq_refl same).
  - injection opened as <- <-.
    injection same as <- _ _ _.
    eexists _, _, _. reflexivity.
  - injection opened as <- <-. destruct prim as [? x]; destruct x; discriminate same.
  - exact (IHt2 _ _ opened same).
Qed.

(** Erasure retains the case's inductive, the length of its predicate
    context and the application of the selected motive. *)
Lemma transfer_case_motive target reference actual
    (expected : case_motive_readback target reference) :
  T.erase_binder_names (trans actual.(dbody)) =
    T.erase_binder_names (trans reference.(dbody)) ->
  ∑ observed : case_motive_readback target actual,
    cmr_inductive _ _ observed = cmr_inductive _ _ expected.
Proof.
  destruct expected as [Δ' ci p' c' brs' k n decl' opened' selected' applic' motive'].
  cbn. intros same.
  destruct (open_eliminator_body actual.(dbody)) as [Δ terminal] eqn:opened.
  pose proof (open_template_body_trans _ _ _ opened) as observed.
  rw same (open_template_body_trans _ _ _ opened') in observed.
  injection observed as contexts terminalEq.
  destruct (opened_case_of_erased_case _ _ _ _ _ _ _ opened (eq_sym terminalEq))
    as [p [c [brs ->]]].
  assert (returnEq : T.erase_binder_names (trans p.(preturn)) =
    T.erase_binder_names (trans p'.(preturn))).
  { exact (f_equal (fun t => match t with Ast.tCase _ q _ _ => q.(Ast.preturn) | _ => Ast.tRel 0 end)
      (eq_sym terminalEq)). }
  assert (contextLength : #|p.(pcontext)| = #|p'.(pcontext)|).
  { pose proof (f_equal (fun t => match t with Ast.tCase _ q _ _ => #|q.(Ast.pcontext)| | _ => 0 end)
      (eq_sym terminalEq)) as lengthEq.
    cbn [trans T.erase_binder_names Ast.pcontext] in lengthEq.
    now rw !length_map in lengthEq. }
  assert (application : read_template_motive_application (trans p.(preturn)) = Some (#|p.(pcontext)| + k, n)).
  { now rw -(read_motive_application_erase (trans p.(preturn))) returnEq read_motive_application_erase contextLength. }
  destruct (retained_decl_at _ _ _ _ (eq_sym contexts) selected') as [decl [selected sameDecl]].
  assert (motive : read_template_motive (trans decl.(decl_type)) = Some (n, target)).
  { pose proof (f_equal fst sameDecl) as domain.
    cbn [retained_decl fst] in domain.
    now rw -(read_motive_erase (trans (decl_type decl))) domain read_motive_erase. }
  exists {| cmr_telescope := Δ; cmr_inductive := ci; cmr_predicate := p;
           cmr_scrutinee := c; cmr_branches := brs; cmr_index := k; cmr_arity := n;
           cmr_motive := decl; cmr_open := opened; cmr_selected := selected;
           cmr_application := application; cmr_type := motive |}.
  reflexivity.
Qed.

Local Lemma generated_block_length mib kn u target defs :
  Gen.gen_elim_block mib kn u target = Some defs ->
  #|defs| = #|mib.(ind_bodies)|.
Proof.
  rewrite Gen.gen_elim_block_equation. unfold Gen.make_shared_context, Gen.make_body_context.
  destruct (get_params_sep _ _ _) as [uniform remaining].
  cbn beta iota zeta.
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _) as [methods|]; [|discriminate].
  cbn beta iota zeta.
  match goal with
  | |- context [map_option_out ?types] => destruct (map_option_out types) as [builtTypes|]; [|discriminate]
  end.
  cbn beta iota zeta.
  intros generated.
  pose proof (map_option_out_length _ _ generated) as length.
  now rw mapi_length in length.
Qed.

Local Definition erased_fix_def (d : BasicAst.def sort term) :=
  {| TemplateBasicAst.dname := T.erase_binder_name d.(dname);
     TemplateBasicAst.dtype := T.erase_binder_names (trans d.(dtype));
     TemplateBasicAst.dbody := T.erase_binder_names (trans d.(dbody));
     TemplateBasicAst.rarg := d.(rarg) |}.

Local Lemma erased_fix_defs actual reference :
  T.erase_binder_names (trans (tFix actual 0)) =
    T.erase_binder_names (trans (tFix reference 0)) ->
  map erased_fix_def actual = map erased_fix_def reference.
Proof.
  cbn [trans T.erase_binder_names].
  rw !map_map.
  now injection 1.
Qed.

Local Lemma matching_erased_fix_def actual reference i d :
  map erased_fix_def actual = map erased_fix_def reference ->
  nth_error actual i = Some d ->
  ∑ expected, nth_error reference i = Some expected ×
    erased_fix_def d = erased_fix_def expected.
Proof.
  intros same found.
  pose proof (f_equal (fun defs => nth_error defs i) same) as indexed.
  rw !nth_error_map found in indexed.
  destruct (nth_error reference i) as [expected|]; [|discriminate indexed].
  exists expected. split; [reflexivity|].
  exact (f_equal (fun def => match def with Some q => q | None => erased_fix_def d end) indexed).
Qed.

(** Iterate the checked readback over the fixpoint block. The canonical
    providers read only generated syntax, while the actual definitions
    supply the typing judgments recovering their own cached sorts. *)
Lemma checked_block_result_sorts {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) Γ actual reference mib kn u target :
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  Gen.gen_elim_block mib kn u target = Some reference ->
  T.erase_binder_names (trans (tFix actual 0)) =
    T.erase_binder_names (trans (tFix reference 0)) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) actual ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context actual) Γ) actual ->
  (forall i d, nth_error reference i = Some d ->
    (∑ signature : declared_motive_readback target d, assumption_context (dmr_telescope _ _ signature)) ×
    (∑ matching : case_motive_readback target d,
      (cmr_inductive _ _ matching).(ci_ind) = mkInd kn i)) ->
  (forallb (PCUICFixElimGuard.check_result_sorts target) actual = true) ×
  (forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) target)
    mib.(ind_bodies) = true).
Proof.
  intros lookup built erased types bodies canonical.
  pose proof (erased_fix_defs _ _ erased) as same.
  assert (count : #|actual| = #|mib.(ind_bodies)|).
  { pose proof (f_equal (@length _) same) as compared.
    rw !length_map (generated_block_length _ _ _ _ _ built) in compared.
    exact compared. }
  assert (component_checked : forall i d, nth_error actual i = Some d ->
    (PCUICFixElimGuard.check_result_sorts target d = true) ×
    (∑ md component, declared_inductive Σ (mkInd kn i) md component ×
      is_allowed_ind_elimination component.(ind_kelim) target)).
  { intros i d selected.
    destruct (matching_erased_fix_def _ _ _ _ same selected) as [expected [expectedAt sameDef]].
    destruct (canonical i _ expectedAt) as [[signature noLets] [matching associated]].
    pose proof (All_nth_error _ _ _ _ _ types selected) as typed.
    pose proof (All_nth_error _ _ _ _ _ bodies selected) as bodied.
    destruct (transfer_declared_motive _ _ _ signature
      (f_equal TemplateBasicAst.dtype sameDef) (direct_def_plain wfΣ hInj hNorm typed)) as [observed [_ observes]].
    destruct (transfer_case_motive _ _ _ matching (f_equal TemplateBasicAst.dbody sameDef)) as [observedCase observesCase].
    destruct (checked_component_result_sorts wfΣ hNorm hInj _ _ _ _ observed observedCase
      (observes noLets) typed bodied) as [checks [md [component [declared allowed]]]].
    split; [exact checks|].
    exists md, component. split; [|exact allowed].
    now rw observesCase associated in declared. }
  split; apply forallb_forall; intros component contained; apply In_nth_error in contained as [i atIndex].
  - exact (component_checked i _ atIndex).1.
  - assert (enough : i < #|actual|) by
      exact (eq_ind_r (fun n => i < n) (nth_error_Some_length atIndex) count).
    destruct (nth_error actual i) as [d|] eqn:selected;
      [|exfalso; apply nth_error_None in selected; lia].
    destruct (component_checked i _ selected).2 as [md [body [declared allowed]]].
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [found member].
    change (lookup_env Σ.1 kn = Some (InductiveDecl md)) in found.
    rw lookup in found. injection found as <-.
    change (nth_error mib.(ind_bodies) i = Some body) in member.
    rw atIndex in member. now injection member as <-.
Qed.
End TemplateFixElimGuardReference.

(** * Reading the generated motive *)
Module TemplateFixElimGuardGeneratedMotive.
Import ssreflect ssrbool Lia.
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICGlobalEnv
  PCUICAlphaAdmissible PCUICWeakeningTyp PCUICClosedTyp PCUICClosed PCUICLiftSubst
  PCUICSigmaCalculus PCUICInduction PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICAnnotatedTerm
  PCUICAnnotationSkeleton.
Import PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses
  PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedTypingBoundary.
Import PCUICChainCollapse PCUICNormalInjectivity PCUICNormalCertificate PCUICAlphaCase
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICNormalSound.
Import TemplateRecursiveWellformed.
Import PCUICToTemplate.
Import PCUICEliminatorsSpecification PCUICSyntacticPositivityCorrect
  PCUICSyntacticPositivityEliminatorsCorrect.
Import PCUICSyntacticPositivityUniformParameters.
Import PCUICEnvironment.
Module Gen := PCUICSyntacticPositivityEliminators.
Import TemplateFixElimGuardReference.
Import GenerationLayout BodyTyping Instantiation.
Import PCUICAnnotatedTerm.

Local Lemma read_motive_from_decomposition t s ctx target :
  decompose_prod_decls t s = (ctx, tSort target, Sort.super target) ->
  read_template_motive (trans t) = Some (context_assumptions ctx, target).
Proof.
  induction t in s, ctx |- *; intro shape;
    cbn [decompose_prod_decls] in shape; try discriminate shape.
  - inversion shape; reflexivity.
  - now apply (IHt _ _ shape).
  - destruct (decompose_prod_decls t2 sB) as [[inner term] sort] eqn:body.
    injection shape as ctx_eq term_eq sort_eq. subst ctx term sort.
    cbn [trans read_template_motive]. rw (IHt2 _ _ body) context_assumptions_app.
    cbn. now rw Nat.add_1_r.
  - destruct (decompose_prod_decls t3 s) as [[inner term] sort] eqn:body.
    injection shape as ctx_eq term_eq sort_eq. subst ctx term sort.
    cbn [trans read_template_motive]. rw (IHt3 _ _ body) context_assumptions_app.
    cbn. now rw Nat.add_0_r.
Qed.

Local Lemma read_motive_apps f args :
  read_template_motive_application (Ast.mkApps f args) =
  option_map (fun '(k, n) => (k, n + #|args|)) (read_template_motive_application f).
Proof.
  destruct args as [|a args].
  - cbn [Ast.mkApps length].
    destruct (read_template_motive_application f) as [[k n]|]; cbn; now rw ?Nat.add_0_r.
  - destruct f; cbn [Ast.mkApps read_template_motive_application]; try reflexivity.
    destruct (read_template_motive_application f) as [[k n]|]; cbn; [|reflexivity].
    now rw length_app Nat.add_assoc.
Qed.

(** A generated return application consumes exactly the assumptions
    of the motive declaration it looks up. *)
Local Lemma read_generated_motive Γ k params indices value result decl ctx target :
  nth_error Γ k = Some decl ->
  decompose_prod_decls (lift0 (S k) decl.(decl_type)) decl.(decl_sort) =
    (ctx, tSort target, Sort.super target) ->
  Gen.make_pred Γ k params indices value = Some result ->
  read_template_motive_application (trans result.(annotated_value)) =
    Some (k, context_assumptions ctx).
Proof.
  intros found decomp made.
  unfold Gen.make_pred, apply_rel in made. rw found decomp in made.
  pose proof (apply_telescope_arity _ _ _ _ _ _ _ made) as arity.
  destruct (apply_telescope_spine _ _ _ _ _ _ _ made) as [sub [_ [out _]]].
  rw out trans_mkApps.
  rw read_motive_apps.
  cbn [trans read_template_motive_application option_map Nat.add].
  rw length_map.
  pose proof (map_app_spine_tel_args (List.rev ctx) (Sort.super target) (tSort target)
    [] (params ++ indices ++ [value]) arity) as args.
  apply (f_equal (@length term)) in args.
  rw length_map in args. now rw args arity context_assumptions_rev.
Qed.

Local Lemma generated_predicate_declaration kn u mib target uniform nonuniform i component before after :
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error (before ++ Gen.make_pred_context kn u mib target uniform nonuniform ++ after)
    (#|before| + (#|mib.(ind_bodies)| - S i)) =
  Some (vass (mkBindAnn (nNamed "P") Relevant)
    (Gen.make_type_pred kn u i component target uniform nonuniform i).2
    (Gen.make_type_pred kn u i component target uniform nonuniform i).1).
Proof.
  intro selected.
  rw (nth_error_app_ge before _ (#|before| + (#|mib.(ind_bodies)| - S i)) ltac:(lia)).
  replace (#|before| + (#|mib.(ind_bodies)| - S i) - #|before|)
    with (#|mib.(ind_bodies)| - S i) by lia.
  apply nth_error_app_left. now apply make_pred_context_nth.
Qed.

Local Lemma read_generated_predicate kn u i component target uniform nonuniform offset n :
  read_template_motive
    (trans (lift0 n (Gen.make_type_pred kn u i component target uniform nonuniform offset).1)) =
  Some (context_assumptions
    (eliminator_argument_context kn u i component uniform nonuniform (n + offset) nAnon), target).
Proof.
  eapply read_motive_from_decomposition.
  exact (make_type_pred_lift_decompose kn u i component target uniform nonuniform offset n).
Qed.

Local Lemma generated_block_layout mib kn u target defs :
  Gen.gen_elim_block mib kn u target = Some defs ->
  ∑ uniform nonuniform ctors types,
    (get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform)) ×
    (Gen.make_ctor_context kn u mib target uniform nonuniform
      (Gen.make_pred_context kn u mib target uniform nonuniform) (Gen.constructors mib) 0 [] = Some ctors) ×
    (body_return_types kn u mib target uniform nonuniform ctors = Some types) ×
    (body_definitions kn u mib target uniform nonuniform ctors types = Some defs).
Proof.
  rewrite Gen.gen_elim_block_equation. unfold Gen.make_shared_context, Gen.make_body_context.
  destruct (get_params_sep _ _ _) as [uniform nonuniform] eqn:params.
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods; [|discriminate].
  fold (body_outer kn u mib target uniform nonuniform ctors).
  fold (body_return_types kn u mib target uniform nonuniform ctors).
  destruct (body_return_types kn u mib target uniform nonuniform ctors) as [types|] eqn:returns; [|discriminate].
  intro done. exists uniform, nonuniform, ctors, types; split; [reflexivity|]. split; [exact methods|]. split; [exact returns|exact done].
Qed.

(** The declared result of a generated component applies the motive
    selected from its own telescope, at that motive's full arity. *)
Lemma generated_declared_motive_view mib kn u target defs i d :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nth_error defs i = Some d ->
  PCUICSyntacticPositivity.check_syntactic_positivity_shape kn mib = true ->
  ∑ Δ ret rs k n decl,
    (decompose_prod_decls d.(dtype) d.(dsort) = (Δ, ret, rs)) ×
    assumption_context Δ × (isApp ret = true) ×
    (nth_error Δ k = Some decl) ×
    (read_template_motive_application (trans ret) = Some (k, n)) ×
    (read_template_motive (trans decl.(decl_type)) = Some (n, target)).
Proof.
  intros generated found positive.
  destruct (generated_block_layout _ _ _ _ _ generated)
    as [uniform [nonuniform [ctors [types [params [methods [returns definitions]]]]]]].
  destruct (body_definition_data _ _ _ _ _ _ _ _ _ _ _ definitions found)
    as [component [return_type [body [component_at [type_at [made_case def_eq]]]]]].
  destruct (sequence_options_spec _ _ returns) as [_ return_entries].
  specialize (return_entries i).
  rw nth_error_mapi component_at type_at in return_entries.
  cbn [option_map] in return_entries. injection return_entries as made_return.
  set (outer := body_outer kn u mib target uniform nonuniform ctors) in *.
  set (inner := Gen.make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)) in *.
  destruct (make_return_type_lift_decompose _ _ _ _ _ _ _ _ _ _ _ 0 made_return)
    as [out [made_pred [return_eq _]]].
  pose proof (make_pred_isApp _ _ _ _ _ _ made_pred) as is_application.
  set (position := #|inner ++ ctors| + (#|mib.(ind_bodies)| - S i)).
  set (predicate_type := Gen.make_type_pred kn u i component target uniform nonuniform i).
  set (motive := vass (mkBindAnn (nNamed "P") Relevant) predicate_type.2 predicate_type.1).
  have chosen : nth_error (inner ++ outer) position = Some motive.
  { unfold position, outer, body_outer, motive, predicate_type.
    rw app_assoc. now apply generated_predicate_declaration. }
  assert (position_eq : position =
    #|nonuniform| + #|Gen.get_indices u component| + 1 + #|ctors| + (#|mib.(ind_bodies)| - S i)).
  { unfold position. rw length_app make_return_context_length. lia. }
  fold inner in made_pred. rw -position_eq in made_pred.
  set (arity_ctx := eliminator_argument_context kn u i component uniform nonuniform i nAnon).
  exists (inner ++ outer), out.(annotated_value), target, position, (context_assumptions arity_ctx), motive.
  split.
  { rw def_eq return_eq. cbn [dtype dsort close_prods fst snd].
    rw -it_mkProd_or_LetIn_app -it_sort_of_prod_app.
    exact (decompose_closed_spine _ _ _ is_application). }
  split.
  { destruct (syntactic_positivity_no_lets _ _ positive) as [params_ok indices_ok].
    have param_assumptions : is_assumption_context (subst_instance u mib.(ind_params)) = true.
    { now rw assumption_context_instance -assumption_context_rev
        -FixpointWellformed.parameters_without_lets_assumptions. }
    rw (get_params_sep_partition _ _ _ _ _ params) assumption_context_app in param_assumptions.
    move/andP: param_assumptions => [nonuniform_ok uniform_ok].
    have indices_assumptions := indices_without_lets_component _ _ indices_ok component_at.
    have [inner_ok _] := make_return_context_shape kn u i component uniform nonuniform
      (#|mib.(ind_bodies)| + #|ctors|) nonuniform_ok indices_assumptions.
    apply assumption_context_of_boolean.
    unfold outer, body_outer. fold inner in inner_ok.
    now rw !assumption_context_app inner_ok
      (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ methods eq_refl)
      make_pred_context_assumptions uniform_ok. }
  split; [exact is_application|]. split; [exact chosen|].
  split.
  - pose proof (make_type_pred_lift_decompose kn u i component target uniform nonuniform i (S position)) as decomp.
    apply (read_generated_motive _ _ _ _ _ _ _ _ _ chosen decomp) in made_pred.
    rw made_pred. unfold arity_ctx.
    rw -eliminator_argument_context_lift context_assumptions_lift_context. reflexivity.
  - unfold motive, predicate_type, arity_ctx. cbn [decl_type].
    pose proof (read_generated_predicate kn u i component target uniform nonuniform i 0) as read.
    now rw lift0_id in read.
Qed.

Lemma generated_declared_motive_readback mib kn u target defs i d :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nth_error defs i = Some d ->
  PCUICSyntacticPositivity.check_syntactic_positivity_shape kn mib = true ->
  ∑ signature : declared_motive_readback target d, assumption_context (dmr_telescope _ _ signature).
Proof.
  intros generated found positive.
  destruct (generated_declared_motive_view _ _ _ _ _ _ _ generated found positive)
    as [Δ [ret [rs [k [n [decl [opened [assumptions [app [chosen [read motive]]]]]]]]]]].
  exists {| dmr_telescope := Δ; dmr_term := ret; dmr_sort := rs; dmr_index := k;
    dmr_arity := n; dmr_motive := decl; dmr_open := opened; dmr_is_app := app;
    dmr_selected := chosen; dmr_application := read; dmr_type := motive |}.
  exact assumptions.
Qed.

Local Lemma open_eliminator_body_close Δ ty s body opened terminal :
  open_eliminator_body body = (opened, terminal) ->
  open_eliminator_body (it_mkLambda_or_LetIn Δ ty s body) = (opened ++ Δ, terminal).
Proof.
  induction Δ as [|decl Δ ih] in ty, s, body, opened, terminal |- *; intro viewed.
  - cbn [it_mkLambda_or_LetIn List.fold_left fst]. now rw app_nil_r.
  - change (decl :: Δ) with ([decl] ++ Δ). rw it_mkLambda_or_LetIn_app.
    assert (wrapped : open_eliminator_body (it_mkLambda_or_LetIn [decl] ty s body) =
      (opened ++ [decl], terminal)).
    { destruct decl as [na [value|] A sA];
        cbn [it_mkLambda_or_LetIn List.fold_left fst snd mkLambda_or_LetIn
          decl_body open_eliminator_body]; now rw viewed. }
    rw (ih _ _ _ _ _ wrapped). now rw app_assoc.
Qed.

(** The generated match return applies the same component's motive under
    the fixpoint telescope and the cached case binders. *)
Lemma generated_case_motive_view mib kn u target defs i d :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nth_error defs i = Some d ->
  ∑ matching : case_motive_readback target d,
    (cmr_inductive _ _ matching).(ci_ind) = mkInd kn i.
Proof.
  intros generated found.
  destruct (generated_block_layout _ _ _ _ _ generated)
    as [uniform [nonuniform [ctors [types [params [methods [returns definitions]]]]]]].
  destruct (body_definition_data _ _ _ _ _ _ _ _ _ _ _ definitions found)
    as [component [return_type [body [component_at [type_at [made_case def_eq]]]]]].
  set (outer := body_outer kn u mib target uniform nonuniform ctors) in *.
  set (shared := lift_context #|mib.(ind_bodies)| 0 outer) in *.
  set (local := body_component_context kn u mib target uniform nonuniform ctors i component) in *.
  set (functions := generated_fix_context target (map (fun ty => close_prods outer ty.2 ty.1) types)) in *.
  destruct (generated_case_view _ _ _ _ _ _ _ _ _ _ _ _ made_case)
    as [predicate [branches case_eq]].
  set (info := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
    ci_relevance := relevance_of_sort target |}) in *.
  destruct (generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ made_case case_eq)
    as [pred_return [result [_ [made_pred [return_eq [_ [_ [_ [_ [cache_eq _]]]]]]]]]].
  cbn zeta in made_pred.
  lazymatch type of made_pred with
  | Gen.make_pred (?predicate_scope ++ ?scope) ?position _ _ _ = _ =>
      set (pred_prefix := predicate_scope) in *;
      set (pred_position := position) in *
  end.
  set (inner := Gen.make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)) in *.
  set (position := #|inner ++ ctors| + (#|mib.(ind_bodies)| - S i)).
  set (predicate_type := Gen.make_type_pred kn u i component target uniform nonuniform i).
  set (decl := vass (mkBindAnn (nNamed "P") Relevant) predicate_type.2 predicate_type.1).
  have chosen : nth_error (inner ++ outer) position = Some decl.
  { unfold position, outer, body_outer, decl, predicate_type.
    rw app_assoc. now apply generated_predicate_declaration. }
  assert (body_context_lift : local ++ shared = lift_context #|mib.(ind_bodies)| 0 (inner ++ outer)).
  { unfold local, shared, body_component_context. fold outer inner.
    change (lift_context #|mib.(ind_bodies)| #|outer| inner ++ lift_context #|mib.(ind_bodies)| 0 outer =
      lift_context #|mib.(ind_bodies)| 0 (outer ,,, inner)).
    now rw lift_context_app Nat.add_0_r. }
  set (cutoff := #|inner ++ outer| - S position).
  set (opened_decl := map_decl (lift #|mib.(ind_bodies)| cutoff) decl).
  assert (canonical_at : nth_error (local ++ shared) position = Some opened_decl).
  { rw body_context_lift nth_error_lift_context chosen. reflexivity. }
  assert (pred_length : #|pred_prefix| = #|predicate.(pcontext)|).
  { unfold pred_prefix; cbn [length].
    rw !lift_context_length cache_eq ind_predicate_context_length.
    unfold Gen.get_indices. now rw subst_instance_length. }
  have at_position : pred_position = #|pred_prefix| + position.
  { unfold pred_position, pred_prefix, position, inner. cbn [length].
    rw length_app make_return_context_length !lift_context_length. lia. }
  assert (expected_at : nth_error (pred_prefix ++ local ++ shared ++ functions) pred_position = Some opened_decl).
  { rw at_position (nth_error_app_ge pred_prefix _ (#|pred_prefix| + position) ltac:(lia)).
    replace (#|pred_prefix| + position - #|pred_prefix|) with position by lia.
    rw app_assoc. now apply nth_error_app_left. }
  (* The motive's binders survive lifting. Only the free variables in its
     domains move underneath the recursive and case binders. *)
  set (arity_ctx := eliminator_argument_context kn u i component uniform nonuniform i nAnon).
  assert (base : decompose_prod_decls predicate_type.1 predicate_type.2 =
    (arity_ctx, tSort target, Sort.super target)).
  { pose proof (make_type_pred_lift_decompose kn u i component target uniform nonuniform i 0) as decomp.
    now rw lift0_id in decomp. }
  assert (opened : decompose_prod_decls opened_decl.(decl_type) opened_decl.(decl_sort) =
    (lift_context #|mib.(ind_bodies)| cutoff arity_ctx, tSort target, Sort.super target)).
  { change (decompose_prod_decls (lift #|mib.(ind_bodies)| cutoff predicate_type.1)
      predicate_type.2 =
      (lift_context #|mib.(ind_bodies)| cutoff arity_ctx, tSort target, Sort.super target)).
    pose proof (decompose_prod_decls_lift predicate_type.1 predicate_type.2
      #|mib.(ind_bodies)| cutoff) as decomp.
    now rw base in decomp. }
  assert (opened_scope : open_eliminator_body d.(dbody) =
    (local ++ shared, tCase info predicate (tRel 0) branches)).
  { assert (inside : open_eliminator_body (close_lambdas local body).(annotated_value) =
      (local, tCase info predicate (tRel 0) branches)).
    { cbn [close_lambdas annotated_value]. rw case_eq.
      exact (open_eliminator_body_close local _ _
        (tCase info predicate (tRel 0) branches) [] _ eq_refl). }
    rw def_eq. cbn [dbody close_lambdas annotated_value].
    now apply open_eliminator_body_close. }
  refine (@existT _ _ {| cmr_telescope := local ++ shared; cmr_inductive := info;
    cmr_predicate := predicate; cmr_scrutinee := tRel 0; cmr_branches := branches;
    cmr_index := position; cmr_arity := context_assumptions arity_ctx;
    cmr_motive := opened_decl; cmr_open := opened_scope;
    cmr_selected := canonical_at |} eq_refl).
  - rw return_eq -pred_length -at_position.
    pose proof (decompose_prod_decls_lift opened_decl.(decl_type) opened_decl.(decl_sort)
      (S pred_position) 0) as decomp.
    rw opened in decomp. cbn zeta in decomp.
    pose proof (read_generated_motive _ _ _ _ _ _ _ _ _ expected_at decomp made_pred) as read.
    now rw !context_assumptions_lift_context in read.
  - pose proof (read_motive_from_decomposition _ _ _ _ opened) as read.
    now rw context_assumptions_lift_context in read.
Qed.

(** Each generated definition comes from the component at the same ordinal. *)
Lemma generated_block_component_at mib kn u target defs i d :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nth_error defs i = Some d ->
  ∑ component, nth_error mib.(ind_bodies) i = Some component.
Proof.
  intros generated found.
  destruct (generated_block_layout _ _ _ _ _ generated)
    as [uniform [nonuniform [ctors [types [params [methods [returns definitions]]]]]]].
  destruct (body_definition_data _ _ _ _ _ _ _ _ _ _ _ definitions found)
    as [component [return_type [body [component_at _]]]].
  now exists component.
Qed.
End TemplateFixElimGuardGeneratedMotive.

(** * Dependent constructor arguments *)
Module TemplateFixElimGuardArguments.
Import ssreflect.
Import utils.
Import BasicAst config Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICGuardSpecification PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionChain PCUICEraseAnnotations.
Import PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalCertificate PCUICNormalSound
  PCUICErasureSimulation PCUICErasureNormalDeterminism.
Import PCUICCertifiedNormalComputation TemplateConversionSplitMovable.
Import PCUICEnvironment.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Erasing a telescope commutes with instantiating each entry in scope. *)
Lemma erase_subst_telescope σ k Ξ :
  erase_context (subst_telescope σ k Ξ) =
  subst_telescope (map ea σ) k (erase_context Ξ).
Proof.
  induction Ξ as [|[na [b|] A s] Ξ IH] in k |- *; [reflexivity| |].
  all: rw subst_telescope_cons !erase_context_cons subst_telescope_cons IH;
    unfold map_decl, map_decl_su; cbn;
    now rw !erase_subst.
Qed.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** Walk paired dependent constructor arguments. At each assumption, the
    two instantiated types have equal erasures and hence are related by a
    conversion chain. Their argument equality preserves the erased telescope
    invariant at the next entry, including under local definitions. *)
Lemma erased_ctx_inst_conversion Γ Γ' args args' Ξ Ξ' :
  normal_ctx_move Σ Γ Γ' ->
  erase_context Ξ = erase_context Ξ' ->
  map ea args = map ea args' ->
  ctx_inst (typing Σ) Γ args Ξ ->
  ctx_inst (typing Σ) Γ' args' Ξ' ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros moved telescopes arguments left.
  induction left as [|na sd A a args Ξ head left IH|na sd b A args Ξ left IH]
    in args', Ξ', telescopes, arguments |- *;
    intros right;
    destruct right as [|na' sd' B a' args' Ξ' head' right|na' sd' b' B args' Ξ' right];
    cbn [map] in arguments;
    try discriminate arguments;
    try rewrite !erase_context_cons in telescopes;
    cbn [map_decl_su decl_name decl_body decl_type] in telescopes;
    try discriminate telescopes;
    try solve [constructor].
  - injection arguments as term_eq tail_eq.
    assert (domain_eq : ea A = ea B).
    { pose proof (f_equal (fun l => option_map decl_type (hd_error l)) telescopes) as e.
      cbn in e. now injection e. }
    assert (tel_eq : erase_context Ξ = erase_context Ξ').
    { exact (f_equal (@tl context_decl) telescopes). }
    pose proof (head_moved := normal_ctx_move_typing wfΣ moved head').
    destruct (annotated_typing_boundary (wfΣ := wfΣ) head) as [sA sortedA].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) head_moved) as [sB sortedB].
    assert (related : Chain Σ Γ A B).
    { eapply TemplateConversionTwoContextsMovableEntries.movable_erased_type_chain;
        try eassumption.
      exact (comparison_neutral_injectivity hComparison). }
    assert (converted : convSpec0 typing Σ Γ a a' A).
    { eapply PCUICCertifiedNormalComputation.erasure_coherence;
        try eassumption; try exact (comparison_neutral_injectivity hComparison).
      exact (normal_ctx_move_refl (typing_wf_local head), eq_refl). }
    constructor.
    + exact (converted, (head, (conv_typing wfΣ _ _ _ _ converted).2)).
    + eapply IH; [|exact tail_eq|exact right].
      now rw !erase_subst_telescope /= term_eq tel_eq.
  - assert (value_eq : ea b = ea b').
    { pose proof (f_equal (fun l => option_map decl_body (hd_error l)) telescopes) as e.
      cbn in e. now injection e. }
    assert (tel_eq : erase_context Ξ = erase_context Ξ').
    { exact (f_equal (@tl context_decl) telescopes). }
    constructor. eapply IH; [|exact arguments|exact right].
    now rw !erase_subst_telescope /= value_eq tel_eq.
Qed.

End Arguments.
End TemplateFixElimGuardArguments.

(** * Agreement of model views *)
Module TemplateFixElimGuardModelView.
Import DepElim.
Import ssreflect ssrbool PeanoNat Lia.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible
  PCUICEraseAnnotations PCUICAnnotatedTypingBoundary PCUICSigmaCalculus PCUICWeakeningTyp
  PCUICSubstitution PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICInduction
  PCUICEquality.
Import PCUICChainCollapse PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICNormalSound PCUICUnivSubstitutionConv PCUICAlphaCase
  PCUICErasureNormalDeterminism PCUICErasureSimulation.
Import TemplateDirectInductive TemplateConversionSplitMovable.
Import TemplateCaseContextTransport PCUICConversionCongruence.
Import TemplateFixElimGuardArguments.
Import PCUICCtxInst PCUICCases PCUICRenameTyp PCUICContextConversionTyp PCUICUnivSubst
  PCUICClosedTyp.
Import PCUICClosed.
Import PCUICFixElimGuard PCUICFixElimGuardCorrect PCUICReflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Flags.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The selected Pi interpretation depends on the codomain alone. *)
Local Lemma product_prop_flag sa sb :
  Sort.is_propositional (Sort.sort_of_product sa sb) = Sort.is_propositional sb.
Proof. by destruct sa, sb. Qed.

(** Conversion chains preserve the three sort families, even when a lift
    changes a numerical universe level. *)
Lemma chain_prop_flag {Γ A B s s'} :
  Chain Σ Γ A B -> Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
  Sort.is_propositional s = Sort.is_propositional s'.
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH|A s0 s1 B cumulative h w l ch IH
    |A s0 s1 B cumulative h w l ch IH] in s, s' |- *; intros hA hB.
  - exact (direct_eq_sort_propositional _ _ _
      (sort_of_type_compare wfΣ hNorm hInj hA hB)).
  - destruct (conv_typing wfΣ Γ A X (tSort r) st) as [hAr hXr].
    rw (direct_eq_sort_propositional _ _ _
        (sort_of_type_compare wfΣ hNorm hInj hA hAr)).
    exact (IH _ _ hXr hB).
  - pose proof (type_Up _ _ _ _ _ cumulative h w l) as hU.
    rw (direct_eq_sort_propositional _ _ _
        (sort_of_type_compare wfΣ hNorm hInj hA h)).
    destruct s0, s1; try contradiction; exact (IH _ _ hU hB).
  - pose proof (type_Up _ _ _ _ _ cumulative h w l) as hU.
    rw (direct_eq_sort_propositional _ _ _
        (sort_of_type_compare wfΣ hNorm hInj hA hU)).
    destruct s0, s1; try contradiction; exact (IH _ _ h hB).
Qed.

(** The propositional status of a subject's type is independent of the
    type assigned to that subject. *)
Lemma assigned_prop_flag {Γ t A B s s'} :
  Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ t : B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
  Sort.is_propositional s = Sort.is_propositional s'.
Proof.
  intros ht hT hA hB. exact (chain_prop_flag (typing_unique wfΣ Γ t A B ht hT) hA hB).
Qed.

(** A paired substitution records erased equality for every image and a
    typed witness with matching flags for each variable in the raw term's
    scope. The numerical source depth is independent of the two typing
    contexts because zeta instantiation removes a let declaration. *)
Record substituted_prop_flags Γ Δ depth (σ τ : substitutionT) := {
  images_erased i : ea (σ i) = ea (τ i);
  images_typed i : i < depth ->
    ∑ A B s u, (Σ ⨾ Γ ⊢ σ i : A) × (Σ ⨾ Δ ⊢ τ i : B) ×
      (Σ ⨾ Γ ⊢ A : tSort s) × (Σ ⨾ Δ ⊢ B : tSort u) ×
      (Sort.is_propositional s = Sort.is_propositional u)
}.

Lemma substituted_rel_prop_flag Γ Δ depth σ τ i A B s u :
  substituted_prop_flags Γ Δ depth σ τ -> i < depth ->
  Σ ⨾ Γ ⊢ σ i : A -> Σ ⨾ Δ ⊢ τ i : B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Δ ⊢ B : tSort u ->
  Sort.is_propositional s = Sort.is_propositional u.
Proof.
  intros keep scoped typed typed' sorted sorted'.
  destruct (images_typed _ _ _ _ _ keep i scoped)
    as [X [Y [sx [sy [hx [hy [hX [hY flag]]]]]]]].
  exact (eq_trans (assigned_prop_flag typed hx sorted hX)
    (eq_trans flag (assigned_prop_flag hy typed' hY sorted'))).
Qed.

Lemma substituted_prop_flags_extend Γ Δ depth σ τ t u A B s r :
  substituted_prop_flags Γ Δ depth σ τ -> ea t = ea u ->
  Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Δ ⊢ u : B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Δ ⊢ B : tSort r ->
  Sort.is_propositional s = Sort.is_propositional r ->
  substituted_prop_flags Γ Δ (S depth) (t ⋅ σ) (u ⋅ τ).
Proof.
  intros keep erased typed typed' sorted sorted' flag.
  constructor.
  - intros [|i]; [exact erased|apply (images_erased _ _ _ _ _ keep)].
  - intros [|i] scoped.
    + exists A,B,s,r. exact (typed,(typed',(sorted,(sorted',flag)))).
    + apply (images_typed _ _ _ _ _ keep i). exact (proj2 (Nat.succ_lt_mono _ _) scoped).
Qed.

Lemma substituted_prop_flags_erasure Γ Δ depth σ τ t u :
  substituted_prop_flags Γ Δ depth σ τ -> ea t = ea u ->
  ea t.[σ] = ea u.[τ].
Proof.
  intros keep erased. rw !erase_inst erased. apply inst_ext.
  exact (images_erased _ _ _ _ _ keep).
Qed.

Local Lemma up_image σ i : (⇑ σ) (S i) = lift0 1 (σ i).
Proof.
  change ((σ i).[ren S] = lift0 1 (σ i)).
  now rw -rename_inst lift0_rename.
Qed.

(** At the root, context movement supplies the same variable typing for
    both sides of the comparison. *)
Lemma substituted_prop_flags_ids Γ Δ :
  normal_ctx_move Σ Δ Γ -> wf_local Σ Γ ->
  substituted_prop_flags Γ Δ #|Γ| ids ids.
Proof.
  intros move wfL. constructor; [reflexivity|].
  intros i bound. destruct (nth_error Γ i) as [d|] eqn:found.
  2: { apply nth_error_None in found. lia. }
  pose proof (typed := type_Rel Σ Γ i d wfL found).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  exists (lift0 (S i) d.(decl_type)),(lift0 (S i) d.(decl_type)),s,s.
  exact (typed, (normal_ctx_move_typing wfΣ move typed,
    (sorted, (normal_ctx_move_typing wfΣ move sorted, eq_refl)))).
Qed.

(** Enter paired assumptions. The fresh variable uses the two binder
    domains while existing substitution images weaken. *)
Lemma substituted_prop_flags_under_assumptions
    Γ Δ depth σ τ na na' A B s r :
  substituted_prop_flags Γ Δ depth σ τ ->
  wf_local Σ (Γ ,, vass na s A) -> wf_local Σ (Δ ,, vass na' r B) ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Δ ⊢ B : tSort r ->
  Sort.is_propositional s = Sort.is_propositional r ->
  substituted_prop_flags (Γ ,, vass na s A) (Δ ,, vass na' r B)
    (S depth) (⇑ σ) (⇑ τ).
Proof.
  intros keep wfL wfR sorted sorted' matched. constructor.
  - intros [|i]; [reflexivity|]. rw !up_image !erase_lift.
    now rw (images_erased _ _ _ _ _ keep i).
  - intros [|i] scoped.
    + exists (lift0 1 A),(lift0 1 B),s,r.
      split; [exact (type_Rel Σ _ 0 (vass na s A) wfL eq_refl)|].
      split; [exact (type_Rel Σ _ 0 (vass na' r B) wfR eq_refl)|].
      exact ((weakening Σ Γ [vass na s A] _ _ wfΣ wfL sorted),
        ((weakening Σ Δ [vass na' r B] _ _ wfΣ wfR sorted'), matched)).
    + rw !up_image.
      have small := proj2 (Nat.succ_lt_mono _ _) scoped.
      destruct (images_typed _ _ _ _ _ keep i small)
        as [X [Y [sx [sy [hx [hy [hX [hY flag]]]]]]]].
      exists (lift0 1 X),(lift0 1 Y),sx,sy.
      exact ((weakening Σ Γ [vass na s A] _ _ wfΣ wfL hx),
        ((weakening Σ Δ [vass na' r B] _ _ wfΣ wfR hy),
          ((weakening Σ Γ [vass na s A] _ _ wfΣ wfL hX),
            ((weakening Σ Δ [vass na' r B] _ _ wfΣ wfR hY), flag)))).
Qed.

(** Lift a paired substitution under a converted local telescope. Fresh
    variables use context movement and the earlier images weaken past the
    telescope. This covers case branches and nested recursive contexts. *)
Lemma substituted_prop_flags_under_context Γ Δ Ξ Ξ' depth σ τ :
  substituted_prop_flags Γ Δ depth σ τ ->
  #|Ξ| = #|Ξ'| -> wf_local Σ (Γ ,,, Ξ) ->
  normal_ctx_move Σ (Δ ,,, Ξ') (Γ ,,, Ξ) ->
  substituted_prop_flags (Γ ,,, Ξ) (Δ ,,, Ξ') (#|Ξ| + depth)%nat
    (up #|Ξ| σ) (up #|Ξ| τ).
Proof.
  intros keep lengths wfL move.
  assert (wfR : wf_local Σ (Δ ,,, Ξ')) by exact move.2.2.1.
  constructor.
  - intros i. rw /up. destruct (Nat.leb_spec #|Ξ| i).
    + now rw !erase_rename (images_erased _ _ _ _ _ keep (i - #|Ξ|)).
    + reflexivity.
  - intros i bound. rw /up. destruct (#|Ξ| <=? i) eqn:ordered.
    + have old := proj1 (Nat.leb_le _ _) ordered.
      have small : i - #|Ξ| < depth by lia.
      destruct (images_typed _ _ _ _ _ keep _ small)
        as [X [Y [sx [sy [hx [hy [hX [hY flag]]]]]]]].
      exists (lift0 #|Ξ| X),(lift0 #|Ξ'| Y),sx,sy.
      pose proof (left := weakening Σ Γ Ξ _ _ wfΣ wfL hx).
      pose proof (right := weakening Σ Δ Ξ' _ _ wfΣ wfR hy).
      pose proof (left_sort := weakening Σ Γ Ξ _ _ wfΣ wfL hX).
      pose proof (right_sort := weakening Σ Δ Ξ' _ _ wfΣ wfR hY).
      replace (rename (Nat.add #|Ξ|) (σ (i - #|Ξ|))) with
        (lift0 #|Ξ| (σ (i - #|Ξ|))) by now rw lift0_rename.
      replace (rename (Nat.add #|Ξ|) (τ (i - #|Ξ|))) with
        (lift0 #|Ξ'| (τ (i - #|Ξ|))) by now rw -lengths lift0_rename.
      exact (left, (right, (left_sort, (right_sort, flag)))).
    + have new := proj1 (Nat.leb_gt _ _) ordered.
      destruct (nth_error (Γ ,,, Ξ) i) as [d|] eqn:found.
      2: { apply nth_error_None in found. unfold app_context in found.
           rewrite length_app in found. lia. }
      pose proof (typed := type_Rel Σ _ i d wfL found).
      destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
      exists (lift0 (S i) d.(decl_type)),(lift0 (S i) d.(decl_type)),s,s.
      exact (typed, (normal_ctx_move_typing wfΣ move typed,
        (sorted, (normal_ctx_move_typing wfΣ move sorted, eq_refl)))).
Qed.

(** Zeta substitution composes with the substitution from the enclosing
    let. This keeps recursion on the original raw body. *)
Local Lemma subst_let_body σ value body :
  (body.[⇑ σ]){0 := value.[σ]} = body.[value.[σ] ⋅ σ].
Proof.
  change (subst [value.[σ]] 0 body.[⇑ σ] = body.[value.[σ] ⋅ σ]).
  rw subst_inst Upn_0.
  assert (single : ([value.[σ]] ⋅n ids) ≐1 (value.[σ] ⋅ ids)).
  { intros [|i]; [reflexivity|]. unfold subst_consn, subst_cons.
    cbn [nth_error length]. replace (S i - 1) with i by lia. now rw nth_error_nil. }
  rw single inst_assoc. apply inst_ext, Up_comp.
Qed.

(** A typed let exposes typing of its definition and of the body instantiated
    at that definition. The body and let are typed at the same result sort
    after allowing conversion at the let's use site. *)
Lemma let_zeta_typed_flags Γ na sd value A body T R s :
  Σ ⨾ Γ ⊢ tLetIn na sd value A body T : R -> Σ ⨾ Γ ⊢ R : tSort s ->
  (Σ ⨾ Γ ⊢ value : A) × (Σ ⨾ Γ ⊢ A : tSort sd) ×
  (∑ r, (Σ ⨾ Γ ⊢ body{0 := value} : T{0 := value}) ×
    (Σ ⨾ Γ ⊢ T{0 := value} : tSort r) ×
    (Sort.is_propositional s = Sort.is_propositional r)).
Proof.
  intros typed sorted.
  destruct (inversion_tLetIn typed) as [sT [decl [Tty bty]]].
  assert (zeta : Σ ⨾ Γ ⊢ tLetIn na sd value A body T ≡ body{0 := value} : T{0 := value}).
  { eapply conv_zeta; eassumption. }
  destruct (conv_typing wfΣ _ _ _ _ zeta) as [typed' body'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) body') as [r sorted'].
  split; [exact decl.1|split; [exact (conv_boundary_vass_typ (lift_sorting_forget_body decl))|]].
  exists r. split; [exact body'|split; [exact sorted'|]].
  exact (assigned_prop_flag typed typed' sorted sorted').
Qed.

(** Every codomain annotation recomputed by an arity lift is informative. *)
Local Lemma arity_up_sort_informative T s :
  Sort.is_propositional (arity_up_sort T s) = false.
Proof.
  induction T; cbn [arity_up_sort]; try by destruct s.
  now rw product_prop_flag IHT2.
Qed.

(** The source product of a typed arity lift is informative. The conclusion
    also supplies typing of the underlying function for a recursive walk. *)
Local Lemma arity_lift_inversion Γ T s' f X :
  Σ ⨾ Γ ⊢ tUpA T s' f : X ->
  ∑ na sa sb A B s sT sU,
    (T = tProd na sa sb A B) × Σ ⨾ Γ ⊢ f : T ×
    Σ ⨾ Γ ⊢ T : tSort sT × arity_concl B = Some s × PCUICAst.arity_relevant T ×
    wf_sort Σ s' × leq_sort (global_ext_constraints Σ) s s' ×
    Σ ⨾ Γ ⊢ arity_up T s' : tSort sU.
Proof.
  intro h. remember (tUpA T s' f) as t eqn:e.
  induction h; try discriminate; try solve [eauto 2].
  injection e; intros; subst. do 8 eexists. repeat split; eassumption.
Qed.

(** An arity lift preserves the propositional status of the function type,
    including when the type at the use site was retyped by conversion. *)
Lemma arity_lift_prop_flag Γ T s' f X sx :
  Σ ⨾ Γ ⊢ tUpA T s' f : X -> Σ ⨾ Γ ⊢ X : tSort sx ->
  ∑ sf, (Σ ⨾ Γ ⊢ f : T) × (Σ ⨾ Γ ⊢ T : tSort sf) ×
    (Sort.is_propositional sf = Sort.is_propositional sx).
Proof.
  intros lifted sorted.
  destruct (arity_lift_inversion _ _ _ _ _ lifted)
    as [na [sa [sb [A [B [s [sf [su [-> [head [tTy [last [rel [well [le upTy]]]]]]]]]]]]]]].
  exists sf. split; [exact head|split; [exact tTy|]].
  have e : Sort.is_propositional sf =
      Sort.is_propositional (Sort.sort_of_product sa sb).
  { destruct (inversion_tProd tTy) as [dom codom].
    exact (direct_eq_sort_propositional _ _ _
      (sort_of_type_compare wfΣ hNorm hInj tTy (type_Prod _ _ _ _ _ _ _ dom codom))). }
  have e' : Sort.is_propositional sx =
      Sort.is_propositional (Sort.sort_of_product sa (arity_up_sort B s')).
  { pose proof (canonical := type_UpA _ _ _ _ _ _ _ _ _ _ _ _
      (typing_tUpA_cumulative lifted) head tTy last rel well le upTy).
    pose proof (flag := assigned_prop_flag lifted canonical sorted upTy).
    cbn [arity_up] in upTy.
    destruct (inversion_tProd upTy) as [dom codom].
    rw flag.
    exact (direct_eq_sort_propositional _ _ _
      (sort_of_type_compare wfΣ hNorm hInj upTy (type_Prod _ _ _ _ _ _ _ dom codom))). }
  rw e e' !product_prop_flag arity_up_sort_informative.
  cbn [PCUICAst.arity_relevant] in rel. move/andP: rel => [/negbTE -> _]. reflexivity.
Qed.

Context (hComparison : DeclarativeComparisonInjectivity Σ).

(** The same erased type in related contexts has the same propositional
    status. Context movement keeps both typings available. *)
Lemma erased_code_prop_flag {Γ Δ A B s s'} :
  normal_ctx_move Σ Γ Δ -> ea A = ea B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Δ ⊢ B : tSort s' ->
  Sort.is_propositional s = Sort.is_propositional s'.
Proof.
  intros move erased hA hB.
  pose proof (normal_ctx_move_typing wfΣ move hB) as hB'.
  eapply chain_prop_flag; [|exact hA|exact hB'].
  eapply TemplateConversionTwoContextsMovableEntries.movable_erased_type_chain;
    try eassumption.
  exact (comparison_neutral_injectivity hComparison).
Qed.

(** An application reads the propositional status of the product that
    types its head. Comparing these flags needs only the typed heads. *)

(** Every typed application has the propositional flag recorded at its
    codomain, regardless of type conversions at the use site. *)
Lemma app_assigned_prop_flag Γ na sa sb A B f a T r :
  Σ ⨾ Γ ⊢ tApp na sa sb A B f a : T -> Σ ⨾ Γ ⊢ T : tSort r ->
  Sort.is_propositional r = Sort.is_propositional sb.
Proof.
  intros typed sorted.
  destruct (inversion_tApp typed) as [dom [codom [head arg]]].
  exact (assigned_prop_flag typed (type_App _ _ _ _ _ _ _ _ _ dom codom head arg)
    sorted (substitution0 (wfΣ := wfΣ) codom arg)).
Qed.

(** The projection's flag comes from its declaration. In particular,
    cached instances may differ without affecting the flag. *)
Lemma projection_assigned_prop_flags Γ Δ p u v args args' s s' c c' T T' r r' :
  Σ ⨾ Γ ⊢ tProj p u args s c : T -> Σ ⨾ Δ ⊢ tProj p v args' s' c' : T' ->
  Σ ⨾ Γ ⊢ T : tSort r -> Σ ⨾ Δ ⊢ T' : tSort r' ->
  (Sort.is_propositional r = Sort.is_propositional r') ×
  (Sort.is_propositional s = Sort.is_propositional s').
Proof.
  intros typed typed' sorted sorted'.
  destruct (inversion_tProj typed) as [md [id [cd [pd [decl [cu [scrut [len [inst [out es]]]]]]]]]].
  destruct (inversion_tProj typed') as [md' [id' [cd' [pd' [decl' [cu' [scrut' [len' [inst' [out' es']]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) decl decl') as [<- [<- [<- <-]]].
  have flags : Sort.is_propositional s = Sort.is_propositional s'.
  { rw -(direct_eq_sort_propositional _ _ _ es) -(direct_eq_sort_propositional _ _ _ es').
    by destruct pd.(proj_sort). }
  pose proof (canonical := type_Proj _ _ _ _ _ _ _ _ _ _ _
    decl cu scrut len inst out es).
  pose proof (canonical' := type_Proj _ _ _ _ _ _ _ _ _ _ _
    decl' cu' scrut' len' inst' out' es').
  split; [|exact flags].
  now rw (assigned_prop_flag typed canonical sorted out)
    (assigned_prop_flag typed' canonical' sorted' out').
Qed.

(** Forming the result type of a match commutes with annotation erasure
    even when its predicate's cached sort differs. *)
Local Lemma case_type_erasure ci md id p p' c c' :
  erase_predicate p = erase_predicate p' -> ea c = ea c' ->
  ea (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) =
  ea (case_type (case_predicate_context ci.(ci_ind) md id p') p' p'.(pindices) c').
Proof.
  intros ep ec.
  pose proof (pred := erase_case_predicate_context_congr ci.(ci_ind) md id p p' ep).
  unfold case_type. rw !erase_mkApps.
  f_equal.
  - exact (erase_case_motive_congr _ _ _ _ pred ep).
  - apply erase_app_spine_congr.
    + exact pred.
    + destruct (erase_predicate_parts p p' ep) as [_ [_ [indcs _]]].
      now rw !map_app indcs /= ec.
Qed.

(** The match's flag comes from the sorted computed result type. This
    comparison needs no transport between the two predicate contexts. *)
Lemma case_assigned_prop_flags Γ Δ ci p p' c c' bs bs' T T' r r' :
  normal_ctx_move Σ Γ Δ -> erase_predicate p = erase_predicate p' -> ea c = ea c' ->
  Σ ⨾ Γ ⊢ tCase ci p c bs : T -> Σ ⨾ Δ ⊢ tCase ci p' c' bs' : T' ->
  Σ ⨾ Γ ⊢ T : tSort r -> Σ ⨾ Δ ⊢ T' : tSort r' ->
  (Sort.is_propositional r = Sort.is_propositional r') ×
  (Sort.is_propositional p.(psort) = Sort.is_propositional p'.(psort)).
Proof.
  intros move ep ec left right sorted sorted'.
  destruct (PCUICAlphaCase.inversion_tCase left)
    as [md [id [idx [ps [decl [ret [scrut [side [branches out]]]]]]]]].
  destruct (PCUICAlphaCase.inversion_tCase right)
    as [md' [id' [idx' [ps' [decl' [ret' [scrut' [side' [branches' out']]]]]]]]].
  assert (decls : md' = md /\ id' = id).
  { pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decl) as declL.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decl') as declR.
    exact (declared_inductive_inj declL declR). }
  destruct decls as [<- <-].
  pose proof (canonical := type_Case _ _ _ _ _ _ _ _ _ _
    decl ret scrut (case_side_conditions_c_of side) (case_branch_typing_c_of branches) out).
  pose proof (canonical' := type_Case _ _ _ _ _ _ _ _ _ _
    decl' ret' scrut' (case_side_conditions_c_of side') (case_branch_typing_c_of branches') out').
  inversion side; inversion side'; subst.
  pose proof (same := case_type_erasure ci md' id' p p' c c' ep ec).
  pose proof (flag := erased_code_prop_flag move same out out').
  split; [|exact flag].
  now rw (assigned_prop_flag left canonical sorted out)
    (assigned_prop_flag right canonical' sorted' out').
Qed.

(** The same relation for the body sort of a lambda. *)
Lemma lambda_assigned_prop_flag Γ na sa sb A B b T r :
  Σ ⨾ Γ ⊢ tLambda na sa sb A B b : T -> Σ ⨾ Γ ⊢ T : tSort r ->
  Sort.is_propositional r = Sort.is_propositional sb.
Proof.
  intros typed sorted.
  destruct (inversion_tLambda typed) as [dom [codom body]].
  pose proof (canonical := type_Lambda _ _ _ _ _ _ _ _ dom codom body).
  pose proof (flag := assigned_prop_flag typed canonical sorted
    (type_Prod _ _ _ _ _ _ _ dom codom)).
  now rw product_prop_flag in flag.
Qed.
(** Compare the original syntax using typings of the two instantiations.
    The original raw nodes stay fixed as the induction traverses them. *)
Definition substituted_model_comparison t u : Type :=
  forall Γ Δ depth σ τ T U s r,
    closedn depth t -> closedn depth u ->
    normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
    Σ ⨾ Γ ⊢ t.[σ] : T -> Σ ⨾ Δ ⊢ u.[τ] : U ->
    Σ ⨾ Γ ⊢ T : tSort s -> Σ ⨾ Δ ⊢ U : tSort r ->
    (Sort.is_propositional s = Sort.is_propositional r) ×
    (eqb_term (model_sort_view t) (model_sort_view u) = true).

(** Closed atomic observations with identical instantiated subjects are
    compared by transporting the second typing to the first context. *)
Lemma substituted_model_identical t :
  (forall σ τ, t.[σ] = t.[τ]) -> substituted_model_comparison t t.
Proof.
  intros identical Γ Δ depth σ τ T U s r _ _ move keep typed typed' sorted sorted'.
  rewrite -(identical σ τ) in typed'.
  split; [|apply compare_model_views_refl].
  exact (assigned_prop_flag typed (normal_ctx_move_typing wfΣ move typed') sorted
    (normal_ctx_move_typing wfΣ move sorted')).
Qed.

(** Both occurrences of the same raw variable use the pointwise invariant. *)
Lemma substituted_model_rel i :
  substituted_model_comparison (tRel i) (tRel i).
Proof.
  intros Γ Δ depth σ τ T U s r sc _ move keep typed typed' sorted sorted'.
  cbn [closedn] in sc. apply Nat.ltb_lt in sc.
  split; [|apply compare_model_views_refl].
  exact (substituted_rel_prop_flag _ _ _ _ _ _ _ _ _ _ keep sc typed typed' sorted sorted').
Qed.

(** The two raw lets are compared by zeta substitution on their typings.
    Their result flags come from the instantiated bodies. *)
Lemma substituted_model_let na na' sd sd' value value' A A' body body' T T' :
  ea value = ea value' ->
  substituted_model_comparison value value' ->
  substituted_model_comparison body body' ->
  substituted_model_comparison
    (tLetIn na sd value A body T) (tLetIn na' sd' value' A' body' T').
Proof.
  intros erased values bodies Γ Δ depth σ τ X Y sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [/andP [/andP [vclosed Aclosed] bclosed] Tclosed].
  move/andP: sc' => [/andP [/andP [vclosed' Aclosed'] bclosed'] Tclosed'].
  rw !inst_letin in typed, typed'.
  destruct (let_zeta_typed_flags _ _ _ _ _ _ _ _ _ typed sorted)
    as [vty [Aty [r [bty [Tty eqL]]]]].
  destruct (let_zeta_typed_flags _ _ _ _ _ _ _ _ _ typed' sorted')
    as [vty' [Aty' [r' [bty' [Tty' eqR]]]]].
  destruct (values Γ Δ depth σ τ _ _ _ _
    vclosed vclosed' move keep vty vty' Aty Aty') as [same_v views_v].
  have next := substituted_prop_flags_extend _ _ _ _ _ _ _ _ _ _ _
    keep (substituted_prop_flags_erasure _ _ _ _ _ _ _ keep erased)
    vty vty' Aty Aty' same_v.
  rw !subst_let_body in bty, bty', Tty, Tty'.
  destruct (bodies Γ Δ (S depth) _ _ _ _ _ _
    bclosed bclosed' move next bty bty' Tty Tty') as [same_b views_b].
  split.
  - now rw eqL eqR.
  - cbn [model_sort_view eqb_term]. now rw views_v views_b.
Qed.

(** Compare the domain of a product or lambda and extend both
    substitutions under its binder. *)
Local Lemma copied_assumption_contexts Γ Δ depth σ τ na na' A B s r :
  normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
  ea A = ea B ->
  Σ ⨾ Γ ⊢ A.[σ] : tSort s -> Σ ⨾ Δ ⊢ B.[τ] : tSort r ->
  wf_local Σ (Γ ,, vass na s A.[σ]) -> wf_local Σ (Δ ,, vass na' r B.[τ]) ->
  normal_ctx_move Σ (Γ ,, vass na s A.[σ]) (Δ ,, vass na' r B.[τ]) ×
  substituted_prop_flags (Γ ,, vass na s A.[σ]) (Δ ,, vass na' r B.[τ])
    (S depth) (⇑ σ) (⇑ τ).
Proof.
  intros move keep eras L R wfL wfR.
  pose proof (same := substituted_prop_flags_erasure _ _ _ _ _ _ _ keep eras).
  pose proof (R' := normal_ctx_move_typing wfΣ move R).
  assert (codes : Chain Σ Γ A.[σ] B.[τ]).
  { eapply TemplateConversionTwoContextsMovableEntries.movable_erased_type_chain;
      try eassumption. exact (comparison_neutral_injectivity hComparison). }
  split.
  - exact (normal_ctx_move_vass_chain wfΣ move wfL wfR codes).
  - exact (substituted_prop_flags_under_assumptions _ _ _ _ _ _ _ _ _ _ _
      keep wfL wfR L R (chain_prop_flag codes L R')).
Qed.

(** The codomain's sorting determines the model flag of a product. *)
Lemma substituted_model_prod na na' sa sa' sb sb' A A' B B' :
  ea A = ea A' -> ea B = ea B' ->
  substituted_model_comparison A A' ->
  substituted_model_comparison B B' ->
  substituted_model_comparison (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros erasA erasB domains codomains Γ Δ depth σ τ X Y sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [Acl Bcl]. move/andP: sc' => [Acl' Bcl'].
  rw !inst_prod in typed, typed'.
  destruct (inversion_tProd typed) as [dom codom].
  destruct (inversion_tProd typed') as [dom' codom'].
  pose proof (LA := conv_boundary_vass_typ dom).
  pose proof (RA := conv_boundary_vass_typ dom').
  destruct (annotated_typing_boundary (wfΣ := wfΣ) LA) as [sLA LAS].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) RA) as [sRA RAS].
  destruct (domains Γ Δ depth σ τ _ _ _ _ Acl Acl' move keep LA RA LAS RAS) as [_ views_A].
  destruct (copied_assumption_contexts _ _ _ _ _ _ _ _ _ _ _ move keep erasA LA RA
      (typing_wf_local codom) (typing_wf_local codom')) as [move' keep'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) codom) as [sLB LBS].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) codom') as [sRB RBS].
  destruct (codomains _ _ (S depth) _ _ _ _ _ _ Bcl Bcl' move' keep' codom codom' LBS RBS)
    as [_ views_B].
  pose proof (sameB := substituted_prop_flags_erasure _ _ _ _ _ _ _ keep' erasB).
  pose proof (flags := erased_code_prop_flag move' sameB codom codom').
  split.
  - pose proof (L := type_Prod _ _ _ _ _ _ _ dom codom).
    pose proof (R := type_Prod _ _ _ _ _ _ _ dom' codom').
    have Ls : Σ ⨾ Γ ⊢ tSort (Sort.sort_of_product sa sb)
         : tSort (Sort.super (Sort.sort_of_product sa sb)).
    { apply type_Sort; [exact (typing_wf_local L)|exact (typing_wf_sort wfΣ L)]. }
    have Rs : Σ ⨾ Δ ⊢ tSort (Sort.sort_of_product sa' sb')
         : tSort (Sort.super (Sort.sort_of_product sa' sb')).
    { apply type_Sort; [exact (typing_wf_local R)|exact (typing_wf_sort wfΣ R)]. }
    rw (assigned_prop_flag typed L sorted Ls) (assigned_prop_flag typed' R sorted' Rs).
    by destruct (Sort.sort_of_product sa sb), (Sort.sort_of_product sa' sb').
  - apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
    now rw flags (eqb_term_spec _ _ views_A) (eqb_term_spec _ _ views_B).
Qed.

(** At a lambda, compare the domains in the ambient contexts and the
    bodies in the related contexts extended by the two binders. *)
Lemma substituted_model_lambda na na' sa sa' sb sb' A A' B B' b b' :
  ea A = ea A' ->
  substituted_model_comparison A A' ->
  substituted_model_comparison b b' ->
  substituted_model_comparison (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  intros erasA domains bodies Γ Δ depth σ τ X Y sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [/andP [Acl _] bcl]. move/andP: sc' => [/andP [Acl' _] bcl'].
  rw !inst_lam in typed, typed'.
  destruct (inversion_tLambda typed) as [dom [codom body]].
  destruct (inversion_tLambda typed') as [dom' [codom' body']].
  pose proof (LA := conv_boundary_vass_typ dom).
  pose proof (RA := conv_boundary_vass_typ dom').
  destruct (annotated_typing_boundary (wfΣ := wfΣ) LA) as [sLA LAS].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) RA) as [sRA RAS].
  destruct (domains Γ Δ depth σ τ _ _ _ _ Acl Acl' move keep LA RA LAS RAS) as [_ views_A].
  destruct (copied_assumption_contexts _ _ _ _ _ _ _ _ _ _ _ move keep erasA LA RA
      (typing_wf_local codom) (typing_wf_local codom')) as [move' keep'].
  destruct (bodies _ _ (S depth) _ _ _ _ _ _ bcl bcl' move' keep' body body' codom codom')
    as [flags views_b].
  split.
  - now rw (lambda_assigned_prop_flag _ _ _ _ _ _ _ _ _ typed sorted)
      (lambda_assigned_prop_flag _ _ _ _ _ _ _ _ _ typed' sorted').
  - apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
    now rw flags (eqb_term_spec _ _ views_A) (eqb_term_spec _ _ views_b).
Qed.

(** At an application, the compared heads determine the stored result
    flags. Their products are sorted directly by the application premises. *)
Lemma substituted_model_app na na' sa sa' sb sb' A A' B B' f f' a a' :
  substituted_model_comparison f f' ->
  substituted_model_comparison a a' ->
  substituted_model_comparison
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f' a').
Proof.
  intros heads args Γ Δ depth σ τ X Y sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [/andP [/andP [Aclosed Bclosed] fclosed] aclosed].
  move/andP: sc' => [/andP [/andP [Aclosed' Bclosed'] fclosed'] aclosed'].
  rw !inst_app in typed, typed'.
  destruct (inversion_tApp typed) as [dom [codom [head arg]]].
  destruct (inversion_tApp typed') as [dom' [codom' [head' arg']]].
  destruct (heads Γ Δ depth σ τ _ _ _ _
    fclosed fclosed' move keep head head'
    (type_Prod _ _ _ _ _ _ _ dom codom) (type_Prod _ _ _ _ _ _ _ dom' codom'))
    as [flags view_h].
  destruct (args Γ Δ depth σ τ _ _ _ _
    aclosed aclosed' move keep arg arg'
    (conv_boundary_vass_typ dom) (conv_boundary_vass_typ dom')) as [_ view_a].
  rw !product_prop_flag in flags.
  split.
  - now rw (app_assigned_prop_flag _ _ _ _ _ _ _ _ _ _ typed sorted)
      (app_assigned_prop_flag _ _ _ _ _ _ _ _ _ _ typed' sorted').
  - apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
    now rw flags (eqb_term_spec _ _ view_h) (eqb_term_spec _ _ view_a).
Qed.

(** Compare typed argument lists using their individual typing witnesses. *)
Lemma substituted_model_args Γ Δ depth σ τ args args' :
  normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
  All2 substituted_model_comparison args args' ->
  forallb (closedn depth) args -> forallb (closedn depth) args' ->
  All (fun a => ∑ T, Σ ⨾ Γ ⊢ a : T) (map (inst σ) args) ->
  All (fun a => ∑ T, Σ ⨾ Δ ⊢ a : T) (map (inst τ) args') ->
  forallb2 eqb_term (map model_sort_view args) (map model_sort_view args').
Proof.
  intros move keep comps.
  induction comps as [|a a' args args' cmp cmps IH];
    intros closed closed' typed typed'; [reflexivity|].
  move/andP: closed => [ac rest]. move/andP: closed' => [ac' rest'].
  depelim typed. depelim typed'.
  destruct s as [A sty]. destruct s0 as [A' sty'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) sty) as [r sA].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) sty') as [r' sA'].
  destruct (cmp Γ Δ depth σ τ _ _ _ _ ac ac' move keep sty sty' sA sA')
    as [_ view].
  cbn. rw view. now apply IH.
Qed.

(** The type of a saturated inductive node is a sort. Its assigned type
    always has informative sort, independently of the index terms. *)
Lemma substituted_model_ind ind u args args' :
  All2 substituted_model_comparison args args' ->
  substituted_model_comparison (tInd ind u args) (tInd ind u args').
Proof.
  intros comps Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  cbn [inst] in typed, typed'.
  destruct (inversion_tInd typed) as [m [d [wfL [decl [cons argL]]]]].
  destruct (inversion_tInd typed') as [m' [d' [wfR [decl' [cons' argR]]]]].
  pose proof (canonical := type_Ind _ _ _ _ _ _ _ wfL decl cons argL).
  pose proof (canonical' := type_Ind _ _ _ _ _ _ _ wfR decl' cons' argR).
  have sortL : Σ ⨾ Γ ⊢ tSort d.(ind_sort)@[u] : tSort (Sort.super (d.(ind_sort)@[u])).
  { apply type_Sort; [exact wfL|exact (typing_wf_sort wfΣ canonical)]. }
  have sortR : Σ ⨾ Δ ⊢ tSort d'.(ind_sort)@[u] : tSort (Sort.super (d'.(ind_sort)@[u])).
  { apply type_Sort; [exact wfR|exact (typing_wf_sort wfΣ canonical')]. }
  split.
  - rw (assigned_prop_flag typed canonical sorted sortL)
      (assigned_prop_flag typed' canonical' sorted' sortR).
    by destruct (d.(ind_sort)@[u]), (d'.(ind_sort)@[u]).
  - cbn [model_sort_view eqb_term].
    rw !ReflectEq.eqb_refl /=.
    exact (substituted_model_args _ _ _ _ _ _ _ move keep comps sc sc'
      (PCUICAlphaAdmissible.ctx_inst_args_typed argL) (PCUICAlphaAdmissible.ctx_inst_args_typed argR)).
Qed.

(** The declared inductive sort determines a constructor's result flag. *)
Lemma substituted_model_construct ind i u args args' :
  All2 substituted_model_comparison args args' ->
  substituted_model_comparison (tConstruct ind i u args) (tConstruct ind i u args').
Proof.
  intros comps Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  cbn [inst] in typed, typed'.
  destruct (inversion_tConstruct typed) as [m [d [c [wfL [decl [cons argL]]]]]].
  destruct (inversion_tConstruct typed') as [m' [d' [c' [wfR [decl' [cons' argR]]]]]].
  pose proof (canonical := type_Construct _ _ _ _ _ _ _ _ _ wfL decl cons argL).
  pose proof (canonical' := type_Construct _ _ _ _ _ _ _ _ _ wfR decl' cons' argR).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical) as [r sortL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical') as [r' sortR].
  split.
  - rw (assigned_prop_flag typed canonical sorted sortL)
      (assigned_prop_flag typed' canonical' sorted' sortR).
    unfold cstr_node_type in sortL, sortR.
    destruct (inversion_tInd sortL) as [md [id [wL [hL [cuL argsL]]]]].
    destruct (inversion_tInd sortR) as [md' [id' [wR [hR [cuR argsR]]]]].
    assert (decls : md' = md /\ id' = id).
    { exact (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hL)
        (declared_inductive_to_gen (wfΣ := wfΣ) hR)). }
    destruct decls as [<- <-].
    pose proof (codL := type_Ind _ _ _ _ _ _ _ wL hL cuL argsL).
    pose proof (codR := type_Ind _ _ _ _ _ _ _ wR hR cuR argsR).
    exact (eq_trans (direct_eq_sort_propositional _ _ _
        (sort_of_type_compare wfΣ hNorm hInj sortL codL))
      (eq_sym (direct_eq_sort_propositional _ _ _
        (sort_of_type_compare wfΣ hNorm hInj sortR codR)))).
  - cbn [model_sort_view eqb_term].
    rw !ReflectEq.eqb_refl /=.
    exact (substituted_model_args _ _ _ _ _ _ _ move keep comps sc sc'
      (PCUICAlphaAdmissible.ctx_inst_args_typed argL) (PCUICAlphaAdmissible.ctx_inst_args_typed argR)).
Qed.

(** The model observes the projected record and the result sort family. *)
Lemma substituted_model_proj p u u' args args' s s' c c' :
  substituted_model_comparison c c' ->
  substituted_model_comparison (tProj p u args s c) (tProj p u' args' s' c').
Proof.
  intros comp Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [_ cclosed]. move/andP: sc' => [_ cclosed'].
  cbn [inst] in typed, typed'.
  destruct (projection_assigned_prop_flags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    typed typed' sorted sorted') as [same flag].
  destruct (inversion_tProj typed) as [md [id [cd [pd [decl [cu [scrut rest]]]]]]].
  destruct (inversion_tProj typed') as [md' [id' [cd' [pd' [decl' [cu' [scrut' rest']]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) scrut) as [r scrutT].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) scrut') as [r' scrutT'].
  destruct (comp Γ Δ depth σ τ _ _ _ _ cclosed cclosed' move keep scrut scrut' scrutT scrutT')
    as [_ view].
  split; [exact same|].
  apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
  now rw flag (eqb_term_spec _ _ view).
Qed.

(** A sort lifts a code but leaves the flag of its assigned type unchanged.
    Both assignments type the code at a universe, which itself is informative. *)
Local Lemma universe_lift_prop_flag Γ s s' A T r :
  Σ ⨾ Γ ⊢ tUp s s' A : T -> Σ ⨾ Γ ⊢ T : tSort r ->
  (Σ ⨾ Γ ⊢ A : tSort s) × (Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s)) ×
  (Sort.is_propositional r = Sort.is_propositional (Sort.super s)).
Proof.
  intros ty sortT.
  destruct (inversion_tUp ty) as [tyA [well le]].
  have canonical := type_Up _ _ _ _ _ (typing_tUp_cumulative ty) tyA well le.
  have sortL : Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s).
  { apply type_Sort; [exact (typing_wf_local tyA)|exact (typing_wf_sort wfΣ tyA)]. }
  have sortR : Σ ⨾ Γ ⊢ tSort s' : tSort (Sort.super s').
  { apply type_Sort; [exact (typing_wf_local tyA)|exact well]. }
  split; [exact tyA|split; [exact sortL|]].
  rw (assigned_prop_flag ty canonical sortT sortR).
  by destruct s, s'.
Qed.

Lemma substituted_model_up_l s s' A b :
  substituted_model_comparison A b ->
  substituted_model_comparison (tUp s s' A) b.
Proof.
  intros comp Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  cbn [inst] in typed.
  destruct (universe_lift_prop_flag _ _ _ _ _ _ typed sorted) as [code [sortT flag]].
  destruct (comp Γ Δ depth σ τ _ _ _ _ sc sc' move keep code typed' sortT sorted')
    as [matched view].
  exact (eq_trans flag matched, view).
Qed.

Lemma substituted_model_up_r a s s' B :
  substituted_model_comparison a B ->
  substituted_model_comparison a (tUp s s' B).
Proof.
  intros comp Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  cbn [inst] in typed'.
  destruct (universe_lift_prop_flag _ _ _ _ _ _ typed' sorted') as [code [sortT flag]].
  destruct (comp Γ Δ depth σ τ _ _ _ _ sc sc' move keep typed code sorted sortT)
    as [matched view].
  exact (eq_trans matched (eq_sym flag), view).
Qed.

Lemma substituted_model_upa_l Tf s f b :
  substituted_model_comparison f b ->
  substituted_model_comparison (tUpA Tf s f) b.
Proof.
  intros comp Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc => [_ fclosed].
  cbn [inst] in typed.
  destruct (arity_lift_prop_flag _ _ _ _ _ _ typed sorted) as [r [head [sortT flag]]].
  destruct (comp Γ Δ depth σ τ _ _ _ _ fclosed sc' move keep head typed' sortT sorted')
    as [matched view].
  exact (eq_trans (eq_sym flag) matched, view).
Qed.

Lemma substituted_model_upa_r a Tg s g :
  substituted_model_comparison a g ->
  substituted_model_comparison a (tUpA Tg s g).
Proof.
  intros comp Γ Δ depth σ τ T U sx sy sc sc' move keep typed typed' sorted sorted'.
  move/andP: sc' => [_ gclosed].
  cbn [inst] in typed'.
  destruct (arity_lift_prop_flag _ _ _ _ _ _ typed' sorted') as [r [head [sortT flag]]].
  destruct (comp Γ Δ depth σ τ _ _ _ _ sc gclosed move keep typed head sorted sortT)
    as [matched view].
  exact (eq_trans matched flag, view).
Qed.

(** Compare the declarations of two copied recursive blocks before
    entering either recursive context. *)
Local Lemma substituted_fix_types Γ Δ depth σ τ ds ds' :
  normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
  All2 (fun (d d' : BasicAst.def sort term) => ea d.(dtype) = ea d'.(dtype) ×
    substituted_model_comparison d.(dtype) d'.(dtype)) ds ds' ->
  All (fun d => closedn depth d.(dtype)) ds ->
  All (fun d => closedn depth d.(dtype)) ds' ->
  All (fun d => Σ ⨾ Γ ⊢ d.(dtype).[σ] : tSort d.(dsort)) ds ->
  All (fun d => Σ ⨾ Δ ⊢ d.(dtype).[τ] : tSort d.(dsort)) ds' ->
  All2 (fun d d' => Chain Σ Γ d.(dtype).[σ] d'.(dtype).[τ] ×
      (eqb_term (model_sort_view d.(dtype)) (model_sort_view d'.(dtype)) = true))
    ds ds'.
Proof.
  intros move keep pairs cl cl' h h'.
  pose proof (typed := All2_All_mix_right h' (All2_All_mix_left h pairs)).
  pose proof (scoped := All2_All_mix_right cl' (All2_All_mix_left cl typed)).
  eapply All2_impl; [exact scoped|].
  intros d d' [[ld [[ty [e cmp]] ty']] rd].
  pose proof (erased := substituted_prop_flags_erasure _ _ _ _ _ _ _ keep e).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ty) as [s sL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ty') as [r sR].
  destruct (cmp Γ Δ depth σ τ _ _ _ _ ld rd move keep ty ty' sL sR) as [_ views].
  split; [|exact views].
  pose proof (tyR := normal_ctx_move_typing wfΣ move ty').
  eapply TemplateConversionTwoContextsMovableEntries.movable_erased_type_chain;
    try eassumption. exact (comparison_neutral_injectivity hComparison).
Qed.

(** Type chains align the recursive contexts, and their fresh bindings
    become the new entries of the paired substitutions. *)
Local Lemma substituted_fix_contexts Γ Δ depth σ τ ds ds' :
  normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
  wf_local Σ (Γ ,,, fix_context ds) -> wf_local Σ (Δ ,,, fix_context ds') ->
  All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) ds ds' ->
  normal_ctx_move Σ (Γ ,,, fix_context ds) (Δ ,,, fix_context ds') ×
  substituted_prop_flags (Γ ,,, fix_context ds) (Δ ,,, fix_context ds')
    (#|ds| + depth)%nat (up #|ds| σ) (up #|ds'| τ).
Proof.
  intros move keep hx hy types.
  pose proof (len := All2_length types).
  assert (move' : normal_ctx_move Σ (Δ ,,, fix_context ds') (Γ ,,, fix_context ds)).
  { exact (fix_context_gen_move wfΣ ds ds' [] []
      (normal_ctx_move_sym (wf_local_app_l _ _ _ hy) move) eq_refl hx hy
      (All2_impl types (fun d d' ch => chain_move wfΣ (normal_ctx_move_sym
        (wf_local_app_l _ _ _ hy) move) (chain_sym ch)))). }
  split; [exact (normal_ctx_move_sym hx move')|].
  assert (len' : #|fix_context ds| = #|fix_context ds'|) by now rw !fix_context_length.
  pose proof (flags := substituted_prop_flags_under_context _ _ _ _ _ _ _ keep len' hx move').
  rw fix_context_length in flags.
  now rw -len.
Qed.

(** Compare the copied bodies once their recursive contexts are available. *)
Local Lemma substituted_fix_bodies Γ Δ depth σ τ ds ds' :
  normal_ctx_move Σ Γ Δ -> substituted_prop_flags Γ Δ depth σ τ ->
  All2 (fun (d d' : BasicAst.def sort term) =>
    substituted_model_comparison d.(dbody) d'.(dbody)) ds ds' ->
  All (fun d => closedn depth d.(dbody)) ds ->
  All (fun d => closedn depth d.(dbody)) ds' ->
  All (fun d => ∑ T, Σ ⨾ Γ ⊢ d.(dbody).[σ] : T) ds ->
  All (fun d => ∑ T, Σ ⨾ Δ ⊢ d.(dbody).[τ] : T) ds' ->
  All2 (fun d d' => eqb_term
    (model_sort_view d.(dbody)) (model_sort_view d'.(dbody)) = true) ds ds'.
Proof.
  intros move keep comps cl cl' h h'.
  pose proof (typed := All2_All_mix_right h' (All2_All_mix_left h comps)).
  pose proof (scoped := All2_All_mix_right cl' (All2_All_mix_left cl typed)).
  eapply All2_impl; [exact scoped|].
  intros d d' [[ld [[[T ty] cmp] [T' ty']]] rd].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ty) as [s sL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ty') as [r sR].
  exact (cmp Γ Δ depth σ τ T T' s r ld rd move keep ty ty' sL sR).2.
Qed.

Lemma substituted_model_fix ds ds' i :
  All2 (fun d d' => (ea d.(dtype) = ea d'.(dtype)) ×
      substituted_model_comparison d.(dtype) d'.(dtype) ×
      substituted_model_comparison d.(dbody) d'.(dbody)) ds ds' ->
  substituted_model_comparison (tFix ds i) (tFix ds' i).
Proof.
  intros paired Γ Δ depth σ τ X Y sx sy sc sc' move keep L R sX sY.
  pose (bodyL := up #|ds| σ). pose (bodyR := up #|ds'| τ).
  pose (instL := map_def (S := sort) (inst σ) (inst bodyL)).
  pose (instR := map_def (S := sort) (inst τ) (inst bodyR)).
  pose (defsL := map instL ds). pose (defsR := map instR ds').
  change (forallb (test_def (closedn depth) (closedn (#|ds| + depth)%nat)) ds = true) in sc.
  change (forallb (test_def (closedn depth) (closedn (#|ds'| + depth)%nat)) ds' = true) in sc'.
  pose proof (closedL := forallb_All _ _ sc).
  pose proof (closedR := forallb_All _ _ sc').
  change (Σ ⨾ Γ ⊢ tFix defsL i : X) in L.
  change (Σ ⨾ Δ ⊢ tFix defsR i : Y) in R.
  destruct (inversion_tFix L) as [dL [wfL [guardL [atL [typesL [bodiesL [shapeL obsL]]]]]]].
  destruct (inversion_tFix R) as [dR [wfR [guardR [atR [typesR [bodiesR [shapeR obsR]]]]]]].
  pose proof (canonicalL := type_Fix _ _ _ _ _ wfL guardL atL typesL bodiesL shapeL obsL).
  pose proof (canonicalR := type_Fix _ _ _ _ _ wfR guardR atR typesR bodiesR shapeR obsR).
  pose proof (sortL := on_def_type_typing Σ typesL).
  pose proof (sortR := on_def_type_typing Σ typesR).
  assert (tyPairs : All2 (fun d d' => Chain Σ Γ d.(dtype).[σ] d'.(dtype).[τ] ×
    eqb_term (model_sort_view d.(dtype)) (model_sort_view d'.(dtype)) = true) ds ds').
  { eapply substituted_fix_types; [exact move|exact keep| | | | |].
    - exact (All2_impl paired (fun _ _ h => (h.1,h.2.1))).
    - exact (All_impl closedL (fun _ h => proj1 (proj1 (andb_true_iff _ _) h))).
    - exact (All_impl closedR (fun _ h => proj1 (proj1 (andb_true_iff _ _) h))).
    - exact (All_map_inv _ _ _ sortL).
    - exact (All_map_inv _ _ _ sortR). }
  pose proof (chains := All2_impl tyPairs (fun _ _ h => h.1)).
  assert (mapChains : All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) defsL defsR)
    by exact (All2_map (f := instL) (g := instR) chains).
  pose proof (len := All2_length paired).
  pose proof (ctxL := wf_local_fix_context wfL bodiesL).
  pose proof (ctxR := wf_local_fix_context wfR bodiesR).
  destruct (substituted_fix_contexts _ _ _ _ _ _ _ move keep ctxL ctxR mapChains)
    as [recMove recFlags].
  unfold defsL, defsR in recFlags. rw !length_map in recFlags.
  assert (bodyViews : All2 (fun d d' => eqb_term
      (model_sort_view d.(dbody)) (model_sort_view d'.(dbody)) = true) ds ds').
  { eapply substituted_fix_bodies; [exact recMove|exact recFlags| | | | |].
    - exact (All2_impl paired (fun _ _ h => h.2.2)).
    - exact (All_impl closedL (fun _ h => proj2 (proj1 (andb_true_iff _ _) h))).
    - rw len. exact (All_impl closedR (fun _ h => proj2 (proj1 (andb_true_iff _ _) h))).
    - eapply All_impl; [exact (All_map_inv _ _ _ (PCUICErasureNormalDeterminism.def_body_typing bodiesL))|].
      intros d ty. eexists. exact ty.
    - eapply All_impl; [exact (All_map_inv _ _ _ (PCUICErasureNormalDeterminism.def_body_typing bodiesR))|].
      intros d ty. eexists. exact ty. }
  split.
  - pose proof (tyL := All_nth_error _ _ _ _ _ sortL atL).
    pose proof (tyR := All_nth_error _ _ _ _ _ sortR atR).
    rw (assigned_prop_flag L canonicalL sX tyL) (assigned_prop_flag R canonicalR sY tyR).
    exact (chain_prop_flag (All2_nth_error _ _ _ mapChains atL atR)
      tyL (normal_ctx_move_typing wfΣ move tyR)).
  - cbn [model_sort_view eqb_term].
    rw ReflectEq.eqb_refl /=.
    apply All2_forallb2, All2_map.
    eapply All2_impl; [exact (All2_All2_mix _ _ tyPairs bodyViews)|].
    intros d d' [views body]. apply box. cbn. now rw views.2 body.
Qed.

(** Primitive literals, including the array primitive, have informative
    assigned types. Their model view is the common placeholder. *)
Local Lemma prim_assigned_informative Γ p T s :
  Σ ⨾ Γ ⊢ tPrim p : T -> Σ ⨾ Γ ⊢ T : tSort s ->
  Sort.is_propositional s = false.
Proof.
  intros typed sorted.
  destruct (inversion_tPrim typed) as [c [cd [w [registered [decl [inv hyps]]]]]].
  pose proof (canonical := type_Prim _ _ _ _ _ w registered decl inv hyps).
  destruct p as [tag m]. destruct m as [i|f|st|a].
  1-3: cbn in inv; destruct inv as [ctype cbody cuniv];
    assert (canonical_sort : Σ ⨾ Γ ⊢ tConst c [] : tSort (subst_instance_sort [] Sort.type0)) by
      (change (tSort (subst_instance_sort [] Sort.type0)) with ((tSort Sort.type0)@[[]]);
       rw -ctype; refine (type_Const _ _ c [] _ w decl _);
       rw cuniv; reflexivity);
    exact (assigned_prop_flag typed canonical sorted canonical_sort).
  exact (assigned_prop_flag typed canonical sorted
    (prim_type_array_sorting (wfΣ := wfΣ) w decl inv hyps)).
Qed.

Lemma substituted_model_prim p p' :
  substituted_model_comparison (tPrim p) (tPrim p').
Proof.
  intros Γ Δ depth σ τ T U sx sy sc sc' move keep L R sX sY.
  split; [|reflexivity]. cbn [inst] in L, R.
  now rw (prim_assigned_informative _ _ _ _ L sX)
    (prim_assigned_informative _ _ _ _ R sY).
Qed.

Lemma substituted_model_str n p e e' :
  substituted_model_comparison e e' ->
  substituted_model_comparison (tStr n p e) (tStr n p e').
Proof.
  intros ih Γ Δ depth σ τ T U sx sy sc sc' move keep L R sX sY.
  cbn [inst] in L, R.
  destruct (inversion_tStr L) as [eL [regL shapeL]].
  destruct (inversion_tStr R) as [eR [regR shapeR]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) eL) as [s sL].
  pose proof (sR := normal_ctx_move_typing wfΣ
    (normal_ctx_move_sym (typing_wf_local R) move) sL).
  split.
  - exact (eq_trans (assigned_prop_flag L (type_Str _ _ _ _ _ eL regL shapeL) sX sL)
      (eq_sym (assigned_prop_flag R (type_Str _ _ _ _ _ eR regR shapeR) sY sR))).
  - cbn [closedn] in sc, sc'.
    destruct (ih _ _ _ _ _ _ _ _ _ sc sc' move keep eL eR sL sR) as [_ viewed].
    apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
    now rw (eqb_term_spec _ _ viewed).
Qed.

(** The model view discards cofixpoints. Their selected declarations
    still determine the flag used when they occur as application heads. *)
Lemma substituted_model_cofix ds ds' i :
  All2 (fun (d d' : BasicAst.def sort term) => ea d.(dtype) = ea d'.(dtype)) ds ds' ->
  substituted_model_comparison (tCoFix ds i) (tCoFix ds' i).
Proof.
  intros paired Γ Δ depth σ τ X Y sx sy sc sc' move keep L R sX sY.
  pose (instL := map_def (S := sort) (inst σ) (inst (up #|ds| σ))).
  pose (instR := map_def (S := sort) (inst τ) (inst (up #|ds'| τ))).
  change (Σ ⨾ Γ ⊢ tCoFix (map instL ds) i : X) in L.
  change (Σ ⨾ Δ ⊢ tCoFix (map instR ds') i : Y) in R.
  destruct (inversion_tCoFix L) as [dL [wfL [guardL [atL [typesL [bodiesL shapeL]]]]]].
  destruct (inversion_tCoFix R) as [dR [wfR [guardR [atR [typesR [bodiesR shapeR]]]]]].
  pose proof (canonicalL := type_CoFix _ _ _ _ _ wfL guardL atL typesL bodiesL shapeL).
  pose proof (canonicalR := type_CoFix _ _ _ _ _ wfR guardR atR typesR bodiesR shapeR).
  pose proof (sortL := All_nth_error _ _ _ _ _ (on_def_type_typing Σ typesL) atL).
  pose proof (sortR := All_nth_error _ _ _ _ _ (on_def_type_typing Σ typesR) atR).
  split; [|reflexivity].
  rw (assigned_prop_flag L canonicalL sX sortL) (assigned_prop_flag R canonicalR sY sortR).
  assert (erased : ea dL.(dtype) = ea dR.(dtype)).
  { rw nth_error_map in atL. rw nth_error_map in atR.
    destruct (nth_error ds i) as [d|] eqn:lev; [|discriminate atL].
    destruct (nth_error ds' i) as [d'|] eqn:rev; [|discriminate atR].
    injection atL as <-. injection atR as <-.
    exact (substituted_prop_flags_erasure _ _ _ _ _ _ _ keep
      (All2_nth_error _ _ _ paired lev rev)). }
  exact (erased_code_prop_flag move erased sortL sortR).
Qed.

(** Compare two erased lists using the induction hypotheses on the left. *)
Local Lemma same_erased_argument_pairs args args' :
  All (fun a => forall a', ea a = ea a' -> substituted_model_comparison a a') args ->
  map ea args = map ea args' ->
  All2 substituted_model_comparison args args'.
Proof.
  intros IH. induction IH in args' |- *; destruct args'; cbn; try discriminate.
  - intros _. constructor.
  - intro e. injection e as hd tl. constructor; [exact (p _ hd)|exact (IHIH _ tl)].
Qed.

(** The recursive block readback exposes separate induction hypotheses
    for each declared type and each body. *)
Local Lemma same_erased_definition_pairs ds ds' :
  tFixProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u)
    (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) ds ->
  map erase_def ds = map erase_def ds' ->
  All2 (fun (d d' : BasicAst.def sort term) => ea d.(dtype) = ea d'.(dtype) ×
    substituted_model_comparison d.(dtype) d'.(dtype) ×
    substituted_model_comparison d.(dbody) d'.(dbody)) ds ds'.
Proof.
  intros IH. induction IH in ds' |- *; destruct ds'; cbn; try discriminate.
  - intros _. constructor.
  - intro e. injection e as _ et eb _ tl. constructor; [|exact (IHIH _ tl)].
    exact (et,(p.1 _ et,p.2 _ eb)).
Qed.

(** In the structural walk, strip the right term's leading lifts without
    changing its view or strengthening the hypotheses for the left term. *)
Local Lemma peel_right_model_lifts t u :
  (forall v, (forall s s' A, v <> tUp s s' A) ->
    (forall T s f, v <> tUpA T s f) ->
    ea t = ea v -> substituted_model_comparison t v) ->
  ea t = ea u -> substituted_model_comparison t u.
Proof.
  intros compare. induction u; intro erased.
  all: try solve [apply compare; [discriminate|discriminate|exact erased]].
  - apply substituted_model_up_r. exact (IHu erased).
  - apply substituted_model_upa_r. exact (IHu2 erased).
Qed.

(** The case clause needs its own typed alignment of branch contexts.
    The rest of the comparison is a structural walk over the raw syntax. *)
Local Lemma same_erased_term_comparison
  (case_walk : forall ci p c brs,
    tCasePredProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u)
      (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) p ->
    (forall u, ea c = ea u -> substituted_model_comparison c u) ->
    tCaseBrsProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) brs ->
    forall p' c' brs', ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
    substituted_model_comparison (tCase ci p c brs) (tCase ci p' c' brs')) :
  forall t u, ea t = ea u -> substituted_model_comparison t u.
Proof.
  induction t using term_forall_list_ind.
  all: intros rhs same.
  17: apply substituted_model_up_l; now apply IHt.
  17: apply substituted_model_upa_l; now apply IHt2.
  all: revert same; apply peel_right_model_lifts; intros v no_up no_upa same;
    destruct v; try solve [exfalso; eapply no_up; reflexivity];
    try solve [exfalso; eapply no_upa; reflexivity];
    cbn [erase_annotations] in same; try discriminate.
  - injection same as <-. apply substituted_model_rel.
  - intros Γ Δ depth σ τ T U sx sy sc sc' move keep L R sX sY.
    exact (False_rect _ (PCUICAlphaAdmissible.typing_tVar_absurd L)).
  - intros Γ Δ depth σ τ T U sx sy sc sc' move keep L R sX sY.
    exact (False_rect _ (PCUICAlphaAdmissible.typing_tEvar_absurd L)).
  - injection same as <-. apply substituted_model_identical. reflexivity.
  - injection same as _ left right. apply substituted_model_prod;
      try eassumption; [now apply IHt1|now apply IHt2].
  - injection same as _ left right. apply substituted_model_lambda;
      try eassumption; [now apply IHt1|now apply IHt3].
  - injection same as _ value declared body. apply substituted_model_let;
      try eassumption; [now apply IHt1|now apply IHt3].
  - injection same as head arg. apply substituted_model_app; [now apply IHt3|now apply IHt4].
  - injection same as <- <-. apply substituted_model_identical. reflexivity.
  - injection same as <- <- pairs. apply substituted_model_ind.
    eapply same_erased_argument_pairs; eassumption.
  - injection same as <- <- <- pairs. apply substituted_model_construct.
    eapply same_erased_argument_pairs; eassumption.
  - match type of same with
    | tCase ?ci _ _ _ = tCase ?ci' _ _ _ =>
      pose proof (f_equal (fun t => match t with tCase k _ _ _ => k | _ => ci end) same)
        as same_ci
    end.
    cbn beta iota in same_ci. destruct same_ci.
    eapply case_walk; eassumption.
  - injection same as <- scrutinee. apply substituted_model_proj. now apply IHt.
  - injection same as defs <-. apply substituted_model_fix.
    eapply same_erased_definition_pairs; eassumption.
  - injection same as defs <-. apply substituted_model_cofix.
    eapply All2_impl; [eapply same_erased_definition_pairs; eassumption|].
    intros d d' pair. exact pair.1.
  - apply substituted_model_prim.
  - injection same as <- <-. apply substituted_model_identical. reflexivity.
  - injection same as <- <- expansions. apply substituted_model_str. now apply IHt.
Qed.

(** The local typing data needed for an aligned pair of branches. *)
Definition copied_branch_typing Γ Δ (b b' : branch term) : Type :=
  ∑ Ξ Ξ' T U s r,
    (#|Ξ| = #|b.(bcontext)|) × (#|Ξ'| = #|b'.(bcontext)|) ×
    wf_local Σ (Γ ,,, Ξ) × normal_ctx_move Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ×
    (Σ ⨾ Γ ,,, Ξ ⊢ b.(bbody) : T) × (Σ ⨾ Δ ,,, Ξ' ⊢ b'.(bbody) : U) ×
    (Σ ⨾ Γ ,,, Ξ ⊢ T : tSort s) × (Σ ⨾ Δ ,,, Ξ' ⊢ U : tSort r).

(** Walk the original branches, with the readback branch typing transported
    through the paired substitution for its local telescope. *)
Local Lemma substituted_model_branches Γ Δ depth σ τ p p' brs brs' :
  substituted_prop_flags Γ Δ depth σ τ ->
  All2 (fun (b b' : branch term) => #|b.(bcontext)| = #|b'.(bcontext)| ×
      substituted_model_comparison b.(bbody) b'.(bbody)) brs brs' ->
  test_branches_k p closedn depth brs -> test_branches_k p' closedn depth brs' ->
  All2 (copied_branch_typing Γ Δ)
    (map (map_branch_shift inst up σ) brs) (map (map_branch_shift inst up τ) brs') ->
  forallb2 (fun (b b' : branch term) =>
    Nat.eqb #|b.(bcontext)| #|b'.(bcontext)| &&
      eqb_term (model_sort_view b.(bbody)) (model_sort_view b'.(bbody))) brs brs'.
Proof.
  intros keep paired sc sc' typed.
  apply All2_map_inv in typed.
  pose proof (scoped := All2_All_mix_right (forallb_All _ _ sc')
    (All2_All_mix_left (forallb_All _ _ sc) paired)).
  apply All2_forallb2.
  eapply All2_impl; [exact (All2_All2_mix _ _ scoped typed)|].
  intros b b' [[[cl [same cmp]] cl'] wt].
  destruct wt as [Ξ [Ξ' [T [U [s [r [len [len' [local [move [L [R [sL sR]]]]]]]]]]]]].
  cbn in len, len'.
  have eql : #|Ξ| = #|Ξ'| by now rw len len'.
  have wfR : wf_local Σ (Δ ,,, Ξ').
  { destruct move as [toL [toR _]]. exact (toR.1 [] local). }
  pose proof (back := normal_ctx_move_sym wfR move).
  pose proof (bkeep := substituted_prop_flags_under_context _ _ _ _ _ _ _ keep eql local back).
  rewrite len in bkeep.
  assert (second : up #|b.(bcontext)| τ = up #|b'.(bcontext)| τ) by now rw same.
  rewrite second in bkeep.
  pose proof (cL := proj2 (proj1 (andb_true_iff _ _) cl)).
  pose proof (cR := proj2 (proj1 (andb_true_iff _ _) cl')).
  rw -same in cR.
  destruct (cmp _ _ _ _ _ _ _ _ _ cL cR move bkeep L R sL sR) as [_ view].
  apply box. now rw same Nat.eqb_refl view.
Qed.

(** Split a case's erased representation into the pieces observed in its
    model view. The shape of its saved binder lists gives branch lengths. *)
Local Lemma erased_case_parts ci p p' c c' brs brs' :
  ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
  (erase_predicate p = erase_predicate p') × (ea c = ea c') ×
  (map erase_branch brs = map erase_branch brs').
Proof.
  intro H. change (tCase ci (erase_predicate p) (ea c) (map erase_branch brs) =
    tCase ci (erase_predicate p') (ea c') (map erase_branch brs')) in H.
  injection H as pars inds u ctx ret ec eb.
  split; [|exact (ec,eb)].
  unfold erase_predicate. now rw pars inds u ctx ret.
Qed.

Local Lemma same_erased_branch_pairs brs brs' :
  tCaseBrsProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) brs ->
  map erase_branch brs = map erase_branch brs' ->
  All2 (fun (b b' : branch term) => #|b.(bcontext)| = #|b'.(bcontext)| ×
      substituted_model_comparison b.(bbody) b'.(bbody)) brs brs'.
Proof.
  intros IH. induction IH in brs' |- *; destruct brs' as [|b' brs']; cbn; try discriminate.
  - intros _. constructor.
  - intro e. injection e as ec eb el.
    constructor; [|exact (IHIH _ el)]. split.
    + now rw -(erase_context_length x.(bcontext)) ec erase_context_length.
    + now apply p.2.
Qed.

(** The branch context conversion is established on already typed cases.
    This is the source-syntax traversal which uses it. *)
Local Lemma substituted_model_case
  (typed_branches : forall Γ Δ ci p p' c c' brs brs' T U,
    normal_ctx_move Σ Γ Δ -> ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
    Σ ⨾ Γ ⊢ tCase ci p c brs : T -> Σ ⨾ Δ ⊢ tCase ci p' c' brs' : U ->
    All2 (copied_branch_typing Γ Δ) brs brs')
  ci p p' c c' brs brs' :
  ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
  All2 substituted_model_comparison p.(pparams) p'.(pparams) ->
  All2 substituted_model_comparison p.(pindices) p'.(pindices) ->
  substituted_model_comparison c c' ->
  All2 (fun (b b' : branch term) => #|b.(bcontext)| = #|b'.(bcontext)| ×
      substituted_model_comparison b.(bbody) b'.(bbody)) brs brs' ->
  substituted_model_comparison (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  intros shape args indargs scrut branches Γ Δ depth σ τ T U sx sy sc sc' move keep L R sX sY.
  pose (P := map_predicate_shift inst up id σ p).
  pose (Q := map_predicate_shift inst up id τ p').
  pose (Bs := map (map_branch_shift inst up σ) brs).
  pose (Ts := map (map_branch_shift inst up τ) brs').
  change (Σ ⨾ Γ ⊢ tCase ci P c.[σ] Bs : T) in L.
  change (Σ ⨾ Δ ⊢ tCase ci Q c'.[τ] Ts : U) in R.
  pose proof (inst_shape := substituted_prop_flags_erasure _ _ _ _ _ _ _ keep shape).
  change (ea (tCase ci P c.[σ] Bs) = ea (tCase ci Q c'.[τ] Ts)) in inst_shape.
  destruct (erased_case_parts _ _ _ _ _ _ _ inst_shape) as [ep [ec eb]].
  destruct (case_assigned_prop_flags _ _ _ _ _ _ _ _ _ _ _ _ _ move ep ec L R sX sY)
    as [flag match_sort].
  destruct (PCUICAlphaCase.inversion_tCase L)
    as [md [id [idx [ps [decl [ret [scrutL [side [branchL out]]]]]]]]].
  destruct (PCUICAlphaCase.inversion_tCase R)
    as [md' [id' [idx' [ps' [decl' [ret' [scrutR [side' [branchR out']]]]]]]]].
  pose proof (alignment := typed_branches _ _ _ _ _ _ _ _ _ _ _ move inst_shape L R).
  pose proof (sortL := annotated_typing_boundary (wfΣ := wfΣ) scrutL).
  pose proof (sortR := annotated_typing_boundary (wfΣ := wfΣ) scrutR).
  move/andP: sc => [/andP [clp clc] clb]. move/andP: sc' => [/andP [clp' clc'] clb'].
  unfold test_predicate_k in clp, clp'.
  move/andP: clp => [/andP [/andP [/andP [_ clpars] clinds] _] _].
  move/andP: clp' => [/andP [/andP [/andP [_ clpars'] clinds'] _] _].
  destruct sortL as [s sL]. destruct sortR as [r sR].
  destruct (scrut _ _ _ _ _ _ _ _ _ clc clc' move keep scrutL scrutR sL sR)
    as [_ scrut_view].
  pose proof (branches_view := substituted_model_branches _ _ _ _ _ _ _ _ _
    keep branches clb clb' alignment).
  destruct side as [np wp cons local alpha allowed rel ci_inst cofinite eta eind esort].
  destruct side' as [np' wp' cons' local' alpha' allowed' rel' ci_inst' cofinite' eta' eind' esort'].
  pose proof (parsL := (All_app (PCUICAlphaAdmissible.ctx_inst_args_typed ci_inst)).1).
  pose proof (parsR := (All_app (PCUICAlphaAdmissible.ctx_inst_args_typed ci_inst')).1).
  pose proof (pars_view := substituted_model_args _ _ _ _ _ _ _
    move keep args clpars clpars' parsL parsR).
  pose proof (indsL := (All_app (PCUICAlphaAdmissible.ctx_inst_args_typed ci_inst)).2).
  pose proof (indsR := (All_app (PCUICAlphaAdmissible.ctx_inst_args_typed ci_inst')).2).
  rw -eind in indsL. rw -eind' in indsR.
  pose proof (inds_view := substituted_model_args _ _ _ _ _ _ _
    move keep indargs clinds clinds' indsL indsR).
  pose proof (inst_eq := (erase_predicate_parts _ _ ep).1).
  split; [exact flag|].
  have terms (xs ys : list term) : forallb2 eqb_term xs ys -> xs = ys.
  { intro checked. apply forallb2_All2 in checked.
    induction checked as [|x y xs ys [h] _ ih]; [reflexivity|].
    now rw (eqb_term_spec _ _ h) ih. }
  apply (introP (eqb_term_spec _ _)). cbn [model_sort_view].
  change (p.(puinst) = p'.(puinst)) in inst_eq.
  change (Sort.is_propositional p.(psort) = Sort.is_propositional p'.(psort)) in match_sort.
  rw inst_eq match_sort (terms _ _ pars_view) (terms _ _ inds_view)
    (eqb_term_spec _ _ scrut_view).
  f_equal. apply forallb2_All2 in branches_view.
  clear - branches_view.
  induction branches_view as [|b b' bs bs' [h] _ ih]; [reflexivity|].
  move/andP: h => [size body]. apply Nat.eqb_eq in size.
  unfold map_branches in *. cbn [map]. rw ih. unfold map_branch.
  now rw !map_cst_repeat size (eqb_term_spec _ _ body).
Qed.

(** Split a typed inductive spine at its parameters. *)
Local Lemma copied_case_parameters Γ ind md id u pars indices :
  declared_inductive Σ ind md id ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ (pars ++ indices) (List.rev (ind_telescope md id u)) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]).
Proof.
  intros decl len full.
  rw /ind_telescope subst_instance_app_ctx /app_context rev_app_distr in full.
  destruct (ctx_inst_app_inv full) as [dom _].
  rw context_assumptions_rev context_assumptions_subst_instance
    -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 decl)) -len
    (firstn_app_left _ _ _ eq_refl) in dom.
  exact dom.
Qed.

(** A typed branch and its copied counterpart use convertible instantiations
    of the same constructor context. The ambient contexts may already have
    moved along type chains because this case occurs under copied binders. *)
Local Lemma copied_branch_context Γ Δ ci md id p p' ps ps' i cd b b' :
  normal_ctx_move Σ Γ Δ ->
  wf_local Σ Γ ->
  declared_constructor Σ (ci.(ci_ind), i) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ md.(ind_universes) p'.(puinst) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]) ->
  ctx_inst (typing Σ) Γ p'.(pparams) (List.rev md.(ind_params)@[p'.(puinst)]) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))) ->
  erase_predicate p = erase_predicate p' -> erase_branch b = erase_branch b' ->
  branch_judgement (Σ := Σ) Γ ci md id p ps
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd b ->
  branch_judgement (Σ := Σ) Δ ci md id p' ps'
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cd b' ->
  copied_branch_typing Γ Δ b b'.
Proof.
  intros move wfL declared cu cu' instances pars pars' args ep eb
    [cache [ctxL [bodyL sortL]]] [cache' [ctxR [bodyR sortR]]].
  pose (ctx := case_branch_context ci.(ci_ind) md p (forget_types b.(bcontext)) cd).
  pose (ctx' := case_branch_context ci.(ci_ind) md p' (forget_types b'.(bcontext)) cd).
  change (wf_local Σ (Γ ,,, ctx)) in ctxL.
  change (wf_local Σ (Δ ,,, ctx')) in ctxR.
  pose proof (cc := reconstructed_branch_context_conversion wfΣ wfL declared
    cu cu' instances pars pars' args cache cache').
  pose proof (rhs := (normal_ctx_transport_app ctx' move.1).1 [] ctxR).
  pose proof (back := PCUICContextConversionTyp.conv_ctx_sym (wfΣ := wfΣ) ctxL rhs cc).
  have aligned : normal_ctx_move Σ (Γ ,,, ctx) (Δ ,,, ctx').
  { split.
    - exact (normal_ctx_transport_trans (normal_ctx_transport_conv_ctx wfΣ cc ctxL)
        (normal_ctx_transport_app ctx' move.1)).
    - split.
      + exact (normal_ctx_transport_trans (normal_ctx_transport_app ctx' move.2.1)
          (normal_ctx_transport_conv_ctx wfΣ back rhs)).
      + split; [exact ctxL|]. unfold app_context.
        apply All2_app; [|exact move.2.2.2].
        apply normal_ctx_shape_of_erase.
        exact (erase_branch_result_ctx_congr ci md id p p' b b' cd ep eb). }
  assert (len : #|ctx| = #|b.(bcontext)|).
  { unfold ctx. rw (case_branch_context_eq cache). apply inst_case_branch_context_length. }
  assert (len' : #|ctx'| = #|b'.(bcontext)|).
  { unfold ctx'. rw (case_branch_context_eq cache'). apply inst_case_branch_context_length. }
  exists ctx,ctx'. eexists. eexists. exists ps,ps'.
  exact (len,(len',(ctxL,(aligned,(bodyL,(bodyR,(sortL,sortR))))))).
Qed.

(** Pair branch typings by walking the common list of constructors. *)
Local Lemma copied_branches_walk Γ Δ ci md id p p' ps ps'
    (move : normal_ctx_move Σ Γ Δ) (wfL : wf_local Σ Γ)
    (cu : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cu' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (pars : ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]))
    (pars' : ctx_inst (typing Σ) Γ p'.(pparams) (List.rev md.(ind_params)@[p'.(puinst)]))
    (args : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (ep : erase_predicate p = erase_predicate p') :
  forall i ctors brs brs',
  (forall j cd, nth_error ctors j = Some cd ->
     declared_constructor Σ (ci.(ci_ind), (i + j)%nat) md id cd) ->
  All2i (branch_judgement (Σ := Σ) Γ ci md id p ps
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i ctors brs ->
  All2i (branch_judgement (Σ := Σ) Δ ci md id p' ps'
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) i ctors brs' ->
  map erase_branch brs = map erase_branch brs' ->
  All2 (copied_branch_typing Γ Δ) brs brs'.
Proof.
  intros i ctors brs brs' declared left.
  induction left as [|i cd b ctors brs judge left IH] in brs', declared |- *;
    intros right erased; depelim right; constructor.
  - assert (hdecl : declared_constructor Σ (ci.(ci_ind), i) md id cd).
    { replace i with (i + 0)%nat by lia. now apply (declared 0). }
    assert (eb : erase_branch b = erase_branch y).
    { exact (f_equal (hd (erase_branch b)) erased). }
    eapply (copied_branch_context Γ Δ ci md id p p' ps ps' i cd b y
      move wfL hdecl cu cu' instances pars pars' args ep eb); eassumption.
  - apply IH.
    + intros j c found. replace (S i + j)%nat with (i + S j)%nat by lia.
      exact (declared (S j) _ found).
    + exact right.
    + exact (f_equal (@tl (branch term)) erased).
Qed.

(** Recover the branch contexts from the two actual case typing premises.
    Parameter conversion is derived from the typed spines provided there. *)
Local Lemma copied_case_branch_typings Γ Δ ci p p' c c' brs brs' T U :
  normal_ctx_move Σ Γ Δ -> ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
  Σ ⨾ Γ ⊢ tCase ci p c brs : T -> Σ ⨾ Δ ⊢ tCase ci p' c' brs' : U ->
  All2 (copied_branch_typing Γ Δ) brs brs'.
Proof.
  intros move erased L R.
  destruct (erased_case_parts _ _ _ _ _ _ _ erased) as [ep [ec eb]].
  destruct (erase_predicate_parts _ _ ep) as [einst [epars [einds _]]].
  destruct (PCUICAlphaCase.inversion_tCase L)
    as [md [id [idx [ps [decl [ret [scrutL [side [branchL out]]]]]]]]].
  destruct (PCUICAlphaCase.inversion_tCase R)
    as [md' [id' [idx' [ps' [decl' [ret' [scrutR [side' [branchR out']]]]]]]]].
  assert (decls : md' = md /\ id' = id).
  { exact (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) decl)
      (declared_inductive_to_gen (wfΣ := wfΣ) decl')). }
  destruct decls as [<- <-].
  destruct side as [np wp cons local alpha allowed rel ci_inst cofinite eta eind esort].
  destruct side' as [np' wp' cons' local' alpha' allowed' rel' ci_inst' cofinite' eta' eind' esort'].
  subst idx idx' ps ps'.
  have wfL := typing_wf_local L.
  have wfR := typing_wf_local R.
  have related : normal_ctx_bridge Σ Γ Δ by
    (exists Δ; exact (move,(normal_ctx_data_eq_refl,wfR))).
  have parsL := copied_case_parameters _ _ _ _ _ _ _ decl (proj1 wp) ci_inst.
  have parsR := copied_case_parameters _ _ _ _ _ _ _ decl' (proj1 wp') ci_inst'.
  have same_tel :
    erase_context (List.rev (ind_telescope md' id' p.(puinst))) =
    erase_context (List.rev (ind_telescope md' id' p'.(puinst))) by now rw einst.
  have same_args : map ea (p.(pparams) ++ p.(pindices)) =
    map ea (p'.(pparams) ++ p'.(pindices)) by now rw !map_app epars einds.
  pose proof (args := erased_ctx_inst_conversion wfΣ hInj hNorm hComparison _ _ _ _ _ _
    move same_tel same_args ci_inst ci_inst').
  have instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst).
  { rw einst. apply cmp_universe_instance_refl. intro x. reflexivity. }
  destruct branchL as [_ branchesL]. destruct branchR as [_ branchesR].
  refine (copied_branches_walk Γ Δ ci md' id' p p' p.(psort) p'.(psort)
    move wfL cons cons' instances parsL (ctx_inst_bridge wfΣ related parsR) args ep
    0 _ _ _ _ branchesL branchesR eb).
  intros j cd found. split; [exact decl|exact found].
Qed.

(** The exact-erasure comparison supplies the model flags of a typed
    copied term in a context related to its original context. *)
Lemma copied_model_view_exact Γ Δ t u T U :
  normal_ctx_move Σ Γ Δ -> ea t = ea u ->
  Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Δ ⊢ u : U ->
  eqb_term (model_sort_view t) (model_sort_view u) = true.
Proof.
  intros move erased left right.
  assert (case_walk : forall ci p c brs,
    tCasePredProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u)
      (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) p ->
    (forall u, ea c = ea u -> substituted_model_comparison c u) ->
    tCaseBrsProp (fun t => forall u, ea t = ea u -> substituted_model_comparison t u) brs ->
    forall p' c' brs', ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
    substituted_model_comparison (tCase ci p c brs) (tCase ci p' c' brs')).
  { intros ci p c bs [parIH [indIH _]] scrutIH brIH p' c' bs' same.
    destruct (erased_case_parts _ _ _ _ _ _ _ same) as [eP [eC eB]].
    eapply substituted_model_case; [exact copied_case_branch_typings|exact same| | | |].
    - exact (same_erased_argument_pairs _ _ parIH (erase_predicate_parts _ _ eP).2.1).
    - exact (same_erased_argument_pairs _ _ indIH (erase_predicate_parts _ _ eP).2.2.1).
    - exact (scrutIH _ eC).
    - exact (same_erased_branch_pairs _ _ brIH eB). }
  pose proof (compare := same_erased_term_comparison case_walk _ _ erased).
  have wfL := typing_wf_local left.
  have wfR := typing_wf_local right.
  pose proof (revMove := normal_ctx_move_sym wfR move).
  pose proof (keep := substituted_prop_flags_ids _ _ revMove wfL).
  have lens : #|Γ| = #|Δ| by exact (All2_length move.2.2.2).
  pose proof (ct := subject_closed (wfΣ := wfΣ) left).
  pose proof (cu := subject_closed (wfΣ := wfΣ) right).
  rw -lens in cu.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [r sR].
  have L : Σ ⨾ Γ ⊢ t.[ids] : T by now rw subst_ids.
  have R : Σ ⨾ Δ ⊢ u.[ids] : U by now rw subst_ids.
  exact (compare Γ Δ #|Γ| ids ids T U s r ct cu move keep L R sL sR).2.
Qed.

End Flags.
End TemplateFixElimGuardModelView.

(** * Binder names and erasure *)
Module TemplateFixElimGuardNameAlignment.
Import Completeness TemplateFixElimGuardModelView.
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICEquality PCUICNamelessDef PCUICEraseAnnotations
  PCUICTyping PCUICGuardSpecification PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses
  PCUICAnnotatedCumulTyping PCUICConversionChain.
Import PCUICAlphaCase PCUICNormalSound PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import ssreflect ssrbool.
Import TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionBinderNames
  TemplateConversionSplitMovable TemplateConversionVerdicts.
Import PCUICFixElimGuard PCUICFixElimGuardCorrect PCUICReflect.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Rename a cached binder, retaining its declaration type, value and sort.
    These fields are checked against the declaration in the global environment. *)
Definition align_context_names : context -> context :=
  map (map_decl_anon (fun t => t)).

Definition align_predicate_names (align : term -> term) (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := p.(psort);
     pparams := map align p.(pparams); pindices := map align p.(pindices);
     pcontext := align_context_names p.(pcontext); preturn := align p.(preturn) |}.

Definition align_branch_names (align : term -> term) (b : branch term) : branch term :=
  {| bcontext := align_context_names b.(bcontext); bbody := align b.(bbody) |}.

(** Anonymize the binders in the Template-visible part of a PCUIC term.
    Preserve the cached data used by PCUIC typing. *)
Fixpoint align_binder_names (t : term) : term :=
  match t with
  | tEvar i args => tEvar i (map align_binder_names args)
  | tUp s r A => tUp s r (align_binder_names A)
  | tUpA A s f => tUpA A s (align_binder_names f)
  | tProd na s r A B =>
      tProd (anonymize na) s r (align_binder_names A) (align_binder_names B)
  | tLambda na s r A B b =>
      tLambda (anonymize na) s r (align_binder_names A) B (align_binder_names b)
  | tLetIn na s b A t B =>
      tLetIn (anonymize na) s (align_binder_names b) (align_binder_names A)
        (align_binder_names t) B
  | tApp na s r A B f a => tApp na s r A B (align_binder_names f) (align_binder_names a)
  | tInd i u args => tInd i u (map align_binder_names args)
  | tConstruct i k u args => tConstruct i k u (map align_binder_names args)
  | tCase ci p c brs =>
      tCase ci (align_predicate_names align_binder_names p) (align_binder_names c)
        (map (align_branch_names align_binder_names) brs)
  | tProj p u params s c => tProj p u params s (align_binder_names c)
  | tFix defs i => tFix (map (map_def_anon align_binder_names align_binder_names) defs) i
  | tCoFix defs i => tCoFix (map (map_def_anon align_binder_names align_binder_names) defs) i
  | tPrim p => tPrim (map_prim align_binder_names p)
  | tStr ind c exp => tStr ind c (align_binder_names exp)
  | _ => t
  end.

Local Lemma align_context_decl_names Δ :
  map decl_name (align_context_names Δ) =
  map TemplateFixElimGuard.erase_binder_name (map decl_name Δ).
Proof. unfold align_context_names. now rw !map_map. Qed.

(** This operation agrees with the name erasure used by Template ElimGuard. *)
Lemma trans_align_binder_names t :
  trans (align_binder_names t) = TemplateFixElimGuard.erase_binder_names (trans t).
Proof.
  induction t using term_forall_list_ind;
    try match goal with p : predicate term |- _ => destruct p end;
    try match goal with p : prim_val |- _ => destruct p as [tag []] end;
    try match goal with a : array_model _ |- _ => destruct a end;
    cbn [align_binder_names trans trans_prim map_prim TemplateFixElimGuard.erase_binder_names
      align_predicate_names align_branch_names P.pparams P.pindices P.pcontext P.puinst P.preturn
      P.bcontext P.bbody BasicAst.decl_name];
    rw ?erase_binder_names_mkApps ?align_context_decl_names;
    cbn in *;
    try match goal with H : _ * (_ * _) |- _ => destruct H as [? [? ?]] end;
    repeat match goal with H : ?x = ?y |- context[?x] => progress rw H end;
    autorewrite with map; try reflexivity;
    repeat (progress (f_equal; solve_all;
      cbn [P.bcontext P.bbody BasicAst.decl_name]; rw ?align_context_decl_names;
      autorewrite with map)).
Qed.

Lemma align_context_upto_names Δ :
  eq_context_upto_names Δ (align_context_names Δ).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; constructor; try exact ih;
    constructor; reflexivity.
Qed.

Local Lemma align_all2 {A B} (f : A -> B) (R : A -> B -> Type) xs :
  All (fun x => R x (f x)) xs -> All2 R xs (map f xs).
Proof. induction 1; constructor; assumption. Qed.

Local Lemma align_term_list_upto_names args :
  All (fun t => forall napp,
    eq_term_upto_univ_napp empty_global_env eq eq napp t (align_binder_names t)) args ->
  All2 upto_names' args (map align_binder_names args).
Proof.
  induction 1; constructor; [exact (p 0)|assumption].
Qed.

Local Lemma align_binder_names_upto_names_napp t :
  forall napp, eq_term_upto_univ_napp empty_global_env eq eq napp t (align_binder_names t).
Proof.
  induction t using term_forall_list_ind; intros napp; cbn [align_binder_names].
  all: try solve [reflexivity].
  all: try constructor; try reflexivity; eauto.
  all: try solve [now apply align_term_list_upto_names].
  all: try solve [apply All2_same; reflexivity].
  - unfold eq_predicate, align_predicate_names. cbn.
    destruct X as [params [indices [cached result]]].
    repeat split; try reflexivity; try apply align_context_upto_names; eauto;
      now apply align_term_list_upto_names.
  - unfold eq_branches. apply align_all2. eapply All_impl; [eassumption|].
    intros branch [context_names body]. split.
    + apply align_context_upto_names.
    + exact (body 0).
  - unfold eq_mfixpoint. apply align_all2. eapply All_impl; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - unfold eq_mfixpoint. apply align_all2. eapply All_impl; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - destruct p as [? []]; constructor; cbn in X; intuition eauto.
    now apply align_term_list_upto_names.
Qed.

(** The aligned term differs only by names, including in its case caches. *)
Lemma align_binder_names_upto_names t : upto_names t (align_binder_names t).
Proof. exact (align_binder_names_upto_names_napp t 0). Qed.

Local Lemma align_spine_fixed t head args :
  spine_of t head args ->
  All (fun a => align_binder_names a = a) args ->
  align_binder_names t = t.
Proof.
  induction 1; intro fixed; cbn [align_binder_names]; try reflexivity;
    try solve [now rw IHX].
  - destruct (All_app fixed) as [prefix last].
    inversion last as [|? ? unchanged]; subst.
    now rw (IHX prefix) unchanged.
  - f_equal. induction fixed; cbn; congruence.
  - f_equal. induction fixed; cbn; congruence.
Qed.

Local Lemma align_string_list_fixed n points :
  forall l, string_list_shape n points l -> align_binder_names l = l.
Proof.
  induction points as [|point rest ih]; cbn [string_list_shape].
  - intros l [ch [list_head char_head]]. eapply align_spine_fixed; [exact list_head|].
    constructor; [|constructor]. now eapply align_spine_fixed; [exact char_head|constructor].
  - intros l [ch [x [v [tail [hlist [hchar [hcall [hpoint htail]]]]]]]].
    eapply align_spine_fixed; [exact hlist|]. constructor.
    + now eapply align_spine_fixed; [exact hchar|constructor].
    + constructor.
      * eapply align_spine_fixed; [exact hcall|]. constructor; [|constructor].
        now eapply align_spine_fixed; [exact hpoint|constructor].
      * constructor; [exact (ih _ htail)|constructor].
Qed.

(** The certified expansion of a string contains only global heads, literal
    nodes and their applications, so it has no visible binder to rename. *)
Lemma align_string_expansion_fixed n points exp :
  string_shape n points exp -> align_binder_names exp = exp.
Proof.
  intros [l [head body]]. eapply align_spine_fixed; [exact head|].
  constructor; [exact (align_string_list_fixed _ _ _ body)|constructor].
Qed.
Import TemplateConversionJoin.
Import TemplateConversionPartialSoundness.

Section NameTyping.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** The aligned term can be substituted for the source at any of its
    assigned types, including under newly opened binders. *)
Definition align_conversion (t : term) : Type :=
  forall Γ T, typing Σ Γ t T -> convSpec0 typing Σ Γ t (align_binder_names t) T.

Local Lemma align_argument_list Γ args :
  All align_conversion args ->
  All2 (join_retypable (Σ := Σ) Γ) args (map align_binder_names args).
Proof.
  induction 1; constructor; [exact (p Γ)|assumption].
Qed.

Local Lemma align_up s s' t :
  align_conversion t -> align_conversion (tUp s s' t).
Proof.
  intros ih Γ T typed. cbn [align_binder_names].
  destruct (inversion_tUp typed) as [inner [sorted order]].
  pose proof (source := typing_wf_sort wfΣ inner).
  eapply conversion_retype; [exact wfΣ| |exact typed].
  exact (conv_Up typing Σ Γ t (align_binder_names t) s s' s s'
    (typing_tUp_cumulative typed) source sorted source sorted
    (eq_sort_refl _) (eq_sort_refl _) order order (ih _ _ inner)).
Qed.

(** The structural induction uses the local rebuilding lemmas for the
    constructors that store dependent declaration contexts. *)
Lemma align_binder_names_conversion
    (align_case : forall ci p c brs,
      tCasePredProp align_conversion align_conversion p ->
      align_conversion c -> tCaseBrsProp align_conversion brs ->
      align_conversion (tCase ci p c brs))
    (align_fix : forall defs i,
      tFixProp align_conversion align_conversion defs ->
      align_conversion (tFix defs i))
    (align_cofix : forall defs i,
      tFixProp align_conversion align_conversion defs ->
      align_conversion (tCoFix defs i)) :
  forall t, align_conversion t.
Proof.
  induction t using term_forall_list_ind;
    try solve [apply align_case; assumption | apply align_fix; assumption |
      apply align_cofix; assumption | apply align_up; assumption];
    intros Γ T typed; cbn [align_binder_names] in *;
    try solve [apply conv_Refl; exact typed].
  - exact (False_rect _ (typing_tEvar_absurd typed)).
  - destruct (inversion_tProd typed) as [domain codomain].
    eapply join_product_side; [exact wfΣ|reflexivity|exact typed| |].
    + eapply IHt1. exact (conv_boundary_vass_typ domain).
    + exact (IHt2 _ _ codomain).
  - destruct (inversion_tLambda (wfΣ := wfΣ) typed) as [domain [codomain body]].
    eapply join_lambda_side; [exact wfΣ|reflexivity|exact typed| |].
    + eapply IHt1. exact (conv_boundary_vass_typ domain).
    + exact (IHt3 _ _ body).
  - destruct (inversion_tLetIn typed) as [sT [value [codomain body]]].
    eapply join_letin_side; [exact wfΣ|reflexivity|exact typed| | |].
    + eapply IHt1. exact (unlift_TermTyp value).
    + eapply IHt2. exact (judge_type_sorting value).
    + exact (IHt3 _ _ body).
  - destruct (inversion_tApp (wfΣ := wfΣ) typed) as [domain [codomain [head arg]]].
    eapply join_application_side; [exact wfΣ|exact typed|exact (IHt3 _ _ head)|exact (IHt4 _ _ arg)].
  - eapply join_inductive_side; [exact wfΣ|exact typed|now apply align_argument_list].
  - eapply join_constructor_side; [exact wfΣ|exact typed|now apply align_argument_list].
  - exact (join_projection_side wfΣ typed (IHt Γ)).
  - destruct p as [? []]; try solve [apply conv_Refl; exact typed].
    destruct X as [typ [default values]].
    eapply join_array_side; [exact wfΣ|exact typed|exact (typ Γ)|exact (default Γ)|].
    now apply align_argument_list.
  - exact (join_upA_congruence wfΣ typed (IHt2 Γ)).
  - destruct (inversion_tStr typed) as [_ [_ shape]].
    rw (align_string_expansion_fixed _ _ _ shape).
    now apply conv_Refl.
Qed.
Local Lemma align_term_comparison t :
  eq_term empty_global_env Σ t (align_binder_names t).
Proof.
  pose proof (same := align_binder_names_upto_names t).
  unfold upto_names in same. unfold eq_term.
  eapply eq_term_upto_univ_impl; try exact same; try reflexivity;
    intros x y ->; reflexivity.
Qed.

Local Lemma align_term_list_comparison args :
  All2 (eq_term empty_global_env Σ) args (map align_binder_names args).
Proof. induction args; constructor; auto using align_term_comparison. Qed.

Local Lemma align_case_branch_conversion brs :
  tCaseBrsProp align_conversion brs ->
  All2 (fun (b b' : branch term) =>
    eq_context_upto_names b.(bcontext) b'.(bcontext) ×
    forall Γ, join_retypable (Σ := Σ) Γ b.(bbody) b'.(bbody))
    brs (map (align_branch_names align_binder_names) brs).
Proof.
  induction 1 as [|b brs [_ body] tail ih]; constructor; [|exact ih].
  split; [apply align_context_upto_names|exact body].
Qed.

Local Lemma align_case_conversion ci p c brs :
  tCasePredProp align_conversion align_conversion p ->
  align_conversion c -> tCaseBrsProp align_conversion brs ->
  align_conversion (tCase ci p c brs).
Proof.
  intros [params [indices [_ ret]]] scrutinee branches Γ T left.
  cbn [align_binder_names].
  eapply case_name_only_conversion;
    [exact wfΣ|exact left|reflexivity|reflexivity| | | | | | | | |].
  - apply align_context_upto_names.
  - cbn [align_predicate_names]. rw -map_app.
    apply align_argument_list. now apply All_app_inv.
  - apply align_term_list_comparison.
  - apply align_term_list_comparison.
  - exact ret.
  - apply align_term_comparison.
  - exact (scrutinee Γ).
  - exact (align_case_branch_conversion brs branches).
  - exact (align_term_comparison (tCase ci p c brs)).
Qed.

Local Lemma align_fix_components defs :
  tFixProp align_conversion align_conversion defs ->
  All2 (recursive_name_component (Σ := Σ)) defs
    (map (map_def_anon align_binder_names align_binder_names) defs).
Proof.
  induction 1 as [|d defs [ty body] rest ih]; constructor; [|exact ih].
  repeat split; try reflexivity; assumption.
Qed.

End NameTyping.

Section ElimGuardNameTyping.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance PCUICFixElimGuard.elim_guard_checker.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma align_elim_fix defs i :
  tFixProp (align_conversion (Σ := Σ)) (align_conversion (Σ := Σ)) defs ->
  align_conversion (Σ := Σ) (tFix defs i).
Proof.
  intros components Γ T typed. cbn [align_binder_names].
  pose proof (same := align_binder_names_upto_names (tFix defs i)).
  eapply rebuild_fix_names; [exact wfΣ|exact same| |constructor| |exact typed].
  - now rw (wf_fixpoint_names (cf := cf) Σ.1 _ _ i same).
  - exact (align_fix_components defs components).
Qed.

Lemma align_elim_cofix defs i :
  align_conversion (Σ := Σ) (tCoFix defs i).
Proof.
  intros Γ T typed.
  destruct (inversion_tCoFix (wfΣ := wfΣ) typed) as [_ [_ [impossible _]]].
  contradiction.
Qed.

(** A PCUIC term remains typed when its visible binders are anonymized.
    The case proof preserves caches, and the fix proof uses ElimGuard's
    empty obligation list. *)
Lemma align_binder_names_typed t Γ T :
  typing Σ Γ t T -> typing Σ Γ (align_binder_names t) T.
Proof.
  intro typed.
  pose proof (same := align_binder_names_conversion wfΣ
    (align_case_conversion wfΣ) align_elim_fix
    (fun defs i _ => align_elim_cofix defs i) t Γ T typed).
  exact (conv_typing wfΣ _ _ _ _ same).2.
Qed.

End ElimGuardNameTyping.

Section Alignment.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

(** Two well-typed representatives with matching Template erasures. Each
    representative only changes binder names and keeps the original type. *)
Definition typed_name_alignment Γ Δ t u T U : Type :=
  ∑ a b, upto_names t a × upto_names u b × (trans a = trans b) ×
    typing Σ Γ a T × typing Σ Δ b U.

Context {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** With both typings available, a change of binder names is a typed
    conversion of the two codes at their common sort. *)
Local Lemma typed_names_chain Γ t a s :
  typing Σ Γ t (tSort s) -> typing Σ Γ a (tSort s) ->
  upto_names t a -> Chain Σ Γ t a.
Proof.
  intros L R named.
  refine (chain_cons (s; _) (chain_nil _ _ _)).
  apply (alpha_convSpec0_closed (wfΣ := wfΣ) L R).
  unfold upto_names in named. unfold eq_term.
  eapply eq_term_upto_univ_impl; try exact named; try reflexivity;
    intros x y ->; reflexivity.
Qed.

(** The aligned type codes can use the existing exact-erasure comparison.
    The original types are connected at the endpoints by typed alpha
    conversion. *)
Lemma copied_type_chain_aligned Γ A B s r :
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  typed_name_alignment Γ Γ A B (tSort s) (tSort r) ->
  Chain Σ Γ A B.
Proof.
  intros L R [a [b [a_names [b_names [same [a_typed b_typed]]]]]].
  pose proof (erased :=
    TemplateConversionErasureCoherence.template_erasure_agreement wfΣ hInj hNorm
      _ _ _ _ _ _ same a_typed b_typed).
  refine (chain_trans (typed_names_chain _ _ _ _ L a_typed a_names)
    (chain_trans _ (chain_sym (typed_names_chain _ _ _ _ R b_typed b_names)))).
  eapply TemplateConversionTwoContextsMovableEntries.movable_erased_type_chain;
    try eassumption.
  exact (comparison_neutral_injectivity hComparison).
Qed.

(** Model-sort views ignore binder names. Compare the aligned representatives
    using their exact erasures and transfer the comparison to the originals. *)
Lemma copied_model_view_aligned Γ Δ t u T U :
  normal_ctx_move Σ Γ Δ ->
  typed_name_alignment Γ Δ t u T U ->
  eqb_term (model_sort_view t) (model_sort_view u) = true.
Proof.
  intros move [a [b [a_names [b_names [same [a_typed b_typed]]]]]].
  rw (model_sort_view_upto_names t Conv 0 a a_names)
    (model_sort_view_upto_names u Conv 0 b b_names).
  pose proof (erased :=
    TemplateConversionErasureCoherence.template_erasure_agreement wfΣ hInj hNorm
      _ _ _ _ _ _ same a_typed b_typed).
  exact (copied_model_view_exact wfΣ hInj hNorm hComparison
    Γ Δ a b T U move erased a_typed b_typed).
Qed.

End Alignment.
End TemplateFixElimGuardNameAlignment.

(** * Soundness and registration *)
Module TemplateFixElimGuardSound.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICInduction PCUICTyping PCUICGuard PCUICAnnotationSkeleton PCUICClosed
  PCUICNamelessDef PCUICReflect PCUICConversionChain PCUICWeakeningEnvTyp.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction PCUICNormalSound
  PCUICErasureNormalDeterminism.
Import PCUICSyntacticPositivityCorrect.
Import PCUICFixElimGuard PCUICFixElimGuardCorrect PCUICReflect.
Import PCUICToTemplate.
Import TemplateGuardSpecification TemplateStaged TemplateDirectInductiveCorrectness
  TemplateConversionFoundations.
Import TemplateFixElimGuardLayout.
Import TemplateFixElimGuardReference.
Import TemplateFixElimGuardGeneratedMotive.
Import TemplateFixElimGuardNameAlignment.
Import ssreflect ssrbool.

Module PG := PCUICFixElimGuard.
Module TG := TemplateFixElimGuard.
Module C := Completeness.
Module Gen := PCUICSyntacticPositivityEliminators.
Import PCUICEnvironment.

Local Existing Instance PG.elim_guard_checker.
Local Existing Instance TG.elim_guard_checker.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.

(** The same generated reference witnesses each conjunct of the guard. *)
Local Lemma check_fix_from_generated_layout (Σ : global_env_ext) Γ defs mib kn u s reference :
  PG.recover_eliminator_header Σ.1 (map skeleton_def defs) = Some (mib, kn, u, s) ->
  PCUICSyntacticPositivityEliminators.gen_elim_block mib kn u s = Some reference ->
  closedn 0 (tFix (map skeleton_def defs) 0) = true ->
  nl (tFix (map skeleton_def defs) 0) = nl (annotation_skeleton (tFix reference 0)) ->
  forallb (PG.check_result_sorts s) defs = true ->
  forallb2 PG.check_component_model_view defs reference = true ->
  PG.check_fix Σ Γ defs = true.
Proof.
  intros header generated closed shape result models.
  unfold PG.check_fix.
  rw closed header generated result models.
  rw !andb_true_r.
  exact (ReflectEq.introP (eqb_term_spec _ _) shape).
Qed.

(** Pair the components selected by the comparison of the two skeletons. *)
Local Lemma paired_skeleton_components defs reference :
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix reference 0)) ->
  All2 (fun d d' =>
    (nl (annotation_skeleton d.(dtype)) = nl (annotation_skeleton d'.(dtype))) ×
    (nl (annotation_skeleton d.(dbody)) = nl (annotation_skeleton d'.(dbody)))) defs reference.
Proof.
  intros same. cbn [annotation_skeleton nl] in same. injection same as same_defs.
  apply All2_from_nth_error.
  - pose proof (f_equal (@length (BasicAst.def sort term)) same_defs) as lengths.
    now rw !length_map in lengths.
  - intros i d d' _ selected selected'.
    pose proof (f_equal (fun ds => nth_error ds i) same_defs) as same_at.
    rw !nth_error_map selected selected' in same_at.
    injection same_at as _ types bodies _.
    exact (types, bodies).
Qed.

(** Compare the projection read by the guard using the comparison of the two
    full terms. *)
Local Lemma check_component_from_views d d' :
  eqb_term (model_sort_view d.(dtype)) (model_sort_view d'.(dtype)) = true ->
  eqb_term (model_sort_view d.(dbody)) (model_sort_view d'.(dbody)) = true ->
  check_component_model_view d d' = true.
Proof.
  intros types bodies. unfold check_component_model_view.
  have same := eqb_term_spec _ _ bodies.
  rw !eliminator_body_model_view_of_projected same (eqb_term_spec _ _ types).
  destruct (projected_eliminator_body _) as [lets branches].
  now rw compare_model_views_refl !(forallb2_refl _ _ compare_model_views_refl).
Qed.

Section ModelBlock.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Type codes are compared in the outer context. Their chains align the two
    recursive contexts, in which the paired bodies are then compared. *)
Local Lemma compare_generated_model_block Γ defs reference
    (code_chain : forall A B s r,
      nl (annotation_skeleton A) = nl (annotation_skeleton B) ->
      typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) -> ∥ Chain Σ Γ A B ∥)
    (compare_typed_views : forall Δ Ξ t u T U,
      erasure_move (Σ := Σ) Δ Ξ ->
      nl (annotation_skeleton t) = nl (annotation_skeleton u) ->
      typing Σ Δ t T -> typing Σ Ξ u U ->
      eqb_term (model_sort_view t) (model_sort_view u) = true) :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) reference ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context reference) Γ) reference ->
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix reference 0)) ->
  forallb2 check_component_model_view defs reference = true.
Proof.
  intros local types types' bodies bodies' shape.
  pose proof (paired := paired_skeleton_components _ _ shape).
  assert (chains : ∥ All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) defs reference ∥).
  { eapply All2_squash_impl_In; [exact paired|].
    intros d d' present present' [same _].
    destruct (All_In _ _ _ present types) as [typed].
    destruct (All_In _ _ _ present' types') as [typed'].
    exact (code_chain _ _ _ _ same (unlift_TypUniv typed) (unlift_TypUniv typed')). }
  destruct chains as [chains].
  assert (outer : erasure_move (Σ := Σ) Γ Γ).
  { exact (normal_ctx_move_refl local, eq_refl). }
  pose proof (recursive := fix_context_erasure_move wfΣ outer
    (wf_local_fix_context local bodies) (wf_local_fix_context local bodies') chains).
  apply All2_forallb2, All2_from_nth_error; [exact (All2_length paired)|].
  intros i d d' _ atd atd'.
  destruct (All2_nth_error _ _ _ paired atd atd') as [same_type same_body].
  constructor. apply check_component_from_views.
  - eapply compare_typed_views; [exact outer|exact same_type| |].
    + exact (unlift_TypUniv (nth_error_all atd types)).
    + exact (unlift_TypUniv (nth_error_all atd' types')).
  - eapply compare_typed_views; [exact recursive|exact same_body| |].
    + exact (unlift_TermTyp (nth_error_all atd bodies)).
    + exact (unlift_TermTyp (nth_error_all atd' bodies')).
Qed.
End ModelBlock.

(** Assemble the soundness argument from the information read from the
    candidate's typing derivations. The premises describe only the remaining
    comparisons and use the exact reference recovered by the Template guard. *)
Lemma template_elim_guard_sound_from_recovery {cf : checker_flags}
    (Σ : global_env_ext) ds Γ defs
    (wfΣ : wf Σ)
    (staged : staged_declarations_translation Σ.1.(declarations) ds)
    (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  wf_fixpoint Σ defs ->
  TG.check_fix ds (trans_local Γ) (map template_erased_definition defs) = true ->
  (forall A B s r,
    nl (annotation_skeleton A) = nl (annotation_skeleton B) ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) -> ∥ Chain Σ Γ A B ∥) ->
  (forall Δ Ξ t u T U,
    erasure_move (Σ := Σ) Δ Ξ ->
    nl (annotation_skeleton t) = nl (annotation_skeleton u) ->
    typing Σ Δ t T -> typing Σ Ξ u U ->
    eqb_term (model_sort_view t) (model_sort_view u) = true) ->
  PG.check_fix Σ Γ defs = true.
Proof.
  intros local types bodies formed accepted code_chain model_views.
  destruct (template_acceptance_reference Σ ds wfΣ staged hInj hNorm Γ defs types accepted)
    as [mib [ind [u [target [reference
      [header [lookup [instance [completed [generated [closed [erased source]]]]]]]]]]]].
  destruct source as [first [rest [domain [decomposition [selected headed]]]]].
  have declared : declared_minductive Σ ind.(inductive_mind) mib.
  { now apply declared_minductive_from_gen. }
  have formed_ind : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib.
  { now apply (on_declared_minductive wfΣ declared). }
  destruct (checked_block_result_sorts wfΣ hNorm hInj Γ defs reference
    mib ind.(inductive_mind) u target lookup generated erased types bodies)
    as [results permitted].
  { intros i d found.
    destruct (generated_block_component_at _ _ _ _ _ _ _ generated found) as [component selected_at].
    have positive := syntactic_positivity_of_completed formed_ind selected_at
      (completed component (nth_error_In _ _ selected_at)).
    split.
    - exact (generated_declared_motive_readback _ _ _ _ _ _ _ generated found positive).
    - exact (generated_case_motive_view _ _ _ _ _ _ _ generated found). }
  destruct (generated_reference_typing_of_header Σ wfΣ hNorm hInj Γ defs first rest domain
    mib ind u target reference decomposition local types formed header selected headed
    lookup instance generated permitted) as [reference_types reference_bodies].
  destruct (template_typed_layout Σ wfΣ hInj hNorm Γ defs Γ reference
    types bodies reference_types reference_bodies closed erased) as [checked same].
  eapply check_fix_from_generated_layout;
    [exact header|exact generated|exact checked|exact same|exact results|].
  exact (compare_generated_model_block wfΣ Γ defs reference
    code_chain model_views local types reference_types bodies reference_bodies same).
Qed.

(** Typing provides representatives that agree literally under Template
    erasure. Their source terms differ only in binder names. *)
Local Lemma align_checked_pair {cf : checker_flags}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    Γ Δ t u T U :
  nl (annotation_skeleton t) = nl (annotation_skeleton u) ->
  typing Σ Γ t T -> typing Σ Δ u U ->
  typed_name_alignment (Σ := Σ) Γ Δ t u T U.
Proof.
  intros erased typed typed'.
  pose proof (aligned := align_binder_names_typed wfΣ).
  exists (align_binder_names t), (align_binder_names u).
  repeat split.
  - apply align_binder_names_upto_names.
  - apply align_binder_names_upto_names.
  - apply (f_equal trans) in erased.
    rw !C.trans_nl !C.trans_annotation_skeleton in erased.
    now rw !trans_align_binder_names.
  - exact (aligned _ _ _ typed).
  - exact (aligned _ _ _ typed').
Qed.

(** The Template guard accepts an erased block only when ElimGuard accepts
    its typed PCUIC source. The premises are available before type_Fix. *)
Theorem template_elim_guard_sound {cf : checker_flags}
    (Σ : global_env_ext) ds Γ defs
    (wfΣ : wf Σ)
    (staged : staged_declarations_translation Σ.1.(declarations) ds)
    (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  wf_fixpoint Σ defs ->
  TG.check_fix ds (trans_local Γ) (map template_erased_definition defs) = true ->
  PG.check_fix Σ Γ defs = true.
Proof.
  intros local types bodies formed accepted.
  eapply template_elim_guard_sound_from_recovery;
    [exact wfΣ|exact staged|exact hInj|exact hNorm|exact local|exact types|
      exact bodies|exact formed|exact accepted| |].
  - intros A B s r same typed typed'. apply sq.
    eapply copied_type_chain_aligned; try eassumption.
    exact (align_checked_pair _ wfΣ _ _ _ _ _ _ same typed typed').
  - intros Δ Ξ t u T U [move _] same typed typed'.
    exact (copied_model_view_aligned wfΣ hInj hNorm hComparison Δ Ξ t u T U
      (normal_ctx_move_sym (typing_wf_local typed) move)
      (align_checked_pair _ wfΣ _ _ _ _ _ _ same typed typed')).
Qed.

End TemplateFixElimGuardSound.
Import TemplateFixElimGuardSound TemplateGuardSpecification PCUICSyntacticPositivityCorrect config
  ssreflect ssrbool.

(** Both guard directions use the same staged environment witnesses.
    Neither ElimGuard accepts cofixpoints. *)
#[global] Instance elim_guard_correspondence {cf : checker_flags} :
  @TemplateGuardCorrespondence cf PG.elim_guard_checker syntactic_positivity_criterion
    syntactic_positivity_stable TG.elim_guard_checker.
Proof.
  constructor.
  - intros Σ ds is_cofix Γ defs wfΣ staged hInj hNorm hComparison
      local types bodies formed accepted.
    destruct is_cofix; [discriminate accepted|].
    exact (template_elim_guard_sound Σ ds Γ defs wfΣ staged hInj hNorm hComparison
      local types bodies formed accepted).
  - exact C.elim_guard_acceptance_complete.
Qed.

(** ElimGuard emits no additional typing obligations. *)
#[global] Instance elim_guard_template_obligations {cf : checker_flags} :
  @TemplateGuardObligations cf PG.elim_guard_checker syntactic_positivity_criterion
    syntactic_positivity_stable TG.elim_guard_checker :=
  @template_guard_obligations_none cf PG.elim_guard_checker syntactic_positivity_criterion
    syntactic_positivity_stable TG.elim_guard_checker (fun _ _ => eq_refl).

(** The bidirectional rules can remove casts. For a typed, well-shaped
    reconstruction, the exact condition for agreement on the original
    source is that reading back the reconstructed block preserves the
    Template decision. This applies to every such output independently
    of the derivation used to produce it. *)
Section Readback.
Import utils PCUICAst PCUICTyping PCUICCumulativitySpec TemplateStaged
  TemplateConversionFoundations.TemplateConversionContexts PCUICToTemplate
  PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Local Existing Instance PG.elim_guard_checker.
Local Existing Instance TG.elim_guard_checker.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Context {cf : checker_flags} (Σ : global_env_ext) ds (co : bool) Γ out
    (well : wf Σ)
    (staged : staged_declarations_translation Σ.1.(declarations) ds)
    (inj : DeepTypeCtorInjStatement Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ)
    (local : wf_local Σ Γ)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) out)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out)
    (shape : if co then wf_cofixpoint Σ out else wf_fixpoint Σ out).
Local Abbreviation accepts := (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
  ds co (trans_local Γ)).
Local Abbreviation guarded := (if co then cofix_guard Σ Γ out else fix_guard Σ Γ out).

Lemma elim_guard_readback_iff :
  accepts (map template_erased_definition out) = true <-> guarded.
Proof.
  exact (TemplateGuardReadback.guard_readback_iff Σ ds co Γ out well staged inj norm
    types bodies cmp local shape).
Qed.

Theorem elim_guard_source_iff raw :
  (accepts raw = true <-> guarded) <->
  accepts raw = accepts (map template_erased_definition out).
Proof.
  exact (TemplateGuardReadback.guard_source_iff Σ ds co Γ out well staged inj norm
    types bodies cmp local raw shape).
Qed.

Corollary elim_guard_iff_on_exact_readback raw
    (same : raw = map template_erased_definition out) :
  accepts raw = true <-> guarded.
Proof. subst raw. exact elim_guard_readback_iff. Qed.
(** This is the equality supplied by successful direct reconstruction.
    It permits casts in both signatures and bodies. *)
Corollary elim_guard_cast_view_iff source
    (same : template_guard_view Σ ds source = map template_erased_definition out) :
  accepts (template_guard_view Σ ds source) = true <-> guarded.
Proof. exact (elim_guard_iff_on_exact_readback _ same). Qed.

(** The executable recursive test combines guard and shape. For that
    test shape need not be a premise, since both directions of the
    independent shape check are available. *)
Import TemplateRecursiveWellformed.
Local Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.
Theorem elim_recursive_guard_view_iff source
    (same : template_guard_view Σ ds source = map template_erased_definition out) :
  template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
    (trans_local Γ) (template_guard_view Σ ds source) = true <->
  guarded /\ (if co then wf_cofixpoint Σ out else wf_fixpoint Σ out).
Proof.
  exact (TemplateGuardReadback.recursive_guard_view_iff Σ ds co Γ out well staged inj norm
    types bodies cmp local source same).
Qed.
End Readback.
