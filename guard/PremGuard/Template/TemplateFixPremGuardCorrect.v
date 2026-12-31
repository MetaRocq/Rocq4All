(* Distributed under the terms of the MIT license. *)
(** Restricted Template PremGuard correspondence on the original
    reconstruction. The source cast check supplies hypotheses for the
    placement of lifts and the guardedness of stored annotations. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Import PCUICSubstCongr.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotationSkeleton PCUICGuardSpecification PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction
  PCUICWfUniverses PCUICOnFreeVars PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuardCorrect PCUICFixElimGuardTests.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuardLemmas.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityUniformParameters
  PCUICSyntacticPositivityUniformParametersLemmas.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard PCUICFixPremGuardCorrect.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateConversionTwoContexts
  TemplateGuardSpecification TemplateRecursiveWellformed
  TemplateDirectDeclarationCheck TemplateConversionSimulations.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
From MetaRocq.SafeChecker Require PCUICRaiseLift TemplateAnnotationSearch.
From MetaRocq.SafeChecker Require Import PCUICRaiseInterpolation
  TemplateConversionCumul TemplateConversionCumulSound TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.UntypedSafeChecker Require UntypedSpineNormal.
From MetaRocq.SafeChecker Require TemplateBidirectional TemplateDirectReconstruction.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard
  TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.
From MetaRocq.SafeChecker Require TemplateCaseTyping PCUICConversionCongruence.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
From MetaRocq.PCUIC Require Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp
  PCUICAnnotatedTypingUnique PCUICSubstitution PCUICAnnotatedCumulTyping PCUICSubslet
  PCUICAnnotatedTypingBoundary PCUICInductiveRenaming PCUICEraseAnnotations.
From MetaRocq.Common Require Import Reflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeNameless.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuard.
Module R := TemplateDirectReconstruction.DirectReconstruction.

From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityEliminatorsCorrect.
Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

From MetaRocq.SafeChecker.PremGuard Require Import TemplateFixPremGuard.
From MetaRocq.SafeChecker Require Import TemplateConversionBinderNames.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuard TemplateFixElimGuardCorrect.

Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardLemmas.Descent.

(** Constructor field classification does not depend on binder names. *)
Local Lemma recursive_field_selection_nl ind Δ :
  P.recursive_field_selection ind (nlctx Δ) = P.recursive_field_selection ind Δ.
Proof.
  unfold P.recursive_field_selection, nlctx.
  induction Δ as [|[na [body|] ty s] Δ ih]; cbn;
    now rw ?Descent.recursive_field_view_isSome_nl ?ih.
Qed.

Local Lemma recursive_field_selection_skeleton ind fields :
  forallb FieldSpines.method_field_type_spineb fields ->
  P.recursive_field_selection ind (recursive_skeleton_context fields) =
    P.recursive_field_selection ind fields.
Proof.
  unfold P.recursive_field_selection, recursive_skeleton_context, map_context_su.
  induction fields as [|[na [value|] A s] fields ih]; cbn [map forallb];
    intros spines; [reflexivity| |].
  - cbn [FieldSpines.method_field_type_spineb decl_body andb] in spines.
    cbn [map_decl_su decl_body isSome andb negb].
    now rw ih.
  - move/andP: spines => [spine remaining].
    have valid := proj1 (FieldSpines.type_spine_without_arity_liftsb_spec A) spine.
    cbn [map_decl_su decl_body decl_type decl_sort isSome andb negb].
    now rw (FieldSpines.recursive_field_view_skeleton_isSome _ _ s Sort.type0 valid) (ih remaining).
Qed.

Local Lemma branch_selection_nl m ci k :
  P.recursive_branch_selection_block
    (guard_block_without_projections (nl_mutual_inductive_body m)) ci k =
  P.recursive_branch_selection_block m ci k.
Proof.
  unfold P.recursive_branch_selection_block. cbn.
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw !nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))) as [o|]; cbn; [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_ctors o) k); cbn; [|reflexivity].
  apply recursive_field_selection_nl.
Qed.

Local Lemma parameter_reference_nl refs t :
  Uniform.parameter_reference refs (nl t) = Uniform.parameter_reference refs t.
Proof. induction t; cbn; auto. Qed.

Local Lemma uniform_prefix_nl refs next remaining args :
  Uniform.uniform_prefix refs next remaining (map nl args) =
  Uniform.uniform_prefix refs next remaining args.
Proof.
  induction remaining in next, args |- *; destruct args; cbn; try reflexivity.
  rw parameter_reference_nl.
  destruct (Uniform.parameter_reference refs t); cbn; [|reflexivity].
  now rw IHremaining.
Qed.

Local Lemma uniform_field_nl kn ninds npars refs t :
  Uniform.uniform_field kn ninds npars refs (nl t) =
  Uniform.uniform_field kn ninds npars refs t.
Proof.
  induction t in refs |- *; cbn; try now auto.
  destruct (_ && _); [apply uniform_prefix_nl|reflexivity].
Qed.

Local Lemma parameter_references_nl Δ next refs :
  Uniform.parameter_references (nlctx Δ) next refs =
  Uniform.parameter_references Δ next refs.
Proof.
  induction Δ as [|[na [body|] ty s] Δ ih] in next, refs |- *;
    cbn [nlctx map Uniform.parameter_references]; now rw ?ih.
Qed.

Local Lemma uniform_fields_nl kn ninds npars refs Δ :
  Uniform.uniform_fields kn ninds npars refs (nlctx Δ) =
  Uniform.uniform_fields kn ninds npars refs Δ.
Proof.
  induction Δ as [|[na [body|] ty s] Δ ih] in refs |- *;
    cbn [nlctx map Uniform.uniform_fields]; now rw ?uniform_field_nl ?ih.
Qed.

Local Lemma count_uniform_parameters_nl kn m :
  Uniform.count_uniform_parameters kn
    (guard_block_without_projections (nl_mutual_inductive_body m)) =
  Uniform.count_uniform_parameters kn m.
Proof.
  unfold Uniform.count_uniform_parameters.
  cbn [guard_block_without_projections nl_mutual_inductive_body ind_params ind_bodies ind_npars].
  rw !length_map.
  have refs : forall Δ, Uniform.parameter_references (List.rev (nlctx Δ)) 0 [] =
    Uniform.parameter_references (List.rev Δ) 0 [].
  { intros Δ. unfold nlctx. rw -map_rev. apply parameter_references_nl. }
  rw refs.
  set (ninds := #|ind_bodies m|).
  set (npars := ind_npars m).
  set (refs' := Uniform.parameter_references (List.rev (ind_params m)) 0 []).
  have fields : forall Δ,
    Uniform.uniform_fields kn ninds npars refs' (List.rev (nlctx Δ)) =
    Uniform.uniform_fields kn ninds npars refs' (List.rev Δ).
  { intros Δ. unfold nlctx. rw -map_rev. apply uniform_fields_nl. }
  have constructors : forall ctors initial,
    fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (map nl_constructor_body ctors) initial =
    fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      ctors initial.
  { induction ctors as [|ctor ctors ih]; intros initial; cbn; [reflexivity|].
    rw fields. apply ih. }
  generalize (ind_bodies m). intros bodies.
  enough (general : forall bs initial,
    fold_left (fun count body => fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (ind_ctors body) count) (map guard_inductive_without_projections (map nl_one_inductive_body bs)) initial =
    fold_left (fun count body => fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (ind_ctors body) count) bs initial) by apply general.
  clear bodies. intros bodies initial.
  induction bodies as [|body bodies ih] in initial |- *; cbn; [reflexivity|].
  rw constructors. apply ih.
Qed.

Local Lemma erased_context_upto_names Δ :
  eq_context_upto_names (erased_context Δ) (nlctx (erased_context Δ)).
Proof.
  induction Δ as [|d Δ ih]; cbn [erased_context nlctx map]; constructor;
    try exact ih. constructor. reflexivity.
Qed.

Local Lemma nl_skeleton_names t : forall napp,
  eq_term_upto_univ_napp empty_global_env eq eq napp
    (annotation_skeleton t) (nl (annotation_skeleton t)).
Proof.
  induction t using term_forall_list_ind; intros napp; cbn [annotation_skeleton nl].
  all: try solve [reflexivity].
  all: try constructor; try reflexivity; eauto.
  all: try solve [rw map_map; apply All2_map;
    eapply All_All2; [eassumption|]; intros a ih; apply ih].
  all: try solve [apply All2_same; reflexivity].
  - unfold eq_predicate, nl_predicate. cbn.
    destruct X as [params [indices [cached result]]].
    repeat split; try reflexivity; try apply erased_context_upto_names; eauto.
    all: try solve [rw map_map; apply All2_map;
      eapply All_All2; [eassumption|]; intros a ih; apply ih].
    all: try solve [apply box; apply All2_same; reflexivity].
  - unfold eq_branches. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros branch [context_names body]. split.
    + apply erased_context_upto_names.
    + exact (body 0).
  - unfold eq_mfixpoint. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - unfold eq_mfixpoint. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - destruct p as [? []]; constructor; cbn in X; intuition eauto.
    destruct a; cbn in *.
    rw map_map. apply All2_map.
    eapply All_All2; [eassumption|]. intros a ih. apply ih.
Qed.

Local Definition inductive_view (m : mutual_inductive_body) :=
  guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton m)).

Local Definition inductive_component_view c :=
  guard_inductive_without_projections (nl_one_inductive_body (guard_inductive_skeleton c)).

Local Lemma singleton_branch_selection {cf : checker_flags} {pc : PositivityCriterion}
    {pst : PositivityStable} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (kernel : direct_kernel_assumptions) kn m :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl m) ->
  forall ci k,
    P.recursive_branch_selection
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view m))) ci k = [] \/
    P.recursive_branch_selection
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view m))) ci k =
    P.recursive_branch_selection Σ ci k.
Proof.
  intros wfΣ declared ci k.
  unfold P.recursive_branch_selection at 1 2.
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  case: eqb_spec => [same|different]; [right|now left].
  unfold P.recursive_branch_selection. rw same declared.
  unfold inductive_view. rw branch_selection_nl.
  unfold P.recursive_branch_selection_block.
  cbn [guard_block_skeleton ind_npars ind_bodies].
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))) as [component|] eqn:component_at;
    cbn; [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_ctors component) k) as [ctor|] eqn:ctor_at; cbn; [|reflexivity].
  apply recursive_field_selection_skeleton.
  apply (TemplateSyntacticPositivityEliminatorsCorrect.declared_constructor_field_spines
    kernel Σ (ci_ind ci) k m component ctor wfΣ).
  split; [split|exact ctor_at].
  - unfold declared_minductive. cbn. rw same. now apply lookup_global_Some_if_In.
  - exact component_at.
Qed.

Local Lemma read_prefix_inductive_view kn m c d :
  P.read_prefix (inductive_view m) (inductive_component_view c) kn d =
  P.read_prefix m c kn d.
Proof.
  unfold P.read_prefix.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|reflexivity].
  cbn beta iota zeta.
  have uniform := PCUICFixElimGuardCorrect.PCUICFixElimGuardRegeneration.count_uniform_parameters_skeleton.
  cbn [inductive_view inductive_component_view guard_block_without_projections
    guard_inductive_without_projections nl_mutual_inductive_body nl_one_inductive_body
    ind_npars ind_indices].
  rw !uniform count_uniform_parameters_nl context_assumptions_nlctx
    PCUICFixPremGuardCorrect.component_assumptions_skeleton uniform.
  reflexivity.
Qed.

Lemma check_shape_singleton {cf : checker_flags} {pc : PositivityCriterion}
    {pst : PositivityStable} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (kernel : direct_kernel_assumptions) kn m defs :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl m) ->
  P.check_fix_shape (add_global_decl empty_global_env
    (kn, InductiveDecl (inductive_view m))) defs = true ->
  P.check_fix_shape Σ defs = true.
Proof.
  intros wfΣ declared.
  have branches := @singleton_branch_selection cf pc pst gc gcc Σ kernel kn m wfΣ declared.
  unfold P.check_fix_shape.
  destruct (map skeleton_def defs) as [|d rest] eqn:skeleton; [discriminate|].
  unfold P.recover_fixpoint_block.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|discriminate].
  cbn beta iota zeta.
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  case: eqb_spec => [same|different]; [|discriminate].
  fold (lookup_env Σ (inductive_mind ind)).
  rw same declared.
  have bodies : ind_bodies (inductive_view m) = map inductive_component_view (ind_bodies m).
  { unfold inductive_view, inductive_component_view.
    cbn [guard_block_without_projections nl_mutual_inductive_body guard_block_skeleton ind_bodies].
    now rw !map_map. }
  rw bodies.
  destruct (ind_bodies m) as [|c cs] eqn:members; [discriminate|].
  cbn [map nth_error inductive_component_view guard_inductive_without_projections
    nl_one_inductive_body guard_inductive_skeleton ind_kelim].
  destruct (ind_kelim c); [|discriminate].
  rw read_prefix_inductive_view.
  destruct (P.read_prefix m c kn d) as [[[first v] prefix]|]; [|discriminate].
  cbn beta iota zeta.
  rw bodies members.
  generalize (mapi (fun i d => (i,d)) (d :: rest)) (c :: cs).
  intros entries components.
  induction entries as [|[i entry] entries ih] in components |- *;
    destruct components as [|component components]; cbn [map forallb2];
    try discriminate; try reflexivity.
  move/andP => [head tail]. apply/andP. split; [|now apply ih].
  unfold P.check_fixpoint_definition, P.check_fixpoint_prefix in *.
  rw read_prefix_inductive_view in head.
  move/andP: head => [prefix_ok body_ok].
  apply/andP. split; [exact prefix_ok|].
  unfold P.check_one_fix_with_prefix in *.
  destruct (P.decompose_fix_body _ _ _ _ _) as [[tagged core]|]; [|discriminate].
  destruct core; try discriminate.
  move/andP: body_ok => [same_ind body_ok]. apply/andP. split; [exact same_ind|].
  now eapply PCUICFixPremGuardCorrect.check_elim_case_environment.
Qed.

(** A cached type with no free references to the mutual block passes
    the annotation traversal, even when it mentions local binders. *)
Lemma annotation_without_recursive_references nfix defs fixed class Δ annotation spine :
  on_free_vars (fun i => (i <? #|Δ|) || (#|Δ| + nfix <=? i)) annotation ->
  P.check_annotated_body nfix defs fixed class Δ annotation spine = true.
Proof.
  intros scoped.
  pose (outside i := (i <? #|Δ|) || (#|Δ| + nfix <=? i)).
  pose (rename_away i := if outside i then i else #|Δ| + nfix).
  have no_recursive_binder : Descent.guard_outside_window #|Δ| nfix rename_away.
  { intros i. unfold rename_away, outside.
    case e: (_ || _); [|right; reflexivity].
    move/orP: e => [/Nat.ltb_lt below | /Nat.leb_le above]; tauto. }
  have same : rename rename_away annotation = annotation.
  { transitivity (rename ren_id annotation); [|exact (rename_ren_id annotation)].
    eapply (rename_ext_cond outside); [|exact scoped].
    intros i outside_i. unfold rename_away. now rw outside_i. }
  rw -same. now eapply PCUICFixPremGuardLemmas.Body.check_annotated_body_outside.
Qed.

(** Extra arguments do not affect a call that already supplies its
    structural argument. The application rule checks each extra
    argument's term and annotations separately. *)
Local Lemma check_recursive_call_app Δ fixed rarg class spine arguments :
  P.check_recursive_call Δ fixed rarg class spine = true ->
  P.check_recursive_call Δ fixed rarg class (spine ++ arguments) = true.
Proof.
  unfold P.check_recursive_call.
  destruct (nth_error spine rarg) as [[structural annotation]|] eqn:found; [|discriminate].
  have inside : rarg < #|spine| by apply nth_error_Some; rw found; discriminate.
  rw nth_error_app1 // found.
  have prefix : firstn (S rarg) (spine ++ arguments) = firstn (S rarg) spine.
  { have zero : S rarg - #|spine| = 0 by lia.
    now rw firstn_app zero /= app_nil_r. }
  move/andP => [/andP [fixed_ok descent] sorts]. apply/andP. split; [apply/andP; split|now rw prefix].
  - unfold P.check_fixed_prefix in *.
    apply forallb_forall. intros j occurs.
    have ok := (proj1 (forallb_forall _ _) fixed_ok j occurs).
    destruct (nth_error (map fst spine) j) as [t|] eqn:position; [|discriminate].
    have bound : j < #|map fst spine| by apply nth_error_Some; rw position; discriminate.
    now rw map_app nth_error_app1 // position.
  - exact descent.
Qed.

Lemma check_annotated_body_extend_spine nfix defs fixed class t Δ spine arguments :
  P.check_annotated_body nfix defs fixed class Δ t spine = true ->
  P.check_annotated_body nfix defs fixed class Δ t (spine ++ arguments) = true.
Proof.
  induction t in spine |- *; cbn [P.check_annotated_body]; try easy.
  - destruct (P.is_fix_struct nfix defs Δ n); [apply check_recursive_call_app|easy].
  - move/andP => [argument function]. apply/andP. split; [exact argument|].
    exact (IHt3 _ function).
Qed.

(** Removing an ordinary binder above the recursive context shifts
    addresses in the recursive window by one and preserves the member
    and its structural-argument position. *)
Local Lemma is_fix_struct_remove_binder nfix defs
    (inner inner' outer : P.subterm_context) binder index :
  #|inner| = #|inner'| ->
  #|inner| < index ->
  P.is_fix_struct nfix defs (inner' ++ outer) (index - 1) =
  P.is_fix_struct nfix defs (inner ++ (binder, P.NotSubterm) :: outer) index.
Proof.
  intros same shorter.
  unfold P.is_fix_struct. rw !length_app -same. cbn [length].
  have lower :
    ((#|inner| + #|outer|) <=? index - 1) =
    ((#|inner| + S #|outer|) <=? index).
  { destruct (Nat.leb_spec (#|inner| + #|outer|) (index - 1)),
      (Nat.leb_spec (#|inner| + S #|outer|) index); try reflexivity; lia. }
  have upper :
    ((index - 1) <? (#|inner| + #|outer| + nfix)) =
    (index <? (#|inner| + S #|outer| + nfix)).
  { destruct (Nat.ltb_spec (index - 1) (#|inner| + #|outer| + nfix)),
      (Nat.ltb_spec index (#|inner| + S #|outer| + nfix)); try reflexivity; lia. }
  have member : index - 1 - (#|inner| + #|outer|) =
    index - (#|inner| + S #|outer|) by lia.
  now rw lower upper member.
Qed.

(** Substituting an ordinary binder inside the fixed arguments shifts
    each fixed variable by one. The replacement cannot affect them. *)
Lemma check_fixed_prefix_subst_local newer_binders older_binders nfixed args replacement :
  nfixed <= older_binders ->
  P.check_fixed_prefix (newer_binders + S older_binders) nfixed args = true ->
  P.check_fixed_prefix (newer_binders + older_binders) nfixed
    (map (subst [replacement] newer_binders) args) = true.
Proof.
  unfold P.check_fixed_prefix.
  intros within_prefix checked.
  apply forallb_forall. intros j position.
  have fixed_argument := (proj1 (forallb_forall _ _) checked j position).
  apply in_seq in position.
  rw nth_error_map.
  destruct (nth_error args j) as [argument|]; [|discriminate].
  destruct argument; try discriminate fixed_argument.
  apply eqb_eq in fixed_argument. subst n.
  cbn [option_map].
  have outside : newer_binders + S older_binders - S j >= newer_binders + 1 by lia.
  rw (subst_rel_gt [replacement] (newer_binders + S older_binders - S j) newer_binders outside).
  have index : newer_binders + S older_binders - S j - 1 = newer_binders + older_binders - S j by lia.
  cbn [length]. now rw index eqb_refl.
Qed.

Lemma direct_subterm_spec_subst_nonsubterm inner inner' binder outer replacement argument :
  map snd inner = map snd inner' ->
  P.direct_subterm_spec (inner ++ (binder, P.NotSubterm) :: outer) argument = P.StrictSubterm ->
  P.direct_subterm_spec (inner' ++ outer) (subst [replacement] #|inner| argument) = P.StrictSubterm.
Proof.
  intros tags.
  have target_tags : map snd (inner ++ outer) = map snd (inner' ++ outer)
    by now rw !map_app tags.
  rw -(PCUICFixPremGuardLemmas.Body.direct_subterm_spec_context _ _ _ target_tags).
  clear inner' tags target_tags.
  induction argument; cbn [P.direct_subterm_spec]; intros strict; try discriminate.
  - destruct (lt_eq_lt_dec n #|inner|) as [[before|same]|after].
    + rw (subst_rel_lt _ _ _ before).
      cbn [P.direct_subterm_spec].
      rw (nth_error_app_lt _ _ _ before).
      now rw (nth_error_app_lt _ _ _ before) in strict.
    + subst n. rw (nth_error_app_ge _ _ _ (Nat.le_refl _)) in strict.
      replace (#|inner| - #|inner|) with 0 in strict by lia. discriminate.
    + have outside : n >= #|inner| + #|[replacement]| by cbn; lia.
      rw (subst_rel_gt [replacement] n #|inner| outside).
      cbn [P.direct_subterm_spec List.length].
      have shifted : #|inner| <= n - 1 by lia.
      rw (nth_error_app_ge _ _ _ shifted).
      have bound : #|inner| <= n by lia.
      rw (nth_error_app_ge _ _ _ bound) in strict.
      replace (n - #|inner|) with (S (n - 1 - #|inner|)) in strict by lia.
      exact strict.
  - cbn [subst P.direct_subterm_spec]. now apply IHargument3.
Qed.

Local Lemma check_recursive_call_subst_local fixed rarg class
    (inner inner' outer : P.subterm_context) binder replacement spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_recursive_call (inner ++ (binder, P.NotSubterm) :: outer)
    fixed rarg class spine = true ->
  P.check_recursive_call (inner' ++ outer) fixed rarg class
    (map (fun entry => (subst [replacement] #|inner| entry.1, entry.2)) spine) = true.
Proof.
  intros tags fixed_inside checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  unfold P.check_recursive_call in *.
  rw nth_error_map.
  destruct (nth_error spine rarg) as [[argument annotation]|]; [|discriminate].
  move/andP: checked => [/andP [fixed_ok descent] sorts].
  apply/andP. split; [apply/andP; split|].
  - rw length_app /= in fixed_ok. rw length_app -inner_length.
    have transported := check_fixed_prefix_subst_local _ _ _ _ replacement fixed_inside fixed_ok.
    now rw !map_map in transported |- *.
  - have smaller : P.direct_subterm_spec (inner ++ (binder, P.NotSubterm) :: outer) argument =
      P.StrictSubterm.
    { destruct (P.direct_subterm_spec _ _) in descent |- *; try discriminate; reflexivity. }
    cbn [fst]. now rw (direct_subterm_spec_subst_nonsubterm _ _ _ _ replacement argument tags smaller).
  - rw firstn_map forallb_map. exact sorts.
Qed.

Local Lemma check_annotated_variable_subst_local nfix defs fixed class
    (inner inner' outer : P.subterm_context) binder replacement index spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed class (inner' ++ outer) (lift0 #|inner| replacement) [] = true ->
  P.check_annotated_body nfix defs fixed class
    (inner ++ (binder, P.NotSubterm) :: outer) (tRel index) spine = true ->
  P.check_annotated_body nfix defs fixed class (inner' ++ outer)
    (subst [replacement] #|inner| (tRel index))
    (map (fun entry => (subst [replacement] #|inner| entry.1, entry.2)) spine) = true.
Proof.
  intros tags fixed_inside replacement_ok checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  destruct (Nat.lt_trichotomy index #|inner|) as [before|[same|after]].
  - rw (subst_rel_lt _ _ _ before).
    cbn [P.check_annotated_body]. suffices outside : P.is_fix_struct nfix defs (inner' ++ outer) index = None by now rw outside.
    apply Descent.is_fix_struct_outside. left.
    rw length_app -inner_length. lia.
  - subst index.
    have substituted : subst [replacement] #|inner| (tRel #|inner|) = lift0 #|inner| replacement.
    { eapply (subst_rel_eq _ _ 0); [reflexivity|lia]. }
    rw substituted. change (P.check_annotated_body nfix defs fixed class
      (inner' ++ outer) (lift0 #|inner| replacement)
      ([] ++ map (fun entry => (subst [replacement] #|inner| entry.1, entry.2)) spine) = true).
    now apply check_annotated_body_extend_spine.
  - have moved : index >= #|inner| + #|[replacement]| by cbn; lia.
    rw (subst_rel_gt _ _ _ moved).
    cbn [length P.check_annotated_body] in checked |- *.
    rw (is_fix_struct_remove_binder nfix defs inner inner' outer binder index inner_length after).
    destruct (P.is_fix_struct _ _ _ _); [|reflexivity].
    exact (check_recursive_call_subst_local fixed n class inner inner' outer binder replacement spine tags fixed_inside checked).
Qed.

(** Transport the body check under a substitution acting below the local
    binders. Only the variable case depends on the change of context. *)
Local Lemma check_annotated_body_inst_local nfix defs fixed class t
    (base target_base : P.subterm_context) σ :
  (forall inner target index spine, map snd inner = map snd target ->
    P.check_annotated_body nfix defs fixed class (inner ++ base) (tRel index) spine = true ->
    P.check_annotated_body nfix defs fixed class (target ++ target_base)
      (inst (up #|inner| σ) (tRel index))
      (map (fun entry => (inst (up #|inner| σ) entry.1, entry.2)) spine) = true) ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed class (inner ++ base) t spine = true ->
  P.check_annotated_body nfix defs fixed class (target ++ target_base)
    (inst (up #|inner| σ) t)
    (map (fun entry => (inst (up #|inner| σ) entry.1, entry.2)) spine) = true.
Proof.
  intros variables.
  induction t using term_forall_list_ind; intros inner target spine tags checked.
  all: try solve [eapply variables; eassumption].
  all: cbn [inst P.check_annotated_body] in checked |- *; try exact checked.
  all: rw ?Descent.guard_inst_up_add.
  all: try solve [
    rw forallb_map; apply All_forallb; apply forallb_All in checked;
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|];
    intros d [[ih_type ih_body] guarded]; cbn [map_def dtype dbody];
    move/andP: guarded => [type_guarded body_guarded]; apply/andP;
    split; [exact (ih_type _ _ [] tags type_guarded)|];
    let new_context := lazymatch goal with
      | |- context [P.check_annotated_body _ _ _ _ (?prefix ++ _) _ _] => prefix
      end in
    let old_context := lazymatch type of body_guarded with
      | context [P.check_annotated_body _ _ _ _ (?prefix ++ _) _ _] => prefix
      end in
    have transferred := ih_body (old_context ++ inner) (new_context ++ target) []
      ltac:(now rw !map_app !Descent.tag_context_tags !fix_context_length length_map tags);
    rw -!app_assoc length_app Descent.tag_context_length fix_context_length in transferred;
    rw ?Descent.guard_inst_up_add; exact (transferred body_guarded)].
  - move/andP: checked => [domain codomain].
    apply/andP. split; [exact (IHt1 _ _ [] tags domain)|].
    exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
      ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
      [] ltac:(now cbn; rw tags) codomain).
  - move/andP: checked => [/andP [domain codomain] body].
    apply/andP. split; [apply/andP; split|].
    + exact (IHt1 _ _ [] tags domain).
    + exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt3 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) body).
  - move/andP: checked => [/andP [/andP [value domain] codomain] body].
    apply/andP. split; [apply/andP; split; [apply/andP; split|]|].
    + exact (IHt1 _ _ [] tags value).
    + exact (IHt2 _ _ [] tags domain).
    + exact (IHt4 ((vdef n sB t1 t2, P.NotSubterm) :: inner)
        ((vdef n sB (inst (up #|inner| σ) t1)
          (inst (up #|inner| σ) t2), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt3 ((vdef n sB t1 t2, P.NotSubterm) :: inner)
        ((vdef n sB (inst (up #|inner| σ) t1)
          (inst (up #|inner| σ) t2), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) body).
  - move/andP: checked => [/andP [/andP [domain codomain] argument] fn].
    apply/andP. split; [apply/andP; split; [apply/andP; split|]|].
    + exact (IHt1 _ _ [] tags domain).
    + exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt4 _ _ [] tags argument).
    + exact (IHt3 _ _ ((t4, sB) :: spine) tags fn).
  - rw forallb_map. apply All_forallb. apply forallb_All in checked.
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|].
    intros term [ih guarded]. exact (ih _ _ [] tags guarded).
  - rw forallb_map. apply All_forallb. apply forallb_All in checked.
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|].
    intros term [ih guarded]. exact (ih _ _ [] tags guarded).
  - destruct X as [parameters [indices [_ predicate]]].
    move/andP: checked => [/andP [/andP [/andP [params indices_ok] subject] result] branches].
    cbn [inst_predicate map_predicate_k map_branch_k pparams pindices pcontext preturn bcontext bbody].
    apply/andP. split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. apply forallb_All in params.
      eapply All_impl; [exact (All_prod _ _ _ _ parameters params)|].
      intros parameter [ih guarded]. exact (ih _ _ [] tags guarded).
    + rw forallb_map. apply All_forallb. apply forallb_All in indices_ok.
      eapply All_impl; [exact (All_prod _ _ _ _ indices indices_ok)|].
      intros index [ih guarded]. exact (ih _ _ [] tags guarded).
    + exact (IHt _ _ [] tags subject).
    + have transferred := predicate (P.tag_context P.NotSubterm p.(pcontext) ++ inner)
        (P.tag_context P.NotSubterm p.(pcontext) ++ target) []
        ltac:(now rw !map_app tags).
      rw -!app_assoc length_app Descent.tag_context_length in transferred.
      rw ?Descent.guard_inst_up_add; exact (transferred result).
    + rw forallb_map. apply All_forallb. apply forallb_All in branches.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches)|].
      intros branch [[_ ih] guarded].
      cbn [inst_branch map_branch_k bcontext bbody].
      have transferred := ih (P.tag_context P.NotSubterm branch.(bcontext) ++ inner)
        (P.tag_context P.NotSubterm branch.(bcontext) ++ target) []
        ltac:(now rw !map_app tags).
      rw -!app_assoc length_app Descent.tag_context_length in transferred.
      rw ?Descent.guard_inst_up_add; exact (transferred guarded).
  - move/andP: checked => [params subject].
    apply/andP. split; [|exact (IHt _ _ [] tags subject)].
    rw forallb_map. apply All_forallb. apply forallb_All in params.
    eapply All_impl; [exact (All_prod _ _ _ _ X params)|].
    intros parameter [ih guarded]. exact (ih _ _ [] tags guarded).
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct a; cbn in *.
    destruct X as [ht [hd hv]].
    move/andP: checked => [/andP [values_guarded default_guarded] type_guarded].
    apply/andP. split; [apply/andP; split|].
    + rw forallb_map. apply All_forallb. apply forallb_All in values_guarded.
      eapply All_impl; [exact (All_prod _ _ _ _ hv values_guarded)|].
      intros value [ih guarded]. exact (ih _ _ [] tags guarded).
    + exact (hd _ _ [] tags default_guarded).
    + exact (ht _ _ [] tags type_guarded).
  - now apply (IHt _ _ [] tags).
  - move/andP: checked => [arity body]. apply/andP. split.
    + exact (IHt1 _ _ [] tags arity).
    + exact (IHt2 _ _ [] tags body).
  - now apply (IHt _ _ [] tags).
Qed.

(** Insert binders inside the fixed prefix. Each fixed variable crosses
    the cutoff and its index increases by the number inserted. *)
Lemma check_fixed_prefix_lift_local newer_binders inserted_binders older_binders nfixed args :
  nfixed <= older_binders ->
  P.check_fixed_prefix (newer_binders + older_binders) nfixed args = true ->
  P.check_fixed_prefix (newer_binders + inserted_binders + older_binders) nfixed
    (map (lift inserted_binders newer_binders) args) = true.
Proof.
  unfold P.check_fixed_prefix.
  intros within_prefix checked.
  apply forallb_forall. intros j position.
  have fixed_argument := (proj1 (forallb_forall _ _) checked j position).
  apply in_seq in position.
  rw nth_error_map.
  destruct (nth_error args j) as [argument|]; [|discriminate].
  destruct argument; try discriminate fixed_argument.
  apply eqb_eq in fixed_argument. subst n.
  cbn [option_map].
  have above_cutoff : newer_binders <= newer_binders + older_binders - S j by lia.
  rw (lift_rel_ge inserted_binders _ _ above_cutoff).
  have shifted_index :
    inserted_binders + (newer_binders + older_binders - S j) =
    newer_binders + inserted_binders + older_binders - S j by lia.
  now rw shifted_index eqb_refl.
Qed.

Lemma direct_subterm_spec_lift_local
    (inner inner' inserted outer : P.subterm_context) argument :
  map snd inner = map snd inner' ->
  P.direct_subterm_spec (inner' ++ inserted ++ outer)
    (lift #|inserted| #|inner| argument) =
  P.direct_subterm_spec (inner ++ outer) argument.
Proof.
  intros same_tags.
  have inner_length := Descent.context_tags_length _ _ same_tags.
  induction argument; try solve [reflexivity].
  - destruct (Nat.lt_ge_cases n #|inner|) as [in_inner|in_outer].
    + rw (lift_rel_lt _ _ _ in_inner).
      have same := PCUICFixPremGuardLemmas.Body.direct_subterm_spec_context
        inner inner' (tRel n) same_tags.
      cbn [P.direct_subterm_spec] in same |- *.
      have in_inner' : n < #|inner'| by lia.
      rw (nth_error_app1 inner outer in_inner)
        (nth_error_app1 inner' (inserted ++ outer) in_inner').
      exact (eq_sym same).
    + rw (lift_rel_ge _ _ _ in_outer).
      cbn [P.direct_subterm_spec].
      have past_inner' : #|inner'| <= #|inserted| + n by lia.
      have past_inserted : #|inserted| <= #|inserted| + n - #|inner'| by lia.
      rw (nth_error_app2 inner outer in_outer)
        (nth_error_app2 inner' (inserted ++ outer) past_inner')
        (nth_error_app2 inserted outer past_inserted).
      have same_index : #|inserted| + n - #|inner'| - #|inserted| = n - #|inner| by lia.
      now rw same_index.
  - exact IHargument3.
Qed.

Local Lemma lift_inst_local inserted cutoff t :
  lift inserted cutoff t = inst (up cutoff (ren (rshiftk inserted))) t.
Proof.
  rw lift_rename lift_renaming_spec rename_inst.
  apply inst_ext. symmetry. apply ren_shiftn.
Qed.

Local Lemma is_fix_struct_lift_local nfix defs
    (inner inner' inserted outer : P.subterm_context) index :
  #|inner| = #|inner'| ->
  #|inner| <= index ->
  P.is_fix_struct nfix defs (inner' ++ inserted ++ outer) (#|inserted| + index) =
  P.is_fix_struct nfix defs (inner ++ outer) index.
Proof.
  intros inner_length cutoff.
  unfold P.is_fix_struct. rw !length_app -inner_length.
  have lower :
    ((#|inner| + (#|inserted| + #|outer|)) <=? #|inserted| + index) =
    ((#|inner| + #|outer|) <=? index).
  { destruct (Nat.leb_spec (#|inner| + (#|inserted| + #|outer|)) (#|inserted| + index)),
      (Nat.leb_spec (#|inner| + #|outer|) index); try reflexivity; lia. }
  have upper :
    ((#|inserted| + index) <? (#|inner| + (#|inserted| + #|outer|) + nfix)) =
    (index <? (#|inner| + #|outer| + nfix)).
  { destruct (Nat.ltb_spec (#|inserted| + index) (#|inner| + (#|inserted| + #|outer|) + nfix)),
      (Nat.ltb_spec index (#|inner| + #|outer| + nfix)); try reflexivity; lia. }
  have member : #|inserted| + index - (#|inner| + (#|inserted| + #|outer|)) =
    index - (#|inner| + #|outer|) by lia.
  now rw lower upper member.
Qed.

Local Lemma check_annotated_variable_lift_local nfix defs fixed class
    (inner inner' inserted outer : P.subterm_context) index spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed class (inner ++ outer) (tRel index) spine = true ->
  P.check_annotated_body nfix defs fixed class (inner' ++ inserted ++ outer)
    (lift #|inserted| #|inner| (tRel index))
    (map (fun entry => (lift #|inserted| #|inner| entry.1, entry.2)) spine) = true.
Proof.
  intros tags fixed_scope checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  destruct (Nat.lt_ge_cases index #|inner|) as [before|after].
  - rw (lift_rel_lt _ _ _ before).
    cbn [P.check_annotated_body].
    suffices outside : P.is_fix_struct nfix defs (inner' ++ inserted ++ outer) index = None by now rw outside.
    apply Descent.is_fix_struct_outside. left. rw !length_app -inner_length. lia.
  - rw (lift_rel_ge _ _ _ after).
    cbn [P.check_annotated_body] in checked |- *.
    rw (is_fix_struct_lift_local nfix defs inner inner' inserted outer index inner_length after).
    destruct (P.is_fix_struct _ _ _ _) as [rarg|]; [|reflexivity].
    unfold P.check_recursive_call in checked |- *.
    rw nth_error_map.
    destruct (nth_error spine rarg) as [[argument annotation]|]; [|discriminate].
    move/andP: checked => [/andP [fixed_ok descent] sorts].
    apply/andP. split; [apply/andP; split|].
    + rw length_app in fixed_ok. rw !length_app -inner_length.
      replace (#|inner| + (#|inserted| + #|outer|)) with
        (#|inner| + #|inserted| + #|outer|) by lia.
      have transported := check_fixed_prefix_lift_local _ #|inserted| _ _ _ fixed_scope fixed_ok.
      now rw !map_map in transported |- *.
    + cbn [fst]. now rw (direct_subterm_spec_lift_local inner inner' inserted outer argument tags).
    + rw firstn_map forallb_map. exact sorts.
Qed.

Local Lemma check_annotated_body_lift_local nfix defs fixed class t
    (inserted outer : P.subterm_context) :
  fixed <= #|outer| ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed class (inner ++ outer) t spine = true ->
  P.check_annotated_body nfix defs fixed class (target ++ inserted ++ outer)
    (lift #|inserted| #|inner| t)
    (map (fun entry => (lift #|inserted| #|inner| entry.1, entry.2)) spine) = true.
Proof.
  intros fixed_scope inner target spine tags checked.
  rw lift_inst_local.
  under map_ext do rw lift_inst_local.
  eapply check_annotated_body_inst_local; [|exact tags|exact checked].
  intros inner' target' index spine' tags' checked'.
  rw -lift_inst_local.
  under map_ext do rw -lift_inst_local.
  now eapply check_annotated_variable_lift_local.
Qed.

(** Dependent annotation copying substitutes the checked argument for a
    local binder tagged [NotSubterm]. The replacement is weakened under
    the binders already present at each occurrence. *)
Lemma check_annotated_body_subst_local nfix defs fixed class t
    (outer : P.subterm_context) binder replacement :
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed class outer replacement [] = true ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed class (inner ++ (binder, P.NotSubterm) :: outer) t spine = true ->
  P.check_annotated_body nfix defs fixed class (target ++ outer)
    (subst [replacement] #|inner| t)
    (map (fun entry => (subst [replacement] #|inner| entry.1, entry.2)) spine) = true.
Proof.
  intros fixed_scope replacement_guarded.
  intros inner target spine tags checked.
  rw subst_inst_aux.
  have map_subst :
    map (fun entry => (subst [replacement] #|inner| entry.1, entry.2)) spine =
    map (fun entry => (inst (up #|inner| (subst_fn [replacement])) entry.1, entry.2)) spine.
  { apply map_ext. intros []; cbn. now rw subst_inst_aux. }
  rw map_subst.
  eapply check_annotated_body_inst_local; [|exact tags|exact checked].
  intros inner' target' index spine' tags' checked'.
  rw -subst_inst_aux.
  under map_ext do rw -subst_inst_aux.
  eapply check_annotated_variable_subst_local; try eassumption.
  rw (Descent.context_tags_length _ _ tags').
  exact (check_annotated_body_lift_local nfix defs fixed class replacement
    target' outer fixed_scope [] [] [] eq_refl replacement_guarded).
Qed.

(** Reconstructing an application copies its argument into the result
    type. The argument and the cached codomain are already checked at
    the application node. *)
Lemma check_annotated_application_type nfix defs fixed class Δ na sa sb A B f a spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ (tApp na sa sb A B f a) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (subst0 [a] B) [] = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [_ codomain] argument] _].
  exact (check_annotated_body_subst_local nfix defs fixed class B Δ
    (vass na sa A) a fixed_scope argument [] [] [] eq_refl codomain).
Qed.

(** Guarded values stored in the local context stay guarded when a new
    declaration is pushed. This is the invariant needed by the relative
    variable step of head reduction. *)
Definition guarded_relative_values nfix defs fixed class
    (Δ : P.subterm_context) (Γ : context) : Prop :=
  forall i body,
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    P.check_annotated_body nfix defs fixed class Δ (lift0 (S i) body) [] = true.

Lemma guarded_relative_values_cons nfix defs fixed class Δ Γ decl tag :
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed class Δ Γ ->
  (forall value, decl.(decl_body) = Some value ->
    P.check_annotated_body nfix defs fixed class Δ value [] = true) ->
  guarded_relative_values nfix defs fixed class ((decl, tag) :: Δ) (decl :: Γ).
Proof.
  intros fixed_scope older_ok decl_ok [|i] body lookup.
  - cbn [nth_error option_map] in lookup. injection lookup as lookup.
    exact (check_annotated_body_lift_local nfix defs fixed class body
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (decl_ok body lookup)).
  - cbn [nth_error] in lookup. rw (simpl_lift0 body (S i)).
    exact (check_annotated_body_lift_local nfix defs fixed class (lift0 (S i) body)
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (older_ok i body lookup)).
Qed.

Lemma check_annotated_body_lift_prefix nfix defs fixed class Δ prefix t :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ t [] = true ->
  P.check_annotated_body nfix defs fixed class
    (P.tag_context P.NotSubterm prefix ++ Δ) (lift0 #|prefix| t) [] = true.
Proof.
  intros fixed_scope checked.
  rw -(Descent.tag_context_length P.NotSubterm prefix).
  exact (check_annotated_body_lift_local nfix defs fixed class t
    (P.tag_context P.NotSubterm prefix) Δ fixed_scope [] [] [] eq_refl checked).
Qed.

Definition guarded_relative_types nfix defs fixed class
    (Δ : P.subterm_context) (Γ : context) : Prop :=
  forall i decl, nth_error Γ i = Some decl ->
    P.check_annotated_body nfix defs fixed class Δ (lift0 (S i) decl.(decl_type)) [] = true.

Lemma guarded_relative_types_cons nfix defs fixed class Δ Γ decl tag :
  fixed <= #|Δ| ->
  guarded_relative_types nfix defs fixed class Δ Γ ->
  P.check_annotated_body nfix defs fixed class Δ decl.(decl_type) [] = true ->
  guarded_relative_types nfix defs fixed class ((decl, tag) :: Δ) (decl :: Γ).
Proof.
  intros fixed_scope older_ok decl_ok [|i] selected lookup.
  - cbn [nth_error] in lookup. injection lookup as <-.
    exact (check_annotated_body_lift_local nfix defs fixed class decl.(decl_type)
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl decl_ok).
  - cbn [nth_error] in lookup. rw (simpl_lift0 selected.(decl_type) (S i)).
    exact (check_annotated_body_lift_local nfix defs fixed class (lift0 (S i) selected.(decl_type))
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (older_ok i selected lookup)).
Qed.

(** The recursive declarations contain lifted signatures from the
    ambient context. Looking up one of their types cannot introduce a
    recursive occurrence into an annotation. *)
Local Lemma guarded_initial_fix_context Γ defs fixed class :
  guarded_relative_values #|defs| defs fixed class [] (Γ ,,, fix_context defs) /\
  guarded_relative_types #|defs| defs fixed class [] (Γ ,,, fix_context defs).
Proof.
  have relative_in_block index :
    index < #|defs| ->
    nth_error (Γ ,,, fix_context defs) index =
    option_map (fun d => vass d.(dname) d.(dsort)
      (lift0 (#|defs| - S index) d.(dtype)))
      (nth_error defs (#|defs| - S index)).
  { intros bound.
    have in_context : index < #|fix_context defs| by now rw fix_context_length.
    unfold app_context.
    rw (nth_error_app_lt _ _ _ in_context).
    set (declaration := fun i (d : def sort term) =>
      vass d.(dname) d.(dsort) (lift0 i d.(dtype))).
    have in_list : index < #|mapi declaration defs| by now rw mapi_length.
    unfold fix_context. fold declaration.
    now rw (nth_error_rev_inv _ _ in_list) mapi_length nth_error_mapi. }
  have outside_lift t extra :
    #|defs| <= extra ->
    P.check_annotated_body #|defs| defs fixed class [] (lift0 extra t) [] = true.
  { intros outside. rw lift0_rename.
    apply PCUICFixPremGuardLemmas.Body.check_annotated_body_outside.
    intros i. right. change (#|defs| <= extra + i). lia. }
  split.
  - intros index value found.
    destruct (lt_dec index #|defs|) as [inside|outside].
    + rw (relative_in_block _ inside) in found.
      destruct (nth_error defs (#|defs| - S index)); discriminate.
    + apply outside_lift. lia.
  - intros index decl found.
    destruct (lt_dec index #|defs|) as [inside|outside].
    + rw (relative_in_block _ inside) in found.
      destruct (nth_error defs (#|defs| - S index)) as [d|]; [|discriminate].
      injection found as <-. cbn [decl_type].
      rw (simpl_lift d.(dtype) (#|defs| - S index) 0 (S index) 0 ltac:(lia) ltac:(lia)).
      apply outside_lift. lia.
    + apply outside_lift. lia.
Qed.


(** After exposing a complete recursive call, reattaching its result
    lifts requires checking each stored arity. *)
Local Fixpoint lifted_arities_guarded nfix defs fixed class Δ (t : term) : Prop :=
  match t with
  | tUp _ _ body => lifted_arities_guarded nfix defs fixed class Δ body
  | tUpA arity _ body =>
      P.check_annotated_body nfix defs fixed class Δ arity [] = true /\
      lifted_arities_guarded nfix defs fixed class Δ body
  | _ => True
  end.

Local Lemma check_annotated_body_with_result_lifts nfix defs fixed class Δ t :
  lifted_arities_guarded nfix defs fixed class Δ t ->
  P.check_annotated_body nfix defs fixed class Δ (strip_lifts t) [] = true ->
  forall spine, P.check_annotated_body nfix defs fixed class Δ t spine = true.
Proof.
  induction t; cbn [lifted_arities_guarded strip_lifts];
    try solve [intros _ guarded spine;
      exact (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine guarded)].
  - intros arities guarded spine. now apply IHt.
  - intros [arity_ok arities] guarded spine.
    cbn [P.check_annotated_body]. apply/andP. split; [exact arity_ok|now apply IHt2].
Qed.

(** Removing universe wrappers preserves the guard check with the same pending
    arguments. The wrapper's operand was checked with an empty spine. *)
Lemma check_annotated_body_surface_core nfix defs fixed class Δ t spine :
  P.check_annotated_body nfix defs fixed class Δ t spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (TemplateConversionReduction.source_surface_core t) spine = true.
Proof.
  induction t in spine |- *; cbn [TemplateConversionReduction.source_surface_core]; try easy.
  - intros guarded. apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
    apply IHt. exact guarded.
  - move/andP => [_ guarded]. apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
    now apply IHt2.
Qed.

Lemma check_annotated_body_beta nfix defs fixed class Δ
    na sa sb A B na' sa' sb' A' B' body arg spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ
    (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (subst0 [arg] body) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [_ arg_ok] /andP [_ guarded]].
  apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
  exact (check_annotated_body_subst_local nfix defs fixed class body Δ (vass na' sa' A') arg
    fixed_scope arg_ok [] [] [] eq_refl guarded).
Qed.

Lemma check_annotated_body_zeta nfix defs fixed class Δ na s arg A body B spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ
    (tLetIn na s arg A body B) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (subst0 [arg] body) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [arg_ok _] _] body_ok].
  apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
  exact (check_annotated_body_subst_local nfix defs fixed class body Δ (vdef na s arg A) arg
    fixed_scope arg_ok [] [] [] eq_refl body_ok).
Qed.

Lemma check_annotated_body_closed
    nfix defs fixed class Δ body spine :
  closed body ->
  P.check_annotated_body nfix defs fixed class Δ body spine = true.
Proof.
  intros closed_body. apply annotation_without_recursive_references.
  exact (closed_on_free_vars closed_body).
Qed.

Lemma check_annotated_body_subst_context nfix defs fixed class
    (outer : P.subterm_context) removable values :
  fixed <= #|outer| ->
  #|removable| = #|values| ->
  All (fun value => P.check_annotated_body nfix defs fixed class outer value [] = true) values ->
  forall t inner,
    P.check_annotated_body nfix defs fixed class
      (inner ++ P.tag_context P.NotSubterm removable ++ outer) t [] = true ->
    P.check_annotated_body nfix defs fixed class
      (inner ++ outer) (subst values #|inner| t) [] = true.
Proof.
  intros fixed_scope matching guarded_values.
  induction guarded_values as [|value values value_ok values_ok ih] in removable, matching |- *;
    intros t inner checked.
  - destruct removable; [|discriminate].
    cbn [P.tag_context List.map List.app] in checked. now rw subst_empty.
  - destruct removable as [|binder removable]; [discriminate|].
    injection matching as matching.
    assert (tagged : P.tag_var_only P.NotSubterm binder = (binder, P.NotSubterm)).
    { destruct binder as [? [] ? ?]; reflexivity. }
    cbn [P.tag_context List.map List.app] in checked.
    rw tagged in checked.
    assert (prepended :
      P.check_annotated_body nfix defs fixed class
        ((inner ++ [(binder, P.NotSubterm)]) ++ P.tag_context P.NotSubterm removable ++ outer)
        t [] = true).
    { now rw -app_assoc. }
    specialize (ih removable matching _ _ prepended).
    rw -app_assoc in ih.
    rw length_app /= in ih.
    change (P.check_annotated_body nfix defs fixed class
      (inner ++ (binder, P.NotSubterm) :: outer)
      (subst values (#|inner| + 1) t) [] = true) in ih.
    rw (subst_app_simpl [value] values #|inner| t).
    exact (check_annotated_body_subst_local nfix defs fixed class _ outer binder value
             fixed_scope value_ok inner inner [] eq_refl ih).
Qed.

Lemma check_annotated_body_delta {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    nfix defs fixed class Δ (Σ : global_env) c decl body u spine :
  wf Σ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  P.check_annotated_body nfix defs fixed class Δ (subst_instance u body) spine = true.
Proof.
  intros wf_env declared body_eq. apply check_annotated_body_closed.
  change (closedn 0 body@[u] = true). rw closedn_subst_instance.
  exact (declared_constant_closed_body Σ c decl body wf_env declared body_eq).
Qed.

Lemma check_annotated_body_apps nfix defs fixed class Δ f g args spine :
  (forall spine', P.check_annotated_body nfix defs fixed class Δ f spine' = true ->
     P.check_annotated_body nfix defs fixed class Δ g spine' = true) ->
  P.check_annotated_body nfix defs fixed class Δ (mkApps f args) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (mkApps g args) spine = true.
Proof.
  induction args as [|arg args ih] in f, g |- *; cbn [mkApps]; [auto|].
  intros head. apply ih.
  cbn [mkApp P.check_annotated_body].
  intros spine'. move/andP => [annotations fn]. apply/andP. split; auto.
Qed.

Lemma check_annotated_body_fix_unfold nfix defs fixed class Δ mfix idx narg fn args spine :
  fixed <= #|Δ| ->
  unfold_fix mfix idx = Some (narg, fn) ->
  P.check_annotated_body nfix defs fixed class Δ (mkApps (tFix mfix idx) args) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ (mkApps fn args) spine = true.
Proof.
  intros fixed_scope unfolded.
  apply check_annotated_body_apps. intros spine' guarded.
  unfold unfold_fix in unfolded.
  destruct (nth_error mfix idx) as [selected|] eqn:nth; [|discriminate].
  injection unfolded as <- <-.
  cbn [P.check_annotated_body] in guarded.
  pose proof (selected_ok := forallb_nth_error _ _ idx guarded).
  rw nth in selected_ok. move/andP: selected_ok => [_ selected_ok].
  apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine').
  refine (check_annotated_body_subst_context nfix defs fixed class Δ (fix_context mfix) (fix_subst mfix)
    fixed_scope _ _ selected.(dbody) [] selected_ok).
  - now rw fix_context_length fix_subst_length.
  - clear selected_ok. unfold fix_subst.
    induction #|mfix|; [constructor|]. constructor; assumption.

Qed.

Lemma check_annotated_body_upA_beta nfix defs fixed class Δ
    na sa sb A B na' sa' sb' A' B' s f a spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ
    (tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s f) a) spine = true ->
  P.check_annotated_body nfix defs fixed class Δ
    (up_at (subst0 [a] B') s (tApp na' sa' sb' A' B' f a)) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [_ arg_ok] /andP [/andP [dom_ok cod_ok] fun_ok]].
  have body_ok : P.check_annotated_body nfix defs fixed class Δ
      (tApp na' sa' sb' A' B' f a) [] = true.
  { cbn [P.check_annotated_body]. apply/andP. split.
    - now rw dom_ok cod_ok arg_ok.
    - apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] [(a, sb')]). exact fun_ok. }
  have arity_ok := check_annotated_application_type nfix defs fixed class Δ na' sa' sb' A' B' f a
    [] fixed_scope body_ok.
  unfold up_at. destruct (subst0 [a] B'); cbn [P.check_annotated_body]; try exact body_ok;
    apply/andP; now split.
Qed.

Lemma check_annotated_body_proj nfix defs fixed class Δ p u params s u' args i arg spine :
  P.check_annotated_body nfix defs fixed class Δ
    (tProj p u params s (tConstruct i 0 u' args)) spine = true ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  P.check_annotated_body nfix defs fixed class Δ arg spine = true.
Proof.
  cbn [P.check_annotated_body]. move/andP => [_ guarded] nth.
  pose proof (arg_ok := forallb_nth_error _ _ (p.(proj_npars) + p.(proj_arg)) guarded).
  rw nth in arg_ok.
  exact (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine arg_ok).
Qed.

Lemma check_annotated_body_iota_assumptions nfix defs fixed class Δ ci p brs
    ctor u args br spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ
    (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) spine = true ->
  nth_error brs ctor = Some br ->
  assumption_context (inst_case_branch_context p br) ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  P.check_annotated_body nfix defs fixed class Δ (iota_red ci.(ci_npar) p args br) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [_ _] args_ok] _] branches_ok] nth assume args_count.
  pose proof (br_ok := forallb_nth_error _ _ ctor branches_ok). rw nth in br_ok.
  apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
  unfold iota_red. rw (expand_lets_assumption_context _ _ assume).
  refine (check_annotated_body_subst_context nfix defs fixed class Δ br.(bcontext)
    (List.rev (List.skipn ci.(ci_npar) args)) fixed_scope _ _ br.(bbody) [] br_ok).
  - rw List.length_rev List.length_skipn args_count.
    change (#|bcontext br| = (ci_npar ci + context_assumptions (bcontext br) - ci_npar ci)%nat).
    unfold inst_case_branch_context in assume.
    pose proof (context_assumptions_context assume) as assume_length.
    rw inst_case_context_assumptions in assume_length.
    change (context_assumptions (bcontext br) = #|inst_case_context (pparams p) (puinst p) (bcontext br)|)
      in assume_length.
    pose proof (inst_case_branch_context_length p br) as hlen.
    unfold inst_case_branch_context in hlen.
    lia.
  - apply forallb_All. apply forallb_forall. intros arg hin.
    apply (proj2 (in_rev _ _)) in hin.
    have hin_args : In arg args.
    { rw -(firstn_skipn (ci_npar ci) args). apply in_or_app. now right. }
    now apply (proj1 (forallb_forall _ _) args_ok arg hin_args).
Qed.

(** A telescope's definitions are guarded in their own suffix. The
    assumption entries contribute no bodies. *)
Fixpoint guarded_context_definitions nfix defs fixed class
    (outer : P.subterm_context) (ctx : context) : Prop :=
  match ctx with
  | [] => True
  | decl :: older =>
      (forall body, decl.(decl_body) = Some body ->
        P.check_annotated_body nfix defs fixed class
          (P.tag_context P.NotSubterm older ++ outer) body [] = true) /\
      guarded_context_definitions nfix defs fixed class outer older
  end.

Lemma check_annotated_body_context_subst nfix defs fixed class outer ctx args values :
  fixed <= #|outer| ->
  context_subst ctx args values ->
  guarded_context_definitions nfix defs fixed class outer ctx ->
  All (fun arg => P.check_annotated_body nfix defs fixed class outer arg [] = true) args ->
  All (fun value => P.check_annotated_body nfix defs fixed class outer value [] = true) values.
Proof.
  intros fixed_scope generated.
  induction generated as [|older args values na sT A arg generated ih|
    older args values na sT body A generated ih]; cbn [guarded_context_definitions]; intros guards args_ok;
    try solve [constructor].
  - destruct (All_app args_ok) as [older_args next_arg].
    constructor; [now inversion next_arg|now apply ih].
  - destruct guards as [body_ok older_ok].
    have values_ok := ih older_ok args_ok. constructor; [|exact values_ok].
    refine (check_annotated_body_subst_context nfix defs fixed class outer older values
      fixed_scope _ values_ok body [] (body_ok body eq_refl)).
    exact (context_subst_length generated).
Qed.

Lemma check_annotated_body_iota_substituted nfix defs fixed class outer ci p br
    args values spine :
  fixed <= #|outer| ->
  context_subst (inst_case_branch_context p br) (List.skipn ci.(ci_npar) args) values ->
  guarded_context_definitions nfix defs fixed class outer (inst_case_branch_context p br) ->
  All (fun arg => P.check_annotated_body nfix defs fixed class outer arg [] = true)
    (List.skipn ci.(ci_npar) args) ->
  P.check_annotated_body nfix defs fixed class
    (P.tag_context P.NotSubterm br.(bcontext) ++ outer) br.(bbody) [] = true ->
  P.check_annotated_body nfix defs fixed class outer (iota_red ci.(ci_npar) p args br) spine = true.
Proof.
  intros fixed_scope generated let_bodies args_ok body_ok.
  have values_ok := check_annotated_body_context_subst nfix defs fixed class
    outer _ _ _ fixed_scope generated let_bodies args_ok.
  unfold iota_red. change (expand_lets _ _) with
    (expand_lets_k (inst_case_branch_context p br) 0 br.(bbody)).
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 generated).
  apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine).
  refine (check_annotated_body_subst_context nfix defs fixed class outer br.(bcontext) values
    fixed_scope _ values_ok br.(bbody) [] body_ok).
  pose proof (len := context_subst_length generated).
  now rw inst_case_branch_context_length in len.
Qed.

Lemma check_annotated_body_subst_closed_telescope nfix defs fixed class
    (outer inner : P.subterm_context) values t :
  fixed <= #|outer| ->
  closedn (#|values| + #|inner|) t = true ->
  All (fun value => P.check_annotated_body nfix defs fixed class outer value [] = true) values ->
  P.check_annotated_body nfix defs fixed class
    (inner ++ outer) (subst values #|inner| t) [] = true.
Proof.
  intros fixed_scope t_closed values_ok.
  set (parameter_context := repeat (vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0)) #|values|).
  refine (check_annotated_body_subst_context nfix defs fixed class outer parameter_context values
    fixed_scope _ values_ok t inner _).
  - unfold parameter_context. now rw repeat_length.
  - apply annotation_without_recursive_references.
    rw closedP_on_free_vars in t_closed.
    eapply on_free_vars_impl; [|exact t_closed].
    intros i only_local. apply/orP. left.
    unfold closedP in only_local. destruct (i <? _) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound. apply Nat.ltb_lt.
    rw !length_app Descent.tag_context_length.
    unfold parameter_context. rw repeat_length. lia.
Qed.

Lemma guarded_context_definitions_closed_instantiation nfix defs fixed class
    (outer : P.subterm_context) ctx values :
  fixed <= #|outer| ->
  closedn_ctx #|values| ctx = true ->
  All (fun value => P.check_annotated_body nfix defs fixed class outer value [] = true) values ->
  guarded_context_definitions nfix defs fixed class outer (subst_context values 0 ctx).
Proof.
  intros fixed_scope ctx_closed values_ok.
  induction ctx as [|decl older ih]; [exact I|].
  move: ctx_closed. rw closedn_ctx_cons => /andP [older_closed decl_closed].
  rw subst_context_snoc. cbn [guarded_context_definitions]. split; [|exact (ih older_closed)].
  destruct decl as [name [value|] A s]; cbn [subst_decl map_decl decl_body]; [|discriminate].
  rw Nat.add_0_r. intros body [= <-].
  move/andP: decl_closed => [value_closed _].
  pose proof (scoped := check_annotated_body_subst_closed_telescope nfix defs fixed class outer
    (P.tag_context P.NotSubterm (subst_context values 0 older)) values value fixed_scope).
  rw Descent.tag_context_length subst_context_length in scoped.
  exact (scoped value_closed values_ok).
Qed.

Fixpoint guarded_context_types nfix defs fixed class
    (outer : P.subterm_context) (ctx : context) : Prop :=
  match ctx with
  | [] => True
  | decl :: older =>
      P.check_annotated_body nfix defs fixed class
        (P.tag_context P.NotSubterm older ++ outer) decl.(decl_type) [] = true /\
      guarded_context_types nfix defs fixed class outer older
  end.

(** Constructor tags can only improve the ordinary-context checks.
    The tags are read from a declaration schema, while relative
    annotations are read from the instantiated context. *)
Local Lemma guarded_relative_tagged_prefix nfix defs fixed class Δ Γ ctx (tags : P.subterm_context) :
  fixed <= #|Δ| ->
  #|tags| = #|ctx| ->
  guarded_relative_values nfix defs fixed class Δ Γ ->
  guarded_relative_types nfix defs fixed class Δ Γ ->
  guarded_context_definitions nfix defs fixed class Δ ctx ->
  guarded_context_types nfix defs fixed class Δ ctx ->
  guarded_relative_values nfix defs fixed class (tags ++ Δ) (Γ ,,, ctx) *
  guarded_relative_types nfix defs fixed class (tags ++ Δ) (Γ ,,, ctx).
Proof.
  intros fixed_scope same_length values types.
  have ordinary : guarded_context_definitions nfix defs fixed class Δ ctx ->
    guarded_context_types nfix defs fixed class Δ ctx ->
    guarded_relative_values nfix defs fixed class
      (P.tag_context P.NotSubterm ctx ++ Δ) (Γ ,,, ctx) *
    guarded_relative_types nfix defs fixed class
      (P.tag_context P.NotSubterm ctx ++ Δ) (Γ ,,, ctx).
  { clear tags same_length.
    induction ctx as [|decl older ih]; [now split|].
    intros [decl_value older_defs] [decl_type_ok older_types].
    destruct (ih older_defs older_types) as [older_values older_decl_types].
    have fixed_available : fixed <= #|P.tag_context P.NotSubterm older ++ Δ|.
    { rw length_app. lia. }
    destruct decl as [name [value|] A s];
      split; [eapply guarded_relative_values_cons|eapply guarded_relative_types_cons|
        eapply guarded_relative_values_cons|eapply guarded_relative_types_cons]; eassumption. }
  intros ctx_defs ctx_types. destruct (ordinary ctx_defs ctx_types) as [scoped_values scoped_types].
  have flags : Descent.context_le (P.tag_context P.NotSubterm ctx) tags.
  { clear -same_length. revert tags same_length.
    induction ctx as [|[name [value|] A s] older ih];
      intros [|[decl tag] tags] same_length; try discriminate.
    - constructor.
    - constructor; [reflexivity|apply ih; cbn in same_length; lia].
    - constructor; [reflexivity|apply ih; cbn in same_length; lia]. }
  have with_outer := Descent.context_le_app _ _ _ _ flags (Descent.context_le_refl Δ).
  split.
  - intros index value found.
    eapply PCUICFixPremGuardLemmas.Body.check_annotated_body_mono;
      [exact with_outer|exact (scoped_values _ _ found)].
  - intros index decl found.
    eapply PCUICFixPremGuardLemmas.Body.check_annotated_body_mono;
      [exact with_outer|exact (scoped_types _ _ found)].
Qed.

Lemma guarded_context_types_closed_instantiation nfix defs fixed class
    (outer : P.subterm_context) ctx values :
  fixed <= #|outer| ->
  closedn_ctx #|values| ctx = true ->
  All (fun value => P.check_annotated_body nfix defs fixed class outer value [] = true) values ->
  guarded_context_types nfix defs fixed class outer (subst_context values 0 ctx).
Proof.
  intros fixed_scope ctx_closed values_ok.
  induction ctx as [|decl older ih]; [exact I|].
  move: ctx_closed. rw closedn_ctx_cons => /andP [older_closed decl_closed].
  rw subst_context_snoc. cbn [guarded_context_types]. split; [|exact (ih older_closed)].
  have scoped t := check_annotated_body_subst_closed_telescope nfix defs fixed class outer
    (P.tag_context P.NotSubterm (subst_context values 0 older)) values t fixed_scope.
  rw Descent.tag_context_length subst_context_length in scoped.
  destruct decl as [name [value|] A s]; cbn [subst_decl map_decl decl_type]; rw Nat.add_0_r.
  - move/andP: decl_closed => [_ type_closed]. exact (scoped A type_closed values_ok).
  - exact (scoped A decl_closed values_ok).
Qed.

Section GuardedBranchLocals.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** In a branch the checker tags the uninstantiated constructor fields.
    The typing context uses those same fields instantiated by the case
    parameters. Their annotations can use the parameters and field binders. *)
Local Lemma guarded_case_branch_locals nfix defs fixed class Δ Γ ci p br k md id cd tags :
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  #|tags| = #|br.(bcontext)| ->
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed class Δ Γ ->
  guarded_relative_types nfix defs fixed class Δ Γ ->
  forallb (fun t => P.check_annotated_body nfix defs fixed class Δ t []) p.(pparams) = true ->
  guarded_relative_values nfix defs fixed class
    (tags ++ Δ) (Γ ,,, inst_case_branch_context p br) *
  guarded_relative_types nfix defs fixed class
    (tags ++ Δ) (Γ ,,, inst_case_branch_context p br).
Proof.
  intros declared predicate cache count fixed_scope values types parameters.
  have cached_closed : closedn_ctx #|p.(pparams)| br.(bcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars predicate).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) declared). }
  have closed_inst : closedn_ctx #|List.rev p.(pparams)| br.(bcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have params_ok :
    All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  apply guarded_relative_tagged_prefix; try assumption.
  - now rw inst_case_branch_context_length.
  - now apply guarded_context_definitions_closed_instantiation.
  - now apply guarded_context_types_closed_instantiation.
Qed.
End GuardedBranchLocals.

Lemma check_annotated_body_projection_terms nfix defs fixed class Δ
    ci c params indices u pctx branch_ctx full_ctx ctx :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ c [] = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed class Δ t []) params = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed class Δ t []) indices = true ->
  #|full_ctx| = #|branch_ctx| ->
  #|ctx| <= #|full_ctx| ->
  guarded_context_definitions nfix defs fixed class Δ ctx ->
  guarded_context_types nfix defs fixed class Δ ctx ->
  All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true)
    (make_projections ci c params indices u pctx branch_ctx full_ctx ctx).
Proof.
  intros fixed_scope subject_ok params_ok indices_ok context_length.
  induction ctx as [|[name [value|] A s] older ih];
    cbn [guarded_context_definitions guarded_context_types make_projections];
    intros length_bound defs_ok types_ok; [constructor| |];
    destruct defs_ok as [_ older_defs]; destruct types_ok as [field_type older_types].
  - apply ih; [cbn [length] in length_bound; lia|exact older_defs|exact older_types].
  - have older_bound : #|older| <= #|full_ctx| by cbn [length] in length_bound; lia.
    have generated_ok := ih older_bound older_defs older_types.
    constructor; [|exact generated_ok].
    set (previous := make_projections ci c params indices u pctx branch_ctx full_ctx older) in *.
    have count : context_assumptions older = #|List.rev previous|.
    { unfold previous. now rw List.length_rev make_projections_length. }
    pose proof (subst_trace := mk_ctx_subst_spec count).
    have generated_values := check_annotated_body_context_subst nfix defs fixed class
      Δ _ _ _ fixed_scope subst_trace older_defs (All_rev _ _ _ generated_ok).
    have projected_type : P.check_annotated_body nfix defs fixed class Δ
        (subst0 previous (expand_lets older A)) [] = true.
    { pose proof (eq_subst := context_subst_subst_expand_lets _ _ _ A 0 subst_trace).
      rw List.rev_involutive in eq_subst. rw -eq_subst.
      refine (check_annotated_body_subst_context nfix defs fixed class Δ older _
        fixed_scope (context_subst_length subst_trace) generated_values A [] field_type). }
    pose proof (lifted := check_annotated_body_lift_prefix nfix defs fixed class Δ pctx
      _ fixed_scope projected_type).
    have closed_branch :
      P.is_fix_struct nfix defs (P.tag_context P.NotSubterm branch_ctx ++ Δ)
        (#|full_ctx| - S #|older|) = None.
    { apply Descent.is_fix_struct_outside. left.
      rw length_app Descent.tag_context_length -context_length.
      cbn [length] in length_bound. lia. }
    cbn [P.check_annotated_body pparams pindices pcontext preturn bcontext bbody forallb].
    now rw params_ok indices_ok subject_ok lifted closed_branch.
Qed.

Section HeadReduction.
Import TypingCertificates.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Context (nfix : nat) (defs : mfixpoint) (fixed : nat) (class : bool)
  (Δ : P.subterm_context) (fixed_scope : fixed <= #|Δ|).
Local Definition guarded t spine :=
  P.check_annotated_body nfix defs fixed class Δ t spine = true.

Local Definition guard_frame (arg : app_annot) :=
  P.check_annotated_body nfix defs fixed class Δ arg.(aa_dom) [] &&
  P.check_annotated_body nfix defs fixed class
    (Δ ,, (vass arg.(aa_name) arg.(aa_sdom) arg.(aa_dom), P.NotSubterm)) arg.(aa_cod) [] &&
  P.check_annotated_body nfix defs fixed class Δ arg.(aa_arg) [].

Lemma check_guarded_apps head args spine :
  guarded (mkApps head args) spine <->
  forallb guard_frame args = true /\
  guarded head (map (fun arg => (arg.(aa_arg), arg.(aa_scod))) args ++ spine).
Proof.
  induction args as [|arg args ih] in head, spine |- *; cbn [mkApps]; [intuition|].
  rw ih. unfold guarded. cbn [mkApp P.check_annotated_body forallb map app].
  repeat rw andb_true_iff. unfold guard_frame. intuition.
Qed.

Lemma check_guarded_apps_arg head pre (arg : app_annot) replacement suffix spine :
  (forall spine' spine'', guarded head spine' -> guarded head spine'') ->
  (guarded arg.(aa_arg) [] -> guarded replacement []) ->
  guarded (mkApps head (pre ++ arg :: suffix)) spine ->
  guarded (mkApps head (pre ++
    mk_app_annot arg.(aa_name) arg.(aa_sdom) arg.(aa_scod)
      arg.(aa_dom) arg.(aa_cod) replacement :: suffix)) spine.
Proof.
  intros head_independent argument_step. rw !check_guarded_apps.
  move=> [frames head_ok]. split; last now eapply head_independent.
  rw !forallb_app in frames |- *. cbn [forallb] in frames |- *.
  move/andP: frames => [pre_ok /andP [arg_ok suf_ok]].
  unfold guard_frame in arg_ok |- *. cbn.
  move/andP: arg_ok => [annotations old_arg]. change (guarded arg.(aa_arg) []) in old_arg.
  have new_arg := argument_step old_arg.
  unfold guarded in new_arg. now rw pre_ok suf_ok annotations new_arg.
Qed.

Lemma check_guarded_apps_arg_in head args spine arg :
  guarded (mkApps head args) spine ->
  List.In arg args ->
  guarded arg.(aa_arg) [].
Proof.
  rw check_guarded_apps.
  move=> [frames _] member.
  pose proof (selected := proj1 (forallb_forall _ _) frames arg member).
  move/andP: selected => [_ arg_ok]. exact arg_ok.
Qed.

Lemma check_guarded_quotient_domain c decl u n1 n2 n3 na sa sb A B :
  declared_constant Σ c decl ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sa sb A B) ->
  guarded n1.(aa_arg) [] ->
  guarded n2.(aa_arg) [] ->
  guarded n3.(aa_arg) [] ->
  guarded (tProd na sa sb A B) [].
Proof.
  intros declared.
  have closed_decl := declared_constant_closed_type (wfΣ := wfΣ) declared.
  change (closedn 0 decl.(cst_type) = true) in closed_decl.
  have closed_inst : closedn 0 decl.(cst_type)@[u] = true by now rw closedn_subst_instance.
  unfold quot_function_domain.
  destruct decl.(cst_type)@[u]; try discriminate.
  destruct t2; try discriminate.
  destruct t2_2; try discriminate.
  destruct t2_2_2; try discriminate.
  intros [= domain_eq] arg1 arg2 arg3.
  cbn [closedn] in closed_inst.
  move/andP: closed_inst => [_ /andP [_ /andP [_ /andP [domain_closed _]]]].
  rw -domain_eq.
  refine (check_annotated_body_subst_context nfix defs fixed class Δ
    [vass n3.(aa_name) n3.(aa_sdom) n3.(aa_dom);
     vass n2.(aa_name) n2.(aa_sdom) n2.(aa_dom);
     vass n1.(aa_name) n1.(aa_sdom) n1.(aa_dom)]
    [n3.(aa_arg); n2.(aa_arg); n1.(aa_arg)] fixed_scope eq_refl _ _ [] _).
  - repeat constructor; assumption.
  - apply annotation_without_recursive_references.
    rw closedP_on_free_vars in domain_closed.
    eapply on_free_vars_impl; [|exact domain_closed].
    intros i only_local. apply/orP. left.
    unfold closedP in only_local. destruct (i <? 3) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound.
    apply Nat.ltb_lt. cbn. lia.
Qed.

Lemma check_guarded_quotient_application c decl u n1 n2 n3 n4 later
    mk u' mk1 mk2 mk3 na sa sb A B spine :
  declared_constant Σ c decl ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  (exists used, List.In used later /\ aa_arg used = mkApps (tConst mk u') [mk1; mk2; mk3]) ->
  guarded (mkApps (tConst c u) ([n1; n2; n3; n4] ++ later)) spine ->
  guarded (tApp na sa sb A B n4.(aa_arg) mk3.(aa_arg)) spine.
Proof.
  intros declared domain [used [used_mem used_eq]] checked.
  have argument_ok arg : List.In arg ([n1; n2; n3; n4] ++ later) -> guarded (aa_arg arg) [].
  { now eapply check_guarded_apps_arg_in. }
  have used_ok := argument_ok used (in_or_app _ _ _ (or_intror used_mem)).
  rw used_eq in used_ok.
  have mk3_ok : guarded (aa_arg mk3) [].
  { eapply check_guarded_apps_arg_in; [exact used_ok|now right; right; left]. }
  have product_ok := check_guarded_quotient_domain _ _ _ _ _ _ _ _ _ _ _
    declared domain (argument_ok _ (or_introl eq_refl)) (argument_ok _ (or_intror (or_introl eq_refl)))
    (argument_ok _ (or_intror (or_intror (or_introl eq_refl)))).
  unfold guarded in product_ok |- *. cbn [P.check_annotated_body] in product_ok |- *.
  move/andP: product_ok => [domain_ok codomain_ok].
  move: mk3_ok (argument_ok _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  unfold guarded. intros mk3_ok n4_ok.
rw domain_ok codomain_ok mk3_ok /=.
  exact (check_annotated_body_extend_spine _ _ _ _ _ _ [] _ n4_ok).
Qed.

Lemma check_guarded_constructor_iota Γ ci p brs ctor u args br T spine :
  Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs : T ->
  guarded (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) spine ->
  nth_error brs ctor = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  guarded (iota_red ci.(ci_npar) p args br) spine.
Proof.
  intros case_typed. unfold guarded. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [params_ok _] args_ok] _] branches_ok] nth args_count.
  destruct (inversion_tCase (wfΣ := wfΣ) case_typed)
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  destruct branches as [_ annotated_branches].
  destruct side as [npars pred_wf].
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches nth) as [cd [selected [cache _]]].
  have cached_closed : closedn_ctx #|p.(pparams)| br.(bcontext) = true.
  { rw (closedn_ctx_alpha cache)
      (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) (ind := ci.(ci_ind)) (i := ctor) (mdecl := md) (idecl := id) (cdecl := cd) (conj declared selected)). }
  set (ctx := inst_case_branch_context p br).
  set (actual_args := List.skipn ci.(ci_npar) args).
  have count : context_assumptions ctx = #|actual_args|.
  { unfold ctx, inst_case_branch_context, actual_args.
    rw inst_case_context_assumptions List.length_skipn args_count. lia. }
  refine (check_annotated_body_iota_substituted nfix defs fixed class Δ ci p br args
    (mk_ctx_subst ctx actual_args) spine fixed_scope (mk_ctx_subst_spec count) _ _ _).
  - unfold ctx, inst_case_branch_context, inst_case_context.
    apply guarded_context_definitions_closed_instantiation; [exact fixed_scope| |].
    + now rw List.length_rev closedn_subst_instance_context.
    + apply forallb_All. now rw forallb_rev.
  - apply forallb_All. apply forallb_forall. intros arg hin.
    have hin_args : In arg args.
    { rw -(firstn_skipn (ci_npar ci) args). apply in_or_app. now right. }
    now apply (proj1 (forallb_forall _ _) args_ok arg hin_args).
  - pose proof (selected_ok := forallb_nth_error _ _ ctor branches_ok).
    now rw nth in selected_ok.
Qed.

Lemma check_guarded_irrelevant_iota Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) spine :
  guarded (tCase ci p c brs) spine ->
  guarded (ic_reduct data) spine.
Proof.
  unfold guarded at 1. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [params_ok indices_ok] subject_ok] _] branches_ok].
  destruct (inversion_tCase (wfΣ := wfΣ) (ic_case_typing data))
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  pose proof (ic_declared data) as declared_input.
  unshelve eapply declared_inductive_to_gen in declared_input, declared; tea.
  destruct (declared_inductive_inj declared_input declared) as [-> ->].
  destruct side as [npars pred_wf].
  destruct branches as [_ annotated_branches].
  have branch_nth : nth_error brs 0 = Some (ic_branch data).
  { generalize (ic_one_branch data). generalize (ic_branch data).
    intros branch only_branch. now rw only_branch. }
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches branch_nth)
    as [cd [selected [cache _]]].
  rw (ic_one_constructor data) in selected. injection selected as <-.
  have constructor_declared :
    declared_constructor Σ (ci.(ci_ind), 0) (ic_mdecl data) (ic_idecl data) (ic_cdecl data).
  { split; [exact (ic_declared data)|now rw (ic_one_constructor data)]. }
  have cached_closed : closedn_ctx #|p.(pparams)| (ic_branch data).(bcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor_declared). }
  have params_guard :
    All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  set (ctx := inst_case_branch_context p (ic_branch data)).
  have closed_inst : closedn_ctx #|List.rev p.(pparams)|
      (ic_branch data).(bcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have ctx_defs : guarded_context_definitions nfix defs fixed class Δ ctx.
  { exact (guarded_context_definitions_closed_instantiation nfix defs fixed class Δ _ _
      fixed_scope closed_inst params_guard). }
  have ctx_types : guarded_context_types nfix defs fixed class Δ ctx.
  { exact (guarded_context_types_closed_instantiation nfix defs fixed class Δ _ _
      fixed_scope closed_inst params_guard). }
  unfold guarded, ic_reduct, case_branch_result.
  rw case_branch_type_fst (case_branch_context_eq cache).
  fold ctx.
  set (projection_list := make_projections
    (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci.(ci_ind) (ic_mdecl data) (ic_cdecl data))
    ctx ctx).
  have projections_count : context_assumptions ctx = #|List.rev projection_list|.
  { unfold projection_list. now rw List.length_rev make_projections_length. }
  have projections_guard :
    All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true) projection_list.
  { unfold projection_list.
    eapply check_annotated_body_projection_terms;
      try eassumption; [|lia].
    unfold ctx. rw inst_case_branch_context_length. exact (All2_length cache). }
  refine (check_annotated_body_iota_substituted nfix defs fixed class Δ
    (mk_case_info ci.(ci_ind) 0 ci.(ci_relevance)) p (ic_branch data) (List.rev projection_list)
    (mk_ctx_subst ctx (List.rev projection_list)) spine fixed_scope
    (mk_ctx_subst_spec projections_count) ctx_defs (All_rev _ _ _ projections_guard) _).
  pose proof (selected_ok := forallb_nth_error _ _ 0 branches_ok).
  now rw branch_nth in selected_ok.
Qed.

Context (Γ : context)
  (guarded_relative_body : guarded_relative_values nfix defs fixed class Δ Γ).

Local Definition guarded_reduction_property (j : normalization_judgment) : Prop :=
  match j with
  | nj_step Γ' t u | nj_red Γ' t u =>
      Γ' = Γ -> forall spine, guarded t spine -> guarded u spine
  | _ => True
  end.

Lemma check_annotated_body_certified_head_reduction j
    (derivation : certified_derivation Σ j) :
  guarded_reduction_property j.
Proof.
  induction derivation; cbn [guarded_reduction_property] in *; try exact I;
    intros same_context spine input_guard; subst;
    try solve [exact input_guard |
      eapply check_annotated_body_beta; eassumption |
      eapply check_annotated_body_zeta; eassumption |
      eapply check_annotated_body_delta; eassumption |
      eapply check_annotated_body_fix_unfold; eassumption |
      eapply check_annotated_body_proj; eassumption |
      eapply check_annotated_body_upA_beta; eassumption |
      eapply check_guarded_constructor_iota; eassumption |
      eapply check_guarded_irrelevant_iota; eassumption |
      eapply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine);
        exact (guarded_relative_body _ _ e) |
      eapply IHderivation2; [reflexivity | eapply IHderivation1; [reflexivity|eassumption]]].
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [parameters cofix_guarded].
    apply/andP. split; [exact parameters|].
    eapply check_annotated_body_apps; [|exact cofix_guarded].
    intros spine' checked.
    unfold unfold_cofix in e. destruct (nth_error mfix idx) as [selected|] eqn:nth; [|discriminate].
    injection e as <- <-.
    cbn [P.check_annotated_body] in checked.
    pose proof (selected_ok := forallb_nth_error _ _ idx checked).
    rw nth in selected_ok. move/andP: selected_ok => [_ selected_ok].
    apply (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine').
    refine (check_annotated_body_subst_context nfix defs fixed class Δ (fix_context mfix)
      (cofix_subst mfix) fixed_scope _ _ selected.(dbody) [] selected_ok).
    + now rw fix_context_length cofix_subst_length.
    + clear selected_ok. unfold cofix_subst. induction #|mfix|; [constructor|].
      constructor; assumption.
  - eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4] ++ [n5; n6])) spine)
      in input_guard.
    eapply check_guarded_quotient_application with (later := [n5; n6]);
      [exact d|exact e3| |exact input_guard].
    exists n6. cbn. intuition.
  - change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++ n6 :: [])) spine)
      in input_guard.
    change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++
      mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) q' :: [])) spine).
    eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) spine)
      in input_guard.
    eapply check_guarded_quotient_application with (later := [n5]);
      [exact d|eassumption| |exact input_guard].
    exists n5. cbn. intuition.
  - change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ n5 :: [])) spine)
      in input_guard.
    change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++
      mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) q' :: [])) spine).
    eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [annotations fn]. apply/andP. split; [exact annotations|].
    now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [/andP [/andP [parameters scrutinee] codomain] branches].
    apply/andP. split; [|exact branches]. apply/andP. split; [|exact codomain].
    apply/andP. split; [exact parameters|]. now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [parameters scrutinee]. apply/andP. split; [exact parameters|].
    now apply IHderivation.
  - exact (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine input_guard).
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [cached_arity operand]. apply/andP. split; [exact cached_arity|].
    now apply IHderivation.
  - unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity.
  - exact (check_annotated_body_extend_spine _ _ _ _ _ _ [] spine input_guard).
Qed.

Lemma check_annotated_body_whred t u spine :
  TypingCertificates.whred Σ Γ t u ->
  guarded t spine ->
  guarded u spine.
Proof.
  intros reduced.
  exact (check_annotated_body_certified_head_reduction _ reduced eq_refl spine).
Qed.
Lemma check_annotated_body_head_exposure t exposed spine :
  R.head_exposure (Σ := Σ) Γ t exposed ->
  guarded t spine ->
  guarded exposed spine.
Proof.
  intros [head [reduced exposed_eq]] checked.
  rw -exposed_eq.
  apply check_annotated_body_surface_core.
  exact (check_annotated_body_whred t head spine reduced checked).
Qed.
End HeadReduction.

(** Building the motive of a case copies the types and values of its
    predicate context into lambda and let annotations. *)
Local Lemma guarded_case_motive nfix defs fixed class Δ ctx T s body :
  fixed <= #|Δ| ->
  guarded_context_definitions nfix defs fixed class Δ ctx ->
  guarded_context_types nfix defs fixed class Δ ctx ->
  P.check_annotated_body nfix defs fixed class (P.tag_context P.NotSubterm ctx ++ Δ) T [] = true ->
  P.check_annotated_body nfix defs fixed class (P.tag_context P.NotSubterm ctx ++ Δ) body [] = true ->
  P.check_annotated_body nfix defs fixed class Δ (it_mkLambda_or_LetIn ctx T s body) [] = true.
Proof.
  intros fixed_scope.
  induction ctx as [|[na [value|] A sa] older ih] in T, s, body |- *;
    cbn [guarded_context_definitions guarded_context_types P.tag_context List.map List.app].
  - auto.
  - intros [value_ok defs_ok] [domain_ok types_ok] type_ok body_ok.
    rw it_mkLambda_or_LetIn_cons. cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn decl_body decl_type decl_sort decl_name fst snd].
    apply ih; try assumption.
    + have scope_under_binders : fixed <= #|P.tag_context P.NotSubterm older ++ Δ|.
      { rw length_app. lia. }
      exact (check_annotated_body_subst_local nfix defs fixed class T
        (P.tag_context P.NotSubterm older ++ Δ) (vdef na sa value A) value
        scope_under_binders (value_ok value eq_refl) [] [] [] eq_refl type_ok).
    + cbn [P.check_annotated_body]. now rw (value_ok value eq_refl) domain_ok type_ok body_ok.
  - intros [_ defs_ok] [domain_ok types_ok] type_ok body_ok.
    rw it_mkLambda_or_LetIn_cons. cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn decl_body decl_type decl_sort decl_name fst snd].
    apply ih; try assumption.
    + cbn [P.check_annotated_body]. now rw domain_ok type_ok.
    + cbn [P.check_annotated_body]. now rw domain_ok type_ok body_ok.
Qed.

Local Lemma tag_context_app ctx older :
  P.tag_context P.NotSubterm (ctx ++ older) =
  P.tag_context P.NotSubterm ctx ++ P.tag_context P.NotSubterm older.
Proof. exact (map_app _ _ _). Qed.

Local Lemma guarded_case_context_app nfix defs fixed class Δ ctx older :
  guarded_context_definitions nfix defs fixed class Δ (ctx ++ older) ->
  guarded_context_types nfix defs fixed class Δ (ctx ++ older) ->
  guarded_context_definitions nfix defs fixed class
    (P.tag_context P.NotSubterm older ++ Δ) ctx /\
  guarded_context_types nfix defs fixed class
    (P.tag_context P.NotSubterm older ++ Δ) ctx /\
  guarded_context_definitions nfix defs fixed class Δ older /\
  guarded_context_types nfix defs fixed class Δ older.
Proof.
  induction ctx as [|decl ctx ih]; [cbn [List.app guarded_context_definitions guarded_context_types]; tauto|].
  cbn [List.app guarded_context_definitions guarded_context_types].
  intros [body body_ctx] [ty ty_ctx].
  rw tag_context_app -app_assoc in body, ty.
  destruct (ih body_ctx ty_ctx) as [defs_ctx [types_ctx [defs_older types_older]]].
  tauto.
Qed.

Local Lemma guarded_case_product nfix defs fixed class Δ ctx T s :
  guarded_context_definitions nfix defs fixed class Δ ctx ->
  guarded_context_types nfix defs fixed class Δ ctx ->
  P.check_annotated_body nfix defs fixed class (P.tag_context P.NotSubterm ctx ++ Δ) T [] = true ->
  P.check_annotated_body nfix defs fixed class Δ (it_mkProd_or_LetIn ctx s T) [] = true.
Proof.
  induction ctx as [|[na [value|] A sa] older ih] in T, s |- *.
  - auto.
  - intros [value_ok defs_ok] [domain_ok types_ok] type_ok.
    rw it_mkProd_or_LetIn_cons. cbn [mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_type decl_sort decl_name].
    apply ih; try assumption.
    cbn [P.check_annotated_body]. now rw (value_ok value eq_refl) domain_ok type_ok.
  - intros [_ defs_ok] [domain_ok types_ok] type_ok.
    rw it_mkProd_or_LetIn_cons. cbn [mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_type decl_sort decl_name].
    apply ih; try assumption.
    cbn [P.check_annotated_body]. now rw domain_ok type_ok.
Qed.

(** The spine of the motive substitutes a growing list of checked
    arguments and let values into the cached product at each application. *)
Local Lemma guarded_case_spine nfix defs fixed class Δ telescope consumed values args T s :
  fixed <= #|Δ| ->
  #|consumed| = #|values| ->
  All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true) values ->
  All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true) args ->
  guarded_context_definitions nfix defs fixed class Δ (List.rev telescope ++ consumed) ->
  guarded_context_types nfix defs fixed class Δ (List.rev telescope ++ consumed) ->
  P.check_annotated_body nfix defs fixed class
    (P.tag_context P.NotSubterm (List.rev telescope ++ consumed) ++ Δ) T [] = true ->
  forallb (guard_frame nfix defs fixed class Δ)
    (app_spine_tel telescope s T values args) = true.
Proof.
  induction telescope as [|[na [value|] A sa] rest ih] in consumed, values, args |- *;
    cbn [List.rev app_spine_tel]; intros fixed_scope count values_ok args_ok defs_ok types_ok type_ok;
    [reflexivity| |].
  - repeat rw -app_assoc in defs_ok, types_ok, type_ok.
    destruct (guarded_case_context_app nfix defs fixed class Δ
      (List.rev rest) (vdef na sa value A :: consumed) defs_ok types_ok)
      as [_ [_ [[decl_ok _] _]]].
    apply (ih (vdef na sa value A :: consumed)); try assumption.
    + now cbn.
    + constructor; [|exact values_ok].
      exact (check_annotated_body_subst_context nfix defs fixed class Δ consumed values
        fixed_scope count values_ok value [] (decl_ok value eq_refl)).
  - destruct args as [|arg args]; [reflexivity|].
    inversion args_ok as [|? ? arg_ok args_ok']; subst.
    repeat rw -app_assoc in defs_ok, types_ok, type_ok.
    destruct (guarded_case_context_app nfix defs fixed class Δ
      (List.rev rest) (vass na sa A :: consumed) defs_ok types_ok)
      as [defs_rest [types_rest [_ [decl_ok _]]]].
    cbn [forallb guard_frame aa_dom aa_name aa_sdom aa_cod aa_arg].
    apply/andP. split; [apply/andP; split; [apply/andP; split|exact arg_ok]|].
    + exact (check_annotated_body_subst_context nfix defs fixed class Δ consumed values
        fixed_scope count values_ok A [] decl_ok).
    + have product_ok := guarded_case_product nfix defs fixed class
        (P.tag_context P.NotSubterm (vass na sa A :: consumed) ++ Δ)
        (List.rev rest) T s defs_rest types_rest.
      rw tag_context_app -app_assoc in type_ok.
      specialize (product_ok type_ok).
      have transported := check_annotated_body_subst_context nfix defs fixed class Δ consumed values
        fixed_scope count values_ok (it_mkProd_or_LetIn (List.rev rest) s T)
        [(vass na sa A, P.NotSubterm)] product_ok.
      have relabeled := PCUICFixPremGuardLemmas.Body.check_annotated_body_inst
        nfix defs fixed class (subst values 1 (it_mkProd_or_LetIn (List.rev rest) s T))
        (subst_fn [])
        ((vass na sa A, P.NotSubterm) :: Δ)
        ((vass na sa (subst values 0 A), P.NotSubterm) :: Δ) [] eq_refl.
      cbn [List.app List.map] in transported, relabeled.
      rw -subst_inst_aux subst_empty in relabeled.
      now rw -relabeled.
    + apply (ih (vass na sa A :: consumed)); try assumption.
      * now cbn.
      * now constructor.
Qed.

Section InferredCaseType.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The case inference rule builds a motive application as its result
    type. Its annotations are guarded because they are assembled from the
    checked predicate and arguments and the closed declaration schema. *)
Lemma check_inferred_case_type Γ ci p c brs md id nfix defs fixed class Δ :
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ⨾ Γ ⊢ tCase ci p c brs :
    case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c ->
  fixed <= #|Δ| ->
  forallb (fun t => P.check_annotated_body nfix defs fixed class Δ t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed class Δ t []) p.(pindices) = true ->
  P.check_annotated_body nfix defs fixed class Δ c [] = true ->
  P.check_annotated_body nfix defs fixed class
    (P.tag_context P.NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] = true ->
  P.check_annotated_body nfix defs fixed class Δ
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) [] = true.
Proof.
  intros declared typed fixed_scope params_ok indices_ok subject_ok return_ok.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      predicate & scrutinee & side & branches & result).
  pose proof declared as declared_gen.
  pose proof actual_declared as actual_declared_gen.
  unshelve eapply declared_inductive_to_gen in declared_gen, actual_declared_gen; tea.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  set (predctx := case_predicate_context ci.(ci_ind) actual_md actual_id p) in *.
  have pred_cache : predctx = inst_case_predicate_context p by exact (case_predicate_context_eq cache).
  have closed_cache : closedn_ctx #|p.(pparams)| p.(pcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars pred_wf).
    rw (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    apply (closed_ind_predicate_context (Σ := Σ.1) declared).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)). }
  have closed_inst : closedn_ctx #|List.rev p.(pparams)| p.(pcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have checked_params : All
    (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true)
    (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  have ctx_defs : guarded_context_definitions nfix defs fixed class Δ predctx.
  { rw pred_cache. exact (guarded_context_definitions_closed_instantiation nfix defs fixed class Δ _ _
      fixed_scope closed_inst checked_params). }
  have ctx_types : guarded_context_types nfix defs fixed class Δ predctx.
  { rw pred_cache. exact (guarded_context_types_closed_instantiation nfix defs fixed class Δ _ _
      fixed_scope closed_inst checked_params). }
  have return_predctx : P.check_annotated_body nfix defs fixed class
      (P.tag_context P.NotSubterm predctx ++ Δ) p.(preturn) [] = true.
  { have tags : map snd (P.tag_context P.NotSubterm predctx ++ Δ) =
      map snd (P.tag_context P.NotSubterm p.(pcontext) ++ Δ).
    { now rw !map_app !Descent.tag_context_tags pred_cache inst_case_predicate_context_length. }
    have relabeled := PCUICFixPremGuardLemmas.Body.check_annotated_body_inst
      nfix defs fixed class p.(preturn) (subst_fn []) _ _ [] tags.
    cbn [List.map] in relabeled. now rw -subst_inst_aux subst_empty in relabeled. }
  have motive_guard := guarded_case_motive nfix defs fixed class Δ predctx
    (tSort p.(psort)) (Sort.super p.(psort)) p.(preturn) fixed_scope ctx_defs ctx_types
    eq_refl return_predctx.
  have args_ok : All (fun t => P.check_annotated_body nfix defs fixed class Δ t [] = true)
    (p.(pindices) ++ [c]).
  { apply All_app_inv; [now apply forallb_All|now repeat constructor]. }
  have frames_guard : forallb (guard_frame nfix defs fixed class Δ)
    (app_spine predctx (Sort.super p.(psort)) (tSort p.(psort)) (p.(pindices) ++ [c])) = true.
  { unfold app_spine.
    apply (guarded_case_spine nfix defs fixed class Δ _ []); try assumption;
      try constructor; try reflexivity;
      now rw List.rev_involutive app_nil_r. }
  unfold case_type, case_motive.
  apply (proj2 (check_guarded_apps nfix defs fixed class Δ _ _ [])).
  split; [exact frames_guard|].
  now apply check_annotated_body_extend_spine with (spine := []).
Qed.
End InferredCaseType.



Lemma check_annotated_projection_type {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env} (wfΣ : wf Σ) nfix defs fixed class Δ p md id cd pd u pars subject :
  declared_projection Σ p md id cd pd ->
  #|pars| = md.(ind_npars) ->
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed class Δ subject [] = true ->
  forallb (fun arg => P.check_annotated_body nfix defs fixed class Δ arg []) pars = true ->
  P.check_annotated_body nfix defs fixed class Δ
    (subst0 (subject :: List.rev pars) pd.(proj_type)@[u]) [] = true.
Proof.
  intros declared count fixed_scope subject_ok pars_ok.
  have scoped := declared_projection_closed (wfΣ := wfΣ) declared.
  have scoped_instance : closedn (S #|pars|) pd.(proj_type)@[u].
  { now rw closedn_subst_instance count. }
  set (values := subject :: List.rev pars).
  set (binders := repeat (vass {| binder_name := nAnon; binder_relevance := Relevant |}
    Sort.type0 (tSort Sort.type0)) #|values|).
  refine (check_annotated_body_subst_context nfix defs fixed class Δ binders values
    fixed_scope _ _ _ [] _).
  - exact (repeat_length _ _).
  - unfold values. constructor; [exact subject_ok|].
    apply forallb_All. apply forallb_forall. intros arg appears.
    apply (proj2 (in_rev _ _)) in appears.
    exact (proj1 (forallb_forall _ _) pars_ok arg appears).
  - apply annotation_without_recursive_references.
    cbn [List.app].
    rw /P.tag_context length_app length_map /binders repeat_length /values /=.
    try rw List.length_rev.
    rw closedP_on_free_vars in scoped_instance.
    eapply on_free_vars_impl; [|exact scoped_instance].
    intros i below. apply/orP. left.
    unfold closedP in below.
    destruct (i <? S #|pars|) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound. apply Nat.ltb_lt. lia.
Qed.

(** Inspect cast targets under binders. [depth] counts binders introduced
    above the forbidden interval of length [width]. *)
Local Fixpoint cast_targets_avoid (depth width : nat) (raw : Ast.term) : bool :=
  let check := cast_targets_avoid depth width in
  let under n := cast_targets_avoid (n + depth) width in
  match raw with
  | Ast.tCast body _ target => Ast.noccur_between depth width target && check body
  | Ast.tProd _ domain codomain | Ast.tLambda _ domain codomain =>
      check domain && under 1 codomain
  | Ast.tLetIn _ value dtype body => check value && check dtype && under 1 body
  | Ast.tApp head args => check head && forallb check args
  | Ast.tCase _ pred scrutinee branches =>
      Ast.test_predicate (fun _ => true) check (under #|Ast.pcontext pred|) pred &&
      check scrutinee &&
      forallb (fun br => under #|Ast.bcontext br| (Ast.bbody br)) branches
  | Ast.tProj _ subject | Ast.tStr _ _ subject => check subject
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (TemplateBasicAst.test_def check (under #|defs|)) defs
  | Ast.tEvar _ args => forallb check args
  | Ast.tArray _ items default dtype =>
      forallb check items && check default && check dtype
  | _ => true
  end.

Lemma noccur_between_mkApps depth width head args :
  Ast.noccur_between depth width (Ast.mkApps head args) =
    (Ast.noccur_between depth width head &&
       forallb (Ast.noccur_between depth width) args).
Proof.
  destruct args as [|a args]; [now rw andb_true_r|].
  destruct head; try reflexivity.
  cbn [Ast.mkApps Ast.noccur_between].
  now rw forallb_app andb_assoc.
Qed.

Definition entry_prefix_scope depth width (index : nat) :=
  (index <? depth) || (depth + width <=? index).

Lemma entry_scope_shift more depth width :
  shiftnP more (entry_prefix_scope depth width) ≐1
  entry_prefix_scope (more + depth) width.
Proof.
  intros index. unfold shiftnP, entry_prefix_scope.
  apply Bool.eq_true_iff_eq.
  rw !orb_true_iff !Nat.ltb_lt !Nat.leb_le. lia.
Qed.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShapeSkeleton.

Module ScopeDescent := PCUICFixPremGuardLemmas.Descent.

Section CastTargetScope.
Context {pc : PositivityCriterion} {pst : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    {signatures_backend : direct_signature_backend declarations}
    {backend : template_split_backend declarations (template_universes Σ)}
    {valid_sort : sort -> bool} {valid_instance : universes_decl -> Instance.t -> bool}
    {guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool}.
Local Abbreviation derives :=
    (@R.annotation_derivation cf gc Σ declarations signatures_backend backend
      valid_sort valid_instance guard).

Local Definition scoped_trace_term raw chosen :=
  forall depth width,
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) (annotation_skeleton chosen) = true.

Local Definition scoped_trace_branch depth width (chosen : branch term) :=
  on_free_vars (entry_prefix_scope (#|chosen.(bcontext)| + depth) width)
      (annotation_skeleton chosen.(bbody)).

Local Definition scoped_trace_def depth width count (chosen : def sort term) :=
  on_free_vars (entry_prefix_scope depth width) (annotation_skeleton chosen.(dtype)) &&
  on_free_vars (entry_prefix_scope (count + depth) width) (annotation_skeleton chosen.(dbody)).

Local Definition trace_scope_goal judgment :=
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

Local Lemma application_lift_step_skeleton t u :
  R.application_lift_step t u -> annotation_skeleton t = annotation_skeleton u.
Proof.
  induction 1; cbn [annotation_skeleton]; try assumption.
  match goal with |- context [up_at ?cache _ _] => now destruct cache end.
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
  - intros depth width scoped.
    exact (descend _ trace depth width scoped).
  - intros depth width scoped.
    exact (descend _ trace depth width scoped).
  - intros depth width scoped.
    have same := application_lift_step_skeleton _ _ a.
    cbn [annotation_skeleton] in *. rw -same. exact (descend _ trace depth width scoped).
  - intros depth width scoped.
    have same := application_lift_step_skeleton _ _ a.
    cbn [annotation_skeleton] in *. rw -same. exact (descend _ trace depth width scoped).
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
  - destruct s as [->|[factor [_ ->]]]; [exact (descend _ trace)|].
    destruct factor as [cache [from [into [sort evidence]]]].
    cbn [projT1 projT2]. destruct cache; exact (descend _ trace).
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

Lemma raw_scope_checks_cast_targets raw :
  forall depth width,
    Ast.noccur_between depth width raw = true ->
    cast_targets_avoid depth width raw = true.
Proof.
  revert raw. fix descend 1. intros raw depth width scope.
  destruct raw; cbn [Ast.noccur_between cast_targets_avoid] in *; try reflexivity.
  - induction args as [|a args ih]; [reflexivity|].
    move/andP: scope => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - move/andP: scope => [operand target]. apply/andP. split; [exact target|now apply descend].
  - move/andP: scope => [domain codomain]. apply/andP. split; now apply descend.
  - move/andP: scope => [domain body]. apply/andP. split; now apply descend.
  - move/andP: scope => [/andP [value dtype] body].
    apply/andP. split; [apply/andP; split|]; now apply descend.
  - move/andP: scope => [head arguments]. apply/andP. split; [now apply descend|].
    clear head raw. induction args as [|a args ih]; [reflexivity|].
    move/andP: arguments => [first rest]. apply/andP. split; [now apply descend|now apply ih].
  - destruct type_info as [instance params context motive indices].
    cbn [Ast.test_predicate Ast.pparams Ast.pcontext Ast.preturn Ast.pinvert] in *.
    move/andP: scope => [/andP [predicate subject] branch].
    move/andP: predicate => [/andP [params_ok motive_ok] indices_ok].
    apply/andP. split; [apply/andP; split|].
    + apply/andP. split; [apply/andP; split|].
      * clear motive_ok indices_ok subject branch.
        change (forallb (Ast.noccur_between depth width) params = true) in params_ok.
        change (forallb (cast_targets_avoid depth width) params = true).
        induction params as [|a args ih]; [reflexivity|].
        move/andP: params_ok => [head tail]. apply/andP. split; [now apply descend|now apply ih].
      * now apply descend.
      * destruct indices as [indices|]; [|reflexivity].
        clear params_ok motive_ok subject branch. cbn [option_default] in *.
        induction indices as [|a args ih]; [reflexivity|].
        move/andP: indices_ok => [head tail]. apply/andP. split; [now apply descend|now apply ih].
    + now apply descend.
    + clear params_ok motive_ok indices_ok subject.
      induction branches as [|[names body] branches ih]; [reflexivity|].
      move/andP: branch => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - now apply descend.
  - set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|d defs ih]; [reflexivity|].
    move/andP: scope => [/andP [dtype body] tail].
    apply/andP. split; [apply/andP; split; now apply descend|now apply ih].
  - set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|d defs ih]; [reflexivity|].
    move/andP: scope => [/andP [dtype body] tail].
    apply/andP. split; [apply/andP; split; now apply descend|now apply ih].
  - move/andP: scope => [/andP [entries default] dtype].
    apply/andP. split; [apply/andP; split; [|now apply descend]|now apply descend].
    clear default dtype. induction arr as [|a args ih]; [reflexivity|].
    move/andP: entries => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - now apply descend.
Qed.

Lemma scoped_cast_target_guarded_source nfix defs fixed tags Γ raw annotated s :
  derives (ej_sort Γ raw annotated s) ->
  Ast.noccur_between #|tags| nfix raw = true ->
  P.guard_fix_body_spine nfix defs fixed tags (nl (annotation_skeleton annotated)) [] = true /\
  cast_targets_avoid #|tags| nfix raw = true.
Proof.
  intros trace scope.
  split; [|now apply raw_scope_checks_cast_targets].
  have scoped := annotation_trace_scoped _ trace #|tags| nfix scope.
  pose outside := entry_prefix_scope #|tags| nfix.
  pose rename_away i := if outside i then i else #|tags| + nfix.
  have avoids : ScopeDescent.guard_outside_window #|tags| nfix rename_away.
  { intros i. unfold rename_away, outside, entry_prefix_scope.
    case e: (_ || _); [|right; reflexivity].
    move/orP: e => [/Nat.ltb_lt below | /Nat.leb_le above]; tauto. }
  have same : rename rename_away (annotation_skeleton annotated) = annotation_skeleton annotated.
  { transitivity (rename ren_id (annotation_skeleton annotated)); [|exact (rename_ren_id _)].
    eapply (rename_ext_cond outside); [|exact scoped].
    intros i outside_i. unfold rename_away. now rw outside_i. }
  rw -[annotation_skeleton annotated]same PCUICFixPremGuardLemmas.Prefix.nl_rename.
  now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_outside.
Qed.

End CastTargetScope.

Section CastScopeTransfer.
Context {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** Restore the erased cast targets using the separately checked scope of
    every target. *)
Lemma cast_targets_restore_scope raw :
  forall depth width,
    cast_targets_avoid depth width raw = true ->
    Ast.noccur_between depth width (view raw) = true ->
    Ast.noccur_between depth width raw = true.
Proof.
  revert raw. fix IH 1. intros raw depth width casts visible.
  destruct raw; cbn [cast_targets_avoid direct_cast_view Ast.noccur_between] in *; try exact visible;
    try reflexivity.
  - move/andP: casts => [target body].
    apply/andP. split; [eapply IH; eassumption|exact target].
  - move/andP: casts => [cdomain ccodomain].
    move/andP: visible => [vdomain vcodomain].
    apply/andP. split; eapply IH; eassumption.
  - move/andP: casts => [cdomain cbody].
    move/andP: visible => [vdomain vbody].
    apply/andP. split; eapply IH; eassumption.
  - move/andP: casts => [/andP [cvalue ctype] cbody].
    move/andP: visible => [/andP [vvalue vtype] vbody].
    apply/andP. split; [apply/andP; split|]; eapply IH; eassumption.
  - destruct (Ast.isApp raw); [exact visible|].
    destruct args as [|first args]; [exact visible|].
    rw noccur_between_mkApps in visible.
    move/andP: casts => [chead cargs].
    move/andP: visible => [vhead vargs].
    apply/andP. split.
    + destruct (direct_saturated declarations raw #|first :: args|);
        [exact vhead|eapply IH; eassumption].
    + clear chead vhead. induction (first :: args) as [|arg args' iargs]; [reflexivity|].
      cbn [map forallb] in *.
      move/andP: cargs => [cv ctail].
      move/andP: vargs => [vv vtail].
      apply/andP. split; [eapply IH; eassumption|exact (iargs ctail vtail)].
  - destruct type_info as [instance params context motive indices].
    cbn [Ast.map_predicate Ast.test_predicate Ast.pcontext Ast.pparams Ast.preturn Ast.pinvert] in *.
    move/andP: casts => [/andP [cpredicate cscrutinee] cbranches].
    move/andP: visible => [/andP [vpredicate vscrutinee] vbranches].
    apply/andP. split; [apply/andP; split|].
    + change (forallb (cast_targets_avoid depth width) params &&
        cast_targets_avoid (#|context| + depth) width motive &&
        option_default (forallb (cast_targets_avoid depth width)) indices true = true) in cpredicate.
      change (forallb (Ast.noccur_between depth width) (map view params) &&
        Ast.noccur_between (#|context| + depth) width (view motive) &&
        option_default (forallb (Ast.noccur_between depth width)) (option_map (map view) indices) true = true)
        in vpredicate.
      change (forallb (Ast.noccur_between depth width) params &&
        Ast.noccur_between (#|context| + depth) width motive &&
        option_default (forallb (Ast.noccur_between depth width)) indices true = true).
      move/andP: cpredicate => [/andP [cparams cmotive] cindices].
      move/andP: vpredicate => [/andP [vparams vmotive] vindices].
      apply/andP. split; [apply/andP; split|].
      * clear cmotive vmotive cindices vindices. induction params as [|param params ip]; [reflexivity|].
        cbn [map forallb] in *.
        move/andP: cparams => [cv ctail].
        move/andP: vparams => [vv vtail].
        apply/andP. split; [eapply IH; eassumption|exact (ip ctail vtail)].
      * eapply IH; eassumption.
      * destruct indices as [indices|]; [|reflexivity].
        clear cmotive vmotive cparams vparams.
        cbn [option_default option_map] in *.
        induction indices as [|index indices ii]; [reflexivity|].
        cbn [map forallb] in *.
        move/andP: cindices => [cv ctail].
        move/andP: vindices => [vv vtail].
        apply/andP. split; [eapply IH; eassumption|exact (ii ctail vtail)].
    + eapply IH; eassumption.
    + clear cpredicate vpredicate cscrutinee vscrutinee.
      induction branches as [|[brctx brbody] branches ib]; [reflexivity|].
      cbn [map forallb Ast.bcontext Ast.bbody Ast.map_branch Ast.test_branch Ast.test_branches_k] in *.
      move/andP: cbranches => [cb ctail].
      move/andP: vbranches => [vb vtail].
      apply/andP. split; [eapply IH; eassumption|exact (ib ctail vtail)].
  - eapply IH; eassumption.
  - rw length_map in visible.
    set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|[name dtype body rarg] defs idefs]; [reflexivity|].
    cbn [map forallb TemplateBasicAst.map_def TemplateBasicAst.test_def
      TemplateBasicAst.dtype TemplateBasicAst.dbody] in *.
    move/andP: casts => [/andP [ctype cbody] ctail].
    move/andP: visible => [/andP [vtype vbody] vtail].
    apply/andP. split; [apply/andP; split|exact (idefs ctail vtail)];
      eapply IH; eassumption.
  - rw length_map in visible.
    set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|[name dtype body rarg] defs idefs]; [reflexivity|].
    cbn [map forallb TemplateBasicAst.map_def TemplateBasicAst.test_def
      TemplateBasicAst.dtype TemplateBasicAst.dbody] in *.
    move/andP: casts => [/andP [ctype cbody] ctail].
    move/andP: visible => [/andP [vtype vbody] vtail].
    apply/andP. split; [apply/andP; split|exact (idefs ctail vtail)];
      eapply IH; eassumption.
  - move/andP: casts => [/andP [cvalues cdefault] ctype].
    move/andP: visible => [/andP [vvalues vdefault] vtype].
    apply/andP. split; [apply/andP; split|].
    + clear cdefault vdefault ctype vtype.
      induction arr as [|item arr iarr]; [reflexivity|].
      cbn [map forallb] in *.
      move/andP: cvalues => [cv ctail].
      move/andP: vvalues => [vv vtail].
      apply/andP. split; [eapply IH; eassumption|exact (iarr ctail vtail)].
    + eapply IH; eassumption.
    + eapply IH; eassumption.
Qed.

End CastScopeTransfer.


Lemma older_relative_type_avoids_scope depth width index (d : context_decl) :
  depth + width <= index ->
  on_free_vars xpredT d.(decl_type) ->
  on_free_vars (fun i => (i <? depth) || (depth + width <=? i))
    (lift0 (S index) d.(decl_type)).
Proof.
  intros older schemas.
  apply on_free_vars_lift0.
  eapply on_free_vars_impl; [|exact schemas].
  intros i _. unfold addnP.
  apply/orP. right. apply Nat.leb_le. lia.
Qed.

Lemma application_lift_step_scope t u (step : R.application_lift_step t u) :
  forall scope, on_free_vars scope t -> on_free_vars scope u.
Proof.
  induction step; intros scope scoped; cbn [on_free_vars] in scoped |- *.
  - move/and4P: scoped => [_ _ /andP [/andP [domain codomain] function] argument].
    have application :
      on_free_vars scope (tApp na' sa' sb' A' B' f a).
    { cbn [on_free_vars]. apply/and4P. now repeat split. }
    have residual := on_free_vars_subst1 scope a B' argument codomain.
    change (on_free_vars scope (subst0 [a] B') = true) in residual.
    destruct (subst0 [a] B') in residual |- *; cbn [up_at on_free_vars];
      try exact application;
      (apply/andP; split; [exact residual|exact application]).
  - now apply IHstep.
  - move/andP: scoped => [arity body].
    apply/andP. split; [exact arity|now apply IHstep].
Qed.

Lemma application_lift_steps_scope t u (steps : R.application_lift_steps t u) :
  forall scope, on_free_vars scope t -> on_free_vars scope u.
Proof.
  induction steps; intros scope scoped; [exact scoped|].
  apply IHsteps. now eapply application_lift_step_scope.
Qed.

Local Fixpoint raw_application_arguments (raw : Ast.term) : list Ast.term :=
  match raw with
  | Ast.tApp head args => raw_application_arguments head ++ args
  | Ast.tCast head _ _ => raw_application_arguments head
  | _ => []
  end.

Local Fixpoint raw_structural_arguments (position : nat) (signature : Ast.term)
    : option (list Ast.term) :=
  match signature with
  | Ast.tCast signature _ _ => raw_structural_arguments position signature
  | Ast.tProd _ domain codomain =>
      match position with
      | 0 => Some (raw_application_arguments domain)
      | S preceding => raw_structural_arguments preceding codomain
      end
  | _ => None
  end.

Local Definition uniform_cast_targets_avoid (nuniform nfixed : nat)
    (member : TemplateBasicAst.def Ast.term) : bool :=
  match raw_structural_arguments member.(TemplateBasicAst.rarg)
      member.(TemplateBasicAst.dtype) with
  | Some args =>
      (nuniform <=? #|args|) &&
      forallb (cast_targets_avoid 0 (member.(TemplateBasicAst.rarg) - nfixed))
        (firstn nuniform args)
  | None => false
  end.

(** Working hypotheses on the original Template block. The encoder needs
    uniform parameters to be scoped outside the varying parameters and
    indices, including in their PCUIC annotations. A cast target can
    introduce a hidden dependency there, or a hidden recursive occurrence
    in a body annotation. *)
Definition cast_targets_well_scoped (Σ : global_env_ext)
    (raw : TemplateBasicAst.mfixpoint Ast.term) (defs : mfixpoint) : Prop :=
  forallb (fun member => cast_targets_avoid 0 #|raw| member.(TemplateBasicAst.dbody))
    raw = true /\
  match P.recover_fixpoint_block Σ.1 (map skeleton_def defs) with
  | Some (_, _, _, prefix) =>
      forallb (uniform_cast_targets_avoid #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed))
        raw = true
  | None => False
  end.

Lemma annotation_free_vars_of_scope t :
  forall scope mode, on_free_vars scope t -> P.annotation_free_vars mode scope t = true.
Proof.
  induction t using term_forall_list_ind; intros scope mode scoped;
    cbn [on_free_vars P.annotation_free_vars] in scoped |- *;
    try solve [destruct mode; auto];
    try solve [rtoProp; intuition eauto].
  all: try solve [
    apply forallb_forall; intros arg member;
    destruct (All_In _ _ _ member X) as [ih];
    apply ih; exact (proj1 (forallb_forall _ _) scoped arg member)].
  - move/and4P: scoped => [value dtype body codomain].
    apply/and4P. split; eauto.
  - move/and4P: scoped => [domain codomain head arg].
    apply/and4P. split; eauto.
  - destruct X as [params [indices [_ ret]]].
    move/and5P: scoped => [pars_ok ret_ok _ subject_ok branches_ok].
    move/andP: pars_ok => [pars_ok indices_ok'].
    apply/and4P. split.
    + apply/andP. split.
      * apply forallb_All in pars_ok; apply All_forallb.
        eapply All_impl; [exact (All_prod _ _ _ _ params pars_ok)|].
        intros arg [ih scoped_arg]. now apply ih.
      * apply forallb_All in indices_ok'; apply All_forallb.
        eapply All_impl; [exact (All_prod _ _ _ _ indices indices_ok')|].
        intros arg [ih scoped_arg]. now apply ih.
    + now apply ret.
    + now apply IHt.
    + apply forallb_All in branches_ok; apply All_forallb.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches_ok)|].
      intros br [[_ ih] scoped_branch].
      move/andP: scoped_branch => [_ body_ok]. now apply ih.
  - move/andP: scoped => [params_ok argument_ok]. apply/andP. split; [|now apply IHt].
    apply forallb_All in params_ok; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X params_ok)|].
    intros arg [ih scoped_arg]. now apply ih.
  - apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]. unfold test_def in *.
    move/andP: scoped_def => [type_ok body_ok]. apply/andP. split; eauto.
  - apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]. unfold test_def in *.
    move/andP: scoped_def => [type_ok body_ok]. apply/andP. split; eauto.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [type_ih [default_ih values_ih]].
    move/andP: scoped => [/andP [values_ok default_ok] type_ok].
    apply/andP. split; [apply/andP; split|]; try now auto.
    apply forallb_All in values_ok; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ values_ih values_ok)|].
    intros value [ih scoped_value]. now apply ih.
Qed.


Local Lemma check_uniform_arguments_from_scope nuniform nfixed (member : def sort term) args :
  P.structural_arguments member.(rarg) member.(dtype) = Some args ->
  forallb (on_free_vars (Nat.leb (member.(rarg) - nfixed))) (firstn nuniform args) = true ->
  P.check_uniform_arguments nuniform nfixed member = true.
Proof.
  intros arguments scoped.
  unfold P.check_uniform_arguments. rw arguments.
  apply forallb_forall. intros arg appears.
  apply annotation_free_vars_of_scope.
  exact (proj1 (forallb_forall _ _) scoped arg appears).
Qed.

Local Definition premguard_members_guarded (Σ : global_env) (defs : mfixpoint) : Type :=
  forall kn mib u prefix,
    P.recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
    All (fun '(i, d) =>
      P.check_uniform_arguments #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed) d = true /\
      exists result_class,
        P.fix_telescope_propositional (S d.(rarg)) d.(dtype) = Some result_class /\
        P.check_entry_lifts (S d.(rarg)) d.(dbody) = true /\
        P.check_annotated_definition #|defs| defs prefix.(P.prefix_nfixed) result_class
          Σ (mkInd kn i) [] (S d.(rarg)) d.(dbody) = true)
      (mapi (fun i d => (i,d)) defs).

(** The erased shape check already validates the signatures against the
    inductive declaration. To rebuild the full guard, it remains to
    check the result class, the uniform arguments and each annotated body. *)
Local Lemma check_annotated_block_from_shape Σ defs :
  P.check_fix_shape Σ defs = true ->
  P.check_common_result_class defs = true ->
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
  intros shape result_class annotated. rw result_class.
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
  destruct first_ok as [uniform [class [telescope [entry checked]]]].
  apply/andP. split.
  - rw telescope entry checked uniform !andb_true_r.
    destruct head. exact prefix_ok.
  - now apply IH.
Qed.

Lemma check_signature_result_class_sound sorts :
  check_signature_result_class sorts = true ->
  { result_class : bool & All (fun s => Sort.is_propositional s = result_class) sorts }.
Proof.
  destruct sorts as [|s sorts]; [discriminate|].
  intros accepted. exists (Sort.is_propositional s).
  unfold check_signature_result_class in accepted.
  eapply Forall_All; [|exact (proj2 (forallb_Forall _ _) accepted)].
  intros t class. exact (Bool.eqb_prop _ _ class).
Qed.

Lemma recursive_signature_sorts defs out :
  All2 recursive_signature defs out -> map dsort defs = map dsort out.
Proof.
  induction 1 as [|d d' defs out [[_ [_ same]]] tail ih]; [reflexivity|].
  cbn. now rw same ih.
Qed.

Lemma checked_signature_classes_after_bodies signatures defs sorts :
  map dsort signatures = sorts ->
  All2 recursive_signature signatures defs ->
  check_signature_result_class sorts = true ->
  { result_class : bool & All (fun d => Sort.is_propositional d.(dsort) = result_class) defs }.
Proof.
  intros stored same accepted.
  destruct (check_signature_result_class_sound _ accepted) as [result_class shared].
  exists result_class.
  rw -stored (recursive_signature_sorts _ _ same) in shared.
  now apply All_map_inv in shared.
Qed.

(** The varying arguments occupy the inner part of the context. Older
    declarations cannot depend on these binders. *)
Lemma context_avoids_initial_interval Γ width :
  is_closed_context Γ ->
  on_ctx_free_vars (Nat.leb width) Γ.
Proof.
  intro closed.
  rw -on_free_vars_ctx_on_ctx_free_vars_closedP in closed.
  unfold on_ctx_free_vars.
  apply alli_Alli. apply forall_nth_error_Alli.
  intros index d found. cbn [Nat.add].
  apply/implyP. intro older.
  have within : closedP #|Γ| xpredT (0 + index)%nat.
  { unfold closedP.
    pose proof (below := nth_error_Some_length found). apply Nat.ltb_lt in below.
    now rw below. }
  pose proof (scoped := nth_error_on_free_vars_ctx
    (closedP #|Γ| xpredT) 0 Γ index d closed within found).
  unfold on_free_vars_decl.
  eapply test_decl_impl; [|exact scoped].
  intros t typed_decl.
  eapply on_free_vars_impl; [|exact typed_decl].
  intros i _. unfold addnP.
  apply Nat.leb_le in older. apply Nat.leb_le. lia.
Qed.

Lemma scoped_relative_type Γ scope index d :
  on_ctx_free_vars scope Γ ->
  scope index ->
  nth_error Γ index = Some d ->
  on_free_vars scope (lift0 (S index) d.(decl_type)).
Proof.
  intros context_ok allowed found.
  pose proof (scoped := nth_error_on_free_vars_ctx scope 0 Γ index d context_ok allowed found).
  apply on_free_vars_lift0.
  now move/andP: scoped => [_ type_scope].
Qed.

Lemma scoped_relative_value Γ scope index body :
  on_ctx_free_vars scope Γ ->
  scope index ->
  option_map decl_body (nth_error Γ index) = Some (Some body) ->
  on_free_vars scope (lift0 (S index) body).
Proof.
  intros context_ok allowed found.
  destruct (nth_error Γ index) as [d|] eqn:declared; [|discriminate].
  injection found as body_eq.
  pose proof (scoped := nth_error_on_free_vars_ctx scope 0 Γ index d context_ok allowed declared).
  apply on_free_vars_lift0.
  move/andP: scoped => [body_scope _].
  cbn in body_eq. now rw body_eq in body_scope.
Qed.

Local Lemma scoped_up_at scope arity target subject :
  on_free_vars scope arity ->
  on_free_vars scope subject ->
  on_free_vars scope (up_at arity target subject).
Proof.
  destruct arity; cbn [up_at on_free_vars]; intros arity_ok subject_ok;
    first [exact subject_ok|now apply/andP; split].
Qed.

Local Lemma scoped_application_argument scope f args arg :
  on_free_vars scope (mkApps f args) ->
  In arg args ->
  on_free_vars scope arg.(aa_arg).
Proof.
  rw on_free_vars_mkApps.
  move/andP => [_ scoped] member.
  pose proof (selected := proj1 (forallb_forall _ _) scoped arg member).
  move/and3P: selected => [_ _ arg_scope]. exact arg_scope.
Qed.

Local Lemma scoped_application_argument_step scope f pre a suffix replacement :
  (on_free_vars scope a.(aa_arg) -> on_free_vars scope replacement) ->
  on_free_vars scope (mkApps f (pre ++ a :: suffix)) ->
  on_free_vars scope (mkApps f (pre ++
    mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) replacement :: suffix)).
Proof.
  intros arg_step.
  rw !on_free_vars_mkApps !forallb_app.
  move/andP => [head /andP [prefix tail]].
  cbn [forallb] in tail |- *.
  move/andP: tail => [/and3P [domain codomain operand] rest].
  have replacement_ok :
    on_free_vars_annot scope (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) replacement).
  { apply/and3P. split; [exact domain|exact codomain|now apply arg_step]. }
  now rw head prefix replacement_ok rest.
Qed.

Section ScopedReduction.
Import TypingCertificates.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma scoped_quotient_domain scope constant declaration inst n1 n2 n3 na sa sb A B :
  declared_constant Σ constant declaration ->
  quot_function_domain declaration.(cst_type) inst n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  on_free_vars scope n1.(aa_arg) ->
  on_free_vars scope n2.(aa_arg) ->
  on_free_vars scope n3.(aa_arg) ->
  on_free_vars scope (tProd na sa sb A B).
Proof.
  intros declared.
  pose proof (closed_type := declared_constant_closed_type (wfΣ := wfΣ) declared).
  have closed_inst : closedn 0 declaration.(cst_type)@[inst] by now rw closedn_subst_instance.
  unfold quot_function_domain.
  destruct declaration.(cst_type)@[inst]; try discriminate.
  destruct t2; try discriminate.
  destruct t2_2; try discriminate.
  destruct t2_2_2; try discriminate.
  intros [= domain_eq] arg1 arg2 arg3.
  cbn [closedn] in closed_inst.
  move/andP: closed_inst => [_ /andP [_ /andP [_ /andP [domain_closed _]]]].
  rw -domain_eq. apply on_free_vars_subst; [cbn; now rw arg1 arg2 arg3|].
  rw closedP_on_free_vars in domain_closed.
  eapply on_free_vars_impl; [|exact domain_closed].
  intros i below. apply/orP. left.
  unfold closedP in below. destruct (i <? 3) eqn:bound; [exact bound|discriminate].
Qed.

Local Lemma scoped_quotient_application scope constant declaration inst n1 n2 n3 n4 later
    mk inst_mk mk1 mk2 mk3 na sa sb A B :
  declared_constant Σ constant declaration ->
  quot_function_domain declaration.(cst_type) inst n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  (exists used, In used later /\ aa_arg used = mkApps (tConst mk inst_mk) [mk1; mk2; mk3]) ->
  on_free_vars scope (mkApps (tConst constant inst) ([n1; n2; n3; n4] ++ later)) ->
  on_free_vars scope (tApp na sa sb A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros declared domain [used [used_mem used_eq]] scoped.
  have argument_ok arg : In arg ([n1; n2; n3; n4] ++ later) -> on_free_vars scope (aa_arg arg).
  { now eapply scoped_application_argument. }
  pose proof (used_ok := argument_ok used (in_or_app _ _ _ (or_intror used_mem))).
  rw used_eq in used_ok.
  have mk3_ok : on_free_vars scope (aa_arg mk3).
  { eapply scoped_application_argument; [exact used_ok|now right; right; left]. }
  have product_ok := scoped_quotient_domain _ _ _ _ _ _ _ _ _ _ _ _ declared domain
    (argument_ok _ (or_introl eq_refl)) (argument_ok _ (or_intror (or_introl eq_refl)))
    (argument_ok _ (or_intror (or_intror (or_introl eq_refl)))).
  move/andP: product_ok => [domain_ok codomain_ok].
  cbn [on_free_vars]. apply/and4P. split; try assumption.
  exact (argument_ok _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
Qed.

Local Lemma scoped_constructor_iota scope ci p brs ctor u args br :
  on_free_vars scope (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) ->
  nth_error brs ctor = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  on_free_vars scope (iota_red ci.(ci_npar) p args br).
Proof.
  cbn [on_free_vars].
  move/and5P => [/andP [params_ok _] _ _ args_ok branches_ok] nth args_count.
  pose proof (selected := nth_error_forallb nth branches_ok).
  move/andP: selected => [cache_ok body_ok].
  now apply on_free_vars_iota_red.
Qed.

Local Lemma scoped_irrelevant_iota scope Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) :
  on_free_vars scope (tCase ci p c brs) ->
  on_free_vars scope (ic_reduct data).
Proof.
  cbn [on_free_vars].
  move/and5P => [/andP [params_ok indices_ok] _ predicate_ok subject_ok branches_ok].
  destruct (inversion_tCase (wfΣ := wfΣ) (ic_case_typing data))
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  pose proof (ic_declared data) as declared_input.
  unshelve eapply declared_inductive_to_gen in declared_input, declared; tea.
  destruct (declared_inductive_inj declared_input declared) as [-> ->].
  destruct side as [npars pred_wf].
  destruct branches as [_ annotated_branches].
  have branch_nth : nth_error brs 0 = Some (ic_branch data).
  { generalize (ic_one_branch data). generalize (ic_branch data).
    intros branch only_branch. now rw only_branch. }
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches branch_nth)
    as [cd [selected [cache _]]].
  rw (ic_one_constructor data) in selected. injection selected as <-.
  have constructor_declared :
    declared_constructor Σ (ci.(ci_ind), 0) (ic_mdecl data) (ic_idecl data) (ic_cdecl data).
  { split; [exact (ic_declared data)|now rw (ic_one_constructor data)]. }
  have cached_schema : test_context_k (fun k => on_free_vars (closedP k xpredT))
      #|p.(pparams)| (cstr_branch_context ci.(ci_ind) (ic_mdecl data) (ic_cdecl data)).
  { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
      (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor_declared). }
  pose proof (selected_ok := nth_error_forallb branch_nth branches_ok).
  move/andP: selected_ok => [stored_ok body_ok].
  set (ctx := inst_case_branch_context p (ic_branch data)).
  have ctx_ok : on_free_vars_ctx scope ctx.
  { unfold ctx, inst_case_branch_context.
    eapply PCUICOnFreeVars.on_free_vars_ctx_inst_case_context; [reflexivity|exact params_ok|exact stored_ok]. }
  unfold ic_reduct, case_branch_result.
  rw case_branch_type_fst (case_branch_context_eq cache).
  fold ctx.
  eapply on_free_vars_iota_red;
    [|exact params_ok|exact stored_ok|exact body_ok|].
  - rw forallb_rev.
    apply on_free_vars_make_projections;
      try assumption; [|lia].
    unfold ctx. rw inst_case_branch_context_length. symmetry. exact (All2_length cache).
  - rw List.length_rev make_projections_length.
    unfold ctx. now rw inst_case_context_assumptions.
Qed.

Local Definition scoped_reduction (scope : nat -> bool) (j : normalization_judgment) : Prop :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      on_ctx_free_vars scope Γ -> on_free_vars scope t -> on_free_vars scope u
  | _ => True
  end.

Lemma scoped_certified_head_reduction scope j (derivation : certified_derivation Σ j) :
  scoped_reduction scope j.
Proof.
  induction derivation; cbn [scoped_reduction] in *; try exact I;
    intros context_ok scoped;
    try solve [
      exact scoped |
      cbn [on_free_vars] in scoped |- *; repeat match goal with
      | H : is_true (_ && _) |- _ => move/andP: H => [? ?]
      | H : (_ && _) = true |- _ => move/andP: H => [? ?]
      end;
      first [apply on_free_vars_subst1; assumption | solve [repeat (apply/andP; split); eauto]] |
      eapply scoped_relative_value; eassumption |
      eapply scoped_constructor_iota; eassumption |
      eapply scoped_irrelevant_iota; eassumption |
      eapply IHderivation2; [exact context_ok|eapply IHderivation1; eassumption] |
      eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped] ].
  - rw on_free_vars_subst_instance.
    apply closed_on_free_vars. eapply declared_constant_closed_body; [exact wfΣ|eassumption|eassumption].
  - cbn [on_free_vars] in scoped |- *.
    move/andP: scoped => [parameters application].
    rw on_free_vars_mkApps in application.
    move/andP: application => [cofix_ok args_ok].
    apply/andP. split; [exact parameters|].
    rw on_free_vars_mkApps args_ok andb_true_r.
    eapply on_free_vars_unfold_cofix; eassumption.
  - cbn [on_free_vars] in scoped.
    move/andP: scoped => [_ args_ok].
    eapply nth_error_forallb; eassumption.
  - rw on_free_vars_mkApps in scoped. rw on_free_vars_mkApps.
    move/andP: scoped => [fix_ok args_ok].
    rw args_ok andb_true_r. eapply on_free_vars_unfold_fix; eassumption.
  - change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4] ++ [n5; n6])) = true)
      in scoped.
    eapply scoped_quotient_application with (constant := lift) (declaration := decl) (later := [n5; n6]);
      [eassumption|eassumption| |exact scoped].
    exists n6. split; [now right; left|eassumption].
  - change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++ [n6])) = true)
      in scoped.
    change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++
      [mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) q'])) = true).
    eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped].
  - change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) = true)
      in scoped.
    eapply scoped_quotient_application with (constant := ind) (declaration := decl) (later := [n5]);
      [eassumption|eassumption| |exact scoped].
    exists n5. split; [now left|eassumption].
  - change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) = true)
      in scoped.
    change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++
      [mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) q'])) = true).
    eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped].
  - cbn [on_free_vars] in scoped.
    move/and4P: scoped => [_ _ /andP [/andP [domain codomain] function] argument].
    apply scoped_up_at.
    + now apply on_free_vars_subst1.
    + cbn [on_free_vars]. apply/and4P. now repeat split.
  - unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity.
Qed.

Lemma scoped_whred Γ scope t u :
  on_ctx_free_vars scope Γ ->
  whred Σ Γ t u ->
  on_free_vars scope t ->
  on_free_vars scope u.
Proof.
  intros context_ok reduced scoped.
  exact (scoped_certified_head_reduction scope _ reduced context_ok scoped).
Qed.

End ScopedReduction.


Section GuardedApplicationHead.
Import TypingCertificates.
Context (nfix : nat) (defs : mfixpoint) (fixed : nat) (class : bool)
  (Δ : P.subterm_context).
Local Definition checked_head_component (t : term) := P.check_annotated_body nfix defs fixed class Δ t [].

(** Pending arguments pass through universe lifts on the application head
    until movement can place the lifts around the completed call.
    Every application argument and stored annotation uses the ordinary check. *)
Fixpoint check_application_head (t : term) (pending : list (term * sort)) : bool :=
  match t with
  | tApp na sa sb A B f arg =>
      checked_head_component A &&
      P.check_annotated_body nfix defs fixed class
        (Δ ,, (vass na sa A, P.NotSubterm)) B [] &&
      checked_head_component arg && check_application_head f ((arg, sb) :: pending)
  | tUp _ _ t => check_application_head t []
  | tUpA arity _ t => checked_head_component arity && check_application_head t pending
  | _ => P.check_annotated_body nfix defs fixed class Δ t pending
  end.

Local Definition spine_view (pending : list (term * sort)) :=
  map (fun '(arg, s) => (arg, Sort.is_propositional s)) pending.

Lemma check_recursive_call_view rarg pending pending' :
  spine_view pending = spine_view pending' ->
  P.check_recursive_call Δ fixed rarg class pending =
  P.check_recursive_call Δ fixed rarg class pending'.
Proof.
  intros same.
  have argument_view values : map fst (spine_view values) = map fst values.
  { unfold spine_view. rw map_map. apply map_ext. now intros []. }
  have class_view values : map snd (spine_view values) =
      map (fun frame => Sort.is_propositional frame.2) values.
  { unfold spine_view. rw map_map. apply map_ext. now intros []. }
  have args : map fst pending = map fst pending'.
  { now rw -(argument_view pending) -(argument_view pending') same. }
  have classes : map (fun frame => Sort.is_propositional frame.2) pending =
      map (fun frame => Sort.is_propositional frame.2) pending'.
  { now rw -(class_view pending) -(class_view pending') same. }
  have picked := f_equal (fun xs => nth_error xs rarg) args.
  rw !nth_error_map in picked.
  unfold P.check_recursive_call.
  destruct (nth_error pending rarg) as [[arg s]|] eqn:found;
    destruct (nth_error pending' rarg) as [[arg' s']|] eqn:found'; cbn in picked;
    try discriminate; try reflexivity.
  injection picked as ->.
  rw args.
  change ((P.check_fixed_prefix #|Δ| fixed (map fst pending') &&
    P.is_spec_strictly_smaller (P.direct_subterm_spec Δ arg')) &&
    forallb (fun frame => Bool.eqb class (Sort.is_propositional frame.2))
      (firstn (S rarg) pending) =
    (P.check_fixed_prefix #|Δ| fixed (map fst pending') &&
    P.is_spec_strictly_smaller (P.direct_subterm_spec Δ arg')) &&
    forallb (fun frame => Bool.eqb class (Sort.is_propositional frame.2))
      (firstn (S rarg) pending')).
  f_equal. rw -!forallb_map -!firstn_map classes. reflexivity.
Qed.

Lemma check_application_head_view t pending pending' :
  spine_view pending = spine_view pending' ->
  check_application_head t pending = check_application_head t pending'.
Proof.
  induction t in pending, pending' |- *; intros same;
    cbn [check_application_head P.check_annotated_body]; try reflexivity.
  - destruct (P.is_fix_struct nfix defs Δ n) as [rarg|]; [|reflexivity].
    exact (check_recursive_call_view _ _ _ same).
  - f_equal. apply IHt3. unfold spine_view in *. cbn. now rw same.
  - f_equal. now apply IHt2.
Qed.

Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma application_lift_codomain_class Γ na sa sb A B na' sa' sb' A' B' s' f a T :
  Σ ⨾ Γ ⊢ tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s' f) a : T ->
  Sort.is_propositional sb = Sort.is_propositional sb'.
Proof.
  intros typed. destruct (inversion_tApp typed) as [dom [cod [typed_head _]]].
  pose proof (parts := ComputationalSoundness.inversion_tUpA_parts typed_head).
  destruct parts as [name [sd [sc [D [C [s [st [su [product [body [arity [concl [valid [leq up]]]]]]]]]]]]]].
  injection product as <- <- <- <- <-.
  pose proof (principal := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative typed_head) body arity concl
    (PCUICTyping.typing_tUpA_relevant typed_head) valid leq up).
  pose proof (same := typing_unique wfΣ _ _ _ _ typed_head principal).
  have sorted := type_Prod Σ Γ na A B sa sb dom cod.
  destruct (chain_upper_conversion (pst := pst) (gcc := gcc) wfΣ hNorm hInj hComparison (typing_tUpA_cumulative typed_head) same sorted up)
    as [[common [left_below right_below]] _].
  have nonpropositional := PCUICRaiseLift.arity_sort_nonpropositional (pst := pst) (gcc := gcc)
    wfΣ hNorm hInj _ _ _ _ concl (inversion_tProd arity).2.
  have lifted_nonpropositional :
    Sort.is_propositional su = false.
  { refine (PCUICRaiseLift.arity_sort_nonpropositional (pst := pst) (gcc := gcc) wfΣ hNorm hInj
      _ _ s' _ _ up).
    cbn [arity_concl arity_up].
    exact (TemplateConversionSimulations.TemplateConversionSimulation.arity_concl_arity_up B' s'). }
  destruct common, sa, sb, su; cbn in *; intuition.
Qed.

(** A nonempty pending spine supplies a typed function. In particular,
    crossing its first frame cannot produce a sort lift. *)
Definition head_can_take_pending Γ t (pending : list (term * sort)) : Prop :=
  pending = [] \/
  (exists name dom_sort cod_sort domain codomain,
     inhabited (Σ ⨾ Γ ⊢ t : tProd name dom_sort cod_sort domain codomain)).

Lemma check_application_head_move Γ na sa sb A B na' sa' sb' A' B' s s' f a T pending :
  fixed <= #|Δ| ->
  arity_concl B' = Some s ->
  Σ ⨾ Γ ⊢ tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s' f) a : T ->
  head_can_take_pending Γ (tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s' f) a) pending ->
  check_application_head (tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s' f) a) pending = true ->
  check_application_head (up_at (subst0 [a] B') s' (tApp na' sa' sb' A' B' f a)) pending = true.
Proof.
  intros fixed_scope concl typed pending_typed. cbn [check_application_head].
  move/andP => [/andP [_ arg_ok] /andP [arity_ok head_ok]].
  unfold checked_head_component in arity_ok. cbn [P.check_annotated_body] in arity_ok.
  move/andP: arity_ok => [domain_ok codomain_ok].
  have same := application_lift_codomain_class _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed.
  have pending_arg rest :
    check_application_head f ((a, sb) :: rest) =
    check_application_head f ((a, sb') :: rest).
  { apply check_application_head_view. unfold spine_view. cbn. now rw same. }
  have base_ok : check_application_head (tApp na' sa' sb' A' B' f a) pending = true.
  { cbn [check_application_head]. rw -pending_arg. unfold checked_head_component in *. now rw domain_ok codomain_ok arg_ok head_ok. }
  have codomain_inst := check_annotated_body_subst_local nfix defs fixed class B' Δ
    (vass na' sa' A') a fixed_scope arg_ok [] [] [] eq_refl codomain_ok.
  destruct B'; try discriminate concl.
  - cbn [up_at subst check_application_head].
    destruct pending_typed as [->|[name [sd [sc [D [C [typed_product]]]]]]]; [exact base_ok|].
    exfalso.
    have moved : Σ ⨾ Γ ⊢
        tApp na sa sb A B (tUpA (tProd na' sa' sb' A' (tSort u)) s' f) a
        ≡ tUp u s' (tApp na' sa' sb' A' (tSort u) f a) : tProd name sd sc D C.
    { exact (ComputationalSoundness.upA_beta_step_comparison_sound wfΣ hNorm hInj concl typed_product). }
    exact (TemplateConversionSimulations.TemplateConversionSimulation.typed_lift_not_product
      wfΣ hInj hNorm (conv_typing wfΣ _ _ _ _ moved).2).
  - cbn [up_at subst check_application_head]. apply/andP. split; [exact codomain_inst|exact base_ok].
Qed.
Lemma application_lift_step_typed Γ t u (step : R.application_lift_step t u) :
  forall T, Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t ≡ u : T.
Proof.
  induction step; intros T typed.
  - eapply ComputationalSoundness.upA_beta_step_comparison_sound; eassumption.
  - eapply ComputationalSoundness.up_step_comparison_sound; eassumption.
  - eapply ComputationalSoundness.upA_step_comparison_sound; eassumption.
Qed.

Lemma check_application_head_lift_step Γ t u (step : R.application_lift_step t u) :
  fixed <= #|Δ| ->
  forall T pending,
    Σ ⨾ Γ ⊢ t : T ->
    head_can_take_pending Γ t pending ->
    check_application_head t pending = true ->
    check_application_head u pending = true.
Proof.
  intros fixed_scope.
  induction step; intros T pending typed spine_typed checked_head.
  - eapply check_application_head_move; eassumption.
  - destruct (inversion_tUp typed) as [inner _].
    change (check_application_head u [] = true).
    eapply IHstep; [exact inner|now left|exact checked_head].
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as [name [sd [sc [D [C [s0 [st [su [-> [body _]]]]]]]]]].
    cbn [check_application_head] in checked_head |- *.
    move/andP: checked_head => [arity_ok head_ok]. apply/andP. split; [exact arity_ok|].
    eapply IHstep; [exact body| |exact head_ok].
    right. do 5 eexists. exact (inhabits body).
Qed.

Lemma check_application_head_lift_steps Γ t u (steps : R.application_lift_steps t u) :
  fixed <= #|Δ| ->
  forall T pending,
    Σ ⨾ Γ ⊢ t : T ->
    head_can_take_pending Γ t pending ->
    check_application_head t pending = true ->
    check_application_head u pending = true.
Proof.
  intros fixed_scope. induction steps as [t|t u v step steps ih];
    intros T pending typed spine_typed head_ok; [exact head_ok|].
  have typed_u : Σ ⨾ Γ ⊢ u : T.
  { exact (conv_typing wfΣ _ _ _ _ (application_lift_step_typed _ _ _ step _ typed)).2. }
  have pending_u : head_can_take_pending Γ u pending.
  { destruct spine_typed as [empty|[na [sa [sb [A [B [typed_prod]]]]]]]; [now left|].
    right. do 5 eexists. apply inhabits.
    exact (conv_typing wfΣ _ _ _ _ (application_lift_step_typed _ _ _ step _ typed_prod)).2. }
  exact (ih T pending typed_u pending_u
    (check_application_head_lift_step Γ t u step fixed_scope T pending typed spine_typed head_ok)).
Qed.

Definition head_has_no_pending_outside_lift t (pending : list (term * sort)) : Prop :=
  match t with tUpA _ _ _ => pending = [] | _ => True end.

Lemma normalized_application_head_checked Γ t :
  forall T pending,
    UntypedSpineNormal.plain (strip_lifts t) ->
    head_has_no_pending_outside_lift t pending ->
    Σ ⨾ Γ ⊢ t : T ->
    check_application_head t pending = true ->
    P.check_annotated_body nfix defs fixed class Δ t pending = true.
Proof.
  induction t; intros T pending plain_head no_pending typed head_ok;
    try solve [exact head_ok].
  - destruct (inversion_tUp typed) as [inner _].
    exact (IHt _ [] plain_head ltac:(destruct t; reflexivity || exact I) inner head_ok).
  - destruct (inversion_tApp typed) as [_ [_ [function_typed _]]].
    cbn [check_application_head P.check_annotated_body] in head_ok |- *.
    move/andP: head_ok => [annotations function_ok].
    apply/andP. split; [exact annotations|].
    have plain_function : UntypedSpineNormal.plain (strip_lifts t3) * head_has_no_pending_outside_lift t3 ((t4, sB) :: pending).
    { change (UntypedSpineNormal.plain t3) in plain_head.
      destruct t3; try (split; [exact plain_head|exact I]).
      - exfalso. exact (TemplateConversionSimulations.TemplateConversionSimulation.typed_lift_not_product
          wfΣ hInj hNorm function_typed).
      - exfalso. exact plain_head. }
    exact (IHt3 _ _ plain_function.1 plain_function.2 function_typed function_ok).
  - cbn [head_has_no_pending_outside_lift] in no_pending. subst pending.
    destruct (ComputationalSoundness.inversion_tUpA_parts typed) as [? [? [? [? [? [? [? [? [_ [inner _]]]]]]]]]].
    cbn [check_application_head P.check_annotated_body] in head_ok |- *.
    move/andP: head_ok => [arity_ok inner_ok]. apply/andP. split; [exact arity_ok|].
    exact (IHt2 _ [] plain_head ltac:(destruct t2; reflexivity || exact I) inner inner_ok).
Qed.

Corollary normalized_application_checked Γ t T :
  UntypedSpineNormal.plain (strip_lifts t) ->
  Σ ⨾ Γ ⊢ t : T ->
  check_application_head t [] = true ->
  checked_head_component t = true.
Proof.
  intros plain_head typed head_ok.
  apply (normalized_application_head_checked Γ t T [] plain_head);
    [destruct t; reflexivity || exact I|exact typed|exact head_ok].
Qed.
End GuardedApplicationHead.

Section GuardedApplication.
Import TypingCertificates TemplateConversionReduction TemplateConversionSimulation.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).
Context {declarations : Ast.Env.global_declarations}
  {signature_backend : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Σ)}
  (head_complete : forall Γ A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists H,
      @TemplateConversionBackend.template_backend_run declarations (template_universes Σ) backend
        (TemplateConversionTwoContexts.split_local (TemplateConversionPartial.request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
      ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) *
        TypingCertificates.whnf Σ Γ H * TypingCertificates.whred Σ Γ A H ∥).

Local Abbreviation product_view := (@direct_product_view declarations
  (template_universes Σ) backend).

Local Definition is_template_product t :=
  match t with Ast.tProd _ _ _ => true | _ => false end.

Lemma guarded_product_view Γ F s na sa sb A B :
  Σ ⨾ Γ ⊢ F : tSort s ->
  Chain Σ Γ F (tProd na sa sb A B) ->
  ∥ ∑ viewed name D C, trans viewed = Ast.tProd name D C ×
    product_view (trans_local Γ) (trans F) ↦ Some (trans viewed) ×
    (Σ ⨾ Γ ⊢ viewed : tSort s) ×
    (Σ ⨾ Γ ⊢ F ≡ viewed : tSort s) ×
    whred Σ Γ F viewed ∥.
Proof.
  intros typed chain.
  destruct (is_template_product (trans F)) eqn:is_prod.
  - destruct (trans F) eqn:erased_F; try discriminate is_prod.
    apply sq. exists F, na0, t1, t2. repeat split; try assumption.
    + unfold product_view, direct_product_view. rw erased_F. apply hasdef_ret.
    + now apply conv_Refl.
    + constructor.
  - destruct (head_complete Γ F s typed) as [head [computed [certificate]]].
    destruct certificate as [[[typed_head converted] normal] reduced].
    have chain_head : Chain Σ Γ head (tProd na sa sb A B).
    { eapply chain_cons with (Y := F); [exists s; now apply conv_Sym|exact chain]. }
    have head_shape : ∑ name sa sb A B, head = tProd name sa sb A B.
    { pose proof (agree := @chain_lagree pc pst cf gc gcc Σ wfΣ hNorm hInj _ _ _ _
        typed_head normal (dn_whnf_prod Σ Γ na sa sb A B) chain_head).
      depelim agree; [now repeat eexists|cbn in *; discriminate..]. }
    destruct head_shape as [head_name [head_sa [head_sb [head_A [head_B ->]]]]].
    apply sq. exists (tProd head_name head_sa head_sb head_A head_B),
      head_name, (trans head_A), (trans head_B).
    split; [reflexivity|split; [|exact (typed_head, (converted, reduced))]].
    unfold product_view, direct_product_view, direct_head.
    destruct (trans F); try exact computed; discriminate is_prod.
Qed.

Local Lemma expose_repaired_application_type Γ f F s na sa sb A B :
  Σ ⨾ Γ ⊢ f : F ->
  Σ ⨾ Γ ⊢ F : tSort s ->
  Chain Σ Γ F (tProd na sa sb A B) ->
  ∥ ∑ name sD sC D C,
    R.head_exposure (Σ := Σ) Γ F (tProd name sD sC D C) ×
    product_view (trans_local Γ) (trans F) ↦ Some (trans (tProd name sD sC D C)) ×
    (Σ ⨾ Γ ⊢ f : tProd name sD sC D C) ×
    (Σ ⨾ Γ ⊢ tProd name sD sC D C : tSort (Sort.sort_of_product sD sC)) ∥.
Proof.
  intros typed_f typed_F chain_F.
  destruct (guarded_product_view _ _ _ _ _ _ _ _ typed_F chain_F)
    as [[viewed [name [D [C [source_view [computed [typed_view [converted reduced]]]]]]]]].
  destruct (template_trans_product_inv _ _ _ _ source_view)
    as [sd [sc [D' [C' [[core erased_D] erased_C]]]]].
  have typed_fun : Σ ⨾ Γ ⊢ f : tProd name sd sc D' C'.
  { rw -core. eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typed_view].
    exact (type_Conv _ _ _ _ _ _ typed_f typed_view converted). }
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typed_view) as [s0 typed_core].
  rw core in typed_core.
  destruct (inversion_tProd typed_core) as [domain codomain].
  have exposed : R.head_exposure (Σ := Σ) Γ F (tProd name sd sc D' C').
  { exists viewed. exact (reduced, core). }
  apply sq. exists name, sd, sc, D', C'. split; [exact exposed|].
  split.
  - cbn [trans]. now rw erased_D erased_C -source_view.
  - exact (typed_fun, type_Prod Σ Γ name D' C' sd sc domain codomain).
Qed.

Context (nfix : nat) (defs : mfixpoint) (fixed : nat) (class : bool)
  (Δ : P.subterm_context) (fixed_scope : fixed <= #|Δ|).

Lemma expose_guarded_application_type Γ f F s na sa sb A B :
  guarded_relative_values nfix defs fixed class Δ Γ ->
  P.check_annotated_body nfix defs fixed class Δ F [] = true ->
  Σ ⨾ Γ ⊢ f : F ->
  Σ ⨾ Γ ⊢ F : tSort s ->
  Chain Σ Γ F (tProd na sa sb A B) ->
  ∥ ∑ name sD sC D C,
    R.head_exposure (Σ := Σ) Γ F (tProd name sD sC D C) ×
    product_view (trans_local Γ) (trans F) ↦ Some (trans (tProd name sD sC D C)) ×
    (Σ ⨾ Γ ⊢ f : tProd name sD sC D C) ×
    (Σ ⨾ Γ ⊢ tProd name sD sC D C : tSort (Sort.sort_of_product sD sC)) ×
    P.check_annotated_body nfix defs fixed class Δ D [] = true ×
    P.check_annotated_body nfix defs fixed class (Δ ,, (vass name sD D, P.NotSubterm)) C [] = true ∥.
Proof.
  intros ctx_ok guard_F typed_f typed_F chain_F.
  destruct (guarded_product_view _ _ _ _ _ _ _ _ typed_F chain_F)
    as [[viewed [name [D [C [source_view [computed [typed_view [converted reduced]]]]]]]]].
  destruct (template_trans_product_inv _ _ _ _ source_view)
    as [sd [sc [D' [C' [[core erased_D] erased_C]]]]].
  have typed_fun : Σ ⨾ Γ ⊢ f : tProd name sd sc D' C'.
  { rw -core. eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typed_view].
    exact (type_Conv _ _ _ _ _ _ typed_f typed_view converted). }
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typed_view) as [s0 typed_core].
  rw core in typed_core.
  destruct (inversion_tProd typed_core) as [domain codomain].
  have exposed : R.head_exposure (Σ := Σ) Γ F (tProd name sd sc D' C').
  { exists viewed. exact (reduced, core). }
  have guarded_core : P.check_annotated_body nfix defs fixed class Δ (tProd name sd sc D' C') [] = true.
  { exact (@check_annotated_body_head_exposure cf gc pc pst gcc Σ wfΣ nfix defs fixed class Δ
      fixed_scope Γ ctx_ok _ _ [] exposed guard_F). }
  cbn [P.check_annotated_body] in guarded_core.
  move/andP: guarded_core => [domain_ok codomain_ok].
  apply sq. exists name, sd, sc, D', C'. split; [exact exposed|].
  split.
  - cbn [trans]. now rw erased_D erased_C -source_view.
  - exact (typed_fun, (type_Prod Σ Γ name D' C' sd sc domain codomain, (domain_ok, codomain_ok))).
Qed.
Context (valid_sort : sort -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (oracle : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Local Abbreviation application_derives :=
  (@R.annotation_derivation cf gc Σ declarations signature_backend backend
    valid_sort valid_instance oracle).

Lemma rebuild_guarded_application Γ raw_fun raw_arg f a F name sa sb A B pending :
  application_derives (ej_infer Γ raw_fun f F) ->
  application_derives (ej_check Γ raw_arg a A) ->
  R.head_exposure (Σ := Σ) Γ F (tProd name sa sb A B) ->
  product_view (trans_local Γ) (trans F) ↦ Some (trans (tProd name sa sb A B)) ->
  Σ ⨾ Γ ⊢ f : tProd name sa sb A B ->
  Σ ⨾ Γ ⊢ tProd name sa sb A B : tSort (Sort.sort_of_product sa sb) ->
  Σ ⨾ Γ ⊢ a : A ->
  P.check_annotated_body nfix defs fixed class Δ A [] = true ->
  P.check_annotated_body nfix defs fixed class (Δ ,, (vass name sa A, P.NotSubterm)) B [] = true ->
  P.check_annotated_body nfix defs fixed class Δ a [] = true ->
  UntypedSpineNormal.plain (strip_lifts f) ->
  check_application_head nfix defs fixed class Δ f ((a, sb) :: pending) = true ->
  head_can_take_pending (Σ := Σ) Γ (tApp name sa sb A B f a) pending ->
  ∑ chosen,
    application_derives (ej_infer Γ (Ast.mkApps raw_fun [raw_arg]) chosen (subst0 [a] B)) ×
    (Σ ⨾ Γ ⊢ chosen : subst0 [a] B) ×
    (trans chosen = trans (tApp name sa sb A B f a)) ×
    UntypedSpineNormal.plain (strip_lifts chosen) ×
    check_application_head nfix defs fixed class Δ chosen pending = true ×
    P.check_annotated_body nfix defs fixed class Δ (subst0 [a] B) [] = true.
Proof.
  intros traced_f traced_a exposed computed typed_f typed_prod typed_a
    domain_ok codomain_ok arg_ok plain_f head_ok pending_type.
  destruct (inversion_tProd typed_prod) as [domain codomain].
  have typed_app := type_App Σ Γ f name A B sa sb a domain codomain typed_f typed_a.
  have traced_app : application_derives (ej_infer Γ (Ast.mkApps raw_fun [raw_arg])
      (tApp name sa sb A B f a) (subst0 [a] B)).
  { exact (@R.application cf gc Σ declarations signature_backend backend valid_sort valid_instance oracle
      Γ raw_fun raw_arg f a F name sa sb A B traced_f traced_a computed exposed). }
  have initial_check :
      check_application_head nfix defs fixed class Δ (tApp name sa sb A B f a) pending = true.
  { cbn [check_application_head]. unfold checked_head_component.
    now rw domain_ok codomain_ok arg_ok head_ok. }
  destruct (@R.application_head_lift_steps cf gc pc pst Σ wfΣ gcc hInj hNorm
    f plain_f Γ name sa sb A B a _ typed_app) as [moved [steps plain_moved]].
  destruct (@R.reconstruct_application_lift_steps cf gc pc pst Σ
    declarations signature_backend backend valid_sort valid_instance oracle wfΣ gcc hInj hNorm
    Γ _ _ _ _ steps traced_app typed_app) as [[moved_trace moved_typed] moved_erase].
  have moved_ok := @check_application_head_lift_steps nfix defs fixed class Δ pc pst cf gc gcc Σ wfΣ
    hNorm hInj hComparison Γ _ _ steps fixed_scope _ pending typed_app pending_type initial_check.
  have type_ok := check_annotated_body_subst_local nfix defs fixed class B Δ
    (vass name sa A) a fixed_scope arg_ok [] [] [] eq_refl codomain_ok.
  exists moved. exact (moved_trace, (moved_typed, (moved_erase, (plain_moved, (moved_ok, type_ok))))).
Qed.
End GuardedApplication.

Section FixedArgument.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (wfΣ : wf Σ) {gcc : GuardCheckerCorrect}.

Local Abbreviation trace := (@R.annotation_derivation cf gc Σ declarations signature_backend backend
  valid_sort valid_instance guard).

(** Retype a relative variable at the instantiated argument domain once the
    two domains are linked by conversion and explicit code-lift coherence. *)
Lemma fixed_argument_check Γ n d A :
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  Chain Σ Γ (lift0 (S n) d.(decl_type)) A ->
  trace (ej_check Γ (Ast.tRel n) (tRel n) A).
Proof.
  intros local selected domain.
  eapply R.checking.
  - eapply R.relative. exact selected.
  - left. reflexivity.
  - exact (chain_retype wfΣ domain (type_Rel Σ Γ n d local selected)).
Qed.

Context
  (conversion : direct_conversion_contract Σ declarations backend).

(** Successful conversion of the actual argument domains works with
    any binder names. No syntactic equality of the PCUIC annotations is
    needed. The domain of the application must already be instantiated. *)
Lemma fixed_argument_check_by_conversion Γ n d A sA :
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  Σ ⨾ Γ ⊢ A : tSort sA ->
  infer_template_backend_types_conversion declarations (template_universes Σ)
    (trans_local Γ) (trans (lift0 (S n) d.(decl_type))) (trans A) ↦ Some true ->
  ∥ trace (ej_check Γ (Ast.tRel n) (tRel n) A) ∥.
Proof.
  intros local selected sorted compared.
  have [sB sorted_B] := annotated_typing_boundary (wfΣ := wfΣ)
    (type_Rel Σ Γ n d local selected).
  destruct (direct_model_types_total Γ _ A sB sA sorted_B sorted)
    as [answer [computed sound]].
  have same := direct_hasdef_unique _ _ _ compared computed.
  injection same as <-.
  destruct (proj1 sound eq_refl) as [chain].
  apply sq. exact (fixed_argument_check Γ n d A local selected chain).
Qed.

Lemma fixed_argument_check_same_erasure Γ n d A sA :
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  Σ ⨾ Γ ⊢ A : tSort sA ->
  trans (lift0 (S n) d.(decl_type)) = trans A ->
  ∥ trace (ej_check Γ (Ast.tRel n) (tRel n) A) ∥.
Proof.
  intros local selected sorted same.
  have [sB sorted_B] := annotated_typing_boundary (wfΣ := wfΣ)
    (type_Rel Σ Γ n d local selected).
  have computed : direct_backend_cumul declarations (template_universes Σ)
      (trans_local Γ) (trans (lift0 (S n) d.(decl_type))) (trans A) ↦ Some (Some cumul_conv).
  { unfold direct_backend_cumul. rw same (eqb_template_term_physical _ _ eq_refl).
    apply hasdef_ret. }
  destruct (direct_model_conv_sound Γ _ A sB sA cumul_conv sorted_B sorted computed)
    as [sound _].
  destruct (sound eq_refl) as [chain].
  apply sq. exact (fixed_argument_check Γ n d A local selected chain).
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** If a cast on the relative variable checks by raising to [C], and the
    application checks by raising from [C] back to a type chain-related to
    the declaration, both checks can use the variable literally. *)
Lemma fixed_argument_cast_check Γ n d kind rawC C sC A :
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  trace (ej_sort Γ rawC C sC) ->
  Σ ⨾ Γ ⊢ C : tSort sC ->
  Raise Σ Γ (lift0 (S n) d.(decl_type)) C ->
  Raise Σ Γ C A ->
  Chain Σ Γ (lift0 (S n) d.(decl_type)) A ->
  trace (ej_check Γ (Ast.tCast (Ast.tRel n) kind rawC) (tRel n) A).
Proof.
  intros local selected cast sorted into_cast out_of_cast endpoints.
  have relative := type_Rel Σ Γ n d local selected.
  have [sB sorted_B] := annotated_typing_boundary (wfΣ := wfΣ) relative.
  have into_decl := raise_chain_right _ out_of_cast (chain_sym endpoints).
  have chain_to_cast := raise_antisym (pst := pst) (gcc := gcc) wfΣ hNorm hInj hComparison
    sorted_B sorted into_cast into_decl.
  have cast_checked := fixed_argument_check Γ n d C local selected chain_to_cast.
  have cast_inferred : trace (ej_infer Γ (Ast.tCast (Ast.tRel n) kind rawC) (tRel n) C).
  { eapply R.cast; [exact cast|exact cast_checked]. }
  have typed := chain_retype (positivity_stable := pst) (gcc := gcc) wfΣ endpoints relative.
  eapply R.checking; [exact cast_inferred|left; reflexivity|exact typed].
Qed.

(** A fixed argument can be wrapped in any number of Template casts. At
    each check the type of the literal raises to the inferred type. Once
    the final domain agrees with the literal's type, interpolation gives
    agreement at every intermediate cast target. Keep the original raw
    syntax and the original sorting derivations for all those targets. *)
Local Definition fixed_literal_goal (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t T =>
      forall n D, annotation_skeleton t = tRel n -> Σ ⨾ Γ ⊢ tRel n : D ->
      (Σ ⨾ Γ ⊢ t : T) × Raise Σ Γ D T ×
      (Chain Σ Γ D T -> (t = tRel n) × trace (ej_infer Γ raw (tRel n) T))
  | ej_check Γ raw t A =>
      forall n D, annotation_skeleton t = tRel n -> Σ ⨾ Γ ⊢ tRel n : D ->
      (Σ ⨾ Γ ⊢ t : A) × Raise Σ Γ D A ×
      (Chain Σ Γ D A -> (t = tRel n) × trace (ej_check Γ raw (tRel n) D))
  | _ => unit
  end.

Local Lemma fixed_literal_trace j : trace j -> fixed_literal_goal j.
Proof.
  intros derivation. induction derivation; cbn [fixed_literal_goal] in *; try exact tt;
    intros index domain visible literal; try discriminate visible.
  - have closed_t : closedn 0 t.
    { destruct s as [eta|saturated].
      - exact (global_eta_closed wfΣ _ _ _ eta).
      - exact (global_trace_arguments_closed _ _ _ saturated). }
    apply closedn_annotation_skeleton in closed_t. rw visible in closed_t.
    destruct index; discriminate.
  - inversion d; subst; discriminate.
  - injection visible as <-.
    have typed := type_Rel Σ Γ n d (typing_wf_local literal) e.
    split; [exact typed|]. split.
    + apply raise_chain. exact (typing_unique wfΣ _ _ _ _ literal typed).
    + intro aligned. split; [reflexivity|now eapply R.relative].
  - destruct (IHderivation2 index domain visible literal) as [typed [raised replay]].
    split; [exact typed|]. split; [exact raised|]. intro aligned.
    destruct (replay aligned) as [same _]. split; [exact same|].
    eapply R.cast; [exact derivation1|].
    have at_cast := chain_retype (positivity_stable := pst) (gcc := gcc) wfΣ aligned literal.
    exact ((IHderivation2 index A visible at_cast).2.2 (chain_nil Σ Γ A)).2.
  - have same := application_lift_step_skeleton _ _ a.
    cbn [annotation_skeleton] in visible. rw -same in visible.
    destruct (IHderivation index domain visible literal) as [_ [raised replay]].
    split; [exact (conv_typing wfΣ _ _ _ _ c).2|]. split; [exact raised|].
    intro aligned. destruct (replay aligned) as [impossible _]. discriminate.
  - have same := application_lift_step_skeleton _ _ a.
    cbn [annotation_skeleton] in visible. rw -same in visible.
    destruct (IHderivation index domain visible literal) as [_ [raised replay]].
    split; [exact (conv_typing wfΣ _ _ _ _ c).2|]. split; [exact raised|].
    intro aligned. destruct (replay aligned) as [impossible _]. discriminate.
  - inversion d; subst; discriminate.
  - split; [assumption|].
    destruct s as [->|[factor [[_ strict] ->]]].
    + destruct (IHderivation index domain visible literal) as [typed [raised replay]].
      have same := typing_unique wfΣ _ _ _ _ typed t0.
      split; [exact (raise_chain_right Σ raised same)|]. intro aligned.
      destruct (replay (chain_trans aligned (chain_sym same))) as [eq reconstructed].
      split; [exact eq|]. eapply R.checking; [exact reconstructed|now left|exact literal].
    + destruct factor as [cache [from [into [cache_sort facts]]]].
      destruct facts as [cumulative [conclusion [valid [leq [typed_cache [typed_up [before after]]]]]]].
      cbn [projT1 projT2] in visible.
      have shape : annotation_skeleton t = tRel index by destruct cache; exact visible.
      destruct (IHderivation index domain shape literal) as [typed [raised replay]].
      have [sD sorted_D] := annotated_typing_boundary (wfΣ := wfΣ) literal.
      have [sT sorted_T] := annotated_typing_boundary (wfΣ := wfΣ) typed.
      have lift X sx (sorted : Σ ⨾ Γ ⊢ X : tSort sx) (step : Raise Σ Γ X T) : Raise Σ Γ X A.
      { eapply (raise_chain_right Σ); [|exact after].
        exact (PCUICRaiseLift.raise_arity_up (pst := pst) (gcc := gcc) wfΣ hNorm hInj
          cache Γ X from into sx cache_sort sorted typed_cache conclusion valid cumulative leq
          (raise_chain_right Σ step before)). }
      split; [exact (lift domain sD sorted_D raised)|]. intro aligned.
      have through := interpolate_chain (pst := pst) (gcc := gcc) wfΣ hNorm hInj hComparison
        sorted_D sorted_T raised (lift T sT sorted_T (raise_refl Σ Γ T)) aligned.
      exfalso. apply strict. exact (chain_trans (chain_sym through) aligned).
  - destruct co; discriminate.
Qed.

Lemma fixed_argument_literal_check Γ raw t A n D :
  trace (ej_check Γ raw t A) ->
  annotation_skeleton t = tRel n ->
  Chain Σ Γ A D ->
  Σ ⨾ Γ ⊢ tRel n : D ->
  trace (ej_check Γ raw (tRel n) D).
Proof.
  intros checked visible aligned literal.
  exact ((fixed_literal_trace _ checked n D visible literal).2.2 (chain_sym aligned)).2.
Qed.

(** Even when the source has casts, re-annotation of a variable whose
    type converts to the final domain keeps the original term literal. *)
Local Lemma checked_literal_from_skeleton Γ raw t A n :
  trace (ej_check Γ raw t A) ->
  annotation_skeleton t = tRel n ->
  Σ ⨾ Γ ⊢ tRel n : A ->
  t = tRel n.
Proof.
  intros checked skeletal typed.
  exact ((fixed_literal_trace _ checked n A skeletal typed).2.2 (chain_nil Σ Γ A)).1.
Qed.

(** A typed exact Template erasure identifies the dropped PCUIC
    annotations, including the cached match contexts. *)
Lemma fixed_argument_domain_chain_from_erasure
    (hHeads : DeclarativeNeutralInjectivity Σ) Γ X A sX sA :
  Σ ⨾ Γ ⊢ X : tSort sX ->
  Σ ⨾ Γ ⊢ A : tSort sA ->
  trans X = trans A ->
  Chain Σ Γ X A.
Proof.
  intros sorted_X sorted_A same.
  have erased := TemplateConversionErasureCoherence.template_erasure_agreement
    (pst := pst) (gcc := gcc) wfΣ hInj hNorm X A Γ Γ _ _ same sorted_X sorted_A.
  exact (TemplateConversionTwoContextsShortcuts.erased_type_chain
    (pst := pst) (gcc := gcc) wfΣ hInj hHeads hNorm hComparison erased sorted_X sorted_A).
Qed.
End FixedArgument.

Section FixedAlignment.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (wfΣ : wf Σ) {gcc : GuardCheckerCorrect}
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Local Abbreviation alignment_trace := (@R.annotation_derivation cf gc Σ declarations signature_backend backend
  valid_sort valid_instance guard).

(** The declared type of a recursive variable and a checked view of the
    type of that same variable start the application walk. *)
Lemma fixed_application_initial_raise Γ head signature cached_product :
  Σ ⨾ Γ ⊢ head : signature ->
  Σ ⨾ Γ ⊢ head : cached_product ->
  Raise Σ Γ signature cached_product.
Proof.
  intros declared exposed.
  apply raise_chain. exact (typing_unique wfΣ _ _ _ _ declared exposed).
Qed.

(** The body check aligns a leading lambda domain with the corresponding
    domain of its signature. Weaken that comparison to the exact context
    where the fixed variable is used. *)
Lemma fixed_lambda_domain_chain Γ binders binder sD sB D B signature_name sA sC A C sP sQ :
  Σ ⨾ Γ ⊢ tProd binder sD sB D B : tSort sP ->
  Σ ⨾ Γ ⊢ tProd signature_name sA sC A C : tSort sQ ->
  Raise Σ Γ (tProd binder sD sB D B) (tProd signature_name sA sC A C) ->
  wf_local Σ ((Γ ,, vass binder sD D) ,,, binders) ->
  Chain Σ ((Γ ,, vass binder sD D) ,,, binders)
    (lift0 (S #|binders|) D) (lift0 (S #|binders|) A).
Proof.
  intros body_type signature_type raised local.
  destruct (raise_prod_inv (positivity_stable := pst) (gcc := gcc) wfΣ hNorm hInj
    body_type signature_type raised) as [domain _].
  assert (lifted_local : wf_local Σ (Γ ,,, (binders ++ [vass binder sD D]))).
  { unfold app_context, snoc in *. now rw -app_assoc. }
  have weakened := chain_weakening_0 (positivity_stable := pst) (gcc := gcc)
    wfΣ lifted_local (chain_sym domain).
  unfold app_context, snoc in weakened.
  rw -app_assoc length_app Nat.add_1_r in weakened.
  exact weakened.
Qed.

(** Choosing the literal variable makes both substituted codomains use
    the same argument. The resulting raise feeds the next application.

    [variable_domain] links the binder to the current callee signature
    domain. For a mutual call, this includes the comparison between
    the caller and callee fixed signature domains. *)
Lemma fixed_recursive_application_step Γ n d
    signature_name sD sB D B application_name sA sC A C sP sQ :
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  Chain Σ Γ (lift0 (S n) d.(decl_type)) D ->
  Σ ⨾ Γ ⊢ tProd signature_name sD sB D B : tSort sP ->
  Σ ⨾ Γ ⊢ tProd application_name sA sC A C : tSort sQ ->
  Raise Σ Γ (tProd signature_name sD sB D B) (tProd application_name sA sC A C) ->
  alignment_trace (ej_check Γ (Ast.tRel n) (tRel n) A) *
  (Σ ⨾ Γ ⊢ tRel n : A) *
  Raise Σ Γ (subst0 [tRel n] B) (subst0 [tRel n] C).
Proof.
  intros local selected variable_domain signature_type application_type raised.
  destruct (raise_prod_inv (positivity_stable := pst) (gcc := gcc) wfΣ hNorm hInj
    signature_type application_type raised) as [domain codomain].
  have at_domain := chain_trans variable_domain (chain_sym domain).
  have typed := chain_retype (positivity_stable := pst) (gcc := gcc) wfΣ at_domain
    (type_Rel Σ Γ n d local selected).
  split; [split|].
  - exact (fixed_argument_check valid_sort valid_instance guard wfΣ Γ n d A local selected at_domain).
  - exact typed.
  - exact (codomain (tRel n) typed).
Qed.

End FixedAlignment.

Module NameAlignment := TemplateFixElimGuardCorrect.TemplateFixElimGuardNameAlignment.
Module ElimGuardCompleteness := TemplateFixElimGuardCorrect.Completeness.

Section NamelessAlignment.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma align_premguard_fix defs i :
  tFixProp (NameAlignment.align_conversion (Σ := Σ)) (NameAlignment.align_conversion (Σ := Σ)) defs ->
  NameAlignment.align_conversion (Σ := Σ) (tFix defs i).
Proof.
  intros components Γ T typed. cbn [NameAlignment.align_binder_names].
  have same := NameAlignment.align_binder_names_upto_names (tFix defs i).
  eapply rebuild_fix_names; [exact wfΣ|exact same| |constructor| |exact typed].
  - now rw (wf_fixpoint_names (cf := cf) Σ.1 _ _ i same).
  - exact (NameAlignment.align_fix_components defs components).
Qed.

Local Lemma align_premguard_cofix defs i :
  NameAlignment.align_conversion (Σ := Σ) (tCoFix defs i).
Proof.
  intros Γ T typed.
  destruct (inversion_tCoFix (wfΣ := wfΣ) typed) as [_ [_ [impossible _]]].
  contradiction.
Qed.

Local Lemma align_premguard_names_typed t Γ T :
  Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ NameAlignment.align_binder_names t : T.
Proof.
  intro typed.
  have same := NameAlignment.align_binder_names_conversion (pst := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ
    (NameAlignment.align_case_conversion (pst := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ) align_premguard_fix
    (fun defs i _ => align_premguard_cofix defs i) t Γ T typed.
  exact (conv_typing wfΣ _ _ _ _ same).2.
Qed.

(** The actual equality used by PremGuard implies a typed chain between
    domains sorted in the same context. Anonymizing visible binders
    preserves the typed caches of each representative. *)
Lemma fixed_domain_chain_from_nameless_shape
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) Γ A B sA sB :
  Σ ⨾ Γ ⊢ A : tSort sA ->
  Σ ⨾ Γ ⊢ B : tSort sB ->
  nl (annotation_skeleton A) = nl (annotation_skeleton B) ->
  Chain Σ Γ A B.
Proof.
  intros left right shape.
  eapply (NameAlignment.copied_type_chain_aligned (pst := pst) wfΣ hInj hNorm hComparison);
    [exact left|exact right|].
  exists (NameAlignment.align_binder_names A), (NameAlignment.align_binder_names B).
  repeat split.
  - apply NameAlignment.align_binder_names_upto_names.
  - apply NameAlignment.align_binder_names_upto_names.
  - apply (f_equal trans) in shape.
    rw !ElimGuardCompleteness.trans_nl !ElimGuardCompleteness.trans_annotation_skeleton in shape.
    now rw !NameAlignment.trans_align_binder_names.
  - now apply align_premguard_names_typed.
  - now apply align_premguard_names_typed.
Qed.
End NamelessAlignment.

(** The same literal preceding arguments preserve the shape comparison
    between the fixed domains of two mutually recursive signatures. *)
Lemma fixed_domain_shape_after_instantiation A B arguments k :
  P.prefix_term A = P.prefix_term B ->
  P.prefix_term (subst arguments k A) = P.prefix_term (subst arguments k B).
Proof.
  intro shape.
  now rw !subst_inst_aux !PCUICFixPremGuardLemmas.Prefix.prefix_term_inst shape.
Qed.

Section FixedSignatureDomains.
Import RecursionSyntax.

Local Lemma strip_prods_length n t Δ B :
  strip_prods n t = Some (Δ, B) -> #|Δ| = n.
Proof.
  induction n in t, Δ, B |- *; cbn [strip_prods].
  - now intros [= <- <-].
  - destruct (strip_up t); try discriminate.
    lazymatch goal with
    | |- context [strip_prods n ?codomain] =>
      destruct (strip_prods n codomain) as [[Γ residual]|] eqn:prefix
    end; cbn [obind]; try discriminate.
    intros [= <- <-]. rw length_app (IHn _ _ _ prefix). cbn. lia.
Qed.

(** The fixed prefix is the outer end of the product context. *)
Local Lemma strip_prods_outer varying fixed t Δ B :
  strip_prods (varying + fixed) t = Some (Δ, B) ->
  { residual : term & strip_prods fixed t = Some (skipn varying Δ, residual) }.
Proof.
  induction fixed in t, Δ, B |- *.
  - rw Nat.add_0_r. intros full.
    have count := strip_prods_length _ _ _ _ full.
    exists t. cbn [strip_prods]. now rw -count skipn_all.
  - rw Nat.add_succ_r. cbn [strip_prods].
    destruct (strip_up t); try discriminate.
    lazymatch goal with
    | |- context [strip_prods (varying + fixed) ?codomain] =>
      destruct (strip_prods (varying + fixed) codomain) as [[Γ residual]|] eqn:prefix
    end; cbn [obind]; try discriminate.
    intros [= <- <-].
    destruct (IHfixed _ _ _ prefix) as [outer outer_read].
    exists outer. rw outer_read. cbn [obind]. f_equal. f_equal.
    rw skipn_app (strip_prods_length _ _ _ _ prefix).
    now replace (varying - (varying + fixed)) with 0 by lia.
Qed.

Section TypedFixedPrefix.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Context {Σ : global_env_ext} (wfΣ : wf Σ)
  (injectivity : DeepTypeCtorInjStatement Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ).

(** Recover the original domain codes from the guard's product contexts.
    A typed signature code cannot be an arity lift. *)
Lemma typed_strip_signature Γ t s count Δ tail :
  Σ ⨾ Γ ⊢ t : tSort s ->
  strip_prods count (P.prefix_term t) = Some (Δ, tail) ->
  { original : context & { residual : term &
      ((strip_prods count t = Some (original, residual)) *
       (map decl_type Δ = map (fun d => P.prefix_term d.(decl_type)) original) *
       (tail = P.prefix_term residual))%type } }.
Proof.
  induction count in Γ, t, s, Δ, tail |- *.
  - cbn [strip_prods]. intros typed [= <- <-].
    exists [], t. repeat split.
  - induction t in Γ, s, Δ, tail |- *; intros typed peeled;
      cbn [P.prefix_term annotation_skeleton nl strip_prods strip_up] in peeled;
      try discriminate.
    + destruct (inversion_tUp typed) as [inner _].
      destruct (IHt _ _ _ _ inner peeled) as [original [residual [[read domains] same]]].
      exists original, residual. repeat split; try assumption.
    + destruct (inversion_tProd typed) as [_ codomain].
      fold (P.prefix_term t2) in peeled.
      destruct (strip_prods count (P.prefix_term t2)) as [[inner returned]|] eqn:prefix;
        [|discriminate peeled].
      cbn [obind] in peeled. injection peeled as <- <-.
      destruct (IHcount _ _ _ _ _ codomain prefix)
        as [original [residual [[read domains] same]]].
      exists (original ++ [vass na sA t1]), residual.
      split; [split|exact same].
      * cbn [strip_prods strip_up]. now rw read.
      * rw !map_app domains /=. reflexivity.
    + exfalso. exact (upA_not_type wfΣ normalization injectivity typed).
Qed.

(** Reading one checked member produces the original outer product prefix,
    together with the domain shapes that are compared across the block. *)
Lemma checked_member_fixed_domains Γ d component mib kn ind u prefix :
  Σ ⨾ Γ ⊢ d.(dtype) : tSort d.(dsort) ->
  P.read_prefix mib component kn (map_def annotation_skeleton id d) = Some (ind, u, prefix) ->
  { fixed : context & { residual : term &
      ((strip_prods prefix.(P.prefix_nfixed) d.(dtype) = Some (fixed, residual)) *
       (map decl_type prefix.(P.prefix_fixed) =
        map (fun decl => P.prefix_term decl.(decl_type)) fixed))%type } }.
Proof.
  intros typed recovered.
  unfold P.read_prefix, P.structural_view, P.structural_type_view in recovered.
  cbn [map_def map_def_su dtype rarg] in recovered.
  fold (P.prefix_term d.(dtype)) in recovered.
  destruct (strip_prods d.(rarg) (P.prefix_term d.(dtype)))
    as [[tele tail]|] eqn:tele_read; [|discriminate].
  destruct tail; try discriminate.
  destruct (P.view_appplied_tInd tail1) as [[[found actual] args]|] eqn:view;
    [|discriminate].
  cbn in recovered.
  set (nuniform := Uniform.count_uniform_parameters kn (guard_block_skeleton mib)) in recovered.
  set (varying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices)) in recovered.
  unfold P.read_prefix_data in recovered. fold varying in recovered.
  match type of recovered with
  | context [if ?passed then _ else _] =>
      destruct passed eqn:checks; [|discriminate]
  end.
  injection recovered as _ _ <-.
  move/andP: checks => [/andP [/andP [shape_bound _] _] _].
  move/Nat.leb_le in shape_bound.
  change (varying <= d.(rarg)) in shape_bound.
  destruct (typed_strip_signature _ _ _ _ _ _ typed tele_read)
    as [original [residual [[read domains] same]]].
  assert (count : varying + (d.(rarg) - varying) = d.(rarg)) by lia.
  destruct (strip_prods_outer varying (d.(rarg)-varying) d.(dtype) original residual
    ltac:(now rw count)) as [outer outer_read].
  exists (skipn varying original), outer. split; [exact outer_read|].
  fold nuniform varying.
  cbn [P.prefix_fixed].
  rw map_map.
  change (map (fun d => P.prefix_term d.(decl_type)) (skipn varying tele) =
    map (fun d => P.prefix_term d.(decl_type)) (skipn varying original)).
  rw !map_skipn. f_equal.
  transitivity (map P.prefix_term (map decl_type tele)); [now rw map_map|].
  rw domains map_map. apply map_ext. intro decl.
  apply PCUICFixPremGuardLemmas.Prefix.prefix_term_idempotent.
Qed.

(** Members checked against the same recovered fixed prefix have pairwise
    identical domain shapes in their original product telescopes. *)
Lemma checked_members_fixed_domains Γ d e mib caller_component callee_component kn u prefix i j :
  Σ ⨾ Γ ⊢ d.(dtype) : tSort d.(dsort) ->
  Σ ⨾ Γ ⊢ e.(dtype) : tSort e.(dsort) ->
  P.check_fixpoint_prefix mib caller_component kn u prefix i (map_def annotation_skeleton id d) = true ->
  P.check_fixpoint_prefix mib callee_component kn u prefix j (map_def annotation_skeleton id e) = true ->
  { caller : context & { callee : context & { caller_result : term & { callee_result : term &
      ((strip_prods prefix.(P.prefix_nfixed) d.(dtype) = Some (caller, caller_result)) *
       (strip_prods prefix.(P.prefix_nfixed) e.(dtype) = Some (callee, callee_result)) *
       (map (fun decl => P.prefix_term decl.(decl_type)) caller =
        map (fun decl => P.prefix_term decl.(decl_type)) callee))%type }}}}.
Proof.
  intros caller_type callee_type caller_check callee_check.
  unfold P.check_fixpoint_prefix in caller_check, callee_check.
  destruct (P.read_prefix mib caller_component kn (map_def annotation_skeleton id d))
    as [[[caller_ind caller_u] caller_prefix]|] eqn:caller_read; [|discriminate].
  destruct (P.read_prefix mib callee_component kn (map_def annotation_skeleton id e))
    as [[[callee_ind callee_u] callee_prefix]|] eqn:callee_read; [|discriminate].
  move/andP: caller_check => [/andP [/andP [_ caller_count] caller_fixed] _].
  move/andP: callee_check => [/andP [/andP [_ callee_count] callee_fixed] _].
  apply eqb_eq in caller_count, caller_fixed, callee_count, callee_fixed.
  destruct (checked_member_fixed_domains _ _ _ _ _ _ _ _ caller_type caller_read)
    as [caller [caller_result [caller_domains caller_shape]]].
  destruct (checked_member_fixed_domains _ _ _ _ _ _ _ _ callee_type callee_read)
    as [callee [callee_result [callee_domains callee_shape]]].
  exists caller, callee, caller_result, callee_result.
  repeat split.
  - now rw -caller_count.
  - now rw -callee_count.
  - now rw -caller_shape -callee_shape caller_fixed callee_fixed.
Qed.
(** Both contexts are innermost first. Compare each domain in the
    context of the preceding, outer body binders. *)
Inductive aligned_fixed_domains (Γ : context) : context -> context -> Type :=
| aligned_fixed_empty : aligned_fixed_domains Γ [] []
| aligned_fixed_outer na s A na' s' A' body_inner signature_inner :
    Chain Σ Γ A A' ->
    aligned_fixed_domains (Γ ,, vass na s A) body_inner signature_inner ->
    aligned_fixed_domains Γ
      (body_inner ++ [vass na s A]) (signature_inner ++ [vass na' s' A']).

(** The body check gives one domain chain per fixed binder. The dependent
    codomain comparison is transported to the body's actual context. *)
Lemma typed_body_fixed_domains Γ body_type declared_type body_sort declared_sort count body_fixed
    signature_fixed body_result signature_result :
  Σ ⨾ Γ ⊢ body_type : tSort body_sort ->
  Σ ⨾ Γ ⊢ declared_type : tSort declared_sort ->
  Raise Σ Γ body_type declared_type ->
  strip_prods count body_type = Some (body_fixed, body_result) ->
  strip_prods count declared_type = Some (signature_fixed, signature_result) ->
  aligned_fixed_domains Γ body_fixed signature_fixed.
Proof.
  induction count in Γ, body_type, declared_type, body_sort, declared_sort, body_fixed,
    signature_fixed, body_result, signature_result |- *.
  - intros body_typed declared_typed raised [= <- _] [= <- _]. constructor.
  - intros body_typed declared_typed raised body_read signature_read.
    destruct (strip_up_chain body_typed) as [s [body_core_typed body_chain]].
    destruct (strip_up_chain declared_typed) as [s' [declared_core_typed declared_chain]].
    cbn [strip_prods] in body_read, signature_read.
    destruct (strip_up body_type) eqn:body_core; try discriminate body_read.
    destruct (strip_up declared_type) eqn:declared_core; try discriminate signature_read.
    match type of body_core with
    | _ = tProd ?bn ?bd _ _ ?cod => rename bn into body_name; rename bd into body_domain_sort; rename cod into body_cod
    end.
    match type of declared_core with
    | _ = tProd ?sn ?sd _ _ ?cod => rename sn into signature_name; rename sd into signature_sort; rename cod into signature_cod
    end.
    destruct (strip_prods count body_cod) as [[inner_body next_body]|] eqn:body_inner;
      [|discriminate body_read].
    destruct (strip_prods count signature_cod) as [[inner_signature next_signature]|] eqn:signature_inner;
      [|discriminate signature_read].
    cbn [obind] in body_read, signature_read.
    injection body_read as <- <-. injection signature_read as <- <-.
    have core_raise := raise_chain_right Σ
      (raise_chain_left Σ (chain_sym body_chain) raised) declared_chain.
    have body_codomain := (inversion_tProd body_core_typed).2.
    have signature_codomain := (inversion_tProd declared_core_typed).2.
    have body_local := typing_wf_local body_codomain.
    destruct (raise_prod_codomain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ normalization injectivity
      body_core_typed declared_core_typed body_local core_raise) as [domain residual].
    constructor; [exact (chain_sym domain)|].
    have transport := normal_ctx_transport_vass_chain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ (na' := signature_name) (s' := signature_sort)
      body_local (chain_sym domain).
    have moved := (fst (snd transport)) [] _ _ signature_codomain.
    exact (IHcount _ _ _ _ _ _ _ _ _ body_codomain moved residual body_inner signature_inner).
Qed.
Lemma typed_fixed_context Γ T s count fixed R :
  Σ ⨾ Γ ⊢ T : tSort s ->
  strip_prods count T = Some (fixed, R) ->
  wf_local Σ (Γ ,,, fixed) * Forall (fun d => d.(decl_body) = None) fixed.
Proof.
  induction count in Γ, T, s, fixed, R |- *.
  - intros typed [= <- _]. split; [exact (typing_wf_local typed)|constructor].
  - intros typed peeled. cbn [strip_prods] in peeled.
    destruct (strip_up_chain typed) as [s' [core _]].
    destruct (strip_up T) eqn:shape; try discriminate peeled.
    lazymatch goal with
    | H : context [strip_prods count ?cod] |- _ =>
        destruct (strip_prods count cod) as [[inner returned]|] eqn:read
    end; cbn [obind] in peeled; try discriminate peeled.
    injection peeled as <- <-.
    have code := (inversion_tProd core).2.
    destruct (IHcount _ _ _ _ _ code read) as [local assumptions].
    split.
    + unfold app_context, snoc in *. now rw -app_assoc.
    + clear read local. induction assumptions; cbn.
      * repeat constructor.
      * constructor; assumption.
Qed.

(** Replace the caller signature telescope by the callee telescope using
    PremGuard's exact nameless comparison. At each step transport both
    remaining signature contexts across the actual body binder. *)
Lemma aligned_fixed_domains_callee
    (comparison : DeclarativeComparisonInjectivity Σ) Γ body caller callee :
    aligned_fixed_domains Γ body caller ->
    map (fun d => P.prefix_term d.(decl_type)) caller =
      map (fun d => P.prefix_term d.(decl_type)) callee ->
    Forall (fun d => d.(decl_body) = None) callee ->
    wf_local Σ (Γ ,,, body) ->
    wf_local Σ (Γ ,,, caller) ->
    wf_local Σ (Γ ,,, callee) ->
    aligned_fixed_domains Γ body callee.
Proof.
  intros aligned. revert callee.
  induction aligned as [Γ|Γ na s A na' s' A' body_inner caller_inner domain aligned ih];
    intros callee shape assumptions body_local caller_local callee_local.
  - destruct callee; [constructor|discriminate].
  - destruct callee as [|[callee_name callee_value callee_type callee_sort] callee_inner]
      using MRList.rev_ind.
    { rw map_app in shape. apply app_eq_nil in shape as [_ impossible]. discriminate. }
    apply Forall_app in assumptions as [inner_assumptions last_assumption].
    have assumption := Forall_inv last_assumption.
    cbn in assumption. subst callee_value.
    rw !map_app in shape. apply app_inj_tail in shape as [inner_shape outer_shape].
    change (P.prefix_term A' = P.prefix_term callee_type) in outer_shape.
    have local_body : wf_local Σ ((Γ ,, vass na s A) ,,, body_inner).
    { change (wf_local Σ (body_inner ++ ([vass na s A] ++ Γ))). now rw app_assoc. }
    have local_caller : wf_local Σ ((Γ ,, vass na' s' A') ,,, caller_inner).
    { change (wf_local Σ (caller_inner ++ ([vass na' s' A'] ++ Γ))). now rw app_assoc. }
    have local_callee : wf_local Σ ((Γ ,, vass callee_name callee_sort callee_type) ,,, callee_inner).
    { change (wf_local Σ (callee_inner ++ ([vass callee_name callee_sort callee_type] ++ Γ))).
      now rw app_assoc. }
    have body_outer := (All_local_env_app_inv local_body).1.
    have caller_outer := (All_local_env_app_inv local_caller).1.
    have callee_outer := (All_local_env_app_inv local_callee).1.
    have caller_sorted := unlift_TypUniv (All_local_env_tip caller_outer).2.
    have callee_sorted := unlift_TypUniv (All_local_env_tip callee_outer).2.
    have between := fixed_domain_chain_from_nameless_shape (pst := pst) wfΣ injectivity normalization
      comparison _ _ _ _ _ caller_sorted callee_sorted outer_shape.
    have to_callee := chain_trans domain between.
    constructor; [exact to_callee|].
    have caller_transport := normal_ctx_transport_vass_chain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ
      (na' := na') (s' := s') body_outer domain.
    have callee_transport := normal_ctx_transport_vass_chain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ
      (na' := callee_name) (s' := callee_sort) body_outer to_callee.
    apply ih; [exact inner_shape|exact inner_assumptions|exact local_body| |].
    + exact (caller_transport.1 _ local_caller).
    + exact (callee_transport.1 _ local_callee).
Qed.
Lemma aligned_fixed_domains_length Γ body callee :
  aligned_fixed_domains Γ body callee -> #|body| = #|callee|.
Proof. induction 1 as [Γ|Γ na s A na' s' A' body callee domain aligned ih]; [reflexivity|now rw !length_app ih]. Qed.

(** The binder selected in the actual body context has the type of the
    corresponding callee domain, weakened past the later binders. *)
Lemma variable_domain_at_fixed_call Γ body callee newer position body_decl callee_decl :
  aligned_fixed_domains Γ body callee ->
  nth_error body position = Some body_decl ->
  nth_error callee position = Some callee_decl ->
  wf_local Σ ((Γ ,,, body) ,,, newer) ->
  (nth_error ((Γ ,,, body) ,,, newer) (#|newer| + position) = Some body_decl) *
  Chain Σ ((Γ ,,, body) ,,, newer)
    (lift0 (S (#|newer| + position)) body_decl.(decl_type))
    (lift0 (S (#|newer| + position)) callee_decl.(decl_type)).
Proof.
  intros aligned body_at callee_at local. split.
  - unfold app_context.
    have bound : #|newer| <= #|newer| + position by lia.
    rw (nth_error_app_ge newer _ _ bound).
    replace (#|newer| + position - #|newer|) with position by lia.
    now apply nth_error_app_left.
  - revert newer position body_decl callee_decl body_at callee_at local.
    induction aligned as [Γ|Γ na s A na' s' A' body_inner callee_inner domain aligned ih];
      intros newer position body_decl callee_decl body_at callee_at local.
    + destruct position; discriminate.
    + have inner_length := aligned_fixed_domains_length _ _ _ aligned.
      destruct (lt_dec position #|body_inner|) as [inside|outer].
      * rw (nth_error_app_lt body_inner _ _ inside) in body_at.
        have inside_callee : position < #|callee_inner| by now rw -inner_length.
        rw (nth_error_app_lt callee_inner _ _ inside_callee) in callee_at.
        have reassoc : (((Γ ,, vass na s A) ,,, body_inner) ,,, newer) =
          ((Γ ,,, (body_inner ++ [vass na s A])) ,,, newer).
        { unfold app_context, snoc. now rw -app_assoc. }
        rw -reassoc in local |- *.
        exact (ih _ _ _ _ body_at callee_at local).
      * have index : position = #|body_inner|.
        { have bound := nth_error_Some_length body_at.
          rw length_app /= in bound. lia. }
        subst position.
        rw (nth_error_app_ge body_inner _ _ (Nat.le_refl _)) Nat.sub_diag in body_at.
        rw inner_length (nth_error_app_ge callee_inner _ _ (Nat.le_refl _)) Nat.sub_diag in callee_at.
        injection body_at as <-. injection callee_at as <-.
        have reassoc : ((Γ ,,, (body_inner ++ [vass na s A])) ,,, newer) =
          (Γ ,,, (newer ++ body_inner ++ [vass na s A])).
        { unfold app_context. now rw app_assoc. }
        rw reassoc in local |- *.
        have chain := chain_weakening_0 (positivity_stable := pst)
          (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ local domain.
        rw !length_app /= Nat.add_1_r Nat.add_succ_r in chain.
        exact chain.
Qed.
End TypedFixedPrefix.
(** Applying the next fixed argument removes exactly one de Bruijn lift
    from the signature codomain. The literal is the binder just crossed. *)
Lemma fixed_argument_substitution n B :
  subst0 [tRel n] (lift (S n) 1 B) = lift0 n B.
Proof.
  rw subst_inst_aux up_Upn Upn_0 !lift_rename !rename_inst rename_inst_assoc.
  apply inst_ext. intros [|i].
  - change (tRel n = tRel (n + 0)). now rw Nat.add_0_r.
  - change (subst_fn [tRel n] (S (n + S i)) = tRel (n + S i)).
    unfold subst_fn.
    have absent : nth_error [tRel n] (S (n + S i)) = None.
    { apply nth_error_None. cbn. lia. }
    rw absent. cbn. f_equal. lia.
Qed.

Lemma checked_fixed_argument_at (body newer : context) spine index :
  index < #|body| ->
  P.check_fixed_prefix (#|newer| + #|body|) #|body| spine = true ->
  nth_error spine index = Some (tRel (#|newer| + (#|body| - S index))).
Proof.
  intros position.
  unfold P.check_fixed_prefix. move/forallb_forall => checked.
  have member : In index (seq 0 #|body|) by apply in_seq; lia.
  specialize (checked _ member).
  destruct (nth_error spine index) as [argument|]; [|discriminate].
  destruct argument; try discriminate. apply eqb_eq in checked. subst.
  replace (#|newer| + #|body| - S index) with (#|newer| + (#|body| - S index)) by lia.
  reflexivity.
Qed.
(** Both signatures cross the same recursive block before the body is
    checked. This preserves the comparison of their fixed domains. *)
Lemma fixed_domain_shape_after_lift A B n k :
  P.prefix_term A = P.prefix_term B ->
  P.prefix_term (lift n k A) = P.prefix_term (lift n k B).
Proof. intro shape. now rw !lift_rename !PCUICFixPremGuardLemmas.Prefix.prefix_term_rename shape. Qed.

Section LiteralApplication.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Context {Σ : global_env_ext} (wfΣ : wf Σ)
  (injectivity : DeepTypeCtorInjStatement Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ).

Context {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

(** Consume the literal fixed binder at the current slot. The next callee
    codomain has one fewer binder to lift over. *)
Lemma aligned_fixed_literal_application Γ body callee newer position body_decl callee_decl
    sig_name sig_dom_sort sig_cod_sort sig_cod app_name app_dom_sort app_cod_sort app_dom app_cod
    sig_sort app_sort :
  let Δ := (Γ ,,, body) ,,, newer in
  let n := #|newer| + position in
  let sig_prod := tProd sig_name sig_dom_sort sig_cod_sort
    (lift0 (S n) callee_decl.(decl_type)) (lift (S n) 1 sig_cod) in
  let app_prod := tProd app_name app_dom_sort app_cod_sort app_dom app_cod in
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  nth_error body position = Some body_decl ->
  nth_error callee position = Some callee_decl ->
  wf_local Σ Δ ->
  Σ ⨾ Δ ⊢ sig_prod : tSort sig_sort ->
  Σ ⨾ Δ ⊢ app_prod : tSort app_sort ->
  Raise Σ Δ sig_prod app_prod ->
  (@R.annotation_derivation cf P.prem_guard_checker Σ declarations signature_backend backend
      valid_sort valid_instance guard (ej_check Δ (Ast.tRel n) (tRel n) app_dom)) *
  (Σ ⨾ Δ ⊢ tRel n : app_dom) *
  Raise Σ Δ (lift0 n sig_cod) (subst0 [tRel n] app_cod).
Proof.
  intros Δ n sig_prod app_prod aligned body_at callee_at local sig_typed app_typed raised.
  destruct (variable_domain_at_fixed_call (pst := pst) wfΣ _ _ _ _ _ _ _
    aligned body_at callee_at local) as [selected domain].
  have [checked residue] := fixed_recursive_application_step (pst := pst)
    (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) valid_sort valid_instance guard wfΣ
    normalization injectivity Δ n body_decl _ _ _ _ _ _ _ _ _ _ _ _ local selected domain
    sig_typed app_typed raised.
  split; [exact checked|].
  rw fixed_argument_substitution in residue. exact residue.
Qed.
(** The innermost [remaining] binders of the declared callee prefix are
    still to be consumed. The original residual is lifted over exactly
    those binders and the locals introduced since the fixed prefix. *)
Local Definition fixed_call_residual Γ body callee newer remaining T : Type :=
  let Δ := (Γ ,,, body) ,,, newer in
  let depth := #|newer| + remaining in
  ∑ signature s pending consumed tail,
    (callee = pending ++ consumed) ×
    (strip_prods remaining signature = Some (pending, tail)) ×
    (Σ ⨾ Δ ⊢ lift0 depth signature : tSort s) ×
    Raise Σ Δ (lift0 depth signature) T.

Local Lemma fixed_call_residual_initial Γ body callee newer signature tail T head :
  let Δ := (Γ ,,, body) ,,, newer in
  let depth := #|newer| + #|body| in
  strip_prods #|body| signature = Some (callee, tail) ->
  Σ ⨾ Δ ⊢ head : lift0 depth signature ->
  Σ ⨾ Δ ⊢ head : T ->
  fixed_call_residual Γ body callee newer #|body| T.
Proof.
  intros Δ depth read declared typed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) declared) as [s sorted].
  exists signature, s, callee, [], tail.
  split; [now rw app_nil_r|]. split; [exact read|]. split; [exact sorted|].
  exact (fixed_application_initial_raise wfΣ Δ head _ T declared typed).
Qed.

Local Lemma fixed_call_residual_chain Γ body callee newer remaining T T' :
  fixed_call_residual Γ body callee newer remaining T ->
  Chain Σ ((Γ ,,, body) ,,, newer) T T' ->
  fixed_call_residual Γ body callee newer remaining T'.
Proof.
  intros [signature [s [pending [consumed [tail [prefix [read [sorted raised]]]]]]]] same.
  exists signature, s, pending, consumed, tail.
  exact (prefix, (read, (sorted, raise_chain_right Σ raised same))).
Qed.

Local Lemma fixed_strip_up_lift n k t :
  strip_up (lift n k t) = lift n k (strip_up t).
Proof. induction t; cbn [strip_up lift]; auto; now destruct (k <=? n0). Qed.

(** Advancing through one application instantiates the declared
    codomain at a literal, reducing its weakening depth by one. *)
Local Lemma fixed_call_residual_step Γ body callee newer position
    app_name app_dom_sort app_cod_sort app_dom app_cod app_sort :
  let Δ := (Γ ,,, body) ,,, newer in
  let n := #|newer| + position in
  let product := tProd app_name app_dom_sort app_cod_sort app_dom app_cod in
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  fixed_call_residual Γ body callee newer (S position) product ->
  Σ ⨾ Δ ⊢ product : tSort app_sort ->
  (Σ ⨾ Δ ⊢ tRel n : app_dom) ×
  fixed_call_residual Γ body callee newer position (subst0 [tRel n] app_cod).
Proof.
  intros Δ n product aligned [signature [s [pending [consumed [tail [prefix [read [sorted raised]]]]]]]] app_typed.
  rw Nat.add_succ_r in sorted, raised. fold n in sorted, raised.
  destruct (strip_up_chain sorted) as [sig_sort [core_typed core_chain]].
  rw fixed_strip_up_lift in core_typed, core_chain.
  cbn [strip_prods] in read.
  destruct (strip_up signature) eqn:head; try discriminate read.
  match type of head with
  | _ = tProd ?nm ?sd ?sc ?dom ?cod =>
      rename nm into sig_name; rename sd into sig_dom_sort; rename sc into sig_cod_sort;
      rename dom into sig_dom; rename cod into sig_cod
  end.
  destruct (strip_prods position sig_cod) as [[inner returned]|] eqn:rest; [|discriminate read].
  cbn [obind] in read. injection read as <- <-.
  have inner_length := strip_prods_length _ _ _ _ rest.
  pose callee_decl := vass sig_name sig_dom_sort sig_dom.
  have callee_at : nth_error callee position = Some callee_decl.
  { rw prefix -app_assoc -inner_length.
    now rw (nth_error_app_ge inner _ _ (Nat.le_refl _)) Nat.sub_diag. }
  destruct (nth_error body position) as [body_decl|] eqn:body_at.
  2: { apply nth_error_None in body_at.
    have bound := nth_error_Some_length callee_at.
    rw (aligned_fixed_domains_length _ _ _ aligned) in body_at. lia. }
  have local := typing_wf_local app_typed.
  have core_raise := raise_chain_left Σ (chain_sym core_chain) raised.
  have [[_ literal] next] := aligned_fixed_literal_application Γ body callee newer position
    body_decl callee_decl sig_name sig_dom_sort sig_cod_sort sig_cod
    app_name app_dom_sort app_cod_sort app_dom app_cod sig_sort app_sort
    aligned body_at callee_at local core_typed app_typed core_raise.
  split; [exact literal|].
  exists sig_cod, sig_cod_sort, inner, (callee_decl :: consumed), returned.
  split; [now rw prefix -app_assoc|]. split; [exact rest|]. split; [|exact next].
  cbn [lift] in core_typed.
  have at_domain := (raise_prod_inv (positivity_stable := pst)
    (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ normalization injectivity
    core_typed app_typed core_raise).1.
  have argument := chain_retype (positivity_stable := pst)
    (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ at_domain literal.
  have codomain : Σ ⨾ Δ ⊢ subst0 [tRel n] (lift (S n) 1 sig_cod) : tSort sig_cod_sort :=
    substitution0 (positivity_stable := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
      (wfΣ := wfΣ) (inversion_tProd core_typed).2 argument.
  now rw fixed_argument_substitution in codomain.
Qed.

(** A cast on the recursive function can change the terminal sort of
    its arity. The unconsumed declared prefix stays the same. *)
Local Lemma fixed_call_residual_raise Γ body callee newer remaining T T' :
  fixed_call_residual Γ body callee newer remaining T ->
  PCUICRaiseLift.raise_factor (Σ := Σ) ((Γ ,,, body) ,,, newer) T T' ->
  fixed_call_residual Γ body callee newer remaining T'.
Proof.
  intros [signature [s [pending [consumed [tail [prefix [read [sorted raised]]]]]]]]
    [cache [from [into [cache_sort [cumulative [conclusion [valid [leq [typed_cache [_ [before after]]]]]]]]]]].
  exists signature, s, pending, consumed, tail.
  split; [exact prefix|]. split; [exact read|]. split; [exact sorted|].
  eapply (raise_chain_right Σ); [|exact after].
  exact (PCUICRaiseLift.raise_arity_up (pst := pst)
    (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ normalization injectivity
    cache _ _ from into s cache_sort sorted typed_cache conclusion valid cumulative leq
    (raise_chain_right Σ raised before)).
Qed.

(** The visible prefix determines the literal. Check that very argument
    against the repaired product while preserving all source casts. *)
Lemma aligned_fixed_argument_replay (comparison : DeclarativeComparisonInjectivity Σ)
    Γ body callee newer spine index raw t A
    app_name app_dom_sort app_cod_sort app_dom app_cod app_sort :
  let Δ := (Γ ,,, body) ,,, newer in
  let n := #|newer| + (#|body| - S index) in
  let product := tProd app_name app_dom_sort app_cod_sort app_dom app_cod in
  let trace := @R.annotation_derivation cf P.prem_guard_checker Σ declarations signature_backend backend
      valid_sort valid_instance guard in
  index < #|body| ->
  P.check_fixed_prefix (#|newer| + #|body|) #|body| spine = true ->
  nth_error spine index = Some (annotation_skeleton t) ->
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  fixed_call_residual Γ body callee newer (#|body| - index) product ->
  Σ ⨾ Δ ⊢ product : tSort app_sort ->
  trace (ej_check Δ raw t A) ->
  Chain Σ Δ A app_dom ->
  trace (ej_check Δ raw (tRel n) app_dom) ×
  (Σ ⨾ Δ ⊢ tRel n : app_dom) ×
  fixed_call_residual Γ body callee newer (#|body| - S index) (subst0 [tRel n] app_cod).
Proof.
  intros Δ n product trace within visible at_index aligned residual sorted checked domains.
  have shape := checked_fixed_argument_at body newer spine index within visible.
  rw at_index in shape. injection shape as literal_shape.
  replace (#|body| - index) with (S (#|body| - S index)) in residual by lia.
  destruct (fixed_call_residual_step Γ body callee newer _ _ _ _ _ _ _ aligned residual sorted)
    as [literal next].
  split; [|exact (literal, next)].
  exact (fixed_argument_literal_check (pst := pst)
    (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) valid_sort valid_instance guard
    wfΣ normalization injectivity comparison Δ raw t A n app_dom checked literal_shape domains literal).
Qed.

End LiteralApplication.
End FixedSignatureDomains.

Section SignatureCollection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (wfΣ : wf Σ) {gcc : GuardCheckerCorrect}
  (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).

Local Abbreviation inferred := (@R.inferred cf gc Σ declarations signature_backend backend
  valid_sort valid_instance guard).
Local Abbreviation block_input := (R.block_input (declarations := declarations) (signature_backend := signature_backend) valid_instance).
Local Abbreviation signature_trace := (@R.signature_trace cf gc Σ declarations signature_backend backend
  valid_sort valid_instance guard).

Lemma collect_signature_sorts_correct Γ inputs
    (correct : All (fun i : direct_recursive_input => inferred Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs) :
  exists result, collect_signature_sorts declarations (template_universes Σ)
      (trans_local Γ) (map block_input inputs) ↦ result /\
    match result with
    | None => True
    | Some sorts => ∥ ∑ ds,
        All2 direct_recursive_signature (direct_recursive_definitions (map block_input inputs)) ds *
        All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
        All2 (signature_trace Γ) (direct_recursive_definitions inputs) ds *
        (map dsort ds = sorts) ∥
    end.
Proof.
  induction correct as [|[raw [infer check]] rest head tail ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []; repeat split; constructor.
  - cbn [collect_signature_sorts map R.block_input fst snd TemplateBasicAst.map_def].
    destruct (R.sort_correct valid_sort valid_instance guard wfΣ hInj hNorm hComparison
      translated conversion _ _ _ head) as [[s|] [computed sound]].
    + destruct (eqb (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance)) eqn:rel.
      * destruct ih as [[sorts|] [executed spec]].
        -- exists (Some (s :: sorts)). split.
           ++ eapply direct_bind_some; [exact computed|]. rw rel.
              eapply direct_bind_some; [exact executed|apply hasdef_ret].
           ++ destruct sound as [[A [[typed erased] trace]]].
              destruct spec as [[ds [[[same types] traces] stored]]].
              apply eqb_eq in rel.
              apply sq. exists ({| dname := raw.(TemplateBasicAst.dname); dtype := A;
                dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |} :: ds).
              split; [split; [split|]|]; try (constructor; [|assumption]).
              ** constructor. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
              ** exact (recovered_assumption typed rel).
              ** exact trace.
              ** cbn. now rw stored.
        -- exists None. split; [|exact I].
           eapply direct_bind_some; [exact computed|]. rw rel. now apply direct_bind_none.
      * exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
        rw rel. apply hasdef_ret.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.
End SignatureCollection.

Section GuardedDependent.
Import TypingCertificates.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** Relate the inferred types of two application frames with changed caches
    and arguments. Only the argument erasure and conversion of the function
    types are needed here. *)
Lemma reconstructed_application_type_chain Γ name name' sa sa' sb sb' A A' B B' a a' s s' :
  Σ ⨾ Γ ⊢ tProd name sa sb A B : tSort s ->
  Σ ⨾ Γ ⊢ tProd name' sa' sb' A' B' : tSort s' ->
  Chain Σ Γ (tProd name sa sb A B) (tProd name' sa' sb' A' B') ->
  Σ ⨾ Γ ⊢ a : A ->
  Σ ⨾ Γ ⊢ a' : A' ->
  trans a = trans a' ->
  ∥ Chain Σ Γ (subst0 [a] B) (subst0 [a'] B') ∥.
Proof.
  intros old_product new_product product_chain old_arg new_arg same_erasure.
  have domain_chain := (chain_product_collapse (positivity_stable := pst) (gcc := gcc)
    wfΣ hNorm hInj old_product product_chain).1.
  have codomain_chain := chain_product_codomains (positivity_stable := pst) (gcc := gcc)
    wfΣ hNorm hInj old_product product_chain.
  destruct (template_erasure_structural_coherence (pst := pst) (gcc := gcc)
    wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison same_erasure old_arg new_arg domain_chain) as [arg_conv].
  pose proof (new_arg_at_old := (conv_typing wfΣ _ _ _ _ arg_conv).2).
  pose proof (old_codom := (inversion_tProd old_product).2).
  pose proof (arg_effect := conv_boundary_subst0_cong (wfΣ := wfΣ)
    old_codom (conv_Refl _ _ _ _ _ old_codom) old_arg new_arg_at_old arg_conv).
  have codomain_effect := chain_substitution_0 (positivity_stable := pst) (gcc := gcc)
    wfΣ new_arg_at_old codomain_chain.
  apply sq. exact (chain_cons (@existT _ _ sb arg_effect) codomain_effect).
Qed.

(** A dependent let may use convertibility of its bound value while checking
    its body, so the two codomain substitutions use their own definition
    contexts. *)
Lemma reconstructed_let_type_chain Γ name s A A' value value' B B' sb' :
  wf_local Σ (Γ ,, vdef name s value A) ->
  wf_local Σ (Γ ,, vdef name s value' A') ->
  conv_ctx Σ (Γ ,, vdef name s value A) (Γ ,, vdef name s value' A') ->
  Σ ⨾ Γ ⊢ value : A ->
  Σ ⨾ Γ ⊢ value' : A' ->
  Σ ⨾ Γ ⊢ value' ≡ value : A' ->
  Σ ⨾ Γ ,, vdef name s value' A' ⊢ B' : tSort sb' ->
  Chain Σ (Γ ,, vdef name s value' A') B B' ->
  Chain Σ Γ (subst0 [value] B) (subst0 [value'] B').
Proof.
  intros old_wf new_wf converted old_value new_value value_conv sorted body_chain.
  have body_at_old : Chain Σ (Γ ,, vdef name s value A) B B'.
  { exact (chain_transport
      (normal_ctx_transport_conv_ctx wfΣ converted old_wf) [] body_chain). }
  have before_values : Chain Σ Γ (subst0 [value] B) (subst0 [value] B').
  { exact (chain_substitution wfΣ (subslet_def_tip old_value) (Δ := []) body_at_old). }
  have replacements :
      conv_subslet2 (Σ := Σ) Γ [value'] [value] [vdef name s value' A'] [vdef name s value A].
  { rw -{1}(subst_empty 0 value') -{1}(subst_empty 0 value).
    constructor; [constructor| | |]; now rw !subst_empty. }
  have ambient_wf := (All_local_env_tip old_wf).1.
  have after_values := typing_subst_congr_list2 (positivity_stable := pst) (gcc := gcc) (wfΣ := wfΣ)
    (Δ := [vdef name s value' A']) (Δ' := [vdef name s value A])
    ambient_wf old_wf converted replacements sorted.
  cbn [subst] in after_values.
  exact (chain_trans before_values
    (chain_sym (chain_cons (@existT _ _ sb' after_values) (chain_nil _ _ _)))).
Qed.

Context (nfix : nat) (defs : mfixpoint) (fixed : nat) (class : bool).

Lemma reconstructed_assumption_context Γ Γ' Δ name s old_type dtype tag :
  normal_ctx_move Σ Γ' Γ ->
  wf_local Σ (Γ ,, vass name s old_type) ->
  wf_local Σ (Γ' ,, vass name s dtype) ->
  Chain Σ Γ' dtype old_type ->
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed class Δ Γ' ->
  guarded_relative_types nfix defs fixed class Δ Γ' ->
  P.check_annotated_body nfix defs fixed class Δ dtype [] = true ->
  let decl := vass name s dtype in
  normal_ctx_move Σ (Γ' ,, decl) (Γ ,, vass name s old_type) ×
  guarded_relative_values nfix defs fixed class (Δ ,, (decl, tag)) (Γ' ,, decl) ×
  guarded_relative_types nfix defs fixed class (Δ ,, (decl, tag)) (Γ' ,, decl).
Proof.
  intros context_move old_wf new_wf dtype_chain fixed_scope values types type_ok. cbv zeta.
  split.
  - exact (normal_ctx_move_vass_chain wfΣ context_move new_wf old_wf dtype_chain).
  - split.
    + now apply guarded_relative_values_cons; [| |discriminate].
    + exact (guarded_relative_types_cons nfix defs fixed class Δ Γ' (vass name s dtype) tag
        fixed_scope types type_ok).
Qed.

Lemma reconstructed_let_context Γ Γ' Δ name s old_value value old_type dtype tag :
  normal_ctx_move Σ Γ' Γ ->
  wf_local Σ (Γ ,, vdef name s old_value old_type) ->
  wf_local Σ (Γ' ,, vdef name s value dtype) ->
  Σ ⨾ Γ' ⊢ value ≡ old_value : dtype ->
  Σ ⨾ Γ' ⊢ dtype ≡ old_type : tSort s ->
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed class Δ Γ' ->
  guarded_relative_types nfix defs fixed class Δ Γ' ->
  P.check_annotated_body nfix defs fixed class Δ value [] = true ->
  P.check_annotated_body nfix defs fixed class Δ dtype [] = true ->
  let decl := vdef name s value dtype in
  normal_ctx_move Σ (Γ' ,, decl) (Γ ,, vdef name s old_value old_type) ×
  guarded_relative_values nfix defs fixed class (Δ ,, (decl, tag)) (Γ' ,, decl) ×
  guarded_relative_types nfix defs fixed class (Δ ,, (decl, tag)) (Γ' ,, decl).
Proof.
  intros context_move old_wf new_wf value_conv type_conv fixed_scope values types
    value_ok type_ok. cbv zeta.
  split.
  - exact (normal_ctx_move_vdef wfΣ context_move new_wf old_wf eq_refl value_conv type_conv
      (conv_typing wfΣ _ _ _ _ type_conv).2).
  - split.
    + apply guarded_relative_values_cons; [exact fixed_scope|exact values|].
      intros body [= <-]. exact value_ok.
    + exact (guarded_relative_types_cons nfix defs fixed class Δ Γ' (vdef name s value dtype) tag
        fixed_scope types type_ok).
Qed.

Lemma reconstructed_relative_type Γ Γ' Δ index decl old_type :
  normal_ctx_move Σ Γ' Γ ->
  wf_local Σ Γ' ->
  Σ ⨾ Γ ⊢ tRel index : old_type ->
  nth_error Γ' index = Some decl ->
  guarded_relative_types nfix defs fixed class Δ Γ' ->
  (Σ ⨾ Γ' ⊢ tRel index : lift0 (S index) decl.(decl_type)) ×
  Chain Σ Γ' old_type (lift0 (S index) decl.(decl_type)) ×
  P.check_annotated_body nfix defs fixed class Δ (lift0 (S index) decl.(decl_type)) [] = true.
Proof.
  intros moved wellformed original lookup context_types.
  have updated := type_Rel Σ Γ' index decl wellformed lookup.
  have typed_original : Σ ⨾ Γ' ⊢ tRel index : old_type.
  { exact (normal_ctx_move_typing wfΣ moved original). }
  exact (updated, (typing_unique wfΣ _ _ _ _ typed_original updated, context_types _ _ lookup)).
Qed.
End GuardedDependent.

Section RecursiveStructuralArgument.
Import TypingCertificates RecursionSyntax.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).
Local Existing Instance pst.
Local Existing Instance gcc.

Local Lemma typed_declared_application Γ head name sA sB A B
    cache_name cache_sA cache_sB cache_A cache_B arg result :
  Σ ⨾ Γ ⊢ head : tProd name sA sB A B ->
  Σ ⨾ Γ ⊢ tApp cache_name cache_sA cache_sB cache_A cache_B head arg : result ->
  (Σ ⨾ Γ ⊢ arg : A) ×
  (Σ ⨾ Γ ⊢ tApp cache_name cache_sA cache_sB cache_A cache_B head arg : subst0 [arg] B).
Proof.
  intros declared typed.
  destruct (inversion_tApp typed) as (domain & codomain & fn & arg_typed).
  have chain := typing_unique wfΣ _ _ _ _ declared fn.
  destruct (annotated_typing_boundary declared) as [s sorted].
  destruct (chain_product_collapse wfΣ hNorm hInj sorted chain) as [domains codomains].
  have at_domain := chain_retype (positivity_stable := pst) (gcc := gcc) wfΣ (chain_sym domains) arg_typed.
  split; [exact at_domain|].
  have app := type_App Σ Γ head cache_name cache_A cache_B cache_sA cache_sB
    arg domain codomain fn arg_typed.
  exact (chain_retype (positivity_stable := pst) (gcc := gcc) wfΣ (chain_sym (codomains arg at_domain)) app).
Qed.

(** The typed application supplies an argument at the selected domain of
    the declared telescope, even if its own cached product differs. *)
Local Lemma typed_declared_argument Γ signature frames rarg selected domain :
  instantiated_telescope_argument signature frames rarg selected domain ->
  forall head result,
    Σ ⨾ Γ ⊢ head : signature ->
    Σ ⨾ Γ ⊢ mkApps head frames : result ->
    Σ ⨾ Γ ⊢ selected.(aa_arg) : domain.
Proof.
  intros position.
  induction position; intros fn result typed_head typed_apps.
  - change (Σ ⨾ Γ ⊢ mkApps (mkApp a fn) args : result) in typed_apps.
    destruct (annotated_mkApps_head typed_apps) as [T typed_app].
    exact (typed_declared_application _ _ _ _ _ _ _ _ _ _ _ _ _ _
      typed_head typed_app).1.
  - change (Σ ⨾ Γ ⊢ mkApps (mkApp a fn) args : result) in typed_apps.
    destruct (annotated_mkApps_head typed_apps) as [T typed_app].
    eapply (IHposition (mkApp a fn) result); [|exact typed_apps].
    exact (typed_declared_application _ _ _ _ _ _ _ _ _ _ _ _ _ _
      typed_head typed_app).2.
  - eapply IHposition; [|exact typed_apps].
    exact (comparison_spine_let_head wfΣ typed_head).
  - eapply IHposition; [|exact typed_apps].
    destruct (annotated_typing_boundary typed_head) as [s0 sorted].
    destruct (inversion_tUp sorted) as [lower_sort [wf_sort leq_sort]].
    exact (type_Lower Σ Γ fn _ _ _ (typing_tUp_cumulative sorted) typed_head lower_sort wf_sort leq_sort).
Qed.

(** The call head has the weakened signature of a variable. Read its
    structural argument from the correspondingly weakened fixpoint block. *)
Local Lemma typed_recursive_structural_argument Γ defs head frames result index d selected depth :
  wf_fixpoint Σ defs ->
  nth_error defs index = Some d ->
  Σ ⨾ Γ ⊢ head : lift0 depth d.(dtype) ->
  Σ ⨾ Γ ⊢ mkApps head frames : result ->
  nth_error frames d.(rarg) = Some selected ->
  ∑ ind u args, Σ ⨾ Γ ⊢ selected.(aa_arg) : tInd ind u args.
Proof.
  intros shaped declaration typed_head typed_apps argument.
  set (weaken := fun d0 : def sort term => map_def (rename (rshiftk depth))
    (rename (shiftn #|defs| (rshiftk depth))) d0).
  have shape' := rename_wf_fixpoint Σ.1 (rshiftk depth) defs shaped.
  have declaration' : nth_error (map weaken defs) index = Some (weaken d).
  { now rw nth_error_map declaration. }
  destruct (comparison_wf_fixpoint_argument_path shape' declaration' argument)
    as [ind [u [D [path [headed _]]]]].
  rw lift0_rename in typed_head.
  pose proof (typed_declared_argument Γ _ _ _ _ _ path head result typed_head typed_apps) as typed.
  pose proof (comparison_typing_strip_up wfΣ typed) as stripped.
  destruct (strip_up D) eqn:strip; cbn [destInd] in headed; try discriminate headed.
  injection headed as <- <-. now repeat eexists.
Qed.
End RecursiveStructuralArgument.

(** Locate the PCUIC declaration represented by a recursive tag. Its
    type is the selected signature weakened past the body binders. *)
Local Lemma recursive_variable_declaration Γ locals defs (tags : P.subterm_context) index structural_position :
  #|locals| = #|tags| ->
  P.is_fix_struct #|defs| defs tags index = Some structural_position ->
  ∑ (member : def sort term) position decl,
    (nth_error defs position = Some member) *
    (member.(rarg) = structural_position) *
    (nth_error ((Γ ,,, fix_context defs) ,,, locals) index = Some decl) *
    (lift0 (S index) decl.(decl_type) = lift0 (#|locals| + #|defs|) member.(dtype)).
Proof.
  intros depth.
  unfold P.is_fix_struct.
  destruct (_ && _) eqn:window; [|discriminate].
  move/andP: window => [/Nat.leb_le after /Nat.ltb_lt before].
  set (position := #|defs| - 1 - (index - #|tags|)).
  destruct (nth_error defs position) as [member|] eqn:member_at; [|discriminate].
  intros [= <-].
  have at_block : index - #|locals| < #|defs| by lia.
  have index_locals : #|locals| <= index by lia.
  have slot : #|defs| - S (index - #|locals|) = position by unfold position; lia.
  set (decl := vass member.(dname) member.(dsort) (lift0 position member.(dtype))).
  exists member, position, decl. split; [split; [now split|]|].
  - unfold app_context.
    rw (nth_error_app_ge _ _ _ index_locals).
    have in_fix : index - #|locals| < #|fix_context defs| by now rw fix_context_length.
    rw (nth_error_app_lt _ _ _ in_fix).
    set (declaration := fun i (d : def sort term) =>
      vass d.(dname) d.(dsort) (lift0 i d.(dtype))).
    have in_list : index - #|locals| < #|mapi declaration defs| by now rw mapi_length.
    unfold fix_context. fold declaration.
    now rw (nth_error_rev_inv _ _ in_list) mapi_length nth_error_mapi slot member_at.
  - unfold decl. cbn [decl_type].
    rw (simpl_lift member.(dtype) position 0 (S index) 0 ltac:(lia) ltac:(lia)).
    now replace (S index + position) with (#|locals| + #|defs|) by lia.
Qed.

Section Move.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** This retains transport through further local binders, which is needed
    by the induction hypotheses under the recursive declarations. *)
Lemma reconstructed_fix_context_move_gen Γ Γ' :
  forall chosen original Θ Θ',
    normal_ctx_move Σ (Γ' ,,, Θ') (Γ ,,, Θ) ->
    wf_local Σ (Γ' ,,, Θ' ,,, fix_context_gen #|Θ'| chosen) ->
    wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ'| original) ->
    All2 (fun (d d' : def sort term) => Chain Σ Γ' d.(dtype) d'.(dtype)) chosen original ->
    normal_ctx_move Σ (Γ' ,,, Θ' ,,, fix_context_gen #|Θ'| chosen)
      (Γ ,,, Θ ,,, fix_context_gen #|Θ'| original).
Proof.
  induction chosen as [|d ds ih]; intros original Θ Θ' moved chosen_wf original_wf signatures.
  - depelim signatures. exact moved.
  - depelim signatures.
    rw app_context_fix_context_gen_cons in chosen_wf.
    rw app_context_fix_context_gen_cons in original_wf.
    pose proof (decl_chosen := wf_local_app_l _ _ _ chosen_wf).
    pose proof (decl_original := wf_local_app_l _ _ _ original_wf).
    pose proof (before_chosen := (All_local_env_tip decl_chosen).1).
    pose proof (type_chain := chain_weakening_0 wfΣ (Γ' := Θ') before_chosen c).
    pose proof (extended := normal_ctx_move_vass_chain wfΣ moved decl_chosen decl_original type_chain).
    rw !app_context_fix_context_gen_cons.
    exact (ih l' (Θ ,, vass y.(dname) y.(dsort) (lift0 #|Θ'| y.(dtype)))
      (Θ' ,, vass d.(dname) d.(dsort) (lift0 #|Θ'| d.(dtype)))
      extended chosen_wf original_wf signatures).
Qed.

Lemma reconstructed_fix_context_move Γ Γ' chosen original :
  normal_ctx_move Σ Γ' Γ ->
  wf_local Σ (Γ' ,,, fix_context chosen) ->
  wf_local Σ (Γ ,,, fix_context original) ->
  All2 (fun (d d' : def sort term) => Chain Σ Γ' d.(dtype) d'.(dtype)) chosen original ->
  normal_ctx_move Σ (Γ' ,,, fix_context chosen) (Γ ,,, fix_context original).
Proof.
  exact (reconstructed_fix_context_move_gen Γ Γ' chosen original [] []).
Qed.
End Move.

Section Block.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Context {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation derives :=
  (R.annotation_derivation (Σ := Σ) (declarations := declarations)
    valid_sort valid_instance guard).
Local Abbreviation raw_member := (TemplateBasicAst.def Ast.term).
Local Abbreviation member := (def sort term).

Record member_reconstruction Γ Ξ (raw : raw_member) (original : member) := {
  raw_name : TemplateBasicAst.dname raw = original.(dname);
  raw_rarg : TemplateBasicAst.rarg raw = original.(rarg);
  raw_sort_trace : derives (ej_sort Γ (TemplateBasicAst.dtype raw) original.(dtype) original.(dsort));
  raw_body_trace : derives (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody raw)
    original.(dbody) (lift0 #|Ξ| original.(dtype)))
}.

Lemma split_block_derivation Γ Ξ raw original :
  derives (ej_mfix Γ Ξ raw original) ->
  All2 (member_reconstruction Γ Ξ) raw original.
Proof.
  induction raw in original |- *; intros traced; inversion traced; subst; constructor.
  - now constructor.
  - now apply IHraw.
Qed.
(** The final body choice keeps every field used by the recursive context
    and the guard's structural-argument lookup. *)
Definition reconstructed_signature (signature final : member) : Type :=
  recursive_signature signature final * Box (signature.(rarg) = final.(rarg)).
End Block.

(** Keep the raw case, including all cast targets that appear under it. *)
Fixpoint entry_cast_core (raw : Ast.term) : Ast.term :=
  match raw with Ast.tCast raw _ _ => entry_cast_core raw | _ => raw end.

Fixpoint raw_entry_case (count : nat) (raw : Ast.term) : option Ast.term :=
  match count, entry_cast_core raw with
  | 0, Ast.tCase ci p c brs => Some (Ast.tCase ci p c brs)
  | S count, Ast.tLambda _ _ body => raw_entry_case count body
  | _, _ => None
  end.

Fixpoint annotated_entry_case (count : nat) (body : term) : option (context * term) :=
  match count, strip_lifts body with
  | 0, tCase ci p c brs => Some ([], tCase ci p c brs)
  | S count, tLambda na sa _ A _ body =>
      option_map (fun '(Δ, entry) => (Δ ++ [vass na sa A], entry))
        (annotated_entry_case count body)
  | _, _ => None
  end.

Local Lemma raw_entry_case_mkApps count head arg :
  raw_entry_case count (Ast.mkApps head [arg]) = None.
Proof. destruct count, head; reflexivity. Qed.

Local Lemma annotated_entry_up_at count A s body :
  annotated_entry_case count (up_at A s body) = annotated_entry_case count body.
Proof. destruct count, A; reflexivity. Qed.

Local Lemma annotated_entry_application_lift count body moved :
  R.application_lift_step body moved ->
  annotated_entry_case count body = annotated_entry_case count moved.
Proof.
  induction 1.
  - rw annotated_entry_up_at. now destruct count.
  - now destruct count.
  - now destruct count.
Qed.

Section BodySelector.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {declarations : Ast.Env.global_declarations}
    {signatures : direct_signature_backend declarations}
    {backend : template_split_backend declarations (template_universes Σ)}
    {valid_sort : sort -> bool} {valid_instance : universes_decl -> Instance.t -> bool}
    {guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool}.
Local Abbreviation derives :=
    (@R.annotation_derivation cf gc Σ declarations signatures backend
      valid_sort valid_instance guard).

Record reconstructed_entry_case Γ count body (raw_case : Ast.term) := {
  entry_context : context;
  entry_term : term;
  entry_type : term;
  entry_read : annotated_entry_case count body = Some (entry_context, entry_term);
  entry_trace : derives (ej_infer (Γ ,,, entry_context) raw_case entry_term entry_type)
}.

Local Definition body_selection (judgment : elaboration_judgment) : Type :=
  match judgment with
  | ej_infer Γ raw body _ | ej_check Γ raw body _ =>
      forall count raw_case,
        raw_entry_case count raw = Some raw_case ->
        reconstructed_entry_case Γ count body raw_case
  | _ => unit
  end.

Local Ltac reject_nonentry :=
  intros [|count] raw_case read; cbn [raw_entry_case entry_cast_core] in read;
  discriminate read.

Lemma annotation_derivation_entry_case judgment (derivation : derives judgment) :
  body_selection judgment.
Proof.
  induction derivation; cbn [body_selection] in *; try exact tt;
    try solve [reject_nonentry];
    try solve [intros count raw_case read; rw raw_entry_case_mkApps in read; discriminate].
  - destruct s as [eta|saturated]; [inversion eta|inversion saturated]; subst; reject_nonentry.
  - inversion d; subst; reject_nonentry.
  - (* Abstraction. *)
    intros [|count] raw_case read; [discriminate|].
    cbn [raw_entry_case entry_cast_core] in read.
    destruct (IHderivation2 count raw_case read) as [inner entry T body_read entry_reconstructed].
    refine {| entry_context := inner ++ [vass na sa A]; entry_term := entry; entry_type := T |}.
    + cbn [annotated_entry_case strip_lifts]. now rw body_read.
    + unfold app_context, snoc in *. now rw -app_assoc.
  - (* Cast. *)
    intros count raw_case read.
    apply IHderivation2. now destruct count.
  - (* Lift moved across an application, with a sort result. *)
    intros count raw_case read.
    destruct (IHderivation count raw_case read) as [Δ entry entry_ty impossible _].
    now destruct count.
  - (* Lift moved across an application, with a product result. *)
    intros count raw_case read.
    destruct (IHderivation count raw_case read) as [Δ entry entry_ty impossible _].
    now destruct count.
  - (* Lift moved below an outer code lift. *)
    intros count raw_case read.
    destruct (IHderivation count raw_case read) as [Δ entry entry_ty entry_read entry_trace].
    refine {| entry_context := Δ; entry_term := entry; entry_type := entry_ty; entry_trace := entry_trace |}.
    eapply eq_trans; [|exact entry_read].
    symmetry. apply annotated_entry_application_lift. constructor. assumption.
  - (* Lift moved below an outer arity lift. *)
    intros count raw_case read.
    destruct (IHderivation count raw_case read) as [Δ entry entry_ty entry_read entry_trace].
    refine {| entry_context := Δ; entry_term := entry; entry_type := entry_ty; entry_trace := entry_trace |}.
    eapply eq_trans; [|exact entry_read].
    symmetry. apply annotated_entry_application_lift. constructor. assumption.
  - (* Entry case. *)
    intros [|count] raw_case read; [|discriminate].
    cbn [raw_entry_case entry_cast_core] in read. injection read as <-.
    unshelve eapply Build_reconstructed_entry_case.
    + exact [].
    + exact (tCase ci p c brs).
    + exact (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
    + reflexivity.
    + cbn [app_context]. eapply R.elimination; eassumption.
  - (* Checking can wrap the inferred code in a lift. *)
    intros count raw_case read.
    destruct (IHderivation count raw_case read) as [Δ entry entry_ty entry_read entry_trace].
    refine {| entry_context := Δ; entry_term := entry; entry_type := entry_ty; entry_trace := entry_trace |}.
    match goal with
    | origin : (_ + { factor : _ & _ })%type |- _ =>
        destruct origin as [->|[factor [_ ->]]]
    end.
    + exact entry_read.
    + now rw annotated_entry_up_at.
  - destruct co; reject_nonentry.
Qed.

Lemma checked_body_entry_case Γ raw body dtype count raw_case :
  derives (ej_check Γ raw body dtype) ->
  raw_entry_case count raw = Some raw_case ->
  reconstructed_entry_case Γ count body raw_case.
Proof.
  intros derivation entry.
  exact (annotation_derivation_entry_case _ derivation _ _ entry).
Qed.
End BodySelector.

Section Class.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ) (normalization : TypingCertificates.DeepNormalizationIn Σ).

Local Lemma eq_sort_class s r :
  eq_sort Σ s r -> Sort.is_propositional s = Sort.is_propositional r.
Proof. destruct s, r; cbn; intuition. Qed.

Local Lemma leq_sort_class s r :
  leq_sort (global_ext_constraints Σ) s r -> Sort.is_propositional s = Sort.is_propositional r.
Proof. destruct s, r; cbn; intuition. Qed.

Local Lemma typing_sort_class Γ A s r :
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ A : tSort r ->
  Sort.is_propositional s = Sort.is_propositional r.
Proof.
  intros first second. apply eq_sort_class.
  exact (sort_of_type_compare wfΣ normalization injectivity first second).
Qed.

Local Lemma entry_chain_sort_class Γ X Y s r :
  Chain Σ Γ X Y ->
  Σ ⨾ Γ ⊢ X : tSort s -> Σ ⨾ Γ ⊢ Y : tSort r ->
  Sort.is_propositional s = Sort.is_propositional r.
Proof.
  induction 1 as [X|X Y Z [mid step] chain ih|X s0 s1 Y cumulative source target order chain ih|
      X s0 s1 Y cumulative source target order chain ih] in s, r |- *; intros first second.
  - exact (typing_sort_class _ _ _ _ first second).
  - destruct (conv_typing wfΣ _ _ _ _ step) as [left right].
    exact (eq_trans (typing_sort_class _ _ _ _ first left) (ih _ _ right second)).
  - have lifted := type_Up _ _ _ _ _ cumulative source target order.
    exact (eq_trans (typing_sort_class _ _ _ _ first source)
      (eq_trans (leq_sort_class _ _ order) (ih _ _ lifted second))).
  - have lifted := type_Up _ _ _ _ _ cumulative source target order.
    exact (eq_trans (typing_sort_class _ _ _ _ first lifted)
      (eq_trans (eq_sym (leq_sort_class _ _ order)) (ih _ _ source second))).
Qed.

Local Lemma body_type_class Γ body first second s r :
  Σ ⨾ Γ ⊢ body : first -> Σ ⨾ Γ ⊢ body : second ->
  Σ ⨾ Γ ⊢ first : tSort s -> Σ ⨾ Γ ⊢ second : tSort r ->
  Sort.is_propositional s = Sort.is_propositional r.
Proof.
  intros left right sorted_first sorted_second.
  exact (entry_chain_sort_class _ _ _ _ _ (typing_unique wfΣ _ _ _ _ left right)
    sorted_first sorted_second).
Qed.

(** The type of a checked body and the predicate of its entry case have
    the same propositional class, including under leading universe lifts. *)
Lemma annotated_entry_case_class Γ body T s count Δ ci p c brs :
  Σ ⨾ Γ ⊢ body : T ->
  Σ ⨾ Γ ⊢ T : tSort s ->
  annotated_entry_case count body = Some (Δ, tCase ci p c brs) ->
  Sort.is_propositional p.(psort) = Sort.is_propositional s.
Proof.
  induction body in Γ, T, s, count, Δ |- *; intros typed sorted read;
    try solve [destruct count; discriminate].
  - (* Code lift. *)
    destruct (inversion_tUp typed) as [inner [target order]].
    have lifted := type_Up _ _ _ _ _ (typing_tUp_cumulative typed) inner target order.
    have input_sort : Σ ⨾ Γ ⊢ tSort s0 : tSort (Sort.super s0).
    { apply type_Sort; [exact (typing_wf_local inner)|].
      eapply typing_wf_sort; [exact wfΣ|exact inner]. }
    have output_sort := type_Sort _ _ _ (typing_wf_local typed) target.
    have inner_read : annotated_entry_case count body = Some (Δ, tCase ci p c brs) by now destruct count.
    have class := IHbody _ _ _ _ _ inner input_sort inner_read.
    have compare := body_type_class _ _ _ _ _ _ lifted typed output_sort sorted.
    have supers : Sort.is_propositional (Sort.super s0) = Sort.is_propositional (Sort.super s')
      by now destruct s0, s'.
    exact (eq_trans class (eq_trans supers compare)).
  - (* Abstraction. *)
    destruct count as [|count]; [discriminate|].
    destruct (inversion_tLambda typed) as [domain [sorted_body native_body]].
    have canonical := type_Lambda _ _ _ _ _ _ _ _ domain sorted_body native_body.
    have canonical_sort := type_Prod _ _ _ _ _ _ _ domain sorted_body.
    cbn [annotated_entry_case strip_lifts] in read.
    destruct (annotated_entry_case count body3) as [[inner term]|] eqn:body_read;
      cbn in read; [|discriminate].
    injection read as _ ->.
    have class := IHbody3 _ _ _ _ _ native_body sorted_body body_read.
    have compare := body_type_class _ _ _ _ _ _ canonical typed canonical_sort sorted.
    destruct sB, sA; cbn in compare, class |- *; congruence.
  - (* Entry case. *)
    destruct count; [|discriminate].
    cbn [annotated_entry_case strip_lifts] in read. injection read as <- <- <- <- <-.
    destruct (inversion_tCase typed) as [md [id [indices [ps
      [declared [motive [scrutinee [side [branches case_sorted]]]]]]]]].
    have canonical := type_Case _ _ _ _ _ _ _ _ _ _ declared motive scrutinee (case_side_conditions_c_of side) (case_branch_typing_c_of branches) case_sorted.
    have compare := body_type_class _ _ _ _ _ _ canonical typed case_sorted sorted.
    inversion side; congruence.
  - (* Arity lift. *)
    destruct (inversion_tUpA typed) as [na [sa [sb [A [B [leaf [sT [sU
      [-> [inner [arity [conclusion [target [order output]]]]]]]]]]]]]].
    have full_conclusion : arity_concl (tProd na sa sb A B) = Some leaf := conclusion.
    have relevant : PCUICAst.arity_relevant (tProd na sa sb A B).
    { exact (PCUICRaiseLift.typed_arity_relevant (pst := pst) (gcc := gcc) wfΣ normalization injectivity _ _ _ _ full_conclusion arity). }
    have lifted := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative typed) inner arity conclusion
      relevant target order output.
    have inner_read : annotated_entry_case count body2 = Some (Δ, tCase ci p c brs) by now destruct count.
    have class := IHbody2 _ _ _ _ _ inner arity inner_read.
    have input_class : Sort.is_propositional sT = false.
    { exact (PCUICRaiseLift.arity_sort_nonpropositional (pst := pst) (gcc := gcc) wfΣ normalization injectivity
        _ _ _ _ full_conclusion arity). }
    have output_class : Sort.is_propositional sU = false.
    { exact (PCUICRaiseLift.arity_sort_nonpropositional (pst := pst) (gcc := gcc) wfΣ normalization injectivity _ _ _ _
        (TemplateConversionSimulation.arity_concl_arity_up _ _) output). }
    have compare := body_type_class _ _ _ _ _ _ lifted typed output sorted.
    congruence.
Qed.
End Class.

Fixpoint annotated_lambda_prefix (count : nat) (body : term) : option context :=
  match count, strip_lifts body with
  | 0, _ => Some []
  | S count, tLambda na sa _ A _ body =>
      option_map (fun Δ => Δ ++ [vass na sa A]) (annotated_lambda_prefix count body)
  | _, _ => None
  end.

Local Lemma repair_entry_length count body Δ entry :
  annotated_entry_case count body = Some (Δ, entry) -> #|Δ| = count.
Proof.
  induction count in body, Δ, entry |- *; cbn [annotated_entry_case];
    destruct (strip_lifts body); try discriminate.
  - now intros [= <- <-].
  - lazymatch goal with
    | |- context [annotated_entry_case count ?b] =>
      destruct (annotated_entry_case count b) as [[inner returned]|] eqn:read
    end; cbn; try discriminate.
    intros [= <- <-]. rw length_app (IHcount _ _ _ read). cbn. lia.
Qed.

Lemma annotated_entry_fixed_prefix fixed later body Δ entry :
  annotated_entry_case (later + fixed) body = Some (Δ, entry) ->
  annotated_lambda_prefix fixed body = Some (skipn later Δ).
Proof.
  induction fixed in body, Δ, entry |- *.
  - rw Nat.add_0_r. intro read.
    have count := repair_entry_length _ _ _ _ read.
    cbn [annotated_lambda_prefix]. now rw -count skipn_all.
  - rw Nat.add_succ_r. cbn [annotated_entry_case annotated_lambda_prefix].
    destruct (strip_lifts body); try discriminate.
    lazymatch goal with
    | |- context [annotated_entry_case (later + fixed) ?b] =>
        destruct (annotated_entry_case (later + fixed) b) as [[inner returned]|] eqn:read
    end; cbn [option_map]; try discriminate.
    intros [= <- <-].
    rw (IHfixed _ _ _ read) /= skipn_app (repair_entry_length _ _ _ _ read).
    now replace (later - (later + fixed)) with 0 by lia.
Qed.

Section Alignment.
Import RecursionSyntax.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance PCUICFixPremGuard.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Context {Σ : global_env_ext} (wfΣ : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ) (normalization : TypingCertificates.DeepNormalizationIn Σ).

(** If a checked arity is raised again, the original type has the same
    raising path to the endpoint. Only the terminal sort can increase. *)
Local Lemma raise_after_arity_lift P Γ X leaf target sP sU sX :
  use_cumulativity = true ->
  Σ ⨾ Γ ⊢ P : tSort sP ->
  arity_concl P = Some leaf ->
  wf_sort Σ target ->
  leq_sort (global_ext_constraints Σ) leaf target ->
  Σ ⨾ Γ ⊢ arity_up P target : tSort sU ->
  Σ ⨾ Γ ⊢ X : tSort sX ->
  Raise Σ Γ (arity_up P target) X ->
  Raise Σ Γ P X.
Proof.
  induction P in Γ, X, leaf, target, sP, sU, sX |- *; intros cumulative original terminal valid order up_type goal_type raised;
    cbn [arity_concl arity_up] in terminal, up_type, raised; try discriminate.
  - injection terminal as ->.
    destruct (raise_from_sort wfΣ normalization injectivity
      (typing_wf_local up_type) valid raised) as [result [back [wf_result below]]].
    refine (raise_sort _ _ _ _ leaf result cumulative (chain_nil _ _ _) back wf_result _).
    etransitivity; [exact order|exact below].
  - destruct (type_whnf_chain wfΣ normalization goal_type) as [H [to_head [head typed_head]]].
    have up_to_head := raise_chain_right Σ raised to_head.
    destruct (raise_prod_source wfΣ normalization injectivity up_type typed_head head up_to_head)
      as [head_name [head_domain_sort [head_codomain_sort [head_domain [head_codomain ->]]]]].
    have inner_type := (inversion_tProd original).2.
    have inner_up := (inversion_tProd up_type).2.
    have right_inner := (inversion_tProd typed_head).2.
    have left_local := typing_wf_local inner_type.
    have right_local := typing_wf_local right_inner.
    destruct (raise_prod_codomain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
      wfΣ normalization injectivity up_type typed_head left_local up_to_head) as [domain inner_raise].
    have move := normal_ctx_transport_vass_chain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ
      (na' := head_name) (s' := head_domain_sort) left_local (chain_sym domain).
    have right_typed := (fst (snd move)) [] _ _ right_inner.
    have lowered := IHP2 _ _ _ _ _ _ _ cumulative inner_type terminal valid order inner_up right_typed inner_raise.
    refine (raise_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chain_nil _ _ _) domain (chain_sym to_head) _).
    exact (raise_move_vass wfΣ right_local domain lowered).
Qed.

(** The annotated lambdas are the real fixed context, even when the
    checker inserted lifts around some of them. At each step the checked
    domain and the signature domain are compared in the real body prefix. *)
Lemma typed_selected_body_fixed_domains Γ body T expected sT sExpected count actual declared tail :
  Σ ⨾ Γ ⊢ body : T ->
  Σ ⨾ Γ ⊢ T : tSort sT ->
  Σ ⨾ Γ ⊢ expected : tSort sExpected ->
  Raise Σ Γ T expected ->
  annotated_lambda_prefix count body = Some actual ->
  strip_prods count expected = Some (declared, tail) ->
  aligned_fixed_domains (Σ := Σ) Γ actual declared.
Proof.
  induction body in Γ, T, expected, sT, sExpected, count, actual, declared, tail |- *;
    intros body_typed sorted expected_sorted raised actual_read declared_read;
    destruct count as [|count];
    try solve [injection actual_read as <-; injection declared_read as <- _; constructor];
    try discriminate actual_read.
  - (* A sort cannot be the type of this product-shaped prefix. *)
    destruct (inversion_tUp body_typed) as [inside [valid below]].
    have native := type_Up _ _ _ _ _ (typing_tUp_cumulative body_typed) inside valid below.
    have sorts := typing_unique wfΣ _ _ _ _ native body_typed.
    have sort_raise := raise_chain_left Σ sorts raised.
    destruct (strip_up_chain expected_sorted) as [stripped_sort [head_typed head_chain]].
    have head_raise := raise_chain_right Σ sort_raise head_chain.
    cbn [strip_prods] in declared_read.
    destruct (strip_up expected); try discriminate declared_read.
    destruct (raise_prod_target wfΣ normalization injectivity
      (type_Sort _ _ _ (typing_wf_local native) valid) ltac:(apply TypingCertificates.dn_whnf_sort) head_raise)
      as [? [? [? [? [? impossible]]]]].
    discriminate impossible.
  - (* A lambda gives the native domain and its typed body. *)
    destruct (inversion_tLambda body_typed) as [domain [sorted_body typed_body]].
    have canonical := type_Lambda _ _ _ _ _ _ _ _ domain sorted_body typed_body.
    have canonical_type := type_Prod _ _ _ _ _ _ _ domain sorted_body.
    have left := typing_unique wfΣ _ _ _ _ canonical body_typed.
    destruct (strip_up_chain expected_sorted) as [ss [head_typed head_chain]].
    have head_raise := raise_chain_right Σ (raise_chain_left Σ left raised) head_chain.
    cbn [strip_prods] in declared_read.
    destruct (strip_up expected) eqn:head; try discriminate declared_read.
    match type of head with
    | _ = tProd ?nm ?sd _ _ ?cod =>
        rename nm into expected_name; rename sd into expected_domain_sort; rename cod into expected_codomain
    end.
    destruct (strip_prods count expected_codomain) as [[inner_declared rest]|] eqn:read_declared;
      cbn [obind] in declared_read; [|discriminate].
    cbn [annotated_lambda_prefix strip_lifts] in actual_read.
    destruct (annotated_lambda_prefix count body3) as [inner_actual|] eqn:read_actual;
      cbn in actual_read; [|discriminate].
    injection declared_read as <- <-. injection actual_read as <-.
    have local := typing_wf_local typed_body.
    destruct (raise_prod_codomain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ normalization injectivity
      canonical_type head_typed local head_raise) as [checked_domain residual].
    constructor; [exact (chain_sym checked_domain)|].
    have moved := normal_ctx_transport_vass_chain (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ
      (na' := expected_name) (s' := expected_domain_sort) local (chain_sym checked_domain).
    exact (IHbody3 _ _ _ _ _ _ _ _ _ typed_body sorted_body
      (fst (snd moved) [] _ _ (inversion_tProd head_typed).2)
      residual read_actual read_declared).
  - (* The arity lift keeps the native leading domains. *)
    destruct (inversion_tUpA body_typed) as [na [sa [sb [A [B [leaf [sP [sU
      [-> [inside [arity [last [valid [below up_type]]]]]]]]]]]]]].
    have full_leaf : arity_concl (tProd na sa sb A B) = Some leaf := last.
    have relevant : PCUICAst.arity_relevant (tProd na sa sb A B).
    { exact (PCUICRaiseLift.typed_arity_relevant (pst := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ normalization injectivity _ _ _ _ full_leaf arity). }
    have canonical := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative body_typed) inside arity last relevant valid below up_type.
    have left := typing_unique wfΣ _ _ _ _ canonical body_typed.
    have original_raise := raise_after_arity_lift _ _ _ _ _ _ _ _ (typing_tUpA_cumulative body_typed) arity full_leaf valid below
      up_type expected_sorted (raise_chain_left Σ left raised).
    have inner_read : annotated_lambda_prefix (S count) body2 = Some actual := actual_read.
    exact (IHbody2 _ _ _ _ _ (S count) _ _ _ inside arity expected_sorted original_raise inner_read declared_read).
Qed.
(** A checked body at the selected signature supplies the actual prefix
    alignment needed when rebuilding the fixed arguments of calls. *)
Lemma selected_body_fixed_entry_domains Γ body T s fixed later Δ entry declared tail :
  Σ ⨾ Γ ⊢ body : T ->
  Σ ⨾ Γ ⊢ T : tSort s ->
  annotated_entry_case (later + fixed) body = Some (Δ, entry) ->
  strip_prods fixed T = Some (declared, tail) ->
  aligned_fixed_domains (Σ := Σ) Γ (skipn later Δ) declared.
Proof.
  intros typed sorted read declared_read.
  eapply typed_selected_body_fixed_domains;
    [exact typed|exact sorted|exact sorted|apply raise_refl| |exact declared_read].
  exact (annotated_entry_fixed_prefix _ _ _ _ _ read).
Qed.
End Alignment.

Lemma accepted_member_annotated_entry Σ nfix defs fixed expected rarg body :
  P.check_one_fix_with_prefix Σ nfix defs fixed expected rarg (annotation_skeleton body) = true ->
  { ctx : context & { entry : term &
      annotated_entry_case (S rarg) body = Some (ctx, entry) } }.
Proof.
  have case_head body0 ci p c brs :
    annotation_skeleton body0 = tCase ci p c brs ->
    { entry : term & annotated_entry_case 0 body0 = Some ([], entry) }.
  { induction body0; cbn [annotation_skeleton annotated_entry_case strip_lifts];
      try discriminate; try assumption; intros _; now eexists. }
  have parse depth n tags original tags' ci p c brs :
    P.decompose_fix_body nfix depth n tags (annotation_skeleton original) =
      Some (tags', tCase ci p c brs) ->
    { ctx : context & { entry : term &
        annotated_entry_case (S n) original = Some (ctx, entry) } }.
  { induction n in depth, tags, original, tags' |- *;
      induction original in depth, tags, tags' |- *;
      cbn [annotation_skeleton P.decompose_fix_body annotated_entry_case strip_lifts];
      try discriminate; try solve [apply IHoriginal]; try solve [apply IHoriginal2].
    - lazymatch goal with |- context [if ?scope then _ else _] =>
        destruct scope; [|discriminate]
      end.
      intros [= _ case_shape].
      destruct (case_head _ _ _ _ _ case_shape) as [entry read].
      fold (annotated_entry_case 0 original3).
      now rw read; do 2 eexists.
    - lazymatch goal with |- context [if ?scope then _ else _] =>
        destruct scope; [|discriminate]
      end.
      intros accepted.
      destruct (IHn _ _ _ _ accepted) as [ctx [entry read]].
      exists (ctx ++ [vass na sA original1]), entry.
      change (option_map (fun '(Γ, core) => (Γ ++ [vass na sA original1], core))
        (annotated_entry_case (S n) original3) = Some (ctx ++ [vass na sA original1], entry)).
      now rw read. }
  unfold P.check_one_fix_with_prefix.
  destruct (P.decompose_fix_body nfix _ rarg [] (annotation_skeleton body))
    as [[tags core]|] eqn:decoded; [|discriminate].
  destruct core; try discriminate. intros _.
  eapply parse. exact decoded.
Qed.

(** Pick the same body position that the block shape check paired with
    a component of the mutual inductive. *)
Lemma accepted_member_body_shape Σ defs kn mib u prefix i member :
  P.recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  P.check_fix_shape Σ defs = true ->
  nth_error defs i = Some member ->
  P.check_one_fix_with_prefix Σ #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) member.(rarg) (annotation_skeleton member.(dbody)) = true.
Proof.
  intros recovered checked selected.
  unfold P.check_fix_shape in checked. rw recovered in checked.
  have entry : nth_error (mapi (fun n d => (n,d)) (map skeleton_def defs)) i =
    Some (i, skeleton_def member) by now rw nth_error_mapi nth_error_map selected.
  destruct (All2_nth_error_Some _ _ (forallb2_All2 checked) entry) as [component [_ [shape]]].
  move/andP: shape => [_ shape].
  now rw length_map in shape.
Qed.

Local Lemma annotated_entry_eta_none Δ A s body :
  (forall n, annotated_entry_case n body = None) ->
  forall n, annotated_entry_case n (it_mkLambda_or_LetIn Δ A s body) = None.
Proof.
  intros base. induction Δ as [|[na [value|] ty sort] Δ ih] using MRList.rev_ind.
  - exact base.
  - intros count. unfold it_mkLambda_or_LetIn in *.
    rw fold_left_app. now destruct count.
  - intros [|count].
    + unfold it_mkLambda_or_LetIn. now rw fold_left_app.
    + unfold it_mkLambda_or_LetIn in *. rw fold_left_app.
      cbn [fold_left fst mkLambda_or_LetIn decl_body annotated_entry_case strip_lifts].
      now rw ih.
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

Section RawSelection.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {declarations : Ast.Env.global_declarations}
    {signatures : direct_signature_backend declarations}
    {backend : template_split_backend declarations (template_universes Σ)}
    {valid_sort : sort -> bool} {valid_instance : universes_decl -> Instance.t -> bool}
    {guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool}.
Local Abbreviation derives :=
    (@R.annotation_derivation cf gc Σ declarations signatures backend
      valid_sort valid_instance guard).

Local Definition raw_selection (judgment : elaboration_judgment) : Type :=
  match judgment with
  | ej_infer _ raw body _ | ej_check _ raw body _ =>
      forall count ctx entry,
        annotated_entry_case count body = Some (ctx, entry) ->
        { raw_case : Ast.term & raw_entry_case count raw = Some raw_case }
  | _ => unit
  end.

Local Ltac reject_nonentry :=
  intros [|count] ctx entry read; cbn [annotated_entry_case strip_lifts] in read;
  discriminate read.

(** A genuine elaborated entry can only come from the corresponding raw
    lambda and case constructors, possibly with casts around them. *)
Lemma annotation_derivation_raw_entry judgment (derivation : derives judgment) :
  raw_selection judgment.
Proof.
  induction derivation; cbn [raw_selection] in *; try exact tt;
    try solve [reject_nonentry].
  - destruct s as [eta|saturated].
    + inversion eta; subst; intros count ctx entry read;
        lazymatch type of read with
        | annotated_entry_case _ (it_mkLambda_or_LetIn ?Δ ?A ?sort ?term) = _ =>
            rw (annotated_entry_eta_none Δ A sort term ltac:(now intros [|n]) count) in read;
            discriminate
        end.
    + inversion saturated; subst; reject_nonentry.
  - inversion d; subst; reject_nonentry.
  - (* Abstraction. *)
    intros [|count] ctx entry read; [discriminate|].
    cbn [annotated_entry_case strip_lifts] in read.
    destruct (annotated_entry_case count b) as [[inner returned]|] eqn:inner_read;
      [|discriminate].
    destruct (IHderivation2 count inner returned inner_read) as [raw_case read_raw].
    exists raw_case. exact read_raw.
  - (* Cast. *)
    intros count ctx entry read.
    destruct (IHderivation2 _ _ _ read) as [raw_case source].
    exists raw_case. now destruct count.
  - (* Lift moved below an outer code lift. *)
    intros count ctx entry read.
    eapply IHderivation.
    etransitivity; [|exact read]. apply annotated_entry_application_lift. constructor. assumption.
  - (* Lift moved below an outer arity lift. *)
    intros count ctx entry read.
    eapply IHderivation.
    etransitivity; [|exact read]. apply annotated_entry_application_lift. constructor. assumption.
  - inversion d; subst; reject_nonentry.
  - (* Entry case. *)
    intros [|count] ctx entry read; [|discriminate]. now eexists.
  - (* Checking wrappers leave the same entry. *)
    intros count ctx entry read.
    eapply IHderivation.
    match goal with
    | origin : (_ + { factor : _ & _ })%type |- _ =>
        destruct origin as [->|[factor [_ ->]]] in read
    end.
    + exact read.
    + now rw annotated_entry_up_at in read.
  - destruct co; reject_nonentry.
Qed.

Lemma checked_raw_member_entry Γ raw body T nfix defs fixed expected rarg :
  derives (ej_check Γ raw body T) ->
  P.check_one_fix_with_prefix Σ.1 nfix defs fixed expected rarg (annotation_skeleton body) = true ->
  { raw_case : Ast.term & raw_entry_case (S rarg) raw = Some raw_case }.
Proof.
  intros checked accepted.
  destruct (accepted_member_annotated_entry _ _ _ _ _ _ _ accepted) as [ctx [entry read]].
  exact (annotation_derivation_raw_entry _ checked _ _ _ read).
Qed.
End RawSelection.

From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICProjectionRetyping.

(** Reconstruction of the structural signature and its uniform arguments. *)

(** Allow the local prefix and the ambient context, excluding the current
    recursive block. The context predicate checks only allowed declarations. *)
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

Lemma entry_prefix_context_initial Γ Ξ :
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
  P.guard_fix_body_spine #|defs| defs fixed tags (tRel index) spine = true ->
  entry_prefix_scope #|tags| #|defs| index.
Proof.
  intros no_strict guarded.
  destruct (lt_dec index #|tags|) as [local|not_local].
  - unfold entry_prefix_scope. apply/orP. left. now apply Nat.ltb_lt.
  - destruct (le_dec (#|tags| + #|defs|) index) as [older|not_older].
    + unfold entry_prefix_scope. apply/orP. right. now apply Nat.leb_le.
    + exfalso. cbn [P.guard_fix_body_spine] in guarded.
      have inside_lower : (#|tags| <=? index) = true by apply Nat.leb_le; lia.
      have inside_upper : (index <? #|tags| + #|defs|) = true by apply Nat.ltb_lt; lia.
      unfold P.is_fix_struct in guarded. rw inside_lower inside_upper /= in guarded.
      have available : #|defs| - 1 - (index - #|tags|) < #|defs| by lia.
      destruct (nth_error defs (#|defs| - 1 - (index - #|tags|))) as [d|] eqn:selected.
      * move/andP: guarded => [_ calls].
        destruct (nth_error spine d.(rarg)) as [argument|]; [|discriminate].
        now rw (no_strict_entry_argument tags argument no_strict) in calls.
      * apply nth_error_None in selected. lia.
Qed.

(** Evars have no typing rule. Inspect the ambient term fields and leave cached
    case contexts to their declaration schemas. *)
Fixpoint evar_free (t : term) : bool :=
  match t with
  | tEvar _ _ => false
  | tUp _ _ t | tStr _ _ t => evar_free t
  | tProd _ _ _ a b | tUpA a _ b => evar_free a && evar_free b
  | tLambda _ _ _ a b t => evar_free a && evar_free b && evar_free t
  | tApp _ _ _ a b f v | tLetIn _ _ a b f v =>
      evar_free a && evar_free b && evar_free f && evar_free v
  | tCase _ p c brs =>
      forallb evar_free p.(pparams) && forallb evar_free p.(pindices) &&
      evar_free p.(preturn) && evar_free c && forallb (fun br => evar_free br.(bbody)) brs
  | tProj _ _ pars _ c => forallb evar_free pars && evar_free c
  | tInd _ _ args | tConstruct _ _ _ args => forallb evar_free args
  | tFix defs _ | tCoFix defs _ => forallb (test_def evar_free evar_free) defs
  | tPrim p => test_prim evar_free p
  | _ => true
  end.

Section EvarFreeTyping.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.

Local Lemma ctx_inst_evar_free Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun _ _ t _ => is_true (evar_free t)) Σ) Γ args Δ ->
  All (fun t => is_true (evar_free t)) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Lemma typed_evar_free : forall Σ, wf Σ.1 ->
  forall Γ t T, @typing cf gc Σ Γ t T -> evar_free t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => is_true (evar_free t))
    (fun Σ _ => lift_wf_term (fun t => is_true (evar_free t)))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- is_true (evar_free _) => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ => apply ctx_inst_evar_free in h
    end.
  all: try solve [assumption | reflexivity | cbn [evar_free]; repeat (apply/andP; split); assumption].
  all: try solve [cbn [evar_free]; apply All_forallb; assumption].
  all: try solve [cbn [evar_free]; apply/andP; split; [apply All_forallb|]; assumption].
  - rw -H11 in X2.
    destruct (All_app X2) as [params indices_ih].
    have branches : All (fun br => is_true (evar_free br.(bbody))) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    cbn [evar_free].
    repeat (apply/andP; split); try (apply All_forallb); assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - destruct p as [tag []]; try reflexivity.
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ => inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn [evar_free test_prim]. repeat (apply/andP; split); try assumption.
    now apply All_forallb.
  - change (is_true (evar_free (tProd na sA sB A B) && evar_free f)).
    apply/andP. split; assumption.
Qed.
End EvarFreeTyping.

Lemma visible_scope_of_erasure t :
  forall depth width,
    on_free_vars (entry_prefix_scope depth width) t ->
    Ast.noccur_between depth width (trans t) = true.
Proof.
  induction t using term_forall_list_ind; intros depth width scoped;
    cbn [on_free_vars trans Ast.noccur_between] in *; try reflexivity.
  Local Ltac shift_scope scoped :=
    rw (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)) in scoped.
  Local Ltac erase_scoped_list ihs scoped :=
    rw forallb_map; apply forallb_All in scoped;
    apply All_forallb; eapply All_impl; [exact (All_prod _ _ _ _ ihs scoped)|];
    intros item [ih ok]; now apply ih.
  - exact scoped.
  - erase_scoped_list X scoped.
  - move/andP: scoped => [domain body]. shift_scope body.
    apply/andP. split; [now apply IHt1|now apply IHt2].
  - move/and3P: scoped => [domain _ body]. shift_scope body.
    apply/andP. split; [now apply IHt1|now apply IHt3].
  - move/and4P: scoped => [value domain body _]. shift_scope body.
    apply/andP. split; [apply/andP; split; [now apply IHt1|now apply IHt2]|now apply IHt3].
  - move/and4P: scoped => [_ _ function argument].
    rw noccur_between_mkApps /=. apply/andP. split; [now apply IHt3|].
    rw andb_true_r. now apply IHt4.
  - rw noccur_between_mkApps /=. erase_scoped_list X scoped.
  - rw noccur_between_mkApps /=. erase_scoped_list X scoped.
  - destruct X as [params [indices [_ motive]]].
    move/and5P: scoped => [/andP [params_ok indices_ok] motive_ok _ subject_ok branches_ok].
    cbn [Ast.test_predicate Ast.pparams Ast.pcontext Ast.preturn Ast.pinvert option_default].
    rw length_map. shift_scope motive_ok.
    apply/andP. split; [apply/andP; split|].
    + apply/andP. split; [apply/andP; split|].
      * erase_scoped_list params params_ok.
      * now apply motive.
      * change (forallb (Ast.noccur_between depth width) (map trans p.(pindices)) = true).
        erase_scoped_list indices indices_ok.
    + now apply IHt.
    + cbn [Ast.test_branch].
      rw forallb_map. apply forallb_All in branches_ok.
      apply All_forallb.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches_ok)|].
      intros br [[_ ih] ok].
      cbn. rw length_map. move/andP: ok => [_ body].
      shift_scope body. now apply ih.
  - move/andP: scoped => [_ subject]. now apply IHt.
  Local Ltac erase_scoped_definitions ihs scoped :=
    rw length_map forallb_map; apply forallb_All in scoped;
    apply All_forallb; eapply All_impl; [exact (All_prod _ _ _ _ ihs scoped)|];
    intros decl [[type_ih body_ih] ok]; cbn [TemplateBasicAst.test_def test_def] in *;
    move/andP: ok => [type_ok body_ok];
    apply/andP; split; [now apply type_ih|];
    match goal with
    | checked : is_true (on_free_vars (shiftnP _ _) _) |- _ =>
      shift_scope checked; now apply body_ih
    end.
  - erase_scoped_definitions X scoped.
  - erase_scoped_definitions X scoped.
  - destruct p as [tag []]; try reflexivity.
    destruct a; simpl in *. destruct X as [ty [default values]].
    move/andP: scoped => [/andP [values_ok default_ok] ty_ok].
    apply/andP. split; [apply/andP; split; [|now apply default]|now apply ty].
    erase_scoped_list values values_ok.
  - now apply IHt.
  - move/andP: scoped => [_ body]. now apply IHt2.
  - now apply IHt.
Qed.

Lemma scoped_visible_raw {declarations} {signature_backend : direct_signature_backend declarations}
    valid_instance depth width raw annotated :
  direct_cast_view declarations valid_instance raw = trans annotated ->
  cast_targets_avoid depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) (annotation_skeleton annotated) ->
  Ast.noccur_between depth width raw = true.
Proof.
  intros erased casts scoped.
  apply (@cast_targets_restore_scope declarations signature_backend valid_instance raw depth width casts).
  rw erased -(TemplateFixElimGuardCorrect.Completeness.trans_annotation_skeleton annotated).
  exact (visible_scope_of_erasure _ _ _ scoped).
Qed.

Lemma no_strict_guarded_visible_scope defs fixed t :
  forall tags spine,
    no_strict_entry_binder tags ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) spine = true ->
    evar_free t ->
    on_free_vars (entry_prefix_scope #|tags| #|defs|) (annotation_skeleton t).
Proof.
  induction t using term_forall_list_ind;
    intros tags spine no_strict guarded evars;
    cbn [annotation_skeleton P.guard_fix_body_spine on_free_vars evar_free
      PCUICAst.pparams PCUICAst.pindices PCUICAst.pcontext PCUICAst.preturn
      PCUICAst.bcontext PCUICAst.bbody] in *;
    try solve [reflexivity|discriminate evars].
  - exact (no_strict_entry_relative defs fixed tags n spine no_strict guarded).
  all: try solve [now eapply IHt | move/andP: evars => [_ no_body]; now eapply IHt2].
  Local Ltac step_scoped tags defs ih checked :=
    lazymatch type of checked with
    | is_true (P.guard_fix_body_spine _ _ _ ?extended _ _) =>
      rw (on_free_vars_ext _ _ _ (entry_scope_shift 1 #|tags| #|defs|));
      eapply (ih extended); [now apply no_strict_entry_binder_snoc|exact checked|assumption]
    end.
  - move/andP: guarded => [head tail]. move/andP: evars => [no_domain no_body].
    apply/andP. split; [now eapply IHt1|].
    step_scoped tags defs IHt2 tail.
  - move/andP: guarded => [head tail]. move/andP: evars => [/andP [no_domain _] no_body].
    apply/and3P. split; [now eapply IHt1|reflexivity|].
    step_scoped tags defs IHt3 tail.
  - move/andP: guarded => [/andP [value domain] body].
    move/andP: evars => [/andP [/andP [no_value no_domain] no_body] _].
    apply/and4P. split; [now eapply IHt1|now eapply IHt2| |reflexivity].
    step_scoped tags defs IHt3 body.
  - move/andP: guarded => [argument function].
    move/andP: evars => [/andP [/andP [_ _] no_function] no_argument].
    apply/and4P. split; try reflexivity; [now eapply IHt3|now eapply IHt4].
  Local Ltac scope_component_list guarded evars hyps :=
    rw forallb_map in guarded; rw forallb_map; apply forallb_All in guarded, evars;
    apply All_forallb; eapply All_impl;
    [exact (All_prod _ _ _ _ hyps (All_prod _ _ _ _ guarded evars))|];
    intros item [ih [ok no_evars]]; now eapply ih.
  - scope_component_list guarded evars X.
  - scope_component_list guarded evars X.
  - (* Match components share the ambient tags. Predicate and branch binders
       cannot introduce a strict subterm. *)
    destruct X as [params [indices [_ motive]]].
    move/andP: guarded => [/andP [/andP [/andP [params_ok indices_ok] subject_ok] motive_ok] branches_ok].
    move/andP: evars => [/andP [/andP [/andP [params_evars indices_evars] motive_evars] subject_evars] branches_evars].
    apply/and5P. split.
    + rw !forallb_map in params_ok, indices_ok; rw !forallb_map.
      apply/andP. split.
      * apply forallb_All in params_ok, params_evars.
        apply All_forallb. eapply All_impl; [exact (All_prod _ _ _ _ params (All_prod _ _ _ _ params_ok params_evars))|].
        intros item [ih [ok no_evars]]. now eapply ih.
      * apply forallb_All in indices_ok, indices_evars.
        apply All_forallb. eapply All_impl; [exact (All_prod _ _ _ _ indices (All_prod _ _ _ _ indices_ok indices_evars))|].
        intros item [ih [ok no_evars]]. now eapply ih.
    + rw (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)).
      eapply on_free_vars_impl; [|eapply (motive (P.tag_context P.NotSubterm (erased_context p.(pcontext)) ++ tags))].
      * now rw length_app Descent.tag_context_length.
      * now apply no_strict_entry_binder_context.
      * exact motive_ok.
      * exact motive_evars.
    + apply Descent.guard_erased_context_free.
    + now eapply IHt.
    + rw forallb_map in branches_ok; rw forallb_map.
      apply forallb_All in branches_ok, branches_evars.
      apply All_forallb. eapply All_impl; [exact (All_prod _ _ _ _ X0 (All_prod _ _ _ _ branches_ok branches_evars))|].
      intros br [[_ ih] [ok no_evars]]. cbn.
      rw Descent.guard_erased_context_free /= (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)).
      eapply on_free_vars_impl; [|eapply (ih (P.tag_context P.NotSubterm (erased_context br.(bcontext)) ++ tags))].
      * now rw length_app Descent.tag_context_length.
      * now apply no_strict_entry_binder_context.
      * exact ok.
      * exact no_evars.
  - move/andP: evars => [_ no_subject]. now eapply IHt.
  Local Ltac scope_definitions tags guarded evars hyps :=
    rw forallb_map in guarded; rw forallb_map; apply forallb_All in guarded, evars;
    apply All_forallb; eapply All_impl; [exact (All_prod _ _ _ _ hyps (All_prod _ _ _ _ guarded evars))|];
    intros d [[ih_type ih_body] [ok no_evars]];
    cbn [test_def map_def_su dtype dbody] in *;
    move/andP: ok => [type_ok body_ok]; move/andP: no_evars => [type_evars body_evars];
    apply/andP; split; [now eapply ih_type|];
    rw (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _));
    lazymatch goal with
    | body_guard : is_true (P.guard_fix_body_spine _ _ _ ?locals _ []) |- _ =>
      eapply on_free_vars_impl; [|eapply (ih_body locals)];
      [now rw length_app Descent.tag_context_length fix_context_length length_map
      |now apply no_strict_entry_binder_context|eassumption|assumption]
    end.
  - scope_definitions tags guarded evars X.
  - scope_definitions tags guarded evars X.
  - destruct p as [tag []]; cbn [map_prim test_prim] in *; try reflexivity.
    destruct a; simpl in *.
    destruct X as [ty [default values]].
    move/andP: guarded => [/andP [values_ok default_ok] ty_ok].
    move/andP: evars => [/andP [values_evars default_evars] ty_evars].
    apply/andP. split; [apply/andP; split; [|now eapply default]|now eapply ty].
    scope_component_list values_ok values_evars values.
  - exact (IHt tags spine no_strict guarded evars).
  - move/andP: evars => [_ no_body]. exact (IHt2 tags spine no_strict guarded no_body).
  - exact (IHt tags [] no_strict guarded evars).
Qed.

Lemma guarded_entry_predicate_visible_scope {pc : PositivityCriterion}
    {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
    defs fixed tags Γ ci p c brs T :
  no_strict_entry_binder tags ->
  Σ ⨾ Γ ⊢ tCase ci p c brs : T ->
  P.check_elim_case Σ.1 #|defs| defs fixed tags (annotation_skeleton (tCase ci p c brs)) = true ->
  forallb (fun t => on_free_vars (entry_prefix_scope #|tags| #|defs|) (annotation_skeleton t)) p.(pparams)
  && forallb (fun t => on_free_vars (entry_prefix_scope #|tags| #|defs|) (annotation_skeleton t)) p.(pindices)
  && on_free_vars (shiftnP #|p.(pcontext)| (entry_prefix_scope #|tags| #|defs|))
      (annotation_skeleton p.(preturn)).
Proof.
  intros tags_ok typed checked.
  pose proof (evar_typing := typed_evar_free _ wfΣ _ _ _ typed).
  cbn [evar_free] in evar_typing.
  move/andP: evar_typing => [/andP [/andP [/andP [params_evars indices_evars] motive_evars] _] _].
  cbn [annotation_skeleton P.check_elim_case] in checked.
  destruct (annotation_skeleton c); try discriminate.
  move/andP: checked => [/andP [/andP [/andP [_ params_ok] indices_ok] motive_ok] _].
  cbn in params_ok, indices_ok, motive_ok.
  rw !forallb_map in params_ok, indices_ok.
  apply/andP. split; [apply/andP; split|].
  - apply forallb_forall. intros t member.
    eapply (no_strict_guarded_visible_scope defs fixed t tags [] tags_ok).
    + exact (proj1 (forallb_forall _ _) params_ok t member).
    + exact (proj1 (forallb_forall _ _) params_evars t member).
  - apply forallb_forall. intros t member.
    eapply (no_strict_guarded_visible_scope defs fixed t tags [] tags_ok).
    + exact (proj1 (forallb_forall _ _) indices_ok t member).
    + exact (proj1 (forallb_forall _ _) indices_evars t member).
  - rewrite (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)).
    eapply on_free_vars_impl; [|eapply (no_strict_guarded_visible_scope defs fixed _
      (P.tag_context P.NotSubterm (erased_context p.(pcontext)) ++ tags) [])].
    + now rw length_app Descent.tag_context_length length_map.
    + now apply no_strict_entry_binder_context.
    + exact motive_ok.
    + exact motive_evars.
Qed.

Section TypedEntryLifts.
Import RecursionSyntax TypingCertificates.
Context {pc : PositivityCriterion} {pst : @PositivityStable pc}
  {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
  {Σ : global_env_ext} (wfΣ : @wf pc cf gc Σ.1)
  (norm : DeepNormalizationIn Σ) (injectivity : DeepTypeCtorInjStatement Σ).
Local Lemma chain_arity_product_prefix n : forall Γ A A' r s s',
  Σ ⨾ Γ ⊢ A : tSort r ->
  arity_concl A = Some s -> arity_concl A' = Some s' ->
  Chain Σ Γ A A' -> isSome (strip_prods n A) = true ->
  isSome (strip_prods n A') = true.
Proof.
  induction n as [|n ih]; intros Γ A A' r s s' typed arity arity' compared exposed;
    [reflexivity|].
  destruct A; cbn [arity_concl] in arity; try discriminate.
  destruct A'; cbn [arity_concl] in arity'; try discriminate.
  - exfalso. exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm injectivity typed compared).
  - cbn [strip_prods strip_up] in exposed |- *.
    destruct (strip_prods n A2) as [[ctx rest]|] eqn:prefix; [|discriminate].
    pose proof (PCUICChainCollapse.chain_product_codomains wfΣ norm injectivity typed compared) as codomains.
    pose proof (PCUICAlphaAdmissible.inversion_tProd typed).2 as sorted_body.
    specialize (ih _ _ _ _ _ _ sorted_body arity arity' codomains ltac:(now rw prefix)).
    destruct (strip_prods n A'2) as [[ctx' rest']|]; exact ih.
Qed.
Local Lemma arity_up_conclusion A target : arity_concl (arity_up A target) = Some target.
Proof. induction A; cbn [arity_up arity_concl]; auto. Qed.

Local Lemma arity_up_product_prefix n : forall A s target,
  arity_concl A = Some s -> isSome (strip_prods n A) = true ->
  isSome (strip_prods n (arity_up A target)) = true.
Proof.
  induction n as [|n ih]; intros A s target arity exposed; [reflexivity|].
  destruct A; cbn [arity_concl] in arity; try discriminate.
  cbn [strip_prods strip_up arity_up] in exposed |- *.
  destruct (strip_prods n A2) as [[ctx rest]|] eqn:prefix; [|discriminate].
  pose proof (ih A2 s target arity ltac:(now rw prefix)) as ready.
  destruct (strip_prods n (arity_up A2 target)) as [[ctx' rest']|]; exact ready.
Qed.
Local Lemma typed_checked_entry_lifts_aux :
  forall body nfix defs fixed class expected tags remaining Γ T,
  Σ ⨾ Γ ⊢ body : T ->
  P.check_annotated_definition nfix defs fixed class Σ.1 expected tags remaining body = true ->
  P.check_entry_lifts remaining body = true ×
  (forall s, arity_concl T = Some s -> isSome (strip_prods remaining T) = true).
Proof.
  fix IH 1.
  intros body nfix defs fixed class expected tags remaining Γ T typed checked.
  destruct remaining as [|remaining].
  { split; [destruct body; reflexivity|intros; reflexivity]. }
  destruct body; cbn [P.check_annotated_definition] in checked; try discriminate.
  - destruct (PCUICConversionBoundary.inversion_tUp typed) as [code _].
    destruct (IH body _ _ _ _ _ _ _ _ _ code checked) as [_ count].
    specialize (count _ eq_refl). discriminate count.
  - move/andP: checked => [_ tail].
    destruct (PCUICAlphaAdmissible.inversion_tLambda typed) as [domain [codomain inner]].
    destruct (IH body3 _ _ _ _ _ _ _ _ _ inner tail) as [entry _].
    split; [exact entry|]. intros result arity.
    assert (canonical : Σ ⨾ Γ ⊢ tLambda na sA sB body1 body2 body3 :
      tProd na sA sB body1 body2).
    { eapply type_Lambda; eassumption. }
    assert (sorted : Σ ⨾ Γ ⊢ tProd na sA sB body1 body2 : tSort (Sort.sort_of_product sA sB)).
    { eapply type_Prod; eassumption. }
    pose proof (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ canonical typed) as compared.
    destruct T; cbn [arity_concl] in arity; try discriminate.
    + exfalso. exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm injectivity sorted compared).
    + pose proof (PCUICChainCollapse.chain_product_codomains wfΣ norm injectivity sorted compared) as codomains.
      pose proof (PCUICChainCollapse.chain_retype wfΣ codomains inner) as retyped.
      destruct (IH body3 _ _ _ _ _ _ _ _ _ retyped tail) as [_ count].
      specialize (count _ arity).
      cbn [strip_prods strip_up]. destruct (strip_prods remaining T2) as [[ctx rest]|]; exact count.
  - move/andP: checked => [_ tail].
    destruct (PCUICAlphaAdmissible.inversion_tUpA typed) as
      [na [sa [sb [A [B [s [sT [sU [cache [inner [sorted [arity [target_sort [order raised_sorted]]]]]]]]]]]]]].
    subst body1.
    destruct (IH body2 _ _ _ _ _ _ _ _ _ inner tail) as [entry count].
    specialize (count s arity).
    split.
    + cbn [P.check_entry_lifts]. now rw count entry.
    + intros result result_arity.
      assert (canonical : Σ ⨾ Γ ⊢ tUpA (tProd na sa sb A B) s' body2 :
        arity_up (tProd na sa sb A B) s').
      { eapply type_UpA; eauto using typing_tUpA_cumulative, typing_tUpA_relevant. }
      pose proof (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ canonical typed) as compared.
      eapply (chain_arity_product_prefix (S remaining));
        [exact raised_sorted|apply arity_up_conclusion|exact result_arity|exact compared|].
      eapply arity_up_product_prefix; [exact arity|exact count].
Qed.

Lemma typed_checked_entry_lifts nfix defs fixed class expected tags remaining Γ body T :
  Σ ⨾ Γ ⊢ body : T ->
  P.check_annotated_definition nfix defs fixed class Σ.1 expected tags remaining body = true ->
  P.check_entry_lifts remaining body = true.
Proof. intros typed checked. exact (typed_checked_entry_lifts_aux _ _ _ _ _ _ _ _ _ _ typed checked).1. Qed.
End TypedEntryLifts.

Lemma typed_checked_entry_lifts_from_kernel
    {pc : PositivityCriterion} {pst : @PositivityStable pc}
    {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
    {Σ : global_env_ext} (wfΣ : wf Σ) (assumptions : direct_kernel_assumptions)
    nfix defs fixed class expected tags remaining Γ body T :
  Σ ⨾ Γ ⊢ body : T ->
  P.check_annotated_definition nfix defs fixed class Σ.1 expected tags remaining body = true ->
  P.check_entry_lifts remaining body = true.
Proof.
  intros typed checked.
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  eapply (typed_checked_entry_lifts wfΣ normalization injectivity); eassumption.
Qed.

Section Soundness.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}.
Local Existing Instance pst.
Local Existing Instance P.prem_guard_checker.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (assumptions : direct_kernel_assumptions).

(** * Result sort agreement *)

(** A universe raise only relates sorts of the same propositionality.
    For a product, propositionality is determined by the codomain. *)
Local Lemma comparable_sorts_propositional s t :
  leq_sort (global_ext_constraints Σ) s t ->
  Sort.is_propositional s = Sort.is_propositional t.
Proof. destruct s, t; cbn; intuition. Qed.

Local Lemma equivalent_sorts_propositional s t :
  eq_sort Σ s t -> Sort.is_propositional s = Sort.is_propositional t.
Proof. destruct s, t; cbn; intuition. Qed.

Local Lemma product_propositional sA sB :
  Sort.is_propositional (Sort.sort_of_product sA sB) = Sort.is_propositional sB.
Proof. now destruct sA, sB. Qed.

(** Conversion relates types at a common sort and a universe lift keeps
    the propositionality of the sort. *)
Local Lemma chain_sort_class Γ A B s t :
  Chain Σ Γ A B ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  Σ ⨾ Γ ⊢ B : tSort t ->
  Sort.is_propositional s = Sort.is_propositional t.
Proof.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  intro chain.
  induction chain as [A|A X B [r step] chain IH|A s0 s1 B cumulative typed valid leq chain IH
    |A s0 s1 B cumulative typed valid leq chain IH] in s, t |- *; intros typed_A typed_B.
  - exact (equivalent_sorts_propositional _ _
      (sort_of_type_compare wfΣ normalization injectivity typed_A typed_B)).
  - destruct (conv_typing wfΣ Γ _ _ _ step) as [before after].
    rw (equivalent_sorts_propositional _ _
      (sort_of_type_compare wfΣ normalization injectivity typed_A before)).
    exact (IH _ _ after typed_B).
  - have lifted := type_Up _ _ _ _ _ cumulative typed valid leq.
    rw (equivalent_sorts_propositional _ _
      (sort_of_type_compare wfΣ normalization injectivity typed_A typed)).
    rw (comparable_sorts_propositional _ _ leq).
    exact (IH _ _ lifted typed_B).
  - have lifted := type_Up _ _ _ _ _ cumulative typed valid leq.
    rw (equivalent_sorts_propositional _ _
      (sort_of_type_compare wfΣ normalization injectivity typed_A lifted)).
    rw -(comparable_sorts_propositional _ _ leq).
    exact (IH _ _ typed typed_B).
Qed.

(** The return predicate supplies the sort used at the entry match. Its
    class agrees with the class of the type at which the whole match is
    checked. *)
Local Lemma typed_case_result_class Γ ci p c brs T s :
  Σ ⨾ Γ ⊢ tCase ci p c brs : T ->
  Σ ⨾ Γ ⊢ T : tSort s ->
  Sort.is_propositional p.(psort) = Sort.is_propositional s.
Proof.
  intros typed sorted.
  destruct (typing_head_chain typed) as [principal [head chain]].
  destruct (inversion_tCase typed) as (md & id & indices & ps & declared &
    predicate & scrutinee & side & branches & result).
  destruct side as [npars pred_wf instance_ok pred_local pred_context elimination
    relevance instantiated finite eta indices_eq sort_eq].
  have case_head : head_type (cf := cf) Σ Γ (tCase ci p c brs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c).
  { econstructor; eassumption. }
  have shape := head_type_unique wfΣ head case_head.
  subst principal. rw sort_eq.
  exact (chain_sort_class _ _ _ _ _ chain result sorted).
Qed.

(** The class recorded on every frame is the class of the head's
    assigned type. In particular this covers all arguments through the
    structural argument on a recursive call. *)
Local Lemma typed_application_spine_class Γ head args signature s result :
  Σ ⨾ Γ ⊢ head : signature ->
  Σ ⨾ Γ ⊢ signature : tSort s ->
  Σ ⨾ Γ ⊢ mkApps head args : result ->
  All (fun frame => Sort.is_propositional frame.(aa_scod) = Sort.is_propositional s) args.
Proof.
  induction args as [|frame args IH] in head, signature, s |- *;
    intros typed_head typed_signature typed_application; [constructor|].
  cbn [mkApps] in typed_application.
  destruct (annotated_mkApps_head typed_application) as [frame_type typed_frame].
  destruct (inversion_tApp typed_frame) as [domain [codomain [typed_function typed_arg]]].
  have product := type_Prod _ _ _ _ _ _ _ domain codomain.
  have types := typing_unique wfΣ _ _ _ _ typed_function typed_head.
  have sort_class := chain_sort_class _ _ _ _ _ types product typed_signature.
  rw product_propositional in sort_class.
  constructor; [exact sort_class|].
  eapply All_impl.
  - eapply IH; [|exact (substitution0 codomain typed_arg)|exact typed_application].
    exact (type_App _ _ _ _ _ _ _ _ _ domain codomain typed_function typed_arg).
  - intros a same. exact (eq_trans same sort_class).
Qed.

(** Once the structural product has been located, typing makes each
    codomain leading to it agree with the whole signature's sort class. *)
Lemma typed_telescope_propositional Γ signature signature_sort structural_argument result_sort :
  Σ ⨾ Γ ⊢ signature : tSort signature_sort ->
  P.fix_result_sort structural_argument signature = Some result_sort ->
  Sort.is_propositional signature_sort = Sort.is_propositional result_sort /\
  P.fix_telescope_propositional (S structural_argument) signature =
    Some (Sort.is_propositional result_sort).
Proof.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  induction signature in Γ, signature_sort, structural_argument, result_sort |- *;
    intros typed result; cbn [P.fix_result_sort] in result; try discriminate.
  - destruct (inversion_tUp typed) as [code [target ordered]].
    specialize (IHsignature _ _ _ _ code result) as [class telescope].
    have same : eq_sort Σ signature_sort s'.
    { eapply sort_of_type_compare; [exact wfΣ|exact normalization|exact injectivity|exact typed|].
      eapply type_Up; [exact (typing_tUp_cumulative typed)|eassumption..]. }
    split; [|exact telescope].
    rw (equivalent_sorts_propositional _ _ same).
    now rw -(comparable_sorts_propositional _ _ ordered).
  - destruct (inversion_tProd typed) as [domain codomain].
    lazymatch type of typed with
    | context [tProd _ ?sa ?sb _ _] =>
        assert (same : eq_sort Σ signature_sort (Sort.sort_of_product sa sb))
    end.
    { eapply sort_of_type_compare; [exact wfΣ|exact normalization|exact injectivity|exact typed|].
      now eapply type_Prod. }
    have class := equivalent_sorts_propositional _ _ same.
    rw product_propositional in class.
    destruct structural_argument as [|position].
    + injection result as <-. now split.
    + specialize (IHsignature2 _ _ _ _ codomain result) as [rest_class telescope].
      split; [congruence|].
      cbn [P.fix_telescope_propositional]. now rw telescope rest_class Bool.eqb_reflx.
Qed.

(** Reading the products on the annotation skeleton cannot hide an
    arity lift in a well-typed signature. Arity lifts have product types,
    whereas the signature and its codomains are typed at sorts. *)
Lemma typed_skeleton_result_sort Γ signature signature_sort position :
  Σ ⨾ Γ ⊢ signature : tSort signature_sort ->
  isSome (RecursionSyntax.strip_prods (S position)
    (nl (annotation_skeleton signature))) = true ->
  exists result_sort, P.fix_result_sort position signature = Some result_sort.
Proof.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  induction signature in Γ, signature_sort, position |- *;
    intros typed products;
    cbn [annotation_skeleton nl RecursionSyntax.strip_prods strip_up] in products;
    try discriminate.
  - destruct (inversion_tUp typed) as [code _].
    exact (IHsignature _ _ _ code products).
  - destruct (inversion_tProd typed) as [_ codomain].
    destruct position as [|position]; [eexists; reflexivity|].
    destruct (RecursionSyntax.strip_prods (S position) (nl (annotation_skeleton signature2)))
      as [[Δ residual]|] eqn:prefix; [|discriminate].
    apply (IHsignature2 _ _ _ codomain). now rw prefix.
  - exfalso. exact (upA_not_type wfΣ normalization injectivity typed).
Qed.

(** SafeChecker checks the relevance of each declaration against its
    signature sort. With SProp enabled, matching relevance therefore
    identifies the common result class without inspecting universe levels. *)
Local Lemma template_relevance_common_result_class Γ defs first second :
  use_sprop = true ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  template_fix_relevance_uniform (map template_erased_definition defs) = true ->
  In first defs -> In second defs ->
  Sort.is_propositional first.(dsort) = Sort.is_propositional second.(dsort).
Proof.
  intros sprop_enabled types same_relevance first_member second_member.
  destruct (All_In _ _ _ first_member types) as [first_typed].
  destruct (All_In _ _ _ second_member types) as [second_typed].
  destruct (unbox first_typed.2.π2.2) as [first_sort_eq first_rel].
  destruct (unbox second_typed.2.π2.2) as [second_sort_eq second_rel].
  cbn in first_sort_eq, second_sort_eq, first_rel, second_rel.
  rw -first_sort_eq in first_rel. rw -second_sort_eq in second_rel.
  have rel := template_fix_relevance_uniform_sound _ _ _ same_relevance
    (in_map template_erased_definition _ _ first_member)
    (in_map template_erased_definition _ _ second_member).
  cbn [template_erased_definition TemplateBasicAst.dname] in rel.
  rw -first_rel -second_rel in rel.
  have first_wf : wf_sort Σ first.(dsort).
  { eapply typing_wf_sort; [exact wfΣ|exact (unlift_TypUniv first_typed)]. }
  have second_wf : wf_sort Σ second.(dsort).
  { eapply typing_wf_sort; [exact wfΣ|exact (unlift_TypUniv second_typed)]. }
  clear -sprop_enabled rel first_wf second_wf.
  Local Transparent relevance_of_family.
  destruct first.(dsort), second.(dsort);
    cbn [wf_sort relevance_of_family Sort.to_family Sort.is_propositional] in *;
    congruence.
Qed.

Local Lemma strip_prods_with_product position signature Δ na sA sB A B :
  RecursionSyntax.strip_prods position signature = Some (Δ, tProd na sA sB A B) ->
  isSome (RecursionSyntax.strip_prods (S position) signature) = true.
Proof.
  induction position in signature, Δ |- *.
  - cbn [RecursionSyntax.strip_prods].
    intros equal. injection equal as _ same. subst signature. reflexivity.
  - cbn [RecursionSyntax.strip_prods].
    destruct (strip_up signature); try discriminate.
    lazymatch goal with
    | |- RecursionSyntax.obind (RecursionSyntax.strip_prods position ?body) ?extend = ?target -> _ =>
        change (RecursionSyntax.obind (RecursionSyntax.strip_prods position body) extend = target ->
          isSome (RecursionSyntax.obind (RecursionSyntax.strip_prods (S position) body) extend) = true);
        destruct (RecursionSyntax.strip_prods position body) as [[inner residual]|] eqn:prefix
    end.
    + cbn [RecursionSyntax.obind]. intros [= _ same]. subst residual.
      have more := IHposition _ _ prefix.
      lazymatch type of more with
      | @isSome _ ?peeled = true => destruct peeled as [[]|]
      end; [reflexivity|discriminate].
    + discriminate.
Qed.

Local Lemma shape_signature_products defs d :
  P.check_fix_shape Σ.1 defs = true ->
  In d defs ->
  isSome (RecursionSyntax.strip_prods (S d.(rarg)) (nl (annotation_skeleton d.(dtype)))) = true.
Proof.
  intros shape member. apply In_nth_error in member as [position selected].
  unfold P.check_fix_shape in shape.
  destruct (P.recover_fixpoint_block Σ.1 (map skeleton_def defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  have entry : nth_error (mapi (fun i d => (i,d)) (map skeleton_def defs)) position =
    Some (position, skeleton_def d) by now rw nth_error_mapi nth_error_map selected.
  destruct (All2_nth_error_Some _ _ (forallb2_All2 shape) entry) as [component [_ [checked]]].
  unfold P.check_fixpoint_definition in checked.
  move/andP: checked => [declared_shape _].
  unfold P.check_fixpoint_prefix, P.read_prefix in declared_shape.
  destruct (P.structural_view (skeleton_def d)) as [[[[tele ind] inst] args]|] eqn:found;
    [|discriminate].
  unfold P.structural_view, P.structural_type_view in found.
  cbn [skeleton_def map_def_su rarg dtype] in found.
  destruct (RecursionSyntax.strip_prods d.(rarg) (nl (annotation_skeleton d.(dtype))))
    as [[Δ residual]|] eqn:peeled; [|discriminate].
  destruct residual; try discriminate.
  now eapply strip_prods_with_product.
Qed.

Local Lemma typed_signature_result_class Γ defs d :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.check_fix_shape Σ.1 defs = true ->
  In d defs ->
  P.fix_telescope_propositional (S d.(rarg)) d.(dtype) = Some (Sort.is_propositional d.(dsort)).
Proof.
  intros types shape member.
  destruct (All_In _ _ _ member types) as [typed].
  have sorted := unlift_TypUniv typed.
  destruct (typed_skeleton_result_sort _ _ _ _ sorted
    (shape_signature_products _ _ shape member)) as [s result].
  destruct (typed_telescope_propositional _ _ _ _ _ sorted result) as [class telescope].
  destruct (unbox typed.2.π2.2) as [sort_eq _].
  cbn in sort_eq, class. now rw telescope -class sort_eq.
Qed.

(** The classes read by the guard are exactly those inferred when
    checking the signatures. A checker that retains those classes can
    establish the common-class test in either sort configuration. *)
Lemma common_result_class_from_signature_sorts Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.check_fix_shape Σ.1 defs = true ->
  P.check_common_result_class defs =
    match defs with
    | [] => false
    | first :: _ => forallb
        (fun d => Bool.eqb (Sort.is_propositional first.(dsort)) (Sort.is_propositional d.(dsort)))
        defs
    end.
Proof.
  intros types shape.
  have result_class d member := typed_signature_result_class Γ defs d types shape member.
  destruct defs as [|first rest]; [reflexivity|].
  unfold P.check_common_result_class, P.check_block_sorts.
  rw (result_class first (or_introl eq_refl)).
  apply Bool.eq_true_iff_eq. rw !forallb_forall.
  split; intros all d member; specialize (all d member);
    now rw (result_class d member) andb_true_r in all |- *.
Qed.

(** [block_types_correct] stores the sort inferred for each source
    signature in [dsort]. A caller may provide the common class using
    these stored sorts, including in ordinary Prop mode. *)
Lemma template_signature_result_class Γ defs result_class :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.check_fix_shape Σ.1 defs = true ->
  All (fun d => Sort.is_propositional d.(dsort) = result_class) defs ->
  P.check_common_result_class defs = true.
Proof.
  intros types shape shared.
  rw (common_result_class_from_signature_sorts Γ defs types shape).
  destruct defs as [|first rest]; [discriminate|].
  apply forallb_forall. intros d member.
  destruct (All_In _ (first :: rest) first (or_introl eq_refl) shared) as [first_class].
  destruct (All_In _ _ _ member shared) as [member_class].
  now rw first_class member_class Bool.eqb_reflx.
Qed.

Lemma template_signature_result_class_from_sorts Γ defs (sorts : list Sort.t) result_class :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.check_fix_shape Σ.1 defs = true ->
  map dsort defs = sorts ->
  All (fun s => Sort.is_propositional s = result_class) sorts ->
  P.check_common_result_class defs = true.
Proof.
  intros types shape <- shared.
  apply (template_signature_result_class Γ defs result_class types shape).
  now apply All_map_inv in shared.
Qed.
(** For SProp, matching Template binder relevance supplies the common
    PCUIC sort class checked on the annotated block. *)
Lemma template_uniform_relevance_result_classes Γ defs :
  use_sprop = true ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  template_fix_relevance_uniform (map template_erased_definition defs) = true ->
  P.check_fix_shape Σ.1 defs = true ->
  P.check_common_result_class defs = true.
Proof.
  intros sprop_enabled types same_relevance shape.
  rw (common_result_class_from_signature_sorts Γ defs types shape).
  destruct defs as [|first rest]; [discriminate|].
  apply forallb_forall. intros d member.
  have same := template_relevance_common_result_class Γ (first :: rest)
    first d sprop_enabled types same_relevance (or_introl eq_refl) member.
  now rw same Bool.eqb_reflx.
Qed.

(** A structural argument may apply a recursive constructor field to
    arguments. Its inductive type rules out a universe lift at that head. *)
Local Lemma typed_inductive_argument_head Γ head args ind instance indices :
  Σ ⨾ Γ ⊢ mkApps head args : tInd ind instance indices ->
  not_up head.
Proof.
  intros typed.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct head; try exact I.
  - destruct args as [|arg args].
    + eapply TemplateConversionSimulation.typed_lift_not_inductive;
        [exact wfΣ|exact injectivity|exact normalization|exact typed|constructor].
    + destruct (annotated_mkApps_head (args := args) typed) as [first_type first_app].
      destruct (inversion_tApp first_app) as (_ & _ & function_typed & _).
      exact (UntypedSpineNormal.up_not_prod wfΣ normalization injectivity function_typed).
  - exact (TemplateConversionSimulation.typed_arity_lift_spine_not_inductive
      wfΣ injectivity normalization typed (chain_nil Σ Γ _)).
Qed.

(** The guardedness check reads only the head of a structural argument's
    application spine. Typing rules out a head lift that erasure could hide. *)
Local Lemma typed_inductive_argument_descent Γ Δ argument ind instance indices :
  Σ ⨾ Γ ⊢ argument : tInd ind instance indices ->
  P.direct_subterm_spec Δ argument =
  P.direct_subterm_spec Δ (annotation_skeleton argument).
Proof.
  intros typed.
  destruct (decompose_app argument) as [head args] eqn:spine.
  have no_app := decompose_app_notApp _ _ _ spine.
  rw (decompose_app_inv spine) in typed |- *.
  have no_lift := typed_inductive_argument_head Γ head args ind instance indices typed.
  clear typed spine.
  induction args as [|a args IH] using List.rev_ind.
  - destruct head; cbn [not_up isApp] in no_lift, no_app;
      try contradiction; try discriminate; reflexivity.
  - rw mkApps_app.
    cbn [mkApps mkApp annotation_skeleton P.direct_subterm_spec].
    exact IH.
Qed.

(** Once the fixed arguments have literal representatives, the other
    checks on a recursive application follow from its typing and erased
    structural descent. *)
Local Lemma check_typed_recursive_call Γ Δ fixed rarg head args signature s result
    structural ind instance indices :
  Σ ⨾ Γ ⊢ head : signature ->
  Σ ⨾ Γ ⊢ signature : tSort s ->
  Σ ⨾ Γ ⊢ mkApps head args : result ->
  nth_error args rarg = Some structural ->
  Σ ⨾ Γ ⊢ structural.(aa_arg) : tInd ind instance indices ->
  P.check_fixed_prefix #|Δ| fixed (map aa_arg args) = true ->
  P.is_spec_strictly_smaller (P.direct_subterm_spec Δ
    (annotation_skeleton structural.(aa_arg))) = true ->
  P.check_recursive_call Δ fixed rarg (Sort.is_propositional s)
    (map (fun frame => (frame.(aa_arg), frame.(aa_scod))) args) = true.
Proof.
  intros typed_head sorted typed selected typed_structural fixed_args descent.
  unfold P.check_recursive_call.
  rw nth_error_map selected /=.
  rw map_map fixed_args (typed_inductive_argument_descent _ _ _ _ _ _ typed_structural) descent.
  rw firstn_map forallb_map.
  have classes := typed_application_spine_class _ _ _ _ _ _ typed_head sorted typed.
  have all_classes : forallb
    (fun frame => Bool.eqb (Sort.is_propositional s) (Sort.is_propositional frame.(aa_scod))) args = true.
  { apply All_forallb. eapply All_impl; [exact classes|].
    intros frame same. now rw same Bool.eqb_reflx. }
  rw -(firstn_skipn (S rarg) args) forallb_app in all_classes.
  exact (proj1 (andb_prop _ _ all_classes)).
Qed.

(** A checked match scrutinee is checked at the inductive node recorded
    in the match. Neither universe-lift constructor has that type. Thus
    an erased structural variable is already a literal PCUIC variable. *)
Lemma typed_inductive_variable Γ subject ind instance arguments index :
  Σ ⨾ Γ ⊢ subject : tInd ind instance arguments ->
  trans subject = Ast.tRel index ->
  subject = tRel index.
Proof.
  intros typed erased.
  apply TemplateDirectDeclarationCheck.trans_rel_inv; [|exact erased].
  exact (typed_inductive_argument_head Γ subject [] ind instance arguments typed).
Qed.

Local Existing Instance prem_guard_checker.
Local Abbreviation oracle :=
  (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Local Abbreviation view := (template_guard_view Σ ds).

Local Abbreviation derives :=
  (@R.annotation_derivation cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (staged_split_backend ds (template_universes Σ))
    (direct_sortb use_sprop (global_ext_levels Σ))
    (direct_instanceb (global_ext_levels Σ) Σ) oracle).

(** Cached argument typings use the type of the application frame. A
    reconstruction premise names the inferred type of its function instead.
    Read the inferred type back from the derivation before using that premise. *)
Local Definition direct_trace_typing_goal (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ _ subject inferred => forall T, Σ ⨾ Γ ⊢ subject : T -> Σ ⨾ Γ ⊢ subject : inferred
  | ej_check Γ _ subject expected => Σ ⨾ Γ ⊢ subject : expected
  | _ => unit
  end.

Local Lemma direct_trace_typing j (trace : derives j) : direct_trace_typing_goal j.
Proof.
  induction trace; cbn [direct_trace_typing_goal] in *.
  all: try solve [assumption | exact tt].
  all: intros actual typed.
  all: try solve [assumption].
  all: try solve [eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed); reflexivity].
  all: try solve [match goal with converted : _ ⨾ _ ⊢ _ ≡ _ : _ |- _ =>
    exact (conv_typing wfΣ _ _ _ _ converted).2 end].
  - match goal with origin : context [@direct_leaf_origin] |- _ => destruct origin end.
    all: eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed);
      cbn [TemplateAnnotationSearch.principal_type]; try solve [reflexivity | congruence].
    all: try solve [match goal with primitive : primitive_constant _ _ = Some _ |- _ => now rw primitive end].
    pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as lookup.
    apply declared_constant_lookup_gen in lookup.
    change (lookup_constant Σ kn = Some cb) in lookup.
    now rw lookup.
  - eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
    cbn [TemplateAnnotationSearch.principal_type].
    match goal with lookup : nth_error _ _ = Some _ |- _ => now rw lookup end.
  - match goal with saturated : context [@direct_global_application_trace] |- _ =>
      destruct saturated as
        [ind_ref univs block_decl ind_decl raw_argv argv declared argv_trace
        |ind_ref ctor univs block_decl ind_decl ctor_decl raw_argv argv declared argv_trace]
    end.
    + eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
      cbn [TemplateAnnotationSearch.principal_type].
      pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
      apply declared_inductive_lookup_gen in lookup.
      change (lookup_inductive Σ ind_ref = Some (block_decl, ind_decl)) in lookup.
      now rw lookup.
    + eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
      cbn [TemplateAnnotationSearch.principal_type].
      pose proof (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
      apply declared_constructor_lookup_gen in lookup.
      change (lookup_constructor Σ ind_ref ctor = Some (block_decl, ind_decl, ctor_decl)) in lookup.
      now rw lookup.
  - eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
    cbn [TemplateAnnotationSearch.principal_type].
    match goal with declaration : context [@declared_inductive] |- _ => rename declaration into declared end.
    pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
    apply declared_inductive_lookup_gen in lookup.
    change (lookup_inductive Σ ci.(ci_ind) = Some (md, id)) in lookup.
    now rw lookup.
Qed.

Local Lemma direct_inference_trace_typing Γ raw source signature :
  derives (ej_infer Γ raw source signature) ->
  forall T, Σ ⨾ Γ ⊢ source : T -> Σ ⨾ Γ ⊢ source : signature.
Proof. exact (direct_trace_typing (ej_infer Γ raw source signature)). Qed.
Import TemplateConversionReduction.
(** Arity exposure records the products of the inferred type. Their
    domains retain the scope of that type, including under binders. *)
Local Lemma scoped_arity_exposure Γ X A scope :
  TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ X A ->
  on_ctx_free_vars scope Γ ->
  on_free_vars scope X ->
  on_free_vars scope A.
Proof.
  intros exposed. induction exposed as [Γ X s converted|Γ X name sA sB sC A B C reduced exposed IH]
    in scope |- *; intros ctx_ok scoped.
  - reflexivity.
  - have product := scoped_whred (pst := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ _ scope _ _ ctx_ok reduced scoped.
    cbn [on_free_vars] in product |- *.
    apply andb_prop in product as [domain codomain].
    apply andb_true_intro. split; [exact domain|].
    apply IH; [now apply on_ctx_free_vars_snoc_ass|exact codomain].
Qed.

Local Lemma scoped_head_exposure Γ X A scope :
  R.head_exposure (Σ := Σ) Γ X A ->
  on_ctx_free_vars scope Γ ->
  on_free_vars scope X ->
  on_free_vars scope A.
Proof.
  intros [H [step core]] ctx_ok scoped. subst A.
  have exposed := scoped_whred (pst := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ Γ scope _ _ ctx_ok step scoped.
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
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have core := type_Ind Σ _ ind u _ md body boundary.1 declared instance_ok walk.
    have sort_typed := type_Sort Σ _ _ boundary.1 boundary.2.
    destruct (type_annotated_lambda (wfΣ := wfΣ) core sort_typed) as [closed_term closed_type].
    exact (subject_closed (wfΣ := wfΣ) closed_term, subject_closed (wfΣ := wfΣ) closed_type).
  - pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
      localenv_nil declared instance_ok).
    pose proof boundary as closed_telescope. rw app_context_nil_l in closed_telescope.
    have walk := ctx_inst_closed_self (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have sorted := conv_boundary_cstr_type_sorting (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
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
    have subject_exact := direct_inference_trace_typing _ _ _ _ trace _ subject.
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
    have typed_trace := direct_inference_trace_typing _ _ _ _ trace _ expanded.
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
    have typed_body := (inversion_tLambda (wfΣ := wfΣ) (positivity_stable := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) typed).2.2.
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
    have fun_typed := (inversion_tApp (wfΣ := wfΣ) (positivity_stable := pst) (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) typed).2.2.1.
    have exact_typed := direct_inference_trace_typing _ _ _ _ trace1 _ fun_typed.
    destruct (descend _ trace1 depth width exact_typed ctx_ok raw_fun) as [fn inferred].
    have exposed := scoped_head_exposure _ _ _ _ h0 ctx_ok inferred.
    cbn [on_free_vars] in exposed.
    move/andP: exposed => [domain codomain].
    have arg := descend _ trace2 depth width ctx_ok raw_arg.
    split.
    + cbn [on_free_vars]. now rw fn arg domain codomain.
    + now apply on_free_vars_subst1.
  - (* Move an arity lift to a sort lift. *)
    intros depth width typed ctx_ok raw_ok.
    destruct (descend _ trace depth width (conv_typing wfΣ _ _ _ _ c).1 ctx_ok raw_ok) as [old inferred].
    split; [|exact inferred].
    eapply application_lift_step_scope; [|exact old].
    eapply R.move_lift_across_application; reflexivity.
  - (* Move an arity lift to an arity lift. *)
    intros depth width typed ctx_ok raw_ok.
    destruct (descend _ trace depth width (conv_typing wfΣ _ _ _ _ c).1 ctx_ok raw_ok) as [old inferred].
    split; [|exact inferred].
    eapply application_lift_step_scope; [|exact old].
    eapply R.move_lift_across_application; eassumption.
  - (* Move beneath a sort lift. *)
    intros depth width typed ctx_ok raw_ok.
    destruct (descend _ trace depth width (conv_typing wfΣ _ _ _ _ c).1 ctx_ok raw_ok) as [old inferred].
    split; [|exact inferred].
    eapply application_lift_step_scope; [|exact old].
    now apply R.move_lift_under_sort.
  - (* Move beneath an arity lift. *)
    intros depth width typed ctx_ok raw_ok.
    destruct (descend _ trace depth width (conv_typing wfΣ _ _ _ _ c).1 ctx_ok raw_ok) as [old inferred].
    split; [|exact inferred].
    eapply application_lift_step_scope; [|exact old].
    now apply R.move_lift_under_arity.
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
    have exact_type := direct_inference_trace_typing _ _ _ _ trace _ t0.
    exact (proj1 (descend _ trace depth width exact_type ctx_ok raw_ok)).
  - (* Checking. *)
    intros depth width ctx_ok raw_ok.
    destruct s as [->|[factor [[exposure _] ->]]].
    + have exact_type := direct_inference_trace_typing _ _ _ _ trace _ t0.
      exact (proj1 (descend _ trace depth width exact_type ctx_ok raw_ok)).
    + destruct (UntypedSpineNormal.up_at_inner_typed t0) as [actual inner].
      have exact_inner := direct_inference_trace_typing _ _ _ _ trace _ inner.
      destruct (descend _ trace depth width exact_inner ctx_ok raw_ok) as [subject inferred].
      apply scoped_up_at; [|exact subject].
      exact (scoped_arity_exposure _ _ _ _ exposure ctx_ok inferred).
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
    have count : #|rs| = #|ds0|.
    { eapply All2_length. exact (split_block_derivation _ _ _ _ _ _ _ trace). }
    destruct co; cbn [Ast.noccur_between] in raw_ok.
    all: have raw_sig : forallb (fun d => Ast.noccur_between depth width d.(TemplateBasicAst.dtype)) rs = true.
    all: try solve [eapply forallb_impl; [|exact raw_ok]; intros member _ checked;
      exact (proj1 (andb_prop _ _ checked))].
    all: have raw_bod : forallb (fun d => Ast.noccur_between (#|ds0| + depth) width d.(TemplateBasicAst.dbody)) rs = true.
    all: try solve [rw -count; eapply forallb_impl; [|exact raw_ok]; intros member _ checked;
      exact (proj2 (andb_prop _ _ checked))].
    all: have signature := proj1 (descend _ trace) depth width ctx_ok raw_sig.
    all: have ext := scoped_fix_context_types _ _ _ ctx_ok (forallb_All _ _ signature).
    all: rw (on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift #|ds0| depth width)) in ext.
    all: have bodies := proj2 (descend _ trace) _ _ ext raw_bod.
    all: split.
    all: try solve [exact (nth_error_forallb e signature)].
    all: cbn [on_free_vars]; apply forallb_forall; intros member appears.
    all: cbn [test_def]; apply/andP; split;
      [exact (proj1 (forallb_forall _ _) signature _ appears)|].
    all: rw (on_free_vars_ext _ _ _ (entry_scope_shift #|ds0| depth width)).
    all: exact (proj1 (forallb_forall _ _) bodies _ appears).
Qed.

Local Lemma reconstructed_check_scope Γ raw t T depth width :
  derives (ej_check Γ raw t T) ->
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  Ast.noccur_between depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) t.
Proof. intros trace. exact (reconstructed_scope_trace _ trace depth width). Qed.

Local Lemma reconstructed_sort_scope Γ raw t s depth width :
  derives (ej_sort Γ raw t s) ->
  on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
  Ast.noccur_between depth width raw = true ->
  on_free_vars (entry_prefix_scope depth width) t.
Proof. intros trace. exact (reconstructed_scope_trace _ trace depth width). Qed.

Definition reconstructs Γ raw defs :=
  derives (ej_mfix Γ (fix_context defs) raw defs).

(** Literal variables and sorts in the raw syntax constrain the
    corresponding PCUIC nodes. The directed lift rules preserve this
    statement because their premises expose an application. *)
Local Definition literal_source_shape (raw : Ast.term) (t : term) : Prop :=
  match raw with
  | Ast.tRel n => t = tRel n
  | Ast.tSort s => t = tSort s
  | Ast.tProd _ _ (Ast.tSort s) =>
      exists na sA sB A, t = tProd na sA sB A (tSort s)
  | _ => True
  end.

Local Definition signature_shape (j : elaboration_judgment) : Prop :=
  match j with
  | ej_infer _ raw t _ | ej_sort _ raw t _ => literal_source_shape raw t
  | _ => True
  end.

Local Lemma reconstruct_literal_source_shape j :
  derives j -> signature_shape j.
Proof.
  intros trace. induction trace; cbn [signature_shape literal_source_shape] in *; try exact I.
  all: try solve
    [destruct src; cbn [literal_source_shape] in *; try exact I;
     try destruct src2; cbn [signature_shape literal_source_shape] in *; try exact I;
     repeat match goal with h : exists _, _ |- _ => destruct h end;
     discriminate].
  - destruct src; cbn [literal_source_shape] in *; try exact I;
      match goal with
      | h : _ + _ |- _ => destruct h as [eta|saturated]; [inversion eta|inversion saturated]
      end.
  - inversion d; exact I.
  - reflexivity.
  - reflexivity.
  - destruct Y; cbn [literal_source_shape] in *; try exact I. subst B. repeat eexists.
  - destruct x; exact I.
  - assumption.
  - destruct co; exact I.
Qed.

Lemma reconstructed_variable Γ n t T :
  derives (ej_infer Γ (Ast.tRel n) t T) -> t = tRel n.
Proof. exact (reconstruct_literal_source_shape _). Qed.

(** A variable that already inhabits the application domain needs no lift. *)
Local Lemma reconstructed_checked_variable Γ n subject A :
  derives (ej_check Γ (Ast.tRel n) subject A) ->
  Σ ⨾ Γ ⊢ tRel n : A ->
  subject = tRel n.
Proof.
  intros checked literal. inversion checked; subst.
  have same := reconstructed_variable _ _ _ _ X. subst t.
  match goal with
  | origin : (_ = _) + _ |- _ =>
      destruct origin as [->|[factor [[exposure strict] raised]]]; [reflexivity|];
      exfalso; apply strict;
      have typed := direct_inference_trace_typing _ _ _ _ X _ literal;
      exact (typing_unique wfΣ _ _ _ _ typed literal)
  end.
Qed.

(** A variable checked against an inductive type is still literal in
    the reconstructed term, even if checking tried a universe raise. *)
Lemma reconstructed_inductive_variable Γ n subject ind u args :
  derives (ej_check Γ (Ast.tRel n) subject (tInd ind u args)) ->
  subject = tRel n.
Proof.
  intros trace.
  inversion trace; subst.
  apply (typed_inductive_variable Γ _ ind u args n X1).
  have variable := reconstructed_variable _ _ _ _ X.
  destruct X0 as [->|[factor [_ ->]]]; subst; [reflexivity|].
  now rw TemplateConversionSimulations.TemplateConversionReduction.trans_up_at.
Qed.

Local Lemma literal_result_sort Γ name raw_domain s signature signature_sort :
  derives (ej_sort Γ (Ast.tProd name raw_domain (Ast.tSort s)) signature signature_sort) ->
  exists result_sort,
    P.fix_result_sort 0 signature = Some result_sort /\
    eq_sort Σ result_sort (Sort.super s).
Proof.
  intros trace.
  have shape := reconstruct_literal_source_shape _ trace.
  cbn [signature_shape literal_source_shape] in shape.
  destruct shape as [na [sa [sb [A ->]]]].
  have typed : Σ ⨾ Γ ⊢ tProd na sa sb A (tSort s) : tSort signature_sort.
  { inversion trace. assumption. }
  destruct (inversion_tProd typed) as [_ sorted].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  exists sb. split; [reflexivity|].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  eapply sort_of_type_compare; [exact wfΣ|exact normalization|exact injectivity|exact sorted|].
  exact (type_Sort Σ _ s (typing_wf_local sorted)
    (inversion_Sort_wf wfΣ normalization injectivity comparison sorted)).
Qed.

(** Choosing another re-annotation cannot make the common result-sort check
    succeed when these literal codomains have distinct sorts. *)
Lemma reconstructed_literal_result_sorts Γ
    (first second : TemplateBasicAst.def Ast.term) raw_tail chosen
    first_name first_domain first_sort second_name second_domain second_sort :
  first.(TemplateBasicAst.rarg) = 0 ->
  second.(TemplateBasicAst.rarg) = 0 ->
  first.(TemplateBasicAst.dtype) = Ast.tProd first_name first_domain (Ast.tSort first_sort) ->
  second.(TemplateBasicAst.dtype) = Ast.tProd second_name second_domain (Ast.tSort second_sort) ->
  reconstructs Γ (first :: second :: raw_tail) chosen ->
  P.check_common_result_sort chosen = true ->
  eq_sort Σ (Sort.super first_sort) (Sort.super second_sort).
Proof.
  intros first_rarg second_rarg first_type second_type trace accepted.
  unfold reconstructs in trace.
  inversion trace; subst.
  match goal with
  | h : R.annotation_derivation _ _ _ (ej_mfix _ _ (second :: raw_tail) _) |- _ => inversion h; subst
  end.
  match goal with
  | h : R.annotation_derivation _ _ _ (ej_sort _ (TemplateBasicAst.dtype first) _ _) |- _ =>
      rw first_type in h;
      destruct (literal_result_sort _ _ _ _ _ _ h) as [s [first_read first_eq]]
  end.
  match goal with
  | h : R.annotation_derivation _ _ _ (ej_sort _ (TemplateBasicAst.dtype second) _ _) |- _ =>
      rw second_type in h;
      destruct (literal_result_sort _ _ _ _ _ _ h) as [t [second_read second_eq]]
  end.
  cbn [P.check_common_result_sort] in accepted.
  fold (P.fix_result_sort (rarg d) (dtype d)) in accepted.
  repeat match goal with
  | h : TemplateBasicAst.rarg _ = rarg _ |- _ => rw -h in accepted
  end.
  rw first_rarg first_read in accepted.
  cbn [forallb] in accepted.
  repeat match goal with
  | h : TemplateBasicAst.rarg _ = rarg _ |- _ => rw -h in accepted
  end.
  rw ?first_rarg second_rarg ?first_read second_read in accepted.
  move/andP: accepted => [_ /andP [sorts _]].
  apply eqb_eq in sorts. injection sorts as <-.
  etransitivity; [symmetry; exact first_eq|exact second_eq].
Qed.

Lemma template_premguard_shape Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  check_fix ds (map template_erased_definition defs) = true ->
  P.check_fix_shape Σ.1 defs = true.
Proof.
  intros types bodies accepted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  have heads := comparison_neutral_injectivity comparison.
  have skeletons := template_guard_definitions_of_typed injectivity heads normalization
    Γ defs wfΣ (All_def_type_c_of types) (All_def_body_c_of bodies).
  move/andP: accepted => [_ accepted].
  unfold check_fix_shape in accepted. rw skeletons in accepted.
  destruct (map FixShape.guard_skeleton_def defs) as [|d rest] eqn:skeleton; [discriminate accepted|].
  cbn beta iota zeta in accepted.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|discriminate].
  set (kn := inductive_mind ind) in *.
  destruct (template_guard_lookup ds kn) as [block|] eqn:found; [|discriminate].
  have fields : forall name mib, lookup_env Σ.1 name = Some (InductiveDecl mib) ->
    guard_block_fields_exact mib.
  { intros name mib declared. exact (guard_block_fields_of_wf assumptions Σ name mib wfΣ declared). }
  have declaration := template_guard_lookup_sound ds Σ.1 translated fields kn block found.
  unfold FixShape.skeleton_lookup_ind, FixShape.lookup_ind in declaration.
  destruct (lookup_env Σ.1 kn) as [[constant|mib]|] eqn:declared; try discriminate.
  injection declaration as <-.
  have checked := @check_shape_singleton
    cf pc pst P.prem_guard_checker (@PCUICFixPremGuardCorrect.prem_guard_checker_correct cf)
    Σ assumptions kn mib (d :: rest) wfΣ declared accepted.
  rw -skeleton in checked.
  rw -(PCUICFixPremGuardCorrect.check_fix_shape_skeleton Σ.1 defs).
  have names : upto_names (tFix (map skeleton_def defs) 0)
      (tFix (map FixShape.guard_skeleton_def defs) 0).
  { constructor. unfold eq_mfixpoint.
    rw -map_map. apply All2_map_right. apply All2_map.
    apply All2_same. intros def.
    repeat split; try reflexivity.
    - exact (nl_skeleton_names def.(dtype) 0).
    - exact (nl_skeleton_names def.(dbody) 0). }
  now rw (PCUICFixPremGuardCorrect.check_fix_shape_upto_names _ _ _ _ names).
Qed.

Lemma template_premguard_common_result_class Γ defs :
  use_sprop = true ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  check_fix ds (map template_erased_definition defs) = true ->
  P.check_common_result_class defs = true.
Proof.
  intros sprop_enabled types bodies accepted.
  have shape := template_premguard_shape _ _ types bodies accepted.
  move/andP: accepted => [same_relevance _].
  exact (template_uniform_relevance_result_classes _ _ sprop_enabled types same_relevance shape).
Qed.

(** In ordinary Prop mode the caller supplies the signature classes.
    In SProp mode the Template guard's relevance check supplies them. *)
Definition premguard_result_classes (defs : mfixpoint) : Prop :=
  use_sprop = true \/
  exists result_class, ∥ All (fun d => Sort.is_propositional d.(dsort) = result_class) defs ∥.

Local Lemma checked_premguard_result_classes signatures defs sorts :
  map dsort signatures = sorts ->
  All2 recursive_signature signatures defs ->
  check_signature_result_class sorts = true ->
  premguard_result_classes defs.
Proof.
  intros stored same accepted.
  destruct (checked_signature_classes_after_bodies _ _ _ stored same accepted) as [class shared].
  right. exists class. exact (sq shared).
Qed.

Local Lemma template_premguard_result_class Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  check_fix ds (map template_erased_definition defs) = true ->
  premguard_result_classes defs ->
  P.check_common_result_class defs = true.
Proof.
  intros types bodies accepted [sprop_enabled|[result_class [same_class]]].
  - exact (template_premguard_common_result_class Γ defs sprop_enabled types bodies accepted).
  - exact (template_signature_result_class Γ defs result_class types
      (template_premguard_shape Γ defs types bodies accepted) same_class).
Qed.

(** Member prefixes use the nameless signature, so the declared inductive
    and the prefix of a typed member also survive re-annotation. *)
(** Assemble the guard for the selected reconstruction. Its types and
    erased shape determine the result class and the mutual signature
    checks. The reconstruction proof has to supply the member checks. *)
Local Lemma template_premguard_check_reconstructed_members Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  check_fix ds (map template_erased_definition defs) = true ->
  premguard_result_classes defs ->
  premguard_members_guarded Σ.1 defs ->
  P.check_fix Σ Γ defs = true.
Proof.
  intros types bodies accepted result_classes members.
  apply check_annotated_block_from_shape; [| |exact members].
  - exact (template_premguard_shape Γ defs types bodies accepted).
  - exact (template_premguard_result_class Γ defs types bodies accepted result_classes).
Qed.
Local Abbreviation reconstruct_member :=
  (@member_reconstruction cf P.prem_guard_checker Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (staged_split_backend ds (template_universes Σ))
    (direct_sortb use_sprop (global_ext_levels Σ))
    (direct_instanceb (global_ext_levels Σ) Σ) oracle).
(** Casts can change the head reconstructed for a recursive argument.
    Applications themselves leave its head exposed. *)
Local Fixpoint cast_free_head (raw : Ast.term) : bool :=
  match raw with
  | Ast.tCast _ _ _ => false
  | Ast.tApp head _ => cast_free_head head
  | _ => true
  end.

(** Remember the arguments below the nearest cast on the function spine.
    Descend into nested signatures at the current depth, and into nested
    bodies below all the inner recursive binders. *)
Local Fixpoint recursive_casts_placed (rargs : list nat) (fixed depth : nat)
    (raw : Ast.term) (under_cast : bool) (pending : list Ast.term) {struct raw} : bool :=
  let check depth t := recursive_casts_placed rargs fixed depth t false [] in
  match raw with
  | Ast.tRel index =>
      match P.recursive_argument_position rargs depth index with
      | None => true
      | Some rarg =>
          (negb under_cast || (rarg <? #|pending|)) &&
          forallb (fun position =>
            option_default cast_free_head (nth_error pending position) true)
            (rarg :: seq 0 fixed)
      end
  | Ast.tCast body _ _ => recursive_casts_placed rargs fixed depth body true []
  | Ast.tApp head args =>
      forallb (check depth) args &&
      recursive_casts_placed rargs fixed depth head under_cast (args ++ pending)
  | Ast.tProd _ A B | Ast.tLambda _ A B => check depth A && check (S depth) B
  | Ast.tLetIn _ value A body => check depth value && check depth A && check (S depth) body
  | Ast.tCase _ p scrutinee branches =>
      Ast.test_predicate (fun _ => true) (check depth) (check (depth + #|Ast.pcontext p|)) p &&
      check depth scrutinee &&
      forallb (fun br => check (depth + #|Ast.bcontext br|) br.(Ast.bbody)) branches
  | Ast.tFix nested _ | Ast.tCoFix nested _ =>
      forallb (TemplateBasicAst.test_def (check depth) (check (depth + #|nested|))) nested
  | Ast.tProj _ t | Ast.tStr _ _ t => check depth t
  | Ast.tEvar _ args => forallb (check depth) args
  | Ast.tArray _ items default A =>
      forallb (check depth) items && check depth default && check depth A
  | _ => true
  end.

Local Lemma recursive_casts_placed_mkApps rargs fixed depth head args under_cast pending :
  recursive_casts_placed rargs fixed depth (Ast.mkApps head args) under_cast pending =
  (forallb (fun arg => recursive_casts_placed rargs fixed depth arg false []) args &&
   recursive_casts_placed rargs fixed depth head under_cast (args ++ pending)).
Proof.
  destruct args as [|arg args]; [reflexivity|].
  destruct head; try reflexivity.
  cbn [Ast.mkApps recursive_casts_placed].
  rw forallb_app -app_assoc.
  now rw (andb_comm (forallb _ _)) -andb_assoc.
Qed.

Local Lemma template_abstract_not_rel ctx t n :
  t <> Ast.tRel n -> template_abstract ctx t <> Ast.tRel n.
Proof.
  induction ctx as [|[name [value|] ty] ctx ih] in t |- *; cbn [template_abstract]; auto;
    intros _; apply ih; discriminate.
Qed.

Local Lemma cast_view_literal_argument raw n :
  direct_cast_view (staged_completed_view ds)
    (direct_instanceb (global_ext_levels Σ) Σ) raw = Ast.tRel n ->
  cast_free_head raw = true ->
  raw = Ast.tRel n.
Proof.
  destruct raw; cbn [direct_cast_view cast_free_head]; try discriminate; auto.
  - destruct (Ast.isApp raw); [discriminate|].
    destruct args as [|arg args]; [discriminate|].
    intros same _. apply mkApps_rel_inv in same as [impossible _]. discriminate.
  - unfold direct_global_checked_view, direct_global_view.
    destruct direct_saturated; [discriminate|].
    cbn [direct_global_head].
    destruct direct_signature_lookup as [[mib component]|]; [|discriminate].
    destruct direct_instanceb; [|discriminate].
    cbn [fst direct_signature_head].
    intros same _. exfalso. revert same. apply template_abstract_not_rel.
    intros same. apply mkApps_rel_inv in same as [_ impossible]. discriminate.
  - unfold direct_global_checked_view, direct_global_view.
    destruct direct_saturated; [discriminate|].
    cbn [direct_global_head].
    destruct template_constructor as [[mib ctor]|]; [|discriminate].
    destruct direct_instanceb; [|discriminate].
    cbn [fst direct_constructor_head].
    intros same _. exfalso. revert same. apply template_abstract_not_rel.
    intros same. apply mkApps_rel_inv in same as [_ impossible]. discriminate.
Qed.

Local Definition recover_source_prefix raw :=
  P.recover_fixpoint_block Σ.1 (map template_guard_definition (view raw)).

Definition check_casts (raw : TemplateBasicAst.mfixpoint Ast.term) : bool :=
  match recover_source_prefix raw with
  | Some (_, _, _, prefix) =>
      let fixed := prefix.(P.prefix_nfixed) in
      let nuniform := #|prefix.(P.prefix_uniform)| in
      let rargs := map TemplateBasicAst.rarg raw in
      forallb (fun member =>
        cast_targets_avoid 0 #|raw| member.(TemplateBasicAst.dbody) &&
        uniform_cast_targets_avoid nuniform fixed member &&
        recursive_casts_placed rargs fixed 0 member.(TemplateBasicAst.dbody) false []) raw
  | None => false
  end.

Definition check_raw_fix raw := check_casts raw && check_fix ds (view raw).

Local Lemma recover_source_prefix_correct Γ raw defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  view raw = map template_erased_definition defs ->
  recover_source_prefix raw = P.recover_fixpoint_block Σ.1 (map skeleton_def defs).
Proof.
  intros types bodies erased.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  unfold recover_source_prefix. rw erased.
  rw (template_guard_definitions_of_typed injectivity
    (comparison_neutral_injectivity comparison) normalization Γ defs wfΣ
    (All_def_type_c_of types) (All_def_body_c_of bodies)).
  destruct defs as [|d defs]; [reflexivity|].
  unfold P.recover_fixpoint_block, P.read_prefix, P.structural_view.
  cbn [map FixShape.guard_skeleton_def map_def_anon skeleton_def map_def_su dtype rarg].
  have names := PCUICFixElimGuardCorrect.nl_upto_names_gen _ 0 _
    (nl_skeleton_names d.(dtype) 0).
  now rw -names.
Qed.

Local Lemma check_casts_scope Γ raw defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  view raw = map template_erased_definition defs ->
  check_casts raw = true ->
  cast_targets_well_scoped Σ raw defs.
Proof.
  intros types bodies erased accepted.
  unfold check_casts in accepted.
  rw (recover_source_prefix_correct Γ raw defs types bodies erased) in accepted.
  unfold cast_targets_well_scoped.
  destruct (P.recover_fixpoint_block Σ.1 (map skeleton_def defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  split; apply forallb_forall; intros member found;
    have checked := proj1 (forallb_forall _ _) accepted member found;
    move/andP: checked => [/andP [scope uniform] _];
    assumption.
Qed.

(** * Placement of universe lifts on recursive applications *)

Section ReconstructedSpines.

Context (defs : mfixpoint) (fixed : nat) (class : bool).

Local Lemma recursive_argument_position_for_tags (tags : P.subterm_context) index :
  P.recursive_argument_position (map rarg defs) #|tags| index =
  P.is_fix_struct #|defs| defs tags index.
Proof.
  unfold P.recursive_argument_position, P.is_fix_struct.
  rw length_map.
  destruct (_ && _); [now rw nth_error_map|reflexivity].
Qed.

End ReconstructedSpines.

(** The visible recursive calls keep literal fixed arguments during a
    replay of lift movements. The pending spine crosses arity lifts.
    Cached types are checked from their reconstruction evidence. *)
Local Fixpoint visible_spines_placed_rargs (rargs : list nat) (fixed : nat)
    (provisional : bool) depth (t : term)
    (pending : list term) {struct t} : bool :=
  let check depth t := visible_spines_placed_rargs rargs fixed false depth t [] in
  match t with
  | tRel index =>
      match P.recursive_argument_position rargs depth index with
      | Some rarg => (rarg <? #|pending|) && P.check_fixed_prefix depth fixed pending
      | None => true
      end
  | tApp _ _ _ _ _ f a =>
      check depth a && visible_spines_placed_rargs rargs fixed provisional depth f (a :: pending)
  | tLambda _ _ _ A _ body | tProd _ _ _ A body =>
      check depth A && check (S depth) body
  | tLetIn _ _ v A body _ => check depth v && check depth A && check (S depth) body
  | tStr _ _ t => check depth t
  | tUp _ _ t | tUpA _ _ t =>
      visible_spines_placed_rargs rargs fixed provisional depth t (if provisional then pending else [])
  | tCase _ p c brs =>
      forallb (check depth) p.(pparams) && forallb (check depth) p.(pindices) &&
      check (depth + #|p.(pcontext)|) p.(preturn) && check depth c &&
      forallb (fun b => check (depth + #|b.(bcontext)|) b.(bbody)) brs
  | tProj _ _ _ _ c => check depth c
  | tFix nested _ | tCoFix nested _ =>
      forallb (fun d => check depth d.(dtype) &&
        check (depth + #|nested|) d.(dbody)) nested
  | tInd _ _ args | tConstruct _ _ _ args => forallb (check depth) args
  | tPrim p => test_prim (check depth) p
  | tVar _ | tEvar _ _ | tSort _ | tConst _ _ | tNat _ _ => true
  end.

(** The application proof only uses the certified head reduction. *)
Local Lemma staged_premguard_head_complete Γ A s :
  Σ ⨾ Γ ⊢ A : tSort s ->
  exists H,
    @TemplateConversionBackend.template_backend_run (staged_completed_view ds) (template_universes Σ)
      (staged_split_backend ds (template_universes Σ))
      (TemplateConversionTwoContexts.split_local (TemplateConversionPartial.request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) *
      TypingCertificates.whnf Σ Γ H * TypingCertificates.whred Σ Γ A H ∥.
Proof.
  intro sorted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  destruct (staged_type_head_total_with_reduction wfΣ injectivity
    (comparison_neutral_injectivity comparison) normalization comparison ds translated Γ A s sorted)
    as [H [[[converted normal] reduced] computed]].
  exists H. split.
  - exact (staged_split_graph_value _ _ _ _ computed).
  - apply sq. exact ((((conv_typing wfΣ _ _ _ _ converted).2, converted), normal), reduced).
Qed.

Local Definition member_lifts_placed (defs : mfixpoint) prefix (d : def sort term) :=
  visible_spines_placed_rargs (map rarg defs) prefix.(P.prefix_nfixed) false 0 d.(dbody) [] = true.

Local Definition lifts_placed (defs : mfixpoint) :=
  forall kn mib u prefix,
    P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
    All (member_lifts_placed defs prefix) defs.


(** * Guarded occurrences in annotations *)

Section GuardedAnnotations.

(** The tag context describes descent, while the typing context supplies
    the declarations of the corresponding binders. A branch tag may
    retain a declaration schema whose parameters are instantiated only
    in the typing context. *)
Record reconstructed_guard_context Γ defs fixed class
    (tags : P.subterm_context) (locals : context) : Prop := {
  reconstruction_tag_depth : #|locals| = #|tags|;
  reconstruction_fixed_depth : fixed <= #|tags|;
  reconstruction_relative_types : guarded_relative_types #|defs| defs fixed class tags
    ((Γ ,,, fix_context defs) ,,, locals);
  reconstruction_relative_values : guarded_relative_values #|defs| defs fixed class tags
    ((Γ ,,, fix_context defs) ,,, locals)
}.

Local Lemma reconstructed_guard_context_cons Γ defs fixed class tags locals decl tag :
  reconstructed_guard_context Γ defs fixed class tags locals ->
  P.check_annotated_body #|defs| defs fixed class tags decl.(decl_type) [] = true ->
  (forall value, decl.(decl_body) = Some value ->
    P.check_annotated_body #|defs| defs fixed class tags value [] = true) ->
  reconstructed_guard_context Γ defs fixed class (tags ,, (decl, tag)) (locals ,, decl).
Proof.
  intros [depth fixed_depth types values] type_ok value_ok.
  constructor.
  - cbn. now rw depth.
  - cbn. lia.
  - now apply guarded_relative_types_cons.
  - now apply guarded_relative_values_cons.
Qed.

Local Lemma reconstructed_guard_context_branch Γ defs fixed class tags locals ci p br k md id cd
    branch_tags :
  reconstructed_guard_context Γ defs fixed class tags locals ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  #|branch_tags| = #|br.(bcontext)| ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t [])
    p.(pparams) = true ->
  reconstructed_guard_context Γ defs fixed class (branch_tags ++ tags)
    (locals ,,, inst_case_branch_context p br).
Proof.
  intros [depth fixed_depth types values] declared predicate cache count pars.
  destruct (guarded_case_branch_locals wfΣ #|defs| defs fixed class tags
    ((Γ ,,, fix_context defs) ,,, locals) ci p br k md id cd branch_tags
    declared predicate cache count fixed_depth values types pars) as [branch_values branch_types].
  constructor.
  - now rw /app_context !length_app inst_case_branch_context_length count depth.
  - rw length_app. lia.
  - now rw app_context_assoc.
  - now rw app_context_assoc.
Qed.

Local Lemma reconstructed_common_classes Γ defs d :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.check_fix_shape Σ.1 defs = true ->
  P.check_common_result_class defs = true ->
  In d defs ->
  All (fun e => Sort.is_propositional e.(dsort) = Sort.is_propositional d.(dsort)) defs.
Proof.
  intros types shape shared member.
  rw (common_result_class_from_signature_sorts Γ defs types shape) in shared.
  destruct defs as [|first rest]; [contradiction|].
  move/forallb_forall in shared.
  have class_d := shared _ member.
  have class_d_eq := proj1 (Bool.eqb_true_iff _ _) class_d.
  apply forall_nth_error_All. intros index e found.
  have member_e : In e (first :: rest) by now eapply nth_error_In.
  have class_e := shared _ member_e.
  have class_e_eq := proj1 (Bool.eqb_true_iff _ _) class_e.
  exact (eq_trans (eq_sym class_e_eq) class_d_eq).
Qed.

(** The inferred projection and array types stored in reconstruction
    are the exact types computed by principal type search. *)
Local Lemma reconstructed_projection_guarded Γ p c u pars s T defs fixed class tags :
  Σ ⨾ Γ ⊢ tProj p u pars s c : T ->
  TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
  fixed <= #|tags| ->
  P.check_annotated_body #|defs| defs fixed class tags c [] = true ->
  forallb (fun arg => P.check_annotated_body #|defs| defs fixed class tags arg []) pars = true ->
  P.check_annotated_body #|defs| defs fixed class tags T [] = true.
Proof.
  intros typed computed fixed_scope subject_ok pars_ok.
  destruct (inversion_tProj typed) as
    (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
  pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  apply declared_projection_lookup_gen in found.
  change (lookup_projection Σ p = Some (md, id, cd, pd)) in found.
  cbn [TemplateAnnotationSearch.principal_type] in computed.
  rw found in computed. injection computed as <-.
  exact (check_annotated_projection_type wfΣ #|defs| defs fixed class tags
    p md id cd pd u pars c declared count fixed_scope subject_ok pars_ok).
Qed.

Local Lemma reconstructed_array_type_guarded Γ u A default values T defs fixed class tags :
  TemplateAnnotationSearch.principal_type Σ Γ (array_node u A default values) = Some T ->
  P.check_annotated_body #|defs| defs fixed class tags A [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags T [] = true.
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

(** The visible guard and the annotated entry use the same binder order.
    Entry tags depend only on the number of lambdas and the position of
    the structural argument. *)
Local Lemma entry_skeleton_decomposition nfix depth rarg tags body tags' ci p c brs :
  P.decompose_fix_body nfix depth rarg tags (annotation_skeleton body) =
    Some (tags', tCase ci p c brs) ->
  ∑ ctx entry, (annotated_entry_case (S rarg) body = Some (ctx, entry) ×
    tCase ci p c brs = annotation_skeleton entry) ×
    map snd tags' = P.LargeSubterm :: (repeat P.NotSubterm rarg ++ map snd tags).
Proof.
  have read_case t : annotation_skeleton t = tCase ci p c brs ->
    ∑ entry, annotated_entry_case 0 t = Some ([], entry) ×
      tCase ci p c brs = annotation_skeleton entry.
  { induction t; cbn [annotation_skeleton annotated_entry_case strip_lifts];
      try discriminate; try solve [apply IHt]; try solve [apply IHt2].
    intros h. eexists. split; [reflexivity|symmetry; exact h]. }
  induction rarg in depth, tags, body, tags' |- *;
    induction body in depth, tags, tags' |- *;
    cbn [annotation_skeleton P.decompose_fix_body annotated_entry_case strip_lifts];
    try discriminate; try solve [apply IHbody]; try solve [apply IHbody2].
  all: lazymatch goal with |- context [if ?scope then _ else _] =>
    destruct scope; [|discriminate]
  end.
  - intros [= <- erased].
    destruct (read_case _ erased) as [entry [located same]].
    exists [vass na sA body1], entry. split; [split|reflexivity].
    + fold (annotated_entry_case 0 body3). now rw located.
    + exact same.
  - intros success.
    destruct (IHrarg _ _ _ _ success) as [ctx [entry [[read core_eq] tags_eq]]].
    exists (ctx ++ [vass na sA body1]), entry. split; [split|].
    + change (option_map (fun '(Δ, t) => (Δ ++ [vass na sA body1], t))
        (annotated_entry_case (S rarg) body3) = Some (ctx ++ [vass na sA body1], entry)).
      now rw read.
    + exact core_eq.
    + cbn in tags_eq. rw tags_eq.
      f_equal. clear.
      induction rarg; cbn; [reflexivity|now f_equal].
Qed.

(** The visible branch check depends on the descent tags but does not
    inspect declaration annotations. Replace its erased branch context
    by the one inspected by the PCUIC annotation check. *)
Local Lemma entry_skeleton_branch_guard Σguard defs_skel fixed tags tags'
    ci p c brs :
  map snd tags = map snd tags' ->
  P.check_elim_case Σguard #|defs_skel| defs_skel fixed tags
    (annotation_skeleton (tCase ci p c brs)) = true ->
  forall k br, nth_error brs k = Some br ->
  P.guard_fix_body_spine #|defs_skel| defs_skel fixed
    (P.tag_branch_context Σguard ci k P.StrictSubterm br.(bcontext) ++ tags')
    (annotation_skeleton br.(bbody)) [] = true.
Proof.
  intros aligned checked k br selected.
  cbn [annotation_skeleton P.check_elim_case] in checked.
  destruct (annotation_skeleton c); try discriminate.
  move/andP: checked => [_ branches].
  have at_branch :
     nth_error (mapi
       (P.check_branch (fun Δ t => P.guard_fix_body_spine #|defs_skel| defs_skel fixed Δ t [])
         Σguard tags ci P.StrictSubterm)
       (map (fun b => {| bcontext := erased_context b.(bcontext);
          bbody := annotation_skeleton b.(bbody) |}) brs)) k =
     Some (P.guard_fix_body_spine #|defs_skel| defs_skel fixed
       (P.tag_branch_context Σguard ci k P.StrictSubterm (erased_context br.(bcontext)) ++ tags)
       (annotation_skeleton br.(bbody)) []).
  { now rw nth_error_mapi nth_error_map selected. }
  have passed := nth_error_forallb at_branch branches.
  eapply eq_trans; [|exact passed].
  apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context.
  rw !map_app aligned. f_equal.
  apply PCUICFixPremGuardLemmas.Descent.tag_branch_context_tags.
  now unfold erased_context; rw length_map.
Qed.

Local Lemma entry_match_from_members Σguard defs fixed class expected tags ci p brs :
  ci.(ci_ind) = expected ->
  Sort.is_propositional p.(psort) = class ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t []) p.(pindices) = true ->
  P.check_annotated_body #|defs| defs fixed class
    (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true ->
  (forall k br, nth_error brs k = Some br ->
    P.check_annotated_body #|defs| defs fixed class
      (P.tag_branch_context Σguard ci k P.StrictSubterm br.(bcontext) ++ tags)
      br.(bbody) [] = true) ->
  P.check_entry_case #|defs| defs fixed class Σguard expected tags (tCase ci p (tRel 0) brs) = true.
Proof.
  intros matches sort_matches params indices motive branches.
  have passed : forallb id (mapi
    (P.check_branch (fun Δ t => P.check_annotated_body #|defs| defs fixed class Δ t [])
      Σguard tags ci P.StrictSubterm) brs) = true.
  { apply forallb_forall. intros checked member.
    apply In_nth_error in member as [k selected].
    rw nth_error_mapi in selected.
    destruct (nth_error brs k) as [br|] eqn:branch; [|discriminate].
    injection selected as <-. exact (branches k br branch). }
  subst expected class. cbn [P.check_entry_case].
  now rw eqb_refl Bool.eqb_reflx params indices motive passed.
Qed.



Section VisibleFixedArguments.

Context (defs : mfixpoint) (fixed : nat).

Local Lemma visible_fixed_arguments_moved depth t moved :
  R.application_lift_step t moved ->
  forall pending, visible_spines_placed_rargs (map rarg defs) fixed true depth moved pending = visible_spines_placed_rargs (map rarg defs) fixed true depth t pending.
Proof.
  induction 1; intro pending; cbn [visible_spines_placed_rargs].
  - unfold up_at. destruct (subst0 [a] B'); reflexivity.
  - now apply IHX.
  - now apply IHX.
Qed.

Local Lemma check_fixed_prefix_append depth pending suffix :
  P.check_fixed_prefix depth fixed pending = true ->
  P.check_fixed_prefix depth fixed (pending ++ suffix) = true.
Proof.
  unfold P.check_fixed_prefix. move/forallb_forall => checked.
  apply forallb_forall. intros slot in_prefix.
  specialize (checked slot in_prefix).
  destruct (nth_error pending slot) as [argument|] eqn:found; [|discriminate].
  have inside : slot < #|pending| by apply nth_error_Some; rw found; discriminate.
  now rw nth_error_app1 // found.
Qed.

Local Lemma visible_spines_placed_promote t :
  forall mode depth pending suffix,
    visible_spines_placed_rargs (map rarg defs) fixed false depth t pending = true ->
    visible_spines_placed_rargs (map rarg defs) fixed mode depth t (pending ++ suffix) = true.
Proof.
  induction t; intros mode depth pending suffix placed;
    cbn [visible_spines_placed_rargs] in placed |- *; try exact placed.
  - destruct (P.recursive_argument_position (map rarg defs) depth n);
      [|reflexivity].
    move/andP: placed => [/Nat.ltb_lt enough fixed_ok].
    apply/andP. split; [apply Nat.ltb_lt; rw length_app; lia|].
    now apply check_fixed_prefix_append.
  - exact (IHt mode depth [] (if mode then pending ++ suffix else []) placed).
  - move/andP: placed => [arg_ok head_ok]. apply/andP. split; [exact arg_ok|].
    exact (IHt3 mode depth (t4 :: pending) suffix head_ok).
  - exact (IHt2 mode depth [] (if mode then pending ++ suffix else []) placed).
Qed.

Local Lemma strict_placement_moves_outward depth t moved :
  R.application_lift_step t moved ->
  forall pending,
    visible_spines_placed_rargs (map rarg defs) fixed false depth t pending = true ->
    visible_spines_placed_rargs (map rarg defs) fixed false depth moved pending = true.
Proof.
  induction 1; intros pending placed; cbn [visible_spines_placed_rargs] in placed |- *.
  - move/andP: placed => [arg_ok head_ok].
    have applied := visible_spines_placed_promote f false depth [] [a] head_ok.
    unfold up_at. destruct (subst0 [a] B'); cbn [visible_spines_placed_rargs];
      now rw arg_ok applied.
  - exact (IHX [] placed).
  - exact (IHX [] placed).
Qed.

Context (class : bool).

Local Lemma visible_placed_application_head_checked (t : term) :
  forall tags pending suffix,
    visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t (map fst pending) = true ->
    check_application_head #|defs| defs fixed class tags t (pending ++ suffix) = true ->
    P.check_annotated_body #|defs| defs fixed class tags t pending = true.
Proof.
  induction t; intros tags pending suffix placed checked; try exact checked.
  - cbn [visible_spines_placed_rargs] in placed.
    rw recursive_argument_position_for_tags in placed.
    cbn [check_application_head P.check_annotated_body] in checked |- *.
    destruct (P.is_fix_struct #|defs| defs tags n) as [rarg|]; [|reflexivity].
    move/andP: placed => [/Nat.ltb_lt reaches fixed_ok].
    rw length_map in reaches.
    unfold P.check_recursive_call in checked |- *.
    destruct (nth_error pending rarg) as [[structural result_sort]|] eqn:found.
    2: { apply nth_error_None in found. lia. }
    rw nth_error_app1 // found in checked.
    rw fixed_ok.
    move/andP: checked => [/andP [_ smaller] sorts].
    have prefix : firstn (S rarg) (pending ++ suffix) = firstn (S rarg) pending.
    { have offset : S rarg - #|pending| = 0 by lia.
      now rw firstn_app offset /= app_nil_r. }
    now rw smaller -prefix.
  - change (P.check_annotated_body #|defs| defs fixed class tags t [] = true).
    exact (IHt tags [] [] placed checked).
  - cbn [visible_spines_placed_rargs map] in placed.
    cbn [check_application_head P.check_annotated_body] in checked |- *.
    move/andP: placed => [_ function_placed].
    move/andP: checked => [annotations function_checked].
    apply/andP. split; [exact annotations|].
    exact (IHt3 tags ((t4, sB) :: pending) suffix function_placed function_checked).
  - cbn [visible_spines_placed_rargs] in placed.
    cbn [check_application_head P.check_annotated_body] in checked |- *.
    move/andP: checked => [arity_checked body_checked].
    apply/andP. split; [exact arity_checked|].
    exact (IHt2 tags [] (pending ++ suffix) placed body_checked).
Qed.

End VisibleFixedArguments.

Section PendingFixedArguments.

Context (defs : mfixpoint) (fixed : nat).

(** Count arguments already applied to the recursive head. A lift keeps
    the current position even before it moves across an application. *)
Local Fixpoint recursive_application_position (tags : P.subterm_context) (t : term) : option nat :=
  match t with
  | tRel index => option_map (fun _ => 0) (P.is_fix_struct #|defs| defs tags index)
  | tApp _ _ _ _ _ f _ => option_map S (recursive_application_position tags f)
  | tUp _ _ f | tUpA _ _ f => recursive_application_position tags f
  | _ => None
  end.

Local Lemma recursive_application_position_skeleton tags t :
  recursive_application_position tags (annotation_skeleton t) =
  recursive_application_position tags t.
Proof.
  induction t; cbn [annotation_skeleton recursive_application_position];
    try reflexivity; try assumption. now rw IHt3.
Qed.

Local Lemma guarded_pending_fixed_argument tags source spine position offset :
  recursive_application_position tags source = Some position ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton source) spine = true ->
  position + offset < fixed ->
  nth_error spine offset = Some (tRel (#|tags| - S (position + offset))).
Proof.
  induction source in spine, position, offset |- *;
    cbn [recursive_application_position] in *; try discriminate.
  - cbn [P.guard_fix_body_spine annotation_skeleton].
    destruct (P.is_fix_struct #|defs| defs tags n) as [rarg|]; [|discriminate].
    intros [= <-]. move/andP => [fixed_prefix _] within.
    unfold P.check_fixed_prefix in fixed_prefix.
    have member : In offset (seq 0 fixed) by apply in_seq; lia.
    have checked := proj1 (forallb_forall _ _) fixed_prefix offset member.
    destruct (nth_error spine offset) as [candidate|]; [|discriminate].
    destruct candidate; try discriminate.
    apply eqb_eq in checked. now subst.
  - exact (IHsource _ _ _).
  - intros recursive guarded within.
    cbn [P.guard_fix_body_spine annotation_skeleton] in guarded.
    move/andP: guarded => [_ guarded].
    destruct (recursive_application_position tags source3) as [preceding|]; [|discriminate].
    injection recursive as <-.
    have shift : preceding + S offset = S preceding + offset by lia.
    have selected := IHsource3 _ preceding (S offset) eq_refl guarded ltac:(now rw shift).
    cbn [nth_error] in selected. now rw shift in selected.
  - exact (IHsource2 _ _ _).
Qed.

(** The pending list consists of the arguments after the visible source
    applications. Only its slots within the fixed prefix must be literal. *)
Local Definition pending_fixed_arguments_for (tags : P.subterm_context)
    (source : term) (pending : list term) : Prop :=
  forall position offset arg,
    recursive_application_position tags source = Some position ->
    nth_error pending offset = Some arg ->
    position + offset < fixed ->
    arg = tRel (#|tags| - S (position + offset)).

End PendingFixedArguments.

Section ReconstructedRelative.

Context (defs : mfixpoint) (fixed : nat) (class : bool).

(** The typed continuation carries all the application sorts, while the
    skeleton guard supplies the structural descent. The one extra input
    for the exact annotation is the literal fixed prefix. *)
Local Lemma reconstructed_relative_guarded_skeleton Γ locals (tags : P.subterm_context) index
    frames erased_spine result :
  let body_context := (Γ ,,, fix_context defs) ,,, locals in
  #|locals| = #|tags| ->
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (fun d => Sort.is_propositional d.(dsort) = class) defs ->
  Σ ⨾ body_context ⊢ mkApps (tRel index) frames : result ->
  map (fun frame => annotation_skeleton frame.(aa_arg)) frames = erased_spine ->
  P.guard_fix_body_spine #|defs| defs fixed tags (tRel index) erased_spine = true ->
  (P.is_fix_struct #|defs| defs tags index <> None ->
    P.check_fixed_prefix #|tags| fixed (map aa_arg frames) = true) ->
  check_application_head #|defs| defs fixed class tags (tRel index)
    (map (fun frame => (frame.(aa_arg), frame.(aa_scod))) frames) = true.
Proof.
  cbv zeta.
  intros depth shaped types classes typed_spine erased source fixed_args.
  pose body_context := (Γ ,,, fix_context defs) ,,, locals.
  fold body_context in typed_spine.
  cbn [check_application_head P.check_annotated_body P.guard_fix_body_spine] in source |- *.
  destruct (P.is_fix_struct #|defs| defs tags index) as [structural_slot|] eqn:recursive; [|reflexivity].
  rw -erased nth_error_map in source.
  destruct (nth_error frames structural_slot) as [selected|] eqn:at_frame; [|now rw andb_false_r in source].
  cbn [option_map] in source. move/andP: source => [_ smaller].
  destruct (recursive_variable_declaration Γ locals defs tags index structural_slot depth recursive)
    as [member [position [decl [[[found structural] lookup] lowered]]]].
  have local := typing_wf_local typed_spine.
  have typed_head := type_Rel Σ body_context index decl local lookup.
  rw lowered in typed_head.
  have sorted : Σ ⨾ body_context ⊢ lift0 (#|locals| + #|defs|) member.(dtype) : tSort member.(dsort).
  { have context_eq : body_context = Γ ,,, (locals ++ fix_context defs).
    { unfold body_context, app_context. now rw -app_assoc. }
    rw context_eq -fix_context_length -length_app.
    apply (recursive_lifted_type wfΣ); [now rw -context_eq|].
    exact (All_nth_error _ _ _ _ _ types found). }
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  have at_structural : nth_error frames member.(rarg) = Some selected by now rw structural.
  destruct (typed_recursive_structural_argument wfΣ normalization injectivity
    body_context defs (tRel index) frames result position member selected
    (#|locals| + #|defs|) shaped found typed_head typed_spine at_structural)
    as [ind [u [indices typed_arg]]].
  rw -(All_nth_error _ _ _ _ _ classes found).
  exact (check_typed_recursive_call body_context tags fixed structural_slot _ frames _ _ result selected ind u indices
    typed_head sorted typed_spine at_frame typed_arg (fixed_args ltac:(congruence)) smaller).
Qed.

End ReconstructedRelative.

Section ReconstructedApplication.

Context (defs : mfixpoint) (fixed : nat) (class : bool).

Local Lemma reconstructed_application_guarded Γ tags na sa sb A B f a F pending :
  fixed <= #|tags| ->
  guarded_relative_values #|defs| defs fixed class tags Γ ->
  R.head_exposure (Σ := Σ) Γ F (tProd na sa sb A B) ->
  P.check_annotated_body #|defs| defs fixed class tags F [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags a [] = true ->
  check_application_head #|defs| defs fixed class tags f ((a, sb) :: pending) = true ->
  check_application_head #|defs| defs fixed class tags (tApp na sa sb A B f a) pending = true /\
  P.check_annotated_body #|defs| defs fixed class tags (subst0 [a] B) [] = true.
Proof.
  intros fixed_scope ctx_ok exposed guarded_F guarded_a guarded_f.
  have guarded_product := @check_annotated_body_head_exposure cf P.prem_guard_checker
    pc pst PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ #|defs| defs fixed class tags
    fixed_scope Γ ctx_ok F (tProd na sa sb A B) [] exposed guarded_F.
  cbn [P.check_annotated_body] in guarded_product.
  move/andP: guarded_product => [guarded_A guarded_B].
  split.
  - change (((P.check_annotated_body #|defs| defs fixed class tags A [] &&
      P.check_annotated_body #|defs| defs fixed class
        (tags ,, (vass na sa A, P.NotSubterm)) B []) &&
      P.check_annotated_body #|defs| defs fixed class tags a []) &&
      check_application_head #|defs| defs fixed class tags f ((a, sb) :: pending) = true).
    apply/andP. split; [|exact guarded_f].
    apply/andP. split; [|exact guarded_a].
    apply/andP. split; [exact guarded_A|exact guarded_B].
  - exact (check_annotated_body_subst_local #|defs| defs fixed class B tags
      (vass na sa A) a fixed_scope guarded_a [] [] [] eq_refl guarded_B).
Qed.

Local Lemma reconstructed_exposed_arity_guarded Γ X A :
  TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ X A ->
  forall tags, fixed <= #|tags| ->
  guarded_relative_values #|defs| defs fixed class tags Γ ->
  P.check_annotated_body #|defs| defs fixed class tags X [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags A [] = true.
Proof.
  induction 1 as [Γ X s related|Γ X name sA sB sC A B C reduced exposed IH];
    intros tags fixed_scope ctx_ok guarded_X.
  - reflexivity.
  - have guarded_product := @check_annotated_body_whred cf P.prem_guard_checker
      pc pst PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ #|defs| defs fixed class tags
      fixed_scope _ ctx_ok X (tProd name sA sB A B) [] reduced guarded_X.
    cbn [P.check_annotated_body] in guarded_product |- *.
    move/andP: guarded_product => [guarded_A guarded_B].
    apply/andP. split; [exact guarded_A|].
    apply IH; [cbn; lia| |exact guarded_B].
    eapply guarded_relative_values_cons; [exact fixed_scope|exact ctx_ok|discriminate].
Qed.

End ReconstructedApplication.

Section ScopedVisibleSpines.
Context (defs : mfixpoint) (fixed : nat).

Local Lemma scoped_visible_spines_placed t :
  forall mode depth pending,
    on_free_vars (entry_prefix_scope depth #|defs|) (annotation_skeleton t) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed mode depth t pending = true.
Proof.
  induction t using term_forall_list_ind; intros mode depth pending scoped;
    cbn [visible_spines_placed_rargs annotation_skeleton on_free_vars] in scoped |- *;
    try reflexivity.
  - unfold P.recursive_argument_position. rw length_map.
    unfold entry_prefix_scope in scoped.
    move/orP: scoped => [/Nat.ltb_lt below | /Nat.leb_le above].
    + have e : (depth <=? n) = false by apply Nat.leb_gt; lia.
      now rw e.
    + have e : (n <? depth + #|defs|) = false by apply Nat.ltb_ge; lia.
      now rw e andb_false_r.
  Local Ltac shift_visible_scope checked :=
    rw (on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)) in checked;
    try change (1 + ?depth)%nat with (S depth) in checked.
  Local Ltac scoped_visible_list hyps ok :=
    rw forallb_map in ok;
    apply forallb_All in ok; apply All_forallb;
    eapply All_impl; [exact (All_prod _ _ _ _ hyps ok)|];
    intros arg [ih scope]; exact (ih false _ [] scope).
  - move/andP: scoped => [domain body]. shift_visible_scope body.
    apply/andP. split; [exact (IHt1 false _ [] domain)|exact (IHt2 false _ [] body)].
  - move/and3P: scoped => [domain _ body]. shift_visible_scope body.
    apply/andP. split; [exact (IHt1 false _ [] domain)|exact (IHt3 false _ [] body)].
  - move/and4P: scoped => [value dtype body _]. shift_visible_scope body.
    apply/andP. split; [apply/andP; split|].
    + exact (IHt1 false _ [] value).
    + exact (IHt2 false _ [] dtype).
    + exact (IHt3 false _ [] body).
  - move/and4P: scoped => [_ _ head arg].
    apply/andP. split; [exact (IHt4 false _ [] arg)|exact (IHt3 mode _ (t4 :: pending) head)].
  - scoped_visible_list X scoped.
  - scoped_visible_list X scoped.
  - destruct X as [params [indices [_ ret]]].
    move/and5P: scoped => [/andP [params_ok indices_ok] ret_ok _ subj_ok branches_ok].
    shift_visible_scope ret_ok. rw length_map Nat.add_comm in ret_ok.
    apply/andP; split; [|].
    + apply/andP; split; [|exact (IHt false _ [] subj_ok)].
      apply/andP; split; [|exact (ret false _ [] ret_ok)].
      apply/andP. split.
      * scoped_visible_list params params_ok.
      * scoped_visible_list indices indices_ok.
    + rw forallb_map in branches_ok.
      apply forallb_All in branches_ok; apply All_forallb.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches_ok)|].
      intros br [[_ ih] scope]. cbn in scope.
      move/andP: scope => [_ body_ok]. shift_visible_scope body_ok.
      rw length_map Nat.add_comm in body_ok. exact (ih false _ [] body_ok).
  - exact (IHt false _ [] scoped).
  - rw length_map forallb_map in scoped.
    apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]; cbn [test_def map_def_su dtype dbody] in *.
    move/andP: scoped_def => [type_ok body_ok].
    shift_visible_scope body_ok. rw Nat.add_comm in body_ok.
    apply/andP. split; [exact (ih_type false _ [] type_ok)|exact (ih_body false _ [] body_ok)].
  - rw length_map forallb_map in scoped.
    apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]; cbn [test_def map_def_su dtype dbody] in *.
    move/andP: scoped_def => [type_ok body_ok].
    shift_visible_scope body_ok. rw Nat.add_comm in body_ok.
    apply/andP. split; [exact (ih_type false _ [] type_ok)|exact (ih_body false _ [] body_ok)].
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [type_ih [default_ih values_ih]].
    move/andP: scoped => [/andP [values_ok default_ok] type_ok].
    apply/andP. split; [apply/andP; split|].
    + scoped_visible_list values_ih values_ok.
    + exact (default_ih false _ [] default_ok).
    + exact (type_ih false _ [] type_ok).
  - exact (IHt mode _ _ scoped).
  - exact (IHt2 mode _ _ scoped).
  - exact (IHt false _ [] scoped).
Qed.

End ScopedVisibleSpines.

Section ReconstructedPending.
Import UntypedSpineNormal TemplateConversionSimulation.
Local Abbreviation pending_arguments :=
  (map (fun frame : app_annot => (frame.(aa_arg), frame.(aa_scod)))).

Local Lemma typed_pending_head Γ frames :
  forall head replacement X result,
    Σ ⨾ Γ ⊢ head : X ->
    Σ ⨾ Γ ⊢ replacement : X ->
    Σ ⨾ Γ ⊢ mkApps head frames : result ->
    Σ ⨾ Γ ⊢ mkApps replacement frames : result.
Proof.
  induction frames as [|frame frames ih]; intros head replacement X result old new pending.
  - cbn [mkApps] in pending |- *.
    exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ old pending) new).
  - cbn [mkApps] in pending |- *.
    destruct (annotated_mkApps_head pending) as [first_type first_typed].
    unfold mkApp in first_typed.
    destruct (inversion_tApp first_typed) as [domain [codomain [head_typed arg_typed]]].
    have new_head : Σ ⨾ Γ ⊢ replacement : tProd frame.(aa_name) frame.(aa_sdom)
        frame.(aa_scod) frame.(aa_dom) frame.(aa_cod).
    { exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ old head_typed) new). }
    eapply ih; [| |exact pending]; unfold mkApp; now eapply type_App.
Qed.

Local Lemma typed_pending_product Γ t frames result :
  Σ ⨾ Γ ⊢ mkApps t frames : result ->
  head_can_take_pending (Σ := Σ) Γ t (pending_arguments frames).
Proof.
  destruct frames as [|first frames]; [intros _; now left|].
  cbn [mkApps]. intros typed.
  destruct (annotated_mkApps_head typed) as [U first_typed].
  unfold mkApp in first_typed.
  right. do 5 eexists. exact (inhabits (annotated_app_head first_typed)).
Qed.
Local Lemma lifted_product_cache (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) Γ arity target subject na sa sb A B :
  Σ ⨾ Γ ⊢ up_at arity target subject : tProd na sa sb A B ->
  ∑ na' sa' sb' A' B' source,
    (arity = tProd na' sa' sb' A' B') × (arity_concl B' = Some source).
Proof.
  destruct arity; cbn [up_at]; intros typed.
  all: try solve [exfalso; exact (typed_lift_not_product wfΣ hInj hNorm typed)].
  all: destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (na' & sa' & sb' & A' & B' & source & sT & sU & arity_eq & typed_body & sorted &
        concl & wf_sort & leq & sorted_lift);
    try discriminate arity_eq.
  do 6 eexists. exact (arity_eq, concl).
Qed.

(** The original argument terms apply to the lower arity with different
    caches. The guard sees the same arguments and propositional classes. *)
Local Lemma lowered_pending_spine Γ frames :
  forall arity target subject result,
    Σ ⨾ Γ ⊢ mkApps (up_at arity target subject) frames : result ->
    ∥ ∑ lowered lower_type,
      (Σ ⨾ Γ ⊢ mkApps subject lowered : lower_type) ×
      (map aa_arg lowered = map aa_arg frames) ×
      (spine_view (pending_arguments lowered) = spine_view (pending_arguments frames)) ∥.
Proof.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
  destruct (kernel_comparison assumptions Σ wfΣ) as [hComparison].
  induction frames as [|frame frames ih]; intros arity target subject result typed.
  - cbn [mkApps] in typed.
    destruct (UntypedSpineNormal.up_at_inner_typed typed) as [lower_type inner].
    apply sq. exists [], lower_type. exact (inner, (eq_refl, eq_refl)).
  - destruct frame as [na sa sb A B arg]. cbn [mkApps mkApp] in typed.
    destruct (annotated_mkApps_head typed) as [intermediate applied].
    destruct (inversion_tApp applied) as [domain [codomain [typed_head typed_arg]]].
    destruct (lifted_product_cache hInj hNorm _ _ _ _ _ _ _ _ _ typed_head)
      as (na' & sa' & sb' & A' & B' & source & -> & concl).
    cbn [up_at] in typed, applied, typed_head.
    pose proof (moved := ComputationalSoundness.upA_beta_step_comparison_sound
      wfΣ hNorm hInj concl applied).
    pose proof (typed_moved := (conv_typing wfΣ _ _ _ _ moved).2).
    pose proof (typed_tail := typed_pending_head Γ frames _ _ _ _ applied typed_moved typed).
    destruct (ih _ _ _ _ typed_tail) as [[lowered [lower_type [lowered_typed [same_args same_spine]]]]].
    pose proof (same_class := @application_lift_codomain_class pc pst cf P.prem_guard_checker
      PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ hNorm hInj hComparison
      Γ na sa sb A B na' sa' sb' A' B' target subject arg intermediate applied).
    apply sq. exists (mk_app_annot na' sa' sb' A' B' arg :: lowered), lower_type.
    split; [exact lowered_typed|split].
    + cbn [map]. now rw same_args.
    + unfold spine_view in *. cbn [map]. now rw same_class same_spine.
Qed.


End ReconstructedPending.

Section ReconstructedLiftCheck.

Context (defs : mfixpoint) (fixed : nat) (class : bool)
  (tags : P.subterm_context).
Local Abbreviation pending_arguments :=
  (map (fun frame : app_annot => (frame.(aa_arg), frame.(aa_scod)))).

Local Lemma reconstructed_checked_lift_guarded Γ arity target subject frames result :
  Σ ⨾ Γ ⊢ mkApps (up_at arity target subject) frames : result ->
  P.check_annotated_body #|defs| defs fixed class tags arity [] = true ->
  (forall lower_frames lower_type,
    Σ ⨾ Γ ⊢ mkApps subject lower_frames : lower_type ->
    map aa_arg lower_frames = map aa_arg frames ->
    check_application_head #|defs| defs fixed class tags subject (pending_arguments lower_frames) = true) ->
  check_application_head #|defs| defs fixed class tags
    (up_at arity target subject) (pending_arguments frames) = true.
Proof.
  intros typed guarded_arity guarded_operand.
  destruct (lowered_pending_spine Γ frames arity target subject result typed)
    as [[lower_frames [lower_type [lower_typed [same_args same_spine]]]]].
  have lower_ok := guarded_operand _ _ lower_typed same_args.
  have operand_ok : check_application_head #|defs| defs fixed class tags
      subject (pending_arguments frames) = true.
  { rw -(check_application_head_view _ _ _ _ _ _ _ _ same_spine). exact lower_ok. }
  destruct arity; cbn [up_at check_application_head]; try now apply/andP; split.
  destruct frames as [|frame frames]; [exact operand_ok|].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
  cbn [mkApps up_at] in typed.
  destruct (annotated_mkApps_head typed) as [U typed_frame].
  exfalso. exact (TemplateConversionSimulation.typed_lift_not_product
    wfΣ hInj hNorm (annotated_app_head typed_frame)).
Qed.

End ReconstructedLiftCheck.

Section GuardedConstructorResult.
Context (nfix : nat) (defs : mfixpoint) (fixed : nat) (class : bool).
Local Lemma guarded_constructor_result Γ tags i k md id cd u args :
  declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  fixed <= #|tags| ->
  All (fun a => P.check_annotated_body nfix defs fixed class tags a [] = true) args ->
  P.check_annotated_body nfix defs fixed class tags (cstr_node_type i md cd u args) [] = true.
Proof.
  intros declared consistent arguments in_scope guarded_arguments.
  have empty_wf : wf_local Σ [] by constructor.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) empty_wf declared consistent).
  have telescope_wf := typing_wf_local conclusion.
  rw app_context_nil_l in telescope_wf.
  have telescope_closed := closed_wf_local wfΣ telescope_wf.
  have telescope_definitions : guarded_context_definitions nfix defs fixed class tags (cstr_telescope i md cd u).
  { pose proof (definitions := guarded_context_definitions_closed_instantiation nfix defs fixed class tags
      (cstr_telescope i md cd u) [] in_scope telescope_closed ltac:(constructor)).
    now rw subst0_context in definitions. }
  pose proof (generated := PCUICCtxInst.ctx_inst_context_subst arguments).
  pose proof (guarded_values := check_annotated_body_context_subst nfix defs fixed class tags _ _ _
    in_scope generated telescope_definitions guarded_arguments).
  have closed_conclusion := subject_closed (wfΣ := wfΣ) conclusion.
  have values_length := context_subst_length generated.
  rw app_context_nil_l values_length in closed_conclusion.
  rw -(PCUICConversionBoundary.cstr_concl_subst consistent generated).
  refine (check_annotated_body_subst_closed_telescope nfix defs fixed class tags [] _ _
    in_scope _ guarded_values).
  now rw Nat.add_0_r.
Qed.

End GuardedConstructorResult.

Section ReconstructedOrdinaryTerms.

Context (ambient : context) (defs : mfixpoint) (fixed : nat) (class : bool).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation guard_term tags t :=
  (P.check_annotated_body #|defs| defs fixed class tags t [] = true).
Local Abbreviation guard_head tags t spine :=
  (check_application_head #|defs| defs fixed class tags t spine = true).
Local Abbreviation push tags decl := (tags ,, (decl, P.NotSubterm)).

Local Lemma reconstructed_relative_type_guarded locals tags index decl :
  reconstructed_guard_context ambient defs fixed class tags locals ->
  nth_error (body_context locals) index = Some decl ->
  guard_term tags (lift0 (S index) decl.(decl_type)).
Proof.
  intros [_ _ types _] lookup. exact (types _ _ lookup).
Qed.

Local Lemma reconstructed_leaf_guarded raw t T tags spine :
  direct_leaf_origin (Σ := Σ) raw t T ->
  guard_head tags t spine /\ guard_term tags T.
Proof.
  intros origin. destruct origin; split; try reflexivity.
  apply check_annotated_body_closed.
  change (closedn 0 (subst_instance inst cb.(cst_type)) = true).
  rw closedn_subst_instance. exact (declared_constant_closed_type (wfΣ := wfΣ) d).
Qed.

Local Lemma reconstructed_product_guarded tags name sa sb A B pending :
  guard_term tags A ->
  guard_term (push tags (vass name sa A)) B ->
  guard_head tags (tProd name sa sb A B) pending /\
  guard_term tags (tSort (Sort.sort_of_product sa sb)).
Proof.
  intros domain codomain. split; [|reflexivity].
  cbn [check_application_head P.check_annotated_body]. now rw domain codomain.
Qed.

Local Lemma reconstructed_lambda_guarded tags name sa sb A B body pending :
  guard_term tags A ->
  guard_term (push tags (vass name sa A)) B ->
  guard_term (push tags (vass name sa A)) body ->
  guard_head tags (tLambda name sa sb A B body) pending /\
  guard_term tags (tProd name sa sb A B).
Proof.
  intros domain codomain body_ok.
  cbn [check_application_head P.check_annotated_body]. now rw domain codomain body_ok.
Qed.

Local Lemma reconstructed_let_guarded tags name sa A B value body pending :
  fixed <= #|tags| ->
  guard_term tags A ->
  guard_term tags value ->
  guard_term (push tags (vdef name sa value A)) B ->
  guard_term (push tags (vdef name sa value A)) body ->
  guard_head tags (tLetIn name sa value A body B) pending /\
  guard_term tags (subst0 [value] B).
Proof.
  intros fixed_scope dtype definition codomain body_ok. split.
  - cbn [check_application_head P.check_annotated_body].
    now rw dtype definition codomain body_ok.
  - exact (check_annotated_body_subst_local #|defs| defs fixed class B tags
      (vdef name sa value A) value fixed_scope definition [] [] [] eq_refl codomain).
Qed.

End ReconstructedOrdinaryTerms.

Section ReconstructedTraceGuard.

Context (ambient : context) (defs : mfixpoint) (fixed : nat) (class : bool).
Context (formed : wf_fixpoint Σ defs)
  (signature_types : All (on_def_type (lift_typing1 (typing Σ)) ambient) defs)
  (result_classes : All (fun d => Sort.is_propositional d.(dsort) = class) defs).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation arguments frames := (map aa_arg frames).
Local Abbreviation guard_spine frames :=
  (map (fun frame : app_annot => (frame.(aa_arg), frame.(aa_scod))) frames).

(** The current term can be an intermediate stage of moving a head
    lift. Its ordinary argument subterms still use the strict check. *)
Local Definition reconstruction_head_guard locals tags raw t : Prop :=
  forall (frames : list app_annot) final_type,
    Σ ⨾ body_context locals ⊢ mkApps t frames : final_type ->
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton t) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| raw = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| t (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags t (guard_spine frames) = true.

Local Definition reconstruction_inference_guard Γ raw t T : Prop :=
  forall locals tags,
    Γ = body_context locals ->
    reconstructed_guard_context ambient defs fixed class tags locals ->
    Σ ⨾ Γ ⊢ t : T ->
    (forall frames final_type,
      Σ ⨾ Γ ⊢ mkApps t frames : final_type ->
      P.guard_fix_body_spine #|defs| defs fixed tags
        (annotation_skeleton t) (map annotation_skeleton (arguments frames)) = true ->
      cast_targets_avoid #|tags| #|defs| raw = true ->
      visible_spines_placed_rargs (map rarg defs) fixed true #|tags| t (arguments frames) = true ->
      P.check_annotated_body #|defs| defs fixed class tags T [] = true) /\
    reconstruction_head_guard locals tags raw t.

Local Definition reconstruction_checking_guard Γ raw t : Prop :=
  forall locals tags,
    Γ = body_context locals ->
    reconstructed_guard_context ambient defs fixed class tags locals ->
    reconstruction_head_guard locals tags raw t.

Local Definition reconstruction_sorting_guard Γ raw t : Prop :=
  forall locals tags,
    Γ = body_context locals ->
    reconstructed_guard_context ambient defs fixed class tags locals ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
    cast_targets_avoid #|tags| #|defs| raw = true ->
    visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t [] = true ->
    P.check_annotated_body #|defs| defs fixed class tags t [] = true.

Local Lemma reconstructed_inference_relative Γ index decl :
  nth_error Γ index = Some decl ->
  reconstruction_inference_guard Γ (Ast.tRel index) (tRel index) (lift0 (S index) decl.(decl_type)).
Proof.
  intros lookup locals tags -> ctx typed. split.
  - intros frames final_type applied shape casts placed.
    exact (reconstructed_relative_type_guarded ambient defs fixed class locals tags index decl ctx lookup).
  - intros frames final_type applied shape casts placed.
    eapply (reconstructed_relative_guarded_skeleton defs fixed class ambient locals tags index
      frames (map annotation_skeleton (arguments frames)) final_type).
    + exact (reconstruction_tag_depth _ _ _ _ _ _ ctx).
    + exact formed.
    + exact signature_types.
    + exact result_classes.
    + exact applied.
    + now rw map_map.
    + exact shape.
    + intro recursive.
      cbn [visible_spines_placed_rargs] in placed.
      rw recursive_argument_position_for_tags in placed.
      destruct (P.is_fix_struct #|defs| defs tags index); [|contradiction].
      exact (proj2 (andb_prop _ _ placed)).
Qed.

Local Lemma reconstructed_inference_leaf Γ raw t T :
  direct_leaf_origin (Σ := Σ) raw t T ->
  reconstruction_inference_guard Γ raw t T.
Proof.
  intros origin locals tags -> ctx typed. split.
  - intros frames final_type applied shape casts placed.
    exact (proj2 (reconstructed_leaf_guarded defs fixed class raw t T tags [] origin)).
  - intros frames final_type applied shape casts placed.
    exact (proj1 (reconstructed_leaf_guarded defs fixed class raw t T tags _ origin)).
Qed.

Local Lemma reconstructed_inference_universe Γ s :
  reconstruction_inference_guard Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)).
Proof. intros locals tags _ _ _. split; intros frames result applied shape casts placed; reflexivity. Qed.

Local Lemma reconstructed_checked_term locals tags raw t T :
  reconstruction_checking_guard (body_context locals) raw t ->
  reconstructed_guard_context ambient defs fixed class tags locals ->
  Σ ⨾ body_context locals ⊢ t : T ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
  cast_targets_avoid #|tags| #|defs| raw = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags t [] = true.
Proof.
  intros check ctx typed shape casts placed.
  apply (visible_placed_application_head_checked defs fixed class t tags [] [] placed).
  apply (check locals tags eq_refl ctx [] T typed shape casts).
  exact (visible_spines_placed_promote defs fixed t true #|tags| [] [] placed).
Qed.

Local Lemma reconstructed_sorting_from_inference Γ raw t T s :
  derives (ej_infer Γ raw t T) ->
  Σ ⨾ Γ ⊢ t : tSort s ->
  reconstruction_inference_guard Γ raw t T ->
  reconstruction_sorting_guard Γ raw t.
Proof.
  intros trace typed IH locals tags -> ctx shape casts placed.
  have inferred := direct_inference_trace_typing _ _ _ _ trace _ typed.
  destruct (IH locals tags eq_refl ctx inferred) as [_ head].
  apply (visible_placed_application_head_checked defs fixed class t tags [] [] placed).
  apply (head [] T inferred shape casts).
  exact (visible_spines_placed_promote defs fixed t true #|tags| [] [] placed).
Qed.

Local Lemma guard_cast_targets_mkApps depth width head args :
  cast_targets_avoid depth width (Ast.mkApps head args) =
  (cast_targets_avoid depth width head && forallb (cast_targets_avoid depth width) args).
Proof.
  destruct args as [|a args]; [now rw andb_true_r|].
  destruct head; try reflexivity.
  cbn [Ast.mkApps cast_targets_avoid].
  now rw forallb_app andb_assoc.
Qed.

Local Lemma reconstructed_inference_application Γ raw_fun raw_arg f a F name sa sb A B :
  derives (ej_infer Γ raw_fun f F) ->
  reconstruction_inference_guard Γ raw_fun f F ->
  reconstruction_checking_guard Γ raw_arg a ->
  R.head_exposure (Σ := Σ) Γ F (tProd name sa sb A B) ->
  reconstruction_inference_guard Γ (Ast.mkApps raw_fun [raw_arg])
    (tApp name sa sb A B f a) (subst0 [a] B).
Proof.
  intros trace_f ih_f ih_arg exposed locals tags -> ctx typed.
  destruct (inversion_tApp typed) as [domain [codomain [typed_f typed_a]]].
  have inferred_f := direct_inference_trace_typing _ _ _ _ trace_f _ typed_f.
  destruct (ih_f locals tags eq_refl ctx inferred_f) as [f_type f_head].
  have application_guard frames result :
    Σ ⨾ body_context locals ⊢ mkApps (tApp name sa sb A B f a) frames : result ->
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tApp name sa sb A B f a)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.mkApps raw_fun [raw_arg]) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tApp name sa sb A B f a) (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags (tApp name sa sb A B f a)
      (guard_spine frames) = true /\
    P.check_annotated_body #|defs| defs fixed class tags (subst0 [a] B) [] = true.
  { intros applied shape casts placed.
    cbn [P.guard_fix_body_spine annotation_skeleton] in shape.
    move/andP: shape => [arg_shape fun_shape].
    rw guard_cast_targets_mkApps /= andb_true_r in casts.
    move/andP: casts => [fun_casts arg_casts].
    cbn [visible_spines_placed_rargs] in placed.
    move/andP: placed => [arg_placed fun_placed].
    have guarded_arg := reconstructed_checked_term locals tags raw_arg a A ih_arg ctx
      typed_a arg_shape arg_casts arg_placed.
    pose frame := mk_app_annot name sa sb A B a.
    have pending : Σ ⨾ body_context locals ⊢ mkApps f (frame :: frames) : result := applied.
    have guarded_F := f_type (frame :: frames) result pending fun_shape fun_casts fun_placed.
    have guarded_head := f_head (frame :: frames) result pending fun_shape fun_casts fun_placed.
    exact (reconstructed_application_guarded defs fixed class _ tags name sa sb A B f a F _
      (reconstruction_fixed_depth _ _ _ _ _ _ ctx)
      (reconstruction_relative_values _ _ _ _ _ _ ctx) exposed guarded_F guarded_arg guarded_head). }
  split.
  - intros frames result applied shape casts placed.
    exact (proj2 (application_guard _ _ applied shape casts placed)).
  - intros frames result applied shape casts placed.
    exact (proj1 (application_guard _ _ applied shape casts placed)).
Qed.

Local Lemma reconstructed_inference_product Γ name raw_A raw_B A B sa sb :
  reconstruction_sorting_guard Γ raw_A A ->
  reconstruction_sorting_guard (Γ ,, vass name sa A) raw_B B ->
  reconstruction_inference_guard Γ (Ast.tProd name raw_A raw_B)
    (tProd name sa sb A B) (tSort (Sort.sort_of_product sa sb)).
Proof.
  intros IH_A IH_B locals tags -> ctx typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts placed.
    cbn [P.guard_fix_body_spine annotation_skeleton] in shape.
    move/andP: shape => [domain_shape codomain_shape].
    move/andP: casts => [domain_casts codomain_casts].
    move/andP: placed => [domain_placed codomain_placed].
    have domain := IH_A locals tags eq_refl ctx domain_shape domain_casts domain_placed.
    pose binder := vass name sa A.
    pose tags' := tags ,, (binder, P.NotSubterm).
    have ctx' := reconstructed_guard_context_cons ambient defs fixed class tags locals binder
      P.NotSubterm ctx domain ltac:(discriminate).
    have shape' : P.guard_fix_body_spine #|defs| defs fixed tags' (annotation_skeleton B) [] = true.
    { eapply eq_trans; [|exact codomain_shape].
      now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context. }
    have codomain := IH_B (locals ,, binder) tags' eq_refl ctx' shape' codomain_casts codomain_placed.
    exact (proj1 (reconstructed_product_guarded defs fixed class tags name sa sb A B _ domain codomain)).
Qed.

Local Lemma reconstructed_inference_lambda Γ name raw_A raw_body A body B sa sb :
  reconstruction_sorting_guard Γ raw_A A ->
  reconstruction_inference_guard (Γ ,, vass name sa A) raw_body body B ->
  reconstruction_inference_guard Γ (Ast.tLambda name raw_A raw_body)
    (tLambda name sa sb A B body) (tProd name sa sb A B).
Proof.
  intros IH_A IH_body locals tags -> ctx typed.
  destruct (inversion_tLambda typed) as [_ [_ typed_body]].
  have body_parts frames :
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tLambda name sa sb A B body)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tLambda name raw_A raw_body) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tLambda name sa sb A B body) (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags (tLambda name sa sb A B body)
      (guard_spine frames) = true /\
    P.check_annotated_body #|defs| defs fixed class tags (tProd name sa sb A B) [] = true.
  { intros shape casts placed.
    cbn [P.guard_fix_body_spine annotation_skeleton] in shape.
    move/andP: shape => [domain_shape body_shape].
    move/andP: casts => [domain_casts body_casts].
    move/andP: placed => [domain_placed body_placed].
    have domain := IH_A locals tags eq_refl ctx domain_shape domain_casts domain_placed.
    pose binder := vass name sa A.
    pose tags' := tags ,, (binder, P.NotSubterm).
    have ctx' := reconstructed_guard_context_cons ambient defs fixed class tags locals binder
      P.NotSubterm ctx domain ltac:(discriminate).
    have shape' : P.guard_fix_body_spine #|defs| defs fixed tags' (annotation_skeleton body) [] = true.
    { eapply eq_trans; [|exact body_shape].
      now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context. }
    have placed' := visible_spines_placed_promote defs fixed body true (S #|tags|) [] [] body_placed.
    destruct (IH_body (locals ,, binder) tags' eq_refl ctx' typed_body) as [inferred head].
    have codomain := inferred [] B typed_body shape' body_casts placed'.
    have body_guard := visible_placed_application_head_checked defs fixed class body tags' [] []
      body_placed (head [] B typed_body shape' body_casts placed').
    exact (reconstructed_lambda_guarded defs fixed class tags name sa sb A B body _
      domain codomain body_guard). }
  split.
  - intros frames result applied shape casts placed. exact (proj2 (body_parts _ shape casts placed)).
  - intros frames result applied shape casts placed. exact (proj1 (body_parts _ shape casts placed)).
Qed.

Local Lemma reconstructed_inference_let Γ name raw_value raw_A raw_body value A body B sa :
  reconstruction_sorting_guard Γ raw_A A ->
  reconstruction_checking_guard Γ raw_value value ->
  reconstruction_inference_guard (Γ ,, vdef name sa value A) raw_body body B ->
  reconstruction_inference_guard Γ (Ast.tLetIn name raw_value raw_A raw_body)
    (tLetIn name sa value A body B) (subst0 [value] B).
Proof.
  intros IH_A IH_value IH_body locals tags -> ctx typed.
  destruct (inversion_tLetIn typed) as [_ [value_typed [_ body_typed]]].
  have body_parts frames :
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tLetIn name sa value A body B)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tLetIn name raw_value raw_A raw_body) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tLetIn name sa value A body B) (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags (tLetIn name sa value A body B)
      (guard_spine frames) = true /\
    P.check_annotated_body #|defs| defs fixed class tags (subst0 [value] B) [] = true.
  { intros shape casts placed.
    cbn [P.guard_fix_body_spine annotation_skeleton] in shape.
    move/andP: shape => [/andP [value_shape type_shape] body_shape].
    move/andP: casts => [/andP [value_casts type_casts] body_casts].
    move/andP: placed => [/andP [value_placed type_placed] body_placed].
    have dtype := IH_A locals tags eq_refl ctx type_shape type_casts type_placed.
    have definition := reconstructed_checked_term locals tags raw_value value A IH_value ctx
      (unlift_TermTyp value_typed) value_shape value_casts value_placed.
    pose binder := vdef name sa value A.
    pose tags' := tags ,, (binder, P.NotSubterm).
    have ctx' := reconstructed_guard_context_cons ambient defs fixed class tags locals binder
      P.NotSubterm ctx dtype ltac:(now intros _ [= <-]).
    have shape' : P.guard_fix_body_spine #|defs| defs fixed tags' (annotation_skeleton body) [] = true.
    { eapply eq_trans; [|exact body_shape].
      now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context. }
    have placed' := visible_spines_placed_promote defs fixed body true (S #|tags|) [] [] body_placed.
    destruct (IH_body (locals ,, binder) tags' eq_refl ctx' body_typed) as [inferred head].
    have codomain := inferred [] B body_typed shape' body_casts placed'.
    have body_guard := visible_placed_application_head_checked defs fixed class body tags' [] []
      body_placed (head [] B body_typed shape' body_casts placed').
    exact (reconstructed_let_guarded defs fixed class tags name sa A B value body _
      (reconstruction_fixed_depth _ _ _ _ _ _ ctx) dtype definition codomain body_guard). }
  split.
  - intros frames result applied shape casts placed. exact (proj2 (body_parts _ shape casts placed)).
  - intros frames result applied shape casts placed. exact (proj1 (body_parts _ shape casts placed)).
Qed.

Local Lemma reconstructed_inference_projection Γ p raw c F u pars s T :
  derives (ej_infer Γ raw c F) ->
  reconstruction_inference_guard Γ raw c F ->
  R.head_exposure (Σ := Σ) Γ F (tInd p.(proj_ind) u pars) ->
  TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
  reconstruction_inference_guard Γ (Ast.tProj p raw) (tProj p u pars s c) T.
Proof.
  intros trace_c ih_c exposed principal locals tags -> ctx typed.
  destruct (inversion_tProj typed) as
    (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
  have inferred_c := direct_inference_trace_typing _ _ _ _ trace_c _ subject.
  destruct (ih_c locals tags eq_refl ctx inferred_c) as [c_type c_head].
  have projection_guard frames :
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tProj p u pars s c)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tProj p raw) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tProj p u pars s c) (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags (tProj p u pars s c)
      (guard_spine frames) = true /\
    P.check_annotated_body #|defs| defs fixed class tags T [] = true.
  { intros shape casts placement.
    change (visible_spines_placed_rargs (map rarg defs) fixed false #|tags| c [] = true) in placement.
    have provisional := visible_spines_placed_promote defs fixed c true #|tags| [] [] placement.
    have guarded_F := c_type [] F inferred_c shape casts provisional.
    have guarded_c := visible_placed_application_head_checked defs fixed class c tags [] []
      placement (c_head [] F inferred_c shape casts provisional).
    have fixed_scope := reconstruction_fixed_depth _ _ _ _ _ _ ctx.
    have guarded_record := @check_annotated_body_head_exposure cf P.prem_guard_checker
      pc pst PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ #|defs| defs fixed class tags
      fixed_scope _ (reconstruction_relative_values _ _ _ _ _ _ ctx) _ _ [] exposed guarded_F.
    change (forallb (fun arg => P.check_annotated_body #|defs| defs fixed class tags arg []) pars = true)
      in guarded_record.
    split.
    - cbn [check_application_head P.check_annotated_body]. now rw guarded_record guarded_c.
    - exact (reconstructed_projection_guarded _ p c u pars s T defs fixed class tags
        typed principal fixed_scope guarded_c guarded_record). }
  split.
  - intros frames result applied shape casts placed. exact (proj2 (projection_guard _ shape casts placed)).
  - intros frames result applied shape casts placed. exact (proj1 (projection_guard _ shape casts placed)).
Qed.

Local Lemma reconstructed_inference_string Γ n p raw x T :
  derives (ej_infer Γ (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T) ->
  reconstruction_inference_guard Γ (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T ->
  reconstruction_inference_guard Γ (Ast.tStr n p raw)
    (tStr n p x) (PCUICEraseAnnotations.string_type n).
Proof.
  intros trace ih locals tags -> ctx typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts placed.
    destruct (inversion_tStr typed) as [typed_x _].
    have inferred := direct_inference_trace_typing _ _ _ _ trace _ typed_x.
    destruct (ih locals tags eq_refl ctx inferred) as [_ head].
    change (visible_spines_placed_rargs (map rarg defs) fixed false #|tags| x [] = true) in placed.
    have provisional := visible_spines_placed_promote defs fixed x true #|tags| [] [] placed.
    have cast_ok : cast_targets_avoid #|tags| #|defs| (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) = true
      by exact casts.
    exact (visible_placed_application_head_checked defs fixed class x tags [] []
      placed (head [] T inferred shape cast_ok provisional)).
Qed.

Local Lemma reconstructed_inference_array Γ u raw_values raw_default raw_type values default A T :
  derives (ej_check Γ raw_type A (tSort (sType u))) ->
  derives (ej_check Γ raw_default default A) ->
  reconstruction_checking_guard Γ raw_type A ->
  reconstruction_checking_guard Γ raw_default default ->
  All2 (fun r v => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    raw_values values ->
  TemplateAnnotationSearch.principal_type Σ Γ (array_node u A default values) = Some T ->
  reconstruction_inference_guard Γ (Ast.tArray u raw_values raw_default raw_type)
    (array_node u A default values) T.
Proof.
  intros trace_type trace_default ih_type ih_default ih_values principal locals tags -> ctx typed.
  have guarded_values rs xs :
    All2 (fun r v => derives (ej_check (body_context locals) r v A) *
      Box (reconstruction_checking_guard (body_context locals) r v)) rs xs ->
    forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton v) []) xs = true ->
    forallb (cast_targets_avoid #|tags| #|defs|) rs = true ->
    forallb (fun v => visible_spines_placed_rargs (map rarg defs) fixed false #|tags| v []) xs = true ->
    forallb (fun v => P.check_annotated_body #|defs| defs fixed class tags v []) xs = true.
  { induction 1 as [|r v rs xs [trace [ih]] traces IH]; cbn [forallb].
    - reflexivity.
    - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
      move/andP => [placed tail_placed].
      have typed_v := direct_trace_typing _ trace.
      rw (reconstructed_checked_term locals tags r v A ih ctx typed_v shape casts placed).
      exact (IH tail_shape tail_casts tail_placed). }
  have array_guard frames :
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (array_node u A default values)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tArray u raw_values raw_default raw_type) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (array_node u A default values) (arguments frames) = true ->
    check_application_head #|defs| defs fixed class tags (array_node u A default values)
      (guard_spine frames) = true /\
    P.check_annotated_body #|defs| defs fixed class tags T [] = true.
  { intros shape casts placement.
    cbn [array_node annotation_skeleton P.guard_fix_body_spine] in shape.
    rw mapu_prim_equation_4 test_prim_equation_4 in shape.
    cbn [mapu_array_model array_value array_default array_type] in shape.
    rw forallb_map in shape.
    move/andP: shape => [/andP [values_shape default_shape] type_shape].
    move/andP: casts => [/andP [values_casts default_casts] type_casts].
    cbn [visible_spines_placed_rargs array_node] in placement.
    rw test_prim_equation_4 in placement.
    move/andP: placement => [/andP [values_placed default_placed] type_placed].
    have A_ok := reconstructed_checked_term locals tags raw_type A (tSort (sType u)) ih_type
      ctx (direct_trace_typing _ trace_type) type_shape type_casts type_placed.
    have default_ok := reconstructed_checked_term locals tags raw_default default A ih_default
      ctx (direct_trace_typing _ trace_default) default_shape default_casts default_placed.
    have values_ok := guarded_values _ _ ih_values values_shape values_casts values_placed.
    split.
    - cbn [check_application_head P.check_annotated_body array_node].
      rw test_prim_equation_4. now rw values_ok default_ok A_ok.
    - exact (reconstructed_array_type_guarded _ u A default values T defs fixed class tags principal A_ok). }
  split.
  - intros frames result applied shape casts placed. exact (proj2 (array_guard _ shape casts placed)).
  - intros frames result applied shape casts placed. exact (proj1 (array_guard _ shape casts placed)).
Qed.

Local Lemma reconstructed_closed_eta_head tags telescope A s subject pending :
  (forall spine, check_application_head #|defs| defs fixed class tags subject spine =
    P.check_annotated_body #|defs| defs fixed class tags subject spine) ->
  closed (it_mkLambda_or_LetIn telescope A s subject) ->
  check_application_head #|defs| defs fixed class tags
    (it_mkLambda_or_LetIn telescope A s subject) pending = true.
Proof.
  intros plain closed_eta. destruct telescope using List.rev_ind.
  - cbn [it_mkLambda_or_LetIn List.fold_left fst] in closed_eta |- *.
    rewrite plain. now apply check_annotated_body_closed.
  - rw it_mkLambda_or_LetIn_app in closed_eta |- *.
    destruct x as [name [value|] domain binder_sort];
      cbn [it_mkLambda_or_LetIn List.fold_left fst snd mkLambda_or_LetIn decl_body check_application_head];
      now apply check_annotated_body_closed.
Qed.

Local Lemma reconstructed_inference_global Γ raw t T :
  (direct_global_eta_trace (Σ := Σ) raw t T +
    direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] t T)%type ->
  reconstruction_inference_guard Γ raw t T.
Proof.
  intros origin locals tags -> ctx typed.
  destruct (match origin with
    | inl eta => direct_global_eta_closed _ _ _ eta
    | inr saturated => direct_global_empty_closed _ _ _ _ typed saturated
    end) as [closed_t closed_T].
  split; intros frames result applied shape casts placed.
  - now apply check_annotated_body_closed.
  - change (check_application_head #|defs| defs fixed class tags t (guard_spine frames) = true).
    destruct origin as [eta|saturated].
    + destruct eta as [ind u md id decl inst|ind k u md id cd decl inst].
      all: cbv zeta in *.
      all: apply reconstructed_closed_eta_head; [reflexivity|exact closed_t].
    + inversion saturated; subst; cbn [check_application_head];
        now apply check_annotated_body_closed.
Qed.

Local Lemma reconstructed_argument_guards Γ raw values telescope :
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    raw values telescope ->
  forall locals tags,
    Γ = body_context locals ->
    reconstructed_guard_context ambient defs fixed class tags locals ->
    forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton v) []) values = true ->
    forallb (cast_targets_avoid #|tags| #|defs|) raw = true ->
    forallb (fun v => visible_spines_placed_rargs (map rarg defs) fixed false #|tags| v []) values = true ->
    forallb (fun v => P.check_annotated_body #|defs| defs fixed class tags v []) values = true.
Proof.
  induction 1 as [|na s A r rs v values Ξ [trace [ih]] traces IH|na s A b rs values Ξ traces IH];
    intros locals tags -> ctx; cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    move/andP => [placed tail_placed].
    have typed_v := direct_trace_typing _ trace.
    rw (reconstructed_checked_term locals tags r v A ih ctx typed_v shape casts placed).
    now apply (IH locals tags eq_refl ctx).
  - exact (IH locals tags eq_refl ctx).
Qed.

Local Lemma reconstructed_inference_saturated_ind Γ ind u md id raw args :
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    raw args (List.rev (ind_telescope md id u)) ->
  reconstruction_inference_guard Γ (Ast.tApp (Ast.tInd ind u) raw) (tInd ind u args)
    (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros traces locals tags -> ctx typed. split.
  - intros. reflexivity.
  - intros frames result applied shape casts placed.
    cbn [annotation_skeleton P.guard_fix_body_spine] in shape. rw forallb_map in shape.
    exact (reconstructed_argument_guards _ _ _ _ traces locals tags eq_refl ctx shape casts placed).
Qed.

Local Lemma reconstructed_inference_saturated_construct Γ ind k u md id cd raw args :
  declared_constructor Σ (ind, k) md id cd ->
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    raw args (List.rev (cstr_telescope ind md cd u)) ->
  reconstruction_inference_guard Γ (Ast.tApp (Ast.tConstruct ind k u) raw)
    (tConstruct ind k u args) (cstr_node_type ind md cd u args).
Proof.
  intros declared traces locals tags -> ctx typed.
  have guarded_args frames :
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton (tConstruct ind k u args))
      (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tApp (Ast.tConstruct ind k u) raw) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tConstruct ind k u args) (arguments frames) = true ->
    forallb (fun v => P.check_annotated_body #|defs| defs fixed class tags v []) args = true.
  { intros shape casts placed.
    cbn [annotation_skeleton P.guard_fix_body_spine] in shape. rw forallb_map in shape.
    exact (reconstructed_argument_guards _ _ _ _ traces locals tags eq_refl ctx shape casts placed). }
  split; intros frames result applied shape casts placed.
  - have args_ok := guarded_args _ shape casts placed.
    destruct (inversion_tConstruct typed) as [md' [id' [cd' [_ [declared' [instance_ok typed_args]]]]]].
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared) as declared_gen.
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared') as declared_gen'.
    destruct (declared_constructor_inj declared_gen declared_gen') as [-> [-> ->]].
    eapply guarded_constructor_result; [exact declared'|exact instance_ok|exact typed_args|
      exact (reconstruction_fixed_depth _ _ _ _ _ _ ctx)|now apply forallb_All].
  - exact (guarded_args _ shape casts placed).
Qed.

Local Lemma reconstructed_inference_moved Γ raw t moved T :
  R.application_lift_step t moved ->
  Σ ⨾ Γ ⊢ t ≡ moved : T ->
  reconstruction_inference_guard Γ raw t T ->
  reconstruction_inference_guard Γ raw moved T.
Proof.
  intros step converted previous locals tags -> ctx _.
  have [typed_t typed_moved] := conv_typing wfΣ _ _ _ _ converted.
  have [guard_type guard_head] := previous locals tags eq_refl ctx typed_t.
  have same_shape := application_lift_step_skeleton _ _ step.
  split.
  - intros frames final_type applied shape casts placed.
    have typed_frames := typed_pending_head _ frames moved t T final_type typed_moved typed_t applied.
    rw -same_shape in shape.
    rw (visible_fixed_arguments_moved defs fixed _ _ _ step) in placed.
    exact (guard_type frames final_type typed_frames shape casts placed).
  - intros frames final_type applied shape casts placed.
    have typed_frames := typed_pending_head _ frames moved t T final_type typed_moved typed_t applied.
    rw -same_shape in shape.
    rw (visible_fixed_arguments_moved defs fixed _ _ _ step) in placed.
    have guard_before := guard_head frames final_type typed_frames shape casts placed.
    destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
    destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
    destruct (kernel_comparison assumptions Σ wfΣ) as [hComparison].
    exact (@check_application_head_lift_step #|defs| defs fixed class tags
      pc pst cf P.prem_guard_checker PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ
      hNorm hInj hComparison _ t moved step (reconstruction_fixed_depth _ _ _ _ _ _ ctx)
      T (guard_spine frames) typed_t (typed_pending_product _ t frames final_type typed_frames)
      guard_before).
Qed.

Local Lemma reconstructed_checking_from_inference Γ raw t T chosen A :
  derives (ej_infer Γ raw t T) ->
  reconstruction_inference_guard Γ raw t T ->
  ((chosen = t) + (∑ factor : PCUICRaiseLift.raise_factor (Σ := Σ) Γ T A,
      (TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ T factor.π1 ×
      (Chain Σ Γ T A -> False)) *
      (chosen = up_at factor.π1 factor.π2.π2.π1 t))) ->
  Σ ⨾ Γ ⊢ chosen : A ->
  reconstruction_checking_guard Γ raw chosen.
Proof.
  intros trace previous [->|[factor [[exposure _] ->]]] typed locals tags -> ctx
    frames final_type applied shape casts placed.
  - have typed_t := direct_inference_trace_typing _ _ _ _ trace A typed.
    exact ((proj2 (previous locals tags eq_refl ctx typed_t)) frames final_type applied shape casts placed).
  - pose arity := factor.π1.
    pose target := factor.π2.π2.π1.
    change (Σ ⨾ body_context locals ⊢ up_at arity target t : A) in typed.
    change (Σ ⨾ body_context locals ⊢ mkApps (up_at arity target t) frames : final_type) in applied.
    have same_shape : annotation_skeleton (up_at arity target t) = annotation_skeleton t
      by destruct arity.
    have same_placement : forall pending, visible_spines_placed_rargs (map rarg defs) fixed true #|tags|
        (up_at arity target t) pending = visible_spines_placed_rargs (map rarg defs) fixed true #|tags| t pending
      by destruct arity.
    change (P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (up_at arity target t)) (map annotation_skeleton (arguments frames)) = true) in shape.
    change (visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (up_at arity target t)
      (arguments frames) = true) in placed.
    rw same_shape in shape. rw same_placement in placed.
    destruct (lowered_pending_spine _ frames arity target t final_type applied)
      as [[lower [lower_type [lower_typed [same_args same_spine]]]]].
    destruct (UntypedSpineNormal.up_at_inner_typed typed) as [inner_type inner_typed].
    have typed_t := direct_inference_trace_typing _ _ _ _ trace inner_type inner_typed.
    have [guard_type guard_head] := previous locals tags eq_refl ctx typed_t.
    have guarded_T : P.check_annotated_body #|defs| defs fixed class tags T [] = true.
    { apply (guard_type lower lower_type lower_typed); [now rw same_args|exact casts|now rw same_args]. }
    have guarded_arity : P.check_annotated_body #|defs| defs fixed class tags arity [] = true.
    { eapply reconstructed_exposed_arity_guarded; [exact exposure| | |exact guarded_T].
      - exact (reconstruction_fixed_depth _ _ _ _ _ _ ctx).
      - exact (reconstruction_relative_values _ _ _ _ _ _ ctx). }
    eapply (reconstructed_checked_lift_guarded defs fixed class tags _ arity target t frames final_type);
      [exact applied|exact guarded_arity|].
    intros smaller smaller_type smaller_typed smaller_arguments.
    apply (guard_head smaller smaller_type smaller_typed);
      [now rw smaller_arguments|exact casts|now rw smaller_arguments].
Qed.

Local Lemma reconstructed_inference_cast Γ raw kind target a A s :
  derives (ej_sort Γ target A s) ->
  reconstruction_sorting_guard Γ target A ->
  reconstruction_checking_guard Γ raw a ->
  reconstruction_inference_guard Γ (Ast.tCast raw kind target) a A.
Proof.
  intros trace scoped_target checked locals tags -> ctx typed. split.
  - intros frames final_type applied shape casts placed.
    cbn [cast_targets_avoid] in casts. move/andP: casts => [target_scope operand_scope].
    have visible := @annotation_trace_scoped pc pst cf P.prem_guard_checker
      PCUICFixPremGuardCorrect.prem_guard_checker_correct Σ wfΣ
      (staged_completed_view ds) (staged_direct_signatures ds)
      (staged_split_backend ds (template_universes Σ))
      (direct_sortb use_sprop (global_ext_levels Σ))
      (direct_instanceb (global_ext_levels Σ) Σ) oracle
      (ej_sort (body_context locals) target A s) trace #|tags| #|defs| target_scope.
    have shape_target : P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton A) [] = true.
    { pose outside := entry_prefix_scope #|tags| #|defs|.
      pose rename_away i := if outside i then i else #|tags| + #|defs|.
      have avoids : ScopeDescent.guard_outside_window #|tags| #|defs| rename_away.
      { intros i. unfold rename_away, outside, entry_prefix_scope.
        case e: (_ || _); [|right; reflexivity].
        move/orP: e => [/Nat.ltb_lt below | /Nat.leb_le above]; tauto. }
      have same : rename rename_away (annotation_skeleton A) = annotation_skeleton A.
      { transitivity (rename ren_id (annotation_skeleton A)); [|exact (rename_ren_id _)].
        eapply (rename_ext_cond outside); [|exact visible].
        intros i outside_i. unfold rename_away. now rw outside_i. }
      rw -[annotation_skeleton A]same.
      now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_outside. }
    exact (scoped_target locals tags eq_refl ctx shape_target
      (raw_scope_checks_cast_targets _ _ _ target_scope)
      (scoped_visible_spines_placed defs fixed A false #|tags| [] visible)).
  - intros frames final_type applied shape casts placed.
    cbn [cast_targets_avoid] in casts. move/andP: casts => [_ operand_scope].
    exact (checked locals tags eq_refl ctx frames final_type applied shape operand_scope placed).
Qed.

Local Definition reconstruction_branches_guard Γ ci p md id motive offset
    (constructors : list constructor_body) (raw : list (Ast.branch Ast.term)) (branches : list (branch term)) : Prop :=
  forall k br, nth_error branches k = Some br ->
  exists r cd, nth_error raw k = Some r /\ nth_error constructors k = Some cd /\
  Ast.bcontext r = forget_types br.(bcontext) /\
  let branch_context := (case_branch_type ci.(ci_ind) md id p br motive (offset + k) cd).1 in
  reconstruction_checking_guard (Γ ,,, branch_context) r.(Ast.bbody) br.(bbody).

Local Definition reconstruction_block_guard Γ Ξ
    (raw : TemplateBasicAst.mfixpoint Ast.term) (nested : mfixpoint) : Prop :=
  forall k d, nth_error nested k = Some d ->
  exists r, nth_error raw k = Some r /\
    reconstruction_sorting_guard Γ r.(TemplateBasicAst.dtype) d.(dtype) /\
    reconstruction_checking_guard (Γ ,,, Ξ) r.(TemplateBasicAst.dbody) d.(dbody).

Local Definition reconstruction_guarded_judgment (j : elaboration_judgment) : Prop :=
  match j with
  | ej_infer Γ raw t T => reconstruction_inference_guard Γ raw t T
  | ej_sort Γ raw t _ => reconstruction_sorting_guard Γ raw t
  | ej_check Γ raw t _ => reconstruction_checking_guard Γ raw t
  | ej_branches Γ ci p _ md id motive offset cds raw branches =>
      reconstruction_branches_guard Γ ci p md id motive offset cds raw branches
  | ej_mfix Γ Ξ raw nested => reconstruction_block_guard Γ Ξ raw nested
  | _ => True
  end.

Local Definition reconstruction_array_guards Γ A raw values
    (recurse : forall r v, derives (ej_check Γ r v A) ->
      reconstruction_checking_guard Γ r v)
    (trace : All2 (fun r v => derives (ej_check Γ r v A)) raw values) :
  All2 (fun r v => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v)) raw values.
Proof.
  induction trace as [|r v raw values checked tail rest]; constructor.
  - exact (checked, box (recurse r v checked)).
  - exact rest.
Defined.

Local Definition reconstruction_telescope_guards Γ raw values telescope
    (recurse : forall r v A, derives (ej_check Γ r v A) ->
      reconstruction_checking_guard Γ r v)
    (trace : direct_argument_trace (fun r v A => derives (ej_check Γ r v A)) raw values telescope) :
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    raw values telescope.
Proof.
  induction trace as [|na sa A r raw v values Ξ checked tail rest|na sa A b raw values Ξ tail rest].
  - constructor.
  - constructor; [exact (checked, box (recurse r v A checked))|exact rest].
  - now constructor.
Defined.

(** The visible check sees the predicate's uninstantiated binders. The
    reconstruction of its return type uses the instantiated context. *)
Local Lemma reconstructed_guard_context_predicate locals tags ind p md id :
  reconstructed_guard_context ambient defs fixed class tags locals ->
  declared_inductive Σ ind md id ->
  wf_predicate md id p ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id) ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t []) p.(pparams) = true ->
  reconstructed_guard_context ambient defs fixed class (P.tag_context P.NotSubterm p.(pcontext) ++ tags)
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
  have checked : All (fun t => P.check_annotated_body #|defs| defs fixed class tags t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  rw (case_predicate_context_eq cache).
  have count : #|P.tag_context P.NotSubterm p.(pcontext)| = #|inst_case_predicate_context p|
    by now rw Descent.tag_context_length inst_case_predicate_context_length.
  destruct (guarded_relative_tagged_prefix #|defs| defs fixed class tags (body_context locals)
    (inst_case_predicate_context p) _ fixed_depth count values types
    (guarded_context_definitions_closed_instantiation _ _ _ _ _ _ _ fixed_depth closed_inst checked)
    (guarded_context_types_closed_instantiation _ _ _ _ _ _ _ fixed_depth closed_inst checked))
    as [pred_values pred_types].
  constructor.
  - now rw /app_context !length_app count depth.
  - rw length_app. lia.
  - now rw app_context_assoc.
  - now rw app_context_assoc.
Qed.

Local Lemma ordinary_case_skeleton_tags tags ctx body :
  P.guard_fix_body_spine #|defs| defs fixed (P.tag_context P.NotSubterm ctx ++ tags)
    (annotation_skeleton body) [] =
  P.guard_fix_body_spine #|defs| defs fixed (P.tag_context P.NotSubterm (erased_context ctx) ++ tags)
    (annotation_skeleton body) [].
Proof.
  apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context.
  now rw !map_app !Descent.tag_context_tags /erased_context length_map.
Qed.

(** This case uses ordinary match tags. The distinguished match at the
    entry of a PremGuard body is handled separately with descent tags. *)
Local Lemma guarded_reconstructed_case Γ ci rawp rawc rawbrs p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  let motive_context := case_predicate_context ci.(ci_ind) md id p in
  reconstruction_sorting_guard (Γ ,,, motive_context) rawp.(Ast.preturn) p.(preturn) ->
  reconstruction_checking_guard Γ rawc c ->
  reconstruction_branches_guard Γ ci p md id (case_motive motive_context p)
    0 id.(ind_ctors) rawbrs brs ->
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (reconstruction_checking_guard Γ r v))
    (rawp.(Ast.pparams) ++ option_default (fun args => args) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
  reconstruction_inference_guard Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
    (case_type motive_context p p.(pindices) c).
Proof.
  cbv zeta.
  intros declared names motive subject branches args locals tags -> ctx typed.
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
  have guarded_case frames :
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tCase ci p c brs)) (map annotation_skeleton (arguments frames)) = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tCase ci rawp rawc rawbrs) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tCase ci p c brs) (arguments frames) = true ->
    P.check_annotated_body #|defs| defs fixed class tags
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) [] = true /\
    check_application_head #|defs| defs fixed class tags (tCase ci p c brs) (guard_spine frames) = true.
  { intros shape casts placed.
    cbn [annotation_skeleton P.guard_fix_body_spine pparams pindices pcontext preturn] in shape.
    rw !forallb_map in shape.
    move/andP: shape => [/andP [/andP [/andP [shape_params shape_indices] shape_c] shape_return] shape_branches].
    cbn [cast_targets_avoid Ast.test_predicate] in casts.
    move/andP: casts => [/andP [/andP [/andP [casts_params casts_return] casts_indices] casts_c] casts_branches].
    cbn [visible_spines_placed_rargs] in placed.
    move/andP: placed => [/andP [/andP [/andP [placed_params placed_indices] placed_return] placed_c] placed_branches].
    have args_ok := reconstructed_argument_guards _ _ _ _ args locals tags eq_refl ctx.
    rw !forallb_app in args_ok.
    have casts_args : forallb (cast_targets_avoid #|tags| #|defs|)
        (option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
    { destruct rawp.(Ast.pinvert); cbn in *; assumption || reflexivity. }
    have params_indices := args_ok (andb_true_intro (conj shape_params shape_indices))
      (andb_true_intro (conj casts_params casts_args)) (andb_true_intro (conj placed_params placed_indices)).
    move/andP: params_indices => [params_ok indices_ok].
    have subject_ok := reconstructed_checked_term locals tags rawc c _ subject ctx
      typed_subject shape_c casts_c placed_c.
    have return_ctx := reconstructed_guard_context_predicate locals tags _ p md id
      ctx declared pred_wf cache params_ok.
    have return_ok : P.check_annotated_body #|defs| defs fixed class
        (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true.
    { rw -app_context_assoc in motive. apply (motive _ _ eq_refl return_ctx).
      - now rw ordinary_case_skeleton_tags.
      - rw length_app Descent.tag_context_length.
        rw names /forget_types length_map in casts_return. exact casts_return.
      - now rw length_app Descent.tag_context_length Nat.add_comm. }
    split.
    - exact (check_inferred_case_type wfΣ _ ci p c brs md id #|defs| defs fixed class tags
        declared typed (reconstruction_fixed_depth _ _ _ _ _ _ ctx) params_ok indices_ok subject_ok return_ok).
    - cbn [check_application_head P.check_annotated_body].
      rw params_ok indices_ok subject_ok return_ok.
      apply forallb_forall. intros br member.
      apply In_nth_error in member as [k selected].
      destruct (branches k br selected)
        as [r [cd [raw_found [ctor_found [branch_names checked]]]]].
      destruct (All2i_nth_error typed_branches ctor_found selected)
        as [branch_cache [_ [typed_body _]]].
      have ctor : declared_constructor Σ (ci.(ci_ind), k) md id cd by
        (unfold declared_constructor; cbn; now split).
      have branch_ctx := reconstructed_guard_context_branch ambient defs fixed class tags locals
        ci p br k md id cd (P.tag_context P.NotSubterm br.(bcontext)) ctx ctor pred_wf branch_cache
        (Descent.tag_context_length _ _) params_ok.
      cbn [Nat.add] in checked.
      rw case_branch_type_fst (case_branch_context_eq branch_cache) -app_context_assoc in checked typed_body.
      eapply (reconstructed_checked_term _ _ _ _ _ checked branch_ctx typed_body).
      + rw ordinary_case_skeleton_tags. exact (nth_error_forallb selected shape_branches).
      + have scope := nth_error_forallb raw_found casts_branches.
        rw branch_names /forget_types length_map in scope.
        now rw length_app Descent.tag_context_length.
      + rw length_app Descent.tag_context_length Nat.add_comm.
        exact (nth_error_forallb selected placed_branches). }
  split; intros frames result_type applied shape casts placed.
  - exact (proj1 (guarded_case frames shape casts placed)).
  - exact (proj2 (guarded_case frames shape casts placed)).
Qed.

(** The nested signatures are checked outside their own block. Each
    declaration in [fix_context] lifts its signature over the preceding
    declarations, which are all ordinary binders for the outer guard. *)
Local Lemma reconstructed_guard_context_fix tags locals nested :
  reconstructed_guard_context ambient defs fixed class tags locals ->
  forallb (fun d => P.check_annotated_body #|defs| defs fixed class tags d.(dtype) []) nested = true ->
  reconstructed_guard_context ambient defs fixed class
    (P.tag_context P.NotSubterm (fix_context nested) ++ tags)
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
  have lifted := check_annotated_body_lift_prefix #|defs| defs fixed class tags
    (fix_context prefix) d.(dtype) (reconstruction_fixed_depth _ _ _ _ _ _ ctx) signature.
  rw fix_context_length in lifted.
  exact (reconstructed_guard_context_cons ambient defs fixed class _ _
    (vass d.(dname) d.(dsort) (lift0 #|prefix| d.(dtype))) P.NotSubterm
    (ih previous) lifted ltac:(discriminate)).
Qed.

Local Lemma guarded_reconstructed_fixpoint Γ co rs nested n d :
  derives (ej_mfix Γ (fix_context nested) rs nested) ->
  reconstruction_block_guard Γ (fix_context nested) rs nested ->
  nth_error nested n = Some d ->
  Σ ⨾ Γ ⊢ (if co then tCoFix nested n else tFix nested n) : d.(dtype) ->
  reconstruction_inference_guard Γ (if co then Ast.tCoFix rs n else Ast.tFix rs n)
    (if co then tCoFix nested n else tFix nested n) d.(dtype).
Proof.
  intros trace children selected _ locals tags -> ctx _.
  have members := split_block_derivation _ _ _ _ _ _ _ trace.
  have count := All2_length members.
  (* Both fixpoint constructors check the same signatures and bodies,
     independently of the pending application spine. *)
  have block :
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton (tFix nested n)) [] = true ->
    cast_targets_avoid #|tags| #|defs| (Ast.tFix rs n) = true ->
    visible_spines_placed_rargs (map rarg defs) fixed true #|tags| (tFix nested n) [] = true ->
    forallb (fun e => P.check_annotated_body #|defs| defs fixed class tags e.(dtype) [] &&
      P.check_annotated_body #|defs| defs fixed class
        (P.tag_context P.NotSubterm (fix_context nested) ++ tags) e.(dbody) []) nested = true.
  { intros shape casts placed.
    cbn [annotation_skeleton P.guard_fix_body_spine] in shape. rw forallb_map in shape.
    cbn [cast_targets_avoid] in casts. rw count in casts.
    cbn [visible_spines_placed_rargs] in placed.
    have signatures : forallb (fun e =>
      P.check_annotated_body #|defs| defs fixed class tags e.(dtype) []) nested = true.
    { apply forallb_forall. intros e member.
      destruct (In_nth_error _ _ member) as [k found].
      destruct (children k e found) as [r [raw_at [domain _]]].
      exact (domain locals tags eq_refl ctx
        (proj1 (andb_prop _ _ (nth_error_forallb found shape)))
        (proj1 (andb_prop _ _ (nth_error_forallb raw_at casts)))
        (proj1 (andb_prop _ _ (nth_error_forallb found placed)))). }
    have extended := reconstructed_guard_context_fix tags locals nested ctx signatures.
    apply forallb_forall. intros e member.
    destruct (In_nth_error _ _ member) as [k found].
    apply/andP. split; [exact (nth_error_forallb found signatures)|].
    destruct (children k e found) as [r [raw_at [_ body]]].
    destruct (All2_nth_error_Some_r _ _ members found) as [r' [raw_at' rec]].
    rw raw_at in raw_at'. injection raw_at' as <-.
    have typed := direct_trace_typing _ (raw_body_trace _ _ _ _ _ _ _ rec).
    rw -app_context_assoc in body, typed.
    eapply reconstructed_checked_term; [exact body|exact extended|exact typed| | |].
    - eapply eq_trans; [|exact (proj2 (andb_prop _ _ (nth_error_forallb found shape)))].
      apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_context.
      now rw !map_app !Descent.tag_context_tags !fix_context_length length_map.
    - rw length_app Descent.tag_context_length fix_context_length.
      exact (proj2 (andb_prop _ _ (nth_error_forallb raw_at casts))).
    - rw length_app Descent.tag_context_length fix_context_length Nat.add_comm.
      exact (proj2 (andb_prop _ _ (nth_error_forallb found placed))). }
  split; intros frames result applied shape casts placed; destruct co.
  1,2: exact (proj1 (andb_prop _ _ (nth_error_forallb selected (block shape casts placed)))).
  all: exact (block shape casts placed).
Qed.

Local Lemma guarded_reconstruction_trace judgment :
  derives judgment -> reconstruction_guarded_judgment judgment.
Proof.
  revert judgment. fix descend 2. intros judgment trace.
  destruct trace; cbn [reconstruction_guarded_judgment] in *.
  - now eapply reconstructed_inference_global.
  - now eapply reconstructed_inference_leaf.
  - now eapply reconstructed_inference_relative.
  - exact (reconstructed_inference_universe _ _).
  - eapply reconstructed_inference_projection; [exact trace|exact (descend _ trace)|eassumption|assumption].
  - eapply reconstructed_inference_array;
      [exact trace1|exact trace2|exact (descend _ trace1)|exact (descend _ trace2)| |assumption].
    eapply reconstruction_array_guards; [|eassumption].
    intros r v checked. exact (descend _ checked).
  - eapply reconstructed_inference_string; [exact trace|exact (descend _ trace)].
  - exact (reconstructed_inference_product _ _ _ _ _ _ _ _ (descend _ trace1) (descend _ trace2)).
  - exact (reconstructed_inference_lambda _ _ _ _ _ _ _ _ _ (descend _ trace1) (descend _ trace2)).
  - eapply reconstructed_inference_let; [exact (descend _ trace1)|exact (descend _ trace2)|exact (descend _ trace3)].
  - eapply reconstructed_inference_cast; [exact trace1|exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply reconstructed_inference_application; [exact trace1|exact (descend _ trace1)|exact (descend _ trace2)|assumption].
  - eapply reconstructed_inference_moved; [|eassumption|exact (descend _ trace)].
    eapply R.move_lift_across_application. reflexivity.
  - eapply reconstructed_inference_moved; [|eassumption|exact (descend _ trace)].
    eapply R.move_lift_across_application. eassumption.
  - eapply reconstructed_inference_moved; [now apply R.move_lift_under_sort|eassumption|exact (descend _ trace)].
  - eapply reconstructed_inference_moved; [now apply R.move_lift_under_arity|eassumption|exact (descend _ trace)].
  - lazymatch goal with h : context [@direct_global_application_trace] |- _ => destruct h end.
    + eapply reconstructed_inference_saturated_ind.
      eapply reconstruction_telescope_guards; [|eassumption].
      intros r v A child. exact (descend _ child).
    + eapply reconstructed_inference_saturated_construct; [eassumption|].
      eapply reconstruction_telescope_guards; [|eassumption].
      intros r v A child. exact (descend _ child).
  - intros [|k] br found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [assumption|]. rw Nat.add_0_r. exact (descend _ trace1).
    + destruct (descend _ trace2 k selected found) as [r [ctor [raw_at [ctor_at child]]]].
      exists r, ctor. split; [exact raw_at|]. split; [exact ctor_at|].
      now rewrite Nat.add_succ_r.
  - eapply guarded_reconstructed_case;
      [eassumption|eassumption|exact (descend _ trace1)|exact (descend _ trace2)|exact (descend _ trace3)|].
    eapply reconstruction_telescope_guards; [|eassumption].
    intros r v A child. exact (descend _ child).
  - eapply reconstructed_sorting_from_inference; [exact trace|eassumption|exact (descend _ trace)].
  - eapply reconstructed_checking_from_inference; [exact trace|exact (descend _ trace)|eassumption|eassumption].
  - intros [|k] d found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. eexists. split; [reflexivity|].
      split; [exact (descend _ trace1)|exact (descend _ trace2)].
    + destruct (descend _ trace3 k selected found) as [raw_member [raw_at [domain body]]].
      exists raw_member. split; [exact raw_at|]. now split.
  - eapply guarded_reconstructed_fixpoint; [exact trace|exact (descend _ trace)|eassumption|assumption].
Qed.

End ReconstructedTraceGuard.

(** On the final reconstructed term the strict placement check holds,
    so the provisional application check can be used with an empty
    pending spine. *)
Local Lemma reconstructed_body_guarded Γ defs fixed class locals tags raw t T :
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (fun d => Sort.is_propositional d.(dsort) = class) defs ->
  reconstructed_guard_context Γ defs fixed class tags locals ->
  derives (ej_check ((Γ ,,, fix_context defs) ,,, locals) raw t T) ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
  cast_targets_avoid #|tags| #|defs| raw = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags t [] = true.
Proof.
  intros formed types classes ctx trace shape casts placed.
  have guard := guarded_reconstruction_trace Γ defs fixed class formed types classes _ trace.
  have typed := direct_trace_typing _ trace.
  eapply reconstructed_checked_term; eassumption.
Qed.

(** Before entering a constructor branch, no binder can justify
    structural descent. In that part of the body the annotation check
    uses the depth of the tagging context and ignores its other details. *)
Local Lemma annotation_guard_before_branches nfix defs fixed class fixed' class' t :
  forall tags tags' spine,
    no_strict_entry_binder tags ->
    no_strict_entry_binder tags' ->
    #|tags| = #|tags'| ->
    P.check_annotated_body nfix defs fixed class tags t spine =
    P.check_annotated_body nfix defs fixed' class' tags' t spine.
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
    now rw !length_app !PCUICFixPremGuardLemmas.Descent.tag_context_length count same. }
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
    unfold P.check_recursive_call. destruct (nth_error spine _) as [[arg s]|]; [|reflexivity].
    now rw (no_strict_entry_argument _ _ no_strict)
      (no_strict_entry_argument _ _ no_strict') !andb_false_r.
  - destruct X as [hpars [hindices [_ hreturn]]].
    assert (pars : forallb (fun t => P.check_annotated_body nfix defs fixed class tags t []) p.(pparams) =
      forallb (fun t => P.check_annotated_body nfix defs fixed' class' tags' t []) p.(pparams)).
    { eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. now apply ih. }
    assert (indices : forallb (fun t => P.check_annotated_body nfix defs fixed class tags t []) p.(pindices) =
      forallb (fun t => P.check_annotated_body nfix defs fixed' class' tags' t []) p.(pindices)).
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

(** The visible prefix check gives enough binders for its fixed
    arguments before crossing the structural binder. *)
Local Lemma checked_entry_fixed_depth mib component kn u prefix index d :
  P.check_fixpoint_prefix mib component kn u prefix index (skeleton_def d) = true ->
  prefix.(P.prefix_nfixed) <= d.(rarg).
Proof.
  unfold P.check_fixpoint_prefix, P.read_prefix.
  destruct (P.structural_view (skeleton_def d)) as [[[[tele ind] u'] args]|];
    cbn; [|discriminate].
  destruct (P.read_prefix_data _ _ _ _ _ _) as [actual|] eqn:read; [|discriminate].
  move/andP => [/andP [/andP [/andP [_ _] count] _] _].
  apply eqb_eq in count. rw -count.
  unfold P.read_prefix_data in read.
  destruct (_ && _ && _ && _) in read; [|discriminate].
  injection read as <-. cbn. lia.
Qed.

(** An accepted body identifies the annotated match and gives its
    visible guard under the tags accumulated by the shape check. *)
Local Lemma accepted_entry_shape Σg defs fixed expected count body :
  P.check_one_fix_with_prefix Σg #|defs| defs fixed expected count (annotation_skeleton body) = true ->
  ∑ tags ctx ci p c brs,
    (((annotated_entry_case (S count) body = Some (ctx, tCase ci p c brs)) ×
      ci.(ci_ind) = expected) ×
      map snd tags = P.LargeSubterm :: repeat P.NotSubterm count) ×
      P.check_elim_case Σg #|defs| defs fixed tags
        (annotation_skeleton (tCase ci p c brs)) = true.
Proof.
  unfold P.check_one_fix_with_prefix.
  destruct (P.decompose_fix_body #|defs| 0 count [] (annotation_skeleton body))
    as [[tags core]|] eqn:decoded; [|discriminate].
  destruct core; try discriminate.
  move/andP => [inductive_eq guard].
  destruct (entry_skeleton_decomposition _ _ _ _ _ _ _ _ _ _ decoded)
    as [ctx [entry [[read core_eq] tags_eq]]].
  have case_shape body0 count0 Δ e :
    annotated_entry_case count0 body0 = Some (Δ, e) ->
    ∑ ci' p' c' brs', e = tCase ci' p' c' brs'.
  { induction count0 in body0, Δ, e |- *; cbn [annotated_entry_case].
    - destruct (strip_lifts body0); try discriminate.
      intros [= _ <-]. now do 4 eexists.
    - destruct (strip_lifts body0); try discriminate.
      destruct (annotated_entry_case count0 t3) as [[inner returned]|] eqn:located;
        cbn in *; [|discriminate].
      intros [= _ <-]. exact (IHcount0 _ _ _ located). }
  destruct (case_shape _ _ _ _ read) as [ci' [p' [c' [brs' ->]]]].
  apply eqb_eq in inductive_eq.
  exists tags, ctx, ci', p', c', brs'. split; [split; [split; [exact read|]|]|].
  - cbn [annotation_skeleton] in core_eq. congruence.
  - now rw app_nil_r in tags_eq.
  - rw -core_eq. exact guard.
Qed.

(** Recover the elaboration of a selected branch at its constructor
    number, with the original context and the exact reconstructed body. *)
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

(** Each entry branch supplies an ordinary checking derivation under an
    instantiated constructor context. The visible branch check and the
    annotation check use the same declaration-selected descent tags. *)
Local Lemma reconstructed_entry_case_callback Γ defs fixed class expected tags locals
    tags_skel ci rawp rawc rawbrs p c brs md id :
  let current := ((Γ ,,, fix_context defs) ,,, locals) in
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  reconstructed_guard_context Γ defs fixed class tags locals ->
  (forall locals tags raw t T,
    reconstructed_guard_context Γ defs fixed class tags locals ->
    derives (ej_check ((Γ ,,, fix_context defs) ,,, locals) raw t T) ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
    cast_targets_avoid #|tags| #|defs| raw = true ->
    visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t [] = true ->
    P.check_annotated_body #|defs| defs fixed class tags t [] = true) ->
  map snd tags_skel = map snd tags ->
  declared_inductive Σ ci.(ci_ind) md id ->
  wf_predicate md id p ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ current ci p p.(psort)
    md id (case_motive predctx p) brs ->
  derives (ej_branches current ci p p.(psort) md id (case_motive predctx p)
    0 id.(ind_ctors) rawbrs brs) ->
  c = tRel 0 ->
  ci.(ci_ind) = expected ->
  Sort.is_propositional p.(psort) = class ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body #|defs| defs fixed class tags t []) p.(pindices) = true ->
  P.check_annotated_body #|defs| defs fixed class
    (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true ->
  P.check_elim_case Σ.1 #|map skeleton_def defs| (map skeleton_def defs) fixed tags_skel
    (annotation_skeleton (tCase ci p c brs)) = true ->
  cast_targets_avoid #|tags| #|defs| (Ast.tCase ci rawp rawc rawbrs) = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| (tCase ci p c brs) [] = true ->
  P.check_entry_case #|defs| defs fixed class Σ.1 expected tags (tCase ci p c brs) = true.
Proof.
  cbv zeta.
  intros ctx check_branch aligned declared predicate [formed typed_branches]
    traced_branches -> expected_class result_class params indices motive shape casts placed.
  eapply entry_match_from_members; try eassumption.
  intros k br selected.
  destruct (entry_branch_trace _ _ _ _ _ _ _ _ _ _ _ traced_branches k br selected)
    as [raw_branch [cd [[[raw_found ctor_found] names] traced]]]. cbn in traced.
  destruct (All2i_nth_error typed_branches ctor_found selected) as [cache [well [typed sort]]].
  have ctor : declared_constructor Σ (ci.(ci_ind), k) md id cd by
    (unfold declared_constructor; cbn; now split).
  set (branch_tags := P.tag_branch_context Σ.1 ci k P.StrictSubterm br.(bcontext)).
  have count : #|branch_tags| = #|br.(bcontext)| by apply PCUICFixPremGuardLemmas.Descent.tag_branch_context_length.
  have local_ctx := reconstructed_guard_context_branch Γ defs fixed class tags locals ci p br k md id cd
    branch_tags ctx ctor predicate cache count params.
  rw case_branch_type_fst (case_branch_context_eq cache) -app_context_assoc in traced.
  apply (check_branch _ (branch_tags ++ tags) _ _ _ local_ctx traced).
  - have h := entry_skeleton_branch_guard Σ.1 _ fixed _ _ ci p _ _ aligned shape k br selected.
    rw length_map in h.
    have positions : map rarg (map skeleton_def defs) = map rarg defs by now rw map_map.
    rw -(PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_signature #|defs|
      (map skeleton_def defs) defs fixed (annotation_skeleton br.(bbody)) positions _ []).
    exact h.
  - cbn [cast_targets_avoid] in casts.
    have scopes := proj2 (andb_prop _ _ casts).
    have branch_scope := nth_error_forallb raw_found scopes.
    have same := f_equal (@length aname) names.
    unfold forget_types in same. rw length_map in same.
    rw length_app count -same.
    exact branch_scope.
  - cbn [visible_spines_placed_rargs] in placed.
    rw length_app count (Nat.add_comm #|br.(bcontext)| #|tags|).
    exact (nth_error_forallb selected (proj2 (andb_prop _ _ placed))).
Qed.

Local Lemma reconstructed_guard_context_initial Γ defs class :
  reconstructed_guard_context Γ defs 0 class [] [].
Proof.
  have [values types] := guarded_initial_fix_context Γ defs 0 class.
  constructor; [reflexivity|lia|exact types|exact values].
Qed.

Local Lemma reconstructed_entry_inferred_type Γ ci p brs md id defs fixed class tags :
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ⨾ Γ ⊢ tCase ci p (tRel 0) brs :
    case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) (tRel 0) ->
  no_strict_entry_binder tags ->
  0 < #|tags| ->
  forallb (fun t => P.check_annotated_body #|defs| defs 0 class tags t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body #|defs| defs 0 class tags t []) p.(pindices) = true ->
  P.check_annotated_body #|defs| defs 0 class
    (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true ->
  P.check_annotated_body #|defs| defs fixed class tags
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) (tRel 0)) [] = true.
Proof.
  intros declared typed before nonempty params indices predicate.
  rw (annotation_guard_before_branches _ _ _ _ 0 class _ tags tags [] before before eq_refl).
  eapply (check_inferred_case_type wfΣ); try eassumption; [lia|].
  destruct tags as [|[decl tag] tags]; [cbn in nonempty; lia|reflexivity].
Qed.

Local Lemma entry_case_arguments_scoped Γ depth width raw args telescope :
  let scope := entry_prefix_scope depth width in
  let cast_view := (@direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)) in
  (forall r t T, derives (ej_check Γ r t T) ->
    Ast.noccur_between depth width r = true -> on_free_vars scope t = true) ->
  direct_argument_trace (fun r t T => derives (ej_check Γ r t T)) raw args telescope ->
  map cast_view raw = map trans args ->
  forallb (cast_targets_avoid depth width) raw = true ->
  forallb (fun t => on_free_vars scope (annotation_skeleton t)) args = true ->
  forallb (on_free_vars scope) args = true.
Proof.
  cbv zeta.
  intros check traced.
  induction traced as [|na s A r rs t args telescope child rest ih|na s A value rs args telescope rest ih].
  - intros _ _ _. reflexivity.
  - cbn [map forallb]. move=> [= same tail_same] /andP [cast casts] /andP [scope scopes].
    apply/andP. split; [|exact (ih tail_same casts scopes)].
    apply (check r t _ child).
    exact (@scoped_visible_raw (staged_completed_view ds) (staged_direct_signatures ds)
      (direct_instanceb (global_ext_levels Σ) Σ) depth width r t same cast scope).
  - exact ih.
Qed.

Section EntryCaseView.
Context {declarations : Ast.Env.global_declarations}
    {signatures : direct_signature_backend declarations}
    (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation cast_view := (@direct_cast_view declarations signatures valid_instance).

(** The case's erasure determines the erasure of every term that feeds
    its predicate context. *)
Local Lemma entry_case_predicate_view ci rawp rawc rawbrs p c brs :
  cast_view (Ast.tCase ci rawp rawc rawbrs) = trans (tCase ci p c brs) ->
  (map cast_view (rawp.(Ast.pparams) ++ option_default id rawp.(Ast.pinvert) []) =
      map trans (p.(pparams) ++ p.(pindices))) /\
  cast_view rawp.(Ast.preturn) = trans p.(preturn) /\
  cast_view rawc = trans c.
Proof.
  intros same.
  have parameters := f_equal (fun t => match t with Ast.tCase _ p _ _ => p.(Ast.pparams) | _ => [] end) same.
  have indices := f_equal (fun t => match t with Ast.tCase _ p _ _ => p.(Ast.pinvert) | _ => None end) same.
  have motive := f_equal (fun t => match t with Ast.tCase _ p _ _ => p.(Ast.preturn) | _ => Ast.tRel 0 end) same.
  have subject := f_equal (fun t => match t with Ast.tCase _ _ c _ => c | _ => Ast.tRel 0 end) same.
  destruct rawp as [u raw_params raw_ctx raw_motive [raw_indices|]];
    cbn [direct_cast_view trans Ast.map_predicate Ast.pparams Ast.pinvert Ast.preturn option_default] in *.
  - split; [|now split].
    injection indices as indices. now rw !map_app parameters indices.
  - discriminate indices.
Qed.
End EntryCaseView.

(** The visible entry predicate is outside the recursive block before
    constructor fields are tagged. Recover this scope for its exact
    annotated arguments and motive. *)
Local Lemma reconstructed_entry_predicate_scope Γ defs fixed tags
    ci rawp rawc rawbrs p c brs md id T :
  let depth := #|tags| in
  let width := #|defs| in
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let scope := entry_prefix_scope depth width in
  let cast_view := (@direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)) in
  (forall Γ raw t T depth width, derives (ej_check Γ raw t T) ->
    on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) t = true) ->
  (forall Γ raw t s depth width, derives (ej_sort Γ raw t s) ->
    on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) t = true) ->
  no_strict_entry_binder tags ->
  on_ctx_free_vars scope Γ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  wf_predicate md id p ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id) ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  derives (ej_sort (Γ ,,, predctx) rawp.(Ast.preturn) p.(preturn) p.(psort)) ->
  direct_argument_trace (fun r t T => derives (ej_check Γ r t T))
    (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
  Σ ⨾ Γ ⊢ tCase ci p c brs : T ->
  cast_view (Ast.tCase ci rawp rawc rawbrs) = trans (tCase ci p c brs) ->
  P.check_elim_case Σ.1 #|defs| defs fixed tags (annotation_skeleton (tCase ci p c brs)) = true ->
  cast_targets_avoid depth width (Ast.tCase ci rawp rawc rawbrs) = true ->
  (forallb (on_free_vars scope) p.(pparams) = true /\
   forallb (on_free_vars scope) p.(pindices) = true) /\
  on_free_vars (shiftnP #|p.(pcontext)| scope) p.(preturn) = true.
Proof.
  cbv zeta.
  intros check sort tags_ok locals_ok declared predicate cache names motive_trace argument_trace
    typed erased guarded casts.
  pose depth := #|tags|.
  pose width := #|defs|.
  pose scope := entry_prefix_scope depth width.
  destruct (entry_case_predicate_view _ ci rawp rawc rawbrs p c brs erased)
    as [erased_args [erased_motive erased_subject]].
  have visible := guarded_entry_predicate_visible_scope wfΣ _ _ _ _ _ _ _ _ _ tags_ok typed guarded.
  move/andP: visible => [/andP [visible_params visible_indices] visible_motive].
  cbn [cast_targets_avoid] in casts.
  move/andP: casts => [/andP [pred_casts _] _].
  unfold Ast.test_predicate in pred_casts.
  move/andP: pred_casts => [/andP [casts_params casts_motive] casts_indices].
  have casts_args : forallb (cast_targets_avoid depth width)
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) []) = true.
  { rw forallb_app. destruct (Ast.pinvert rawp); cbn in *; now rewrite ?casts_params ?casts_indices. }
  have visible_args : forallb (fun t => on_free_vars scope (annotation_skeleton t))
    (p.(pparams) ++ p.(pindices)) = true.
  { now rw forallb_app visible_params visible_indices. }
  have argument_scope := entry_case_arguments_scoped Γ depth width _ _ _
    (fun raw t T trace raw_ok => check Γ raw t T depth width trace locals_ok raw_ok)
    argument_trace erased_args casts_args visible_args.
  rw forallb_app in argument_scope.
  move/andP: argument_scope => [params indices].
  split; [now split|].
  pose predctx := case_predicate_context ci.(ci_ind) md id p.
  have pred_cache : predctx = inst_case_predicate_context p by exact (case_predicate_context_eq cache).
  have closed_cache : closedn_ctx #|p.(pparams)| p.(pcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars predicate).
    rw (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    apply (closed_ind_predicate_context (Σ := Σ.1) declared).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)). }
  have motive_locals : on_ctx_free_vars (shiftnP #|p.(pcontext)| scope) (Γ ,,, predctx).
  { rw pred_cache. apply on_ctx_free_vars_inst_case_context; try assumption.
    now rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars. }
  have ctx_length := f_equal (@length aname) names.
  unfold forget_types in ctx_length. rw length_map in ctx_length.
  rw (on_free_vars_ext _ _ _ (entry_scope_shift #|p.(pcontext)| depth width)).
  eapply (sort _ _ _ _ _ _ motive_trace).
  - rw -(on_ctx_free_vars_proper_pointwise _ _ (entry_scope_shift #|p.(pcontext)| depth width)).
    exact motive_locals.
  - eapply (@scoped_visible_raw (staged_completed_view ds) (staged_direct_signatures ds)
      (direct_instanceb (global_ext_levels Σ) Σ)); [exact erased_motive|now rw -ctx_length|].
    now rw -(on_free_vars_ext _ _ _ (entry_scope_shift #|p.(pcontext)| depth width)).
Qed.

(** Lambda reconstruction uses the guarded inferred codomain from the
    remainder of the entry telescope. In the stored codomain the new
    binder has the ordinary tag, even for the structural argument. *)
Local Lemma reconstructed_entry_lambda Γ defs fixed class expected tags locals
    count name sa sb A B body :
  let tag := match count with 0 => P.LargeSubterm | S _ => P.NotSubterm end in
  no_strict_entry_binder tags ->
  reconstructed_guard_context Γ defs 0 class tags locals ->
  on_free_vars (entry_prefix_scope #|tags| #|defs|) A = true ->
  (reconstructed_guard_context Γ defs 0 class (tags ,, (vass name sa A, tag))
      (locals ,, vass name sa A) ->
    P.check_annotated_definition #|defs| defs fixed class Σ.1 expected
      (tags ,, (vass name sa A, tag)) count body = true /\
    P.check_annotated_body #|defs| defs 0 class (tags ,, (vass name sa A, tag)) B [] = true) ->
  P.check_annotated_definition #|defs| defs fixed class Σ.1 expected tags (S count)
    (tLambda name sa sb A B body) = true /\
  P.check_annotated_body #|defs| defs 0 class tags (tProd name sa sb A B) [] = true.
Proof.
  cbv zeta.
  intros before ctx domain step.
  have domain_guard : P.check_annotated_body #|defs| defs 0 class tags A [] = true.
  { now apply annotation_without_recursive_references. }
  destruct (step (reconstructed_guard_context_cons Γ defs 0 class tags locals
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
    P.check_annotated_body #|defs| defs fixed class (tags ,, (vass name sa A, P.NotSubterm)) B [] = true.
  { rw (annotation_guard_before_branches _ _ _ _ 0 class _
      _ _ _ before_type before_body eq_refl). exact codomain_guard. }
  have codomain_zero :
    P.check_annotated_body #|defs| defs 0 class (tags ,, (vass name sa A, P.NotSubterm)) B [] = true.
  { rw (annotation_guard_before_branches _ _ _ _ 0 class _
      _ _ _ before_type before_body eq_refl). exact codomain_guard. }
  split; cbn [P.check_annotated_definition P.check_annotated_body].
  - now rw (annotation_free_vars_of_scope _ _ true domain) codomain_fixed body_guard.
  - now rw domain_guard codomain_zero.
Qed.

(** Activate the fixed-prefix requirement at the entry match. Before
    any constructor field is tagged, the checked local declarations can
    be reused with the final fixed-prefix size. *)
Local Lemma reconstructed_entry_enable_fixed Γ defs fixed class tags locals :
  no_strict_entry_binder tags ->
  fixed <= #|tags| ->
  reconstructed_guard_context Γ defs 0 class tags locals ->
  reconstructed_guard_context Γ defs fixed class tags locals.
Proof.
  intros before fits [depth _ types values].
  constructor; try assumption.
  - intros index d found.
    rw (annotation_guard_before_branches _ _ _ _ 0 class _ _ _ _ before before eq_refl).
    exact (types _ _ found).
  - intros index body found.
    rw (annotation_guard_before_branches _ _ _ _ 0 class _ _ _ _ before before eq_refl).
    exact (values _ _ found).
Qed.

(** Lift movement along an application cannot produce a leading lambda
    or the distinguished match. *)
Local Lemma moved_application_not_entry count t moved :
  R.application_lift_step t moved ->
  annotated_entry_case count t = None.
Proof.
  induction 1; destruct count; cbn [annotated_entry_case strip_lifts] in *; assumption || reflexivity.
Qed.


Section ReconstructedEntryTelescope.
Context (ambient : context) (defs : mfixpoint) (fixed : nat) (class : bool)
    (expected : inductive).

Local Abbreviation body_context locals := ((ambient ,,, fix_context defs) ,,, locals).
Local Abbreviation body_scope tags := (entry_prefix_scope #|tags| #|defs|).
Local Abbreviation zero_guard tags t := (P.check_annotated_body #|defs| defs 0 class tags t [] = true).
Local Abbreviation entry_guard tags count t :=
  (P.check_annotated_definition #|defs| defs fixed class Σ.1 expected tags count t = true).
Local Abbreviation cast_view := (@direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ)).

Local Definition entry_skeleton_shape (tags : P.subterm_context) count body :=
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

Local Definition entry_case_result_class count body :=
  match annotated_entry_case count body with
  | Some (_, tCase _ p _ _) => Sort.is_propositional p.(psort) = class
  | _ => False
  end.

Local Definition reconstruction_entry_inputs Γ raw t tags locals tags_skel count raw_case :=
  Γ = body_context locals /\
  reconstructed_guard_context ambient defs 0 class tags locals /\
  map snd tags = map snd tags_skel /\
  no_strict_entry_binder tags /\
  on_ctx_free_vars (body_scope tags) Γ /\
  (fixed < #|tags| + count)%nat /\
  raw_entry_case count raw = Some raw_case /\
  entry_skeleton_shape tags_skel count t = true /\
  entry_case_result_class count t /\
  cast_view raw = trans t /\
  cast_targets_avoid #|tags| #|defs| raw = true /\
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| t [] = true.

Local Definition reconstruction_entry_goal j : Prop :=
  match j with
  | ej_infer Γ raw t T =>
      forall C, Σ ⨾ Γ ⊢ t : C ->
      forall tags locals tags_skel count raw_case,
      reconstruction_entry_inputs Γ raw t tags locals tags_skel count raw_case ->
      entry_guard tags count t /\ zero_guard tags T
  | ej_check Γ raw t _ =>
      forall tags locals tags_skel count raw_case,
      reconstruction_entry_inputs Γ raw t tags locals tags_skel count raw_case ->
      entry_guard tags count t
  | _ => True
  end.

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

Local Lemma entry_skeleton_shape_lambda tags count na sa sb A B t :
  entry_skeleton_shape tags (S count) (tLambda na sa sb A B t) = true ->
  on_free_vars (entry_prefix_scope #|tags| #|defs|) (annotation_skeleton A) = true /\
  entry_skeleton_shape
    (tags ,, (vass na Sort.type0 (annotation_skeleton A),
      if count is 0 then P.LargeSubterm else P.NotSubterm)) count t = true.
Proof.
  unfold entry_skeleton_shape.
  destruct count; cbn [annotation_skeleton P.decompose_fix_body];
    rw annotation_skeleton_idempotent;
    destruct (on_free_vars _ _ ) eqn:scope; try discriminate.
  all: intro accepted; split; [reflexivity|exact accepted].
Qed.

Local Lemma reconstruction_entry_telescope j :
  derives j -> reconstruction_entry_goal j.
Proof.
  intros trace.
  induction trace; cbn [reconstruction_entry_goal] in *; try exact I;
    try solve [
      intros actual_type typed tags locals skel count raw_case entry;
      destruct entry as [_ [_ [_ [_ [_ [_ [read _]]]]]]];
      destruct count; discriminate read].
  all: try solve [
    intros actual_type typed tags locals skel count raw_case entry;
    destruct entry as [_ [_ [_ [_ [_ [_ [read _]]]]]]];
    rw raw_entry_case_mkApps in read; discriminate].
  - (* Global inference always has a non-entry source. *)
    destruct s as [eta|saturated]; [inversion eta|inversion saturated]; subst;
      intros actual_type typed tags locals skel count raw_case entry;
      destruct entry as [_ [_ [_ [_ [_ [_ [read _]]]]]]]; destruct count; discriminate read.
  - (* Primitive or declared leaf. *)
    inversion d; subst; intros actual_type typed tags locals skel count raw_case entry;
      destruct entry as [_ [_ [_ [_ [_ [_ [read _]]]]]]]; destruct count; discriminate read.
  - (* Leading lambda. *)
    intros actual_type typed tags locals skel [|count] raw_case
      [context_eq [ctx [aligned [before [locals_scope [fits [read [shape [result_class [erased [casts placement]]]]]]]]]]];
      [discriminate read|].
    destruct (entry_skeleton_shape_lambda _ _ _ _ _ _ _ _ shape) as [domain_visible next_shape].
    have depth_eq : #|tags| = #|skel| by now apply PCUICFixPremGuardLemmas.Descent.context_tags_length.
    rw -depth_eq in domain_visible.
    cbn [cast_targets_avoid visible_spines_placed_rargs] in casts, placement.
    move/andP: casts => [cast_domain cast_body].
    move/andP: placement => [_ body_placement].
    cbn [direct_cast_view trans] in erased.
    have erased_domain : cast_view X = trans A by congruence.
    have erased_body : cast_view y = trans b by congruence.
    have domain_scope : on_free_vars (body_scope tags) A = true.
    { apply (reconstructed_sort_scope Γ X A sa #|tags| #|defs| trace1 locals_scope).
      exact (@scoped_visible_raw (staged_completed_view ds) (staged_direct_signatures ds)
        (direct_instanceb (global_ext_levels Σ) Σ) #|tags| #|defs| X A
        erased_domain cast_domain domain_visible). }
    destruct (inversion_tLambda typed) as [_ [_ typed_body]].
    eapply (reconstructed_entry_lambda ambient defs fixed class expected tags locals); try eassumption.
    intros child_ctx.
    set (local := vass na sa A).
    set (tag := if count is 0 then P.LargeSubterm else P.NotSubterm).
    set (child_tags := tags ,, (local, tag)).
    set (child_skel := skel ,, (vass na Sort.type0 (annotation_skeleton A), tag)).
    apply (IHtrace2 _ typed_body child_tags (locals ,, local) child_skel count raw_case).
    split; [now rw context_eq|].
    split; [exact child_ctx|].
    split; [change (tag :: map snd tags = tag :: map snd skel); now f_equal|].
    split; [apply no_strict_entry_binder_snoc; [now destruct count|exact before]|].
    split; [exact (entry_prefix_context_cons Γ #|tags| #|defs| na sa A locals_scope domain_scope)|].
    split; [change (fixed < S #|tags| + count); lia|].
    split; [exact read|].
    split; [exact next_shape|].
    split.
    + unfold entry_case_result_class in result_class |- *.
      cbn [annotated_entry_case strip_lifts] in result_class.
      destruct (annotated_entry_case count b) as [[inner returned]|]; cbn in *;
        [destruct returned|]; exact result_class.
    + exact (conj erased_body (conj cast_body body_placement)).
  - (* Explicit cast on the entry path. *)
    intros actual_type typed tags locals skel count raw_case
      [context_eq [ctx [aligned [before [locals_scope [fits [read [shape [result_class [erased [casts placement]]]]]]]]]]].
    move/andP: casts => [cast_type cast_body].
    split.
    + apply (IHtrace2 tags locals skel count raw_case).
      repeat (first [assumption | solve [destruct count; exact read] | split]).
    + apply annotation_without_recursive_references.
      apply (reconstructed_sort_scope Γ X A s #|tags| #|defs| trace1 locals_scope cast_type).
  - (* A move across an application produces no entry match. *)
    intros actual_type typed tags locals skel count raw_case entry.
    destruct entry as [_ [_ [_ [_ [_ [_ [_ [_ [class_ok _]]]]]]]]].
    now destruct count.
  - intros actual_type typed tags locals skel count raw_case entry.
    destruct entry as [_ [_ [_ [_ [_ [_ [_ [_ [class_ok _]]]]]]]]].
    now destruct count.
  - (* A move below an existing universe lift preserves that fact. *)
    intros actual_type typed tags locals skel count raw_case entry.
    destruct entry as [_ [_ [_ [_ [_ [_ [_ [_ [class_ok _]]]]]]]]].
    match goal with move : R.application_lift_step ?source ?moved |- _ =>
      have missing := moved_application_not_entry count source moved move;
      have same := annotated_entry_application_lift count source moved move
    end.
    unfold entry_case_result_class in class_ok.
    destruct count; cbn [annotated_entry_case strip_lifts] in missing, same, class_ok;
      now rw -same missing in class_ok.
  - intros actual_type typed tags locals skel count raw_case entry.
    destruct entry as [_ [_ [_ [_ [_ [_ [_ [_ [class_ok _]]]]]]]]].
    match goal with move : R.application_lift_step ?source ?moved |- _ =>
      have missing := moved_application_not_entry count source moved move;
      have same := annotated_entry_application_lift count source moved move
    end.
    unfold entry_case_result_class in class_ok.
    destruct count; cbn [annotated_entry_case strip_lifts] in missing, same, class_ok;
      now rw -same missing in class_ok.
  - (* Distinguished entry match. *)
    eapply entry_case; eassumption.
  - (* Checked entry. *)
    intros tags locals skel count raw_case inputs.
    match goal with

    | origin : (_ + { factor : _ & _ })%type |- _ =>
      destruct origin as [->|[factor [[exposure _] ->]]]
    end.
    + exact (proj1 (IHtrace _ t0 _ _ _ _ _ inputs)).
    + destruct factor as [cache [from [into [cache_sort facts]]]]. cbn in exposure.
      have operand : ∑ U, Σ ⨾ Γ ⊢ t : U.
      { change (Σ ⨾ Γ ⊢ up_at cache into t : A) in t0.
        destruct cache; cbn [up_at] in t0; try solve [inversion exposure].
        - apply inversion_tUp in t0 as [inner _]. now eexists.
        - destruct (inversion_tUpA t0) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & inner & _).
          now eexists. }
      destruct operand as [U typed_operand].
      destruct inputs as [context_eq [ctx [aligned [before [locals_scope [fits [read [shape [result_class [erased [casts placement]]]]]]]]]]].
      have bare_inputs : reconstruction_entry_inputs Γ x t tags locals skel count raw_case.
      { do 7 (split; [assumption|]).
        split.
        - unfold entry_skeleton_shape in *. destruct count, cache; exact shape.
        - split.
          + unfold entry_case_result_class in *. now rw annotated_entry_up_at in result_class.
          + split; [now rw TemplateConversionReduction.trans_up_at in erased|].
            split; [exact casts|].
            now destruct cache. }
      destruct (IHtrace _ typed_operand _ _ _ _ _ bare_inputs) as [body_guard type_guard].
      have cache_guard : zero_guard tags cache.
      { eapply reconstructed_exposed_arity_guarded; [exact exposure|lia| |exact type_guard].
        rw context_eq. exact (reconstruction_relative_values _ _ _ _ _ _ ctx). }
      have annotation_guard :
        P.check_annotated_body #|defs| defs fixed class tags cache [] = true.
      { rw (annotation_guard_before_branches _ _ _ _ 0 class _ _ _ _ before before eq_refl).
        exact cache_guard. }
      change (entry_guard tags count (up_at cache into t)).
      have arity := facts.1.
      destruct cache; try discriminate arity;
        cbn [up_at P.check_annotated_definition]; try exact body_guard;
        now rw annotation_guard body_guard.
  - destruct co; intros actual_type typed tags locals skel count raw_case entry;
      destruct entry as [_ [_ [_ [_ [_ [_ [read _]]]]]]]; destruct count; discriminate read.
Qed.
End ReconstructedEntryTelescope.

(** At the outermost telescope, the recursive context is already typed,
    and the source and reconstructed bodies have the same guarded view. *)
Local Lemma reconstructed_member_entry_inputs Γ raw defs kn mib u prefix i r d component :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  reconstruct_member Γ (fix_context defs) r d ->
  view raw = map template_erased_definition defs ->
  cast_targets_well_scoped Σ raw defs ->
  nth_error raw i = Some r ->
  nth_error defs i = Some d ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  nth_error mib.(ind_bodies) i = Some component ->
  P.check_fixpoint_prefix mib component kn u prefix i (skeleton_def d) = true ->
  P.check_one_fix_with_prefix Σ.1 #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true ->
  member_lifts_placed defs prefix d ->
  exists raw_case,
    reconstruction_entry_inputs Γ defs prefix.(P.prefix_nfixed) (Sort.is_propositional d.(dsort))
      (mkInd kn i) (Γ ,,, fix_context defs) r.(TemplateBasicAst.dbody) d.(dbody)
      [] [] [] (S d.(rarg)) raw_case.
Proof.
  intros types member erased scope raw_at def_at recovered ctor_at prefix_ok shape placed.
  pose fixed := prefix.(P.prefix_nfixed).
  pose class := Sort.is_propositional d.(dsort).
  have fixed_depth : fixed <= d.(rarg) by exact
    (checked_entry_fixed_depth mib component kn u prefix i d prefix_ok).
  have traced := raw_body_trace _ _ _ _ _ _ _ member.
  have body_typing := direct_trace_typing _ traced.
  have member_type := All_nth_error _ _ _ _ _ types def_at.
  have sorted := recursive_lifted_type (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) wfΣ (typing_wf_local body_typing) member_type.
  have body_view :
    @direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds)
      (direct_instanceb (global_ext_levels Σ) Σ) r.(TemplateBasicAst.dbody) = trans d.(dbody).
  { have E := f_equal (fun members => nth_error members i) erased.
    unfold template_guard_view in E. rw !nth_error_map raw_at def_at in E.
    apply (f_equal (option_map (fun member : TemplateBasicAst.def Ast.term =>
      member.(TemplateBasicAst.dbody)))) in E.
    now injection E. }
  have body_scope : cast_targets_avoid 0 #|defs| r.(TemplateBasicAst.dbody) = true.
  { destruct scope as [bodies _].
    have same := f_equal (@length (TemplateBasicAst.def Ast.term)) erased.
    unfold template_guard_view in same. rw !length_map in same.
    rw -same. exact (nth_error_forallb raw_at bodies). }
  have initial_scope : on_ctx_free_vars (entry_prefix_scope 0 #|defs|) (Γ ,,, fix_context defs).
  { rw -fix_context_length. apply entry_prefix_context_initial.
    exact (typing_closed_context (wfΣ := wfΣ) body_typing). }
  destruct (checked_raw_member_entry _ _ _ _ _ _ _ _ _ traced shape) as [raw_case read_raw].
  have matching_shape : P.check_one_fix_with_prefix Σ.1 #|map skeleton_def defs|
    (map skeleton_def defs) fixed (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true
    by now rw length_map.
  destruct (accepted_entry_shape Σ.1 (map skeleton_def defs) fixed (mkInd kn i) d.(rarg) d.(dbody)
    matching_shape) as [tags [locals [ci [p [c [branches [[[read_entry ind_eq] branch_tags] branch_shape]]]]]]].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  have entry_class : Sort.is_propositional p.(psort) = class.
  { exact (annotated_entry_case_class wfΣ injectivity normalization _ _ _ _ _ _ _ _ _ _
      body_typing sorted read_entry). }
  exists raw_case.
  split; [reflexivity|].
  split; [exact (reconstructed_guard_context_initial Γ defs class)|].
  split; [reflexivity|].
  split; [intros [|index] declaration impossible; discriminate|].
  split; [exact initial_scope|].
  split; [cbn; lia|].
  split; [exact read_raw|].
  split; [exact shape|].
  split; [unfold entry_case_result_class; now rw read_entry|].
  exact (conj body_view (conj body_scope placed)).
Qed.

Local Lemma reconstructed_entry_terminal ambient defs fixed class expected :
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) ambient) defs ->
  All (fun d => Sort.is_propositional d.(dsort) = class) defs ->
  (forall Γ raw t T depth width, derives (ej_check Γ raw t T) ->
    on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) t = true) ->
  (forall Γ raw t s depth width, derives (ej_sort Γ raw t s) ->
    on_ctx_free_vars (entry_prefix_scope depth width) Γ ->
    Ast.noccur_between depth width raw = true ->
    on_free_vars (entry_prefix_scope depth width) t = true) ->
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
    reconstruction_entry_goal ambient defs fixed class expected
      (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
        (case_type Δ p p.(pindices) c)).
Proof.
  cbv zeta.
  intros formed types classes scoped_check scoped_sort Γ ci rawp rawc rawbrs p c brs md id
    declared names pred_trace scrut_trace branch_trace argument_trace.
  cbn [reconstruction_entry_goal].
  intros C typed tags locals skel count raw_case
    [-> [zero_ctx [aligned [no_strict [context_scope [enough [raw_read [shape [result_class [erased [casts placed]]]]]]]]]]].
  destruct count as [|count]; [|discriminate raw_read].
  rewrite Nat.add_0_r in enough.
  have fixed_scope : fixed <= #|tags| by lia.
  have nonempty : 0 < #|tags| by lia.
  have lengths : #|tags| = #|skel| by
    (pose proof (f_equal (@length P.subterm_spec) aligned) as h; now rewrite !length_map in h).
  have skel_non_strict : no_strict_entry_binder skel.
  { intros i decl found.
    have selected := f_equal (fun xs => nth_error xs i) aligned.
    rw !nth_error_map found in selected.
    destruct (nth_error tags i) as [[tag_decl spec]|] eqn:tag_found; [|discriminate].
    cbn [option_map snd] in selected. injection selected as ->.
    exact (no_strict i tag_decl tag_found). }
  cbn [entry_skeleton_shape annotation_skeleton] in shape.
  move/andP: shape => [expected_ind shape]. apply eqb_eq in expected_ind.
  cbn [entry_case_result_class annotated_entry_case strip_lifts] in result_class.
  have visible_subject : annotation_skeleton c = tRel 0.
  { move: shape. cbn [P.check_elim_case].
    destruct (annotation_skeleton c); try discriminate.
    move/andP => [/andP [/andP [/andP [/andP [_ at_zero] _] _] _] _].
    apply eqb_eq in at_zero. subst n.
    reflexivity. }
  have typed_subject := direct_trace_typing _ scrut_trace.
  have subject_erases : trans c = Ast.tRel 0.
  { rewrite -(TemplateFixElimGuardCorrect.Completeness.trans_annotation_skeleton c) visible_subject.
    reflexivity. }
  have literal := typed_inductive_variable _ _ _ _ _ _ typed_subject subject_erases.
  subst c.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared & motive & scrutinee & side & branches & result).
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as declared_gen.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  try rename actual_md into md. try rename actual_id into id.
  have canonical := type_Case _ _ _ _ _ _ _ _ _ _ declared motive scrutinee
    (case_side_conditions_c_of side) (case_branch_typing_c_of branches) result.
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  subst indices ps.
  have full_shape : P.check_elim_case Σ.1 #|map skeleton_def defs| (map skeleton_def defs)
    fixed skel (annotation_skeleton (tCase ci p (tRel 0) brs)) = true.
  { now rw length_map. }
  have [parameter_indices_scope return_scope] :=
    reconstructed_entry_predicate_scope (((ambient ,,, fix_context defs) ,,, locals))
      (map skeleton_def defs) fixed skel ci rawp rawc rawbrs p (tRel 0) brs md id C
      scoped_check scoped_sort skel_non_strict
      ltac:(now rw length_map -lengths)
      declared pred_wf cache names pred_trace argument_trace typed erased full_shape
      ltac:(now rw length_map -lengths).
  rewrite length_map -lengths in parameter_indices_scope, return_scope.
  destruct parameter_indices_scope as [parameters_scope indices_scope].
  have scoped_args params :
    forallb (on_free_vars (entry_prefix_scope #|tags| #|defs|)) params = true ->
    forall nfixed,
    forallb (fun t => P.check_annotated_body #|defs| defs nfixed class tags t []) params = true.
  { intros scope nfixed. apply forallb_forall. intros arg appears.
    apply annotation_without_recursive_references.
    exact (proj1 (forallb_forall _ _) scope arg appears). }
  have guarded_return nfixed :
    P.check_annotated_body #|defs| defs nfixed class
      (P.tag_context P.NotSubterm p.(pcontext) ++ tags) p.(preturn) [] = true.
  { apply annotation_without_recursive_references.
    rewrite length_app PCUICFixPremGuardLemmas.Descent.tag_context_length.
    fold (entry_prefix_scope (#|p.(pcontext)| + #|tags|) #|defs|).
    now rewrite -(on_free_vars_ext _ _ _ (entry_scope_shift _ _ _)). }
  have final_ctx := reconstructed_entry_enable_fixed ambient defs fixed class tags locals
    no_strict fixed_scope zero_ctx.
  split.
  - change (P.check_entry_case #|defs| defs fixed class Σ.1 expected tags
      (tCase ci p (tRel 0) brs) = true).
    eapply (reconstructed_entry_case_callback ambient defs fixed class expected tags locals
      skel ci rawp rawc rawbrs p (tRel 0) brs md id);
      try eassumption; try reflexivity.
    + intros branch_locals tags' raw t T guarded_ctx trace branch_shape branch_casts branch_placed.
      exact (reconstructed_body_guarded ambient defs fixed class branch_locals tags' raw t T
        formed types classes guarded_ctx trace branch_shape branch_casts branch_placed).
    + symmetry. exact aligned.
    + exact (scoped_args _ parameters_scope fixed).
    + exact (scoped_args _ indices_scope fixed).
    + exact (guarded_return fixed).
  - eapply reconstructed_entry_inferred_type; try eassumption.
    + exact (scoped_args _ parameters_scope 0).
    + exact (scoped_args _ indices_scope 0).
    + exact (guarded_return 0).
Qed.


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

Local Lemma scoped_structural_domain_view (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) Γ domain s ind u erased_args :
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
    wfΣ hInj hNorm typed decomposed) as [args [core erased]].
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
  | traced : R.annotation_derivation _ _ _ (ej_infer _ (Ast.tApp (Ast.tInd _ _) _) (tInd _ _ _) _) |- _ =>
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

Local Lemma moved_application_core t u (step : R.application_lift_step t u) ind inst args :
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core u =
    tInd ind inst args -> False.
Proof.
  induction step; cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core];
    try exact IHstep.
  now destruct (subst0 [a] B'); discriminate.
Qed.

Local Lemma saturated_inductive_sort_bare Γ ind u raw subject s args :
  derives (ej_sort Γ (Ast.tApp (Ast.tInd ind u) raw) subject s) ->
  TemplateConversionSimulations.TemplateConversionReduction.source_surface_core subject =
    tInd ind u args ->
  subject = tInd ind u args.
Proof.
  intros sorting core. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ _ _ (ej_infer _ (Ast.tApp (Ast.tInd _ _) _) _ _) |- _ =>
    inversion traced; subst
  end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : R.application_lift_step _ _ |- _ => exact (False_rect _ (moved_application_core _ _ H _ _ _ core))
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
  match goal with traced : R.annotation_derivation _ _ _ (ej_infer _ _ _ _) |- _ => inversion traced; subst end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_leaf_origin _ _ _ |- _ => inversion H; subst; discriminate core
    | H : R.application_lift_step _ _ |- _ => exact (False_rect _ (moved_application_core _ _ H _ _ _ core))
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
  | traced : R.annotation_derivation _ _ _ (ej_infer _ (Ast.tCast _ _ _) _ _) |- _ => inversion traced; subst
  end.
  all: cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core] in core.
  all: try discriminate core.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : R.application_lift_step _ _ |- _ => exact (False_rect _ (moved_application_core _ _ H _ _ _ core))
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

Local Lemma moved_application_not_product t u (step : R.application_lift_step t u) name raw_A raw_B :
  trans u = Ast.tProd name raw_A raw_B -> False.
Proof.
  induction step; cbn [trans]; try exact IHstep.
  destruct (subst0 [a] B'); cbn [up_at trans]; intro erased;
    destruct (trans f); discriminate erased.
Qed.

Local Lemma literal_product_cast_trace Γ raw target ck chosen s name raw_A raw_B :
  derives (ej_sort Γ (Ast.tCast raw ck target) chosen s) ->
  trans chosen = Ast.tProd name raw_A raw_B ->
  ∑ A target_sort, derives (ej_sort Γ target A target_sort) *
    derives (ej_check Γ raw chosen A) *
    (Σ ⨾ Γ ⊢ chosen : tSort s).
Proof.
  intros sorting erased. inversion sorting; subst.
  match goal with
  | traced : R.annotation_derivation _ _ _ (ej_infer _ (Ast.tCast _ _ _) _ _) |- _ => inversion traced; subst
  end.
  all: try solve [match goal with
    | H : direct_global_eta_trace _ _ _ + direct_global_application_trace _ _ [] _ _ |- _ =>
      destruct H as [eta|saturated]; [inversion eta|inversion saturated]
    | H : direct_leaf_origin _ _ _ |- _ => inversion H
    | H : Ast.tCast _ _ _ = Ast.mkApps ?f [_] |- _ => destruct f; discriminate H
    | H : Ast.mkApps ?f [_] = Ast.tCast _ _ _ |- _ => destruct f; discriminate H
    | H : R.application_lift_step _ _ |- _ => exact (False_rect _ (moved_application_not_product _ _ H _ _ _ erased))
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
    exact (reconstructed_scope_trace _ child depth width ctx_ok head).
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
  match goal with H : (_ = _) + _ |- _ => destruct H as [->|[factor [_ ->]]] end.
  - apply sq. match goal with H : R.annotation_derivation _ _ _ (ej_infer _ _ ?t _) |- _ => exists t, s end.
    split; [split; [split|]|]; try reflexivity; try assumption.
    now eapply R.sorting.
  - destruct factor as [cache [from [into [cache_sort facts]]]].
    cbn [projT1 projT2] in sorted |- *.
    unfold up_at in sorted |- *.
    destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
    destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
    destruct cache;
      try solve [exfalso; eapply TemplateConversionReduction.arity_lift_not_sorted;
        eassumption].
    destruct (PCUICConversionBoundary.inversion_tUp sorted) as [operand_typed _].
    apply sq. match type of operand_typed with
    | _ ⨾ _ ⊢ ?operand : tSort ?operand_sort => exists operand, operand_sort
    end.
    split; [split; [split|]|]; try reflexivity; try exact operand_typed.
    now eapply R.sorting.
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
    + destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
      destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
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
      destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
      destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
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
Local Lemma reconstructed_uniform_scope Γ raw defs kn mib u prefix i r d component :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  derives (ej_sort Γ r.(TemplateBasicAst.dtype) d.(dtype) d.(dsort)) ->
  view raw = map template_erased_definition defs ->
  cast_targets_well_scoped Σ raw defs ->
  nth_error raw i = Some r ->
  nth_error defs i = Some d ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  nth_error mib.(ind_bodies) i = Some component ->
  P.check_fixpoint_prefix mib component kn u prefix i (skeleton_def d) = true ->
  P.check_uniform_arguments #|prefix.(P.prefix_uniform)| prefix.(P.prefix_nfixed) d = true.
Proof.
  intros typed traced erased cast_targets raw_at pcuic_at recovered component_at prefix_checked.
  change (map (TemplateBasicAst.map_def uniform_term_view uniform_term_view) raw =
    map template_erased_definition defs) in erased.
  have member_eq := f_equal (fun defs => nth_error defs i) erased.
  rw !nth_error_map raw_at pcuic_at in member_eq.
  have type_view : uniform_term_view r.(TemplateBasicAst.dtype) = trans d.(dtype).
  { now injection member_eq as ? ? ? ?. }
  have rarg_eq : r.(TemplateBasicAst.rarg) = d.(rarg).
  { now injection member_eq as ? ? ? ?. }
  destruct cast_targets as [_ scope].
  rw recovered in scope.
  have scope_r := nth_error_forallb raw_at scope.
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

(** Guardedness is a property of the supplied body. Use the Template
    descent tags for visible occurrences and the reconstruction trace
    for occurrences copied into stored types. *)
Local Lemma reconstructed_entry_guarded Γ raw defs kn mib u prefix i r d component :
  wf_local Σ Γ ->
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ d ->
  reconstruct_member Γ (fix_context defs) r d ->
  view raw = map template_erased_definition defs ->
  cast_targets_well_scoped Σ raw defs ->
  nth_error raw i = Some r ->
  nth_error defs i = Some d ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  nth_error mib.(ind_bodies) i = Some component ->
  P.check_fixpoint_prefix mib component kn u prefix i (skeleton_def d) = true ->
  P.check_one_fix_with_prefix Σ.1 #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true ->
  P.check_fix_shape Σ.1 defs = true ->
  member_lifts_placed defs prefix d ->
  P.check_common_result_class defs = true ->
  P.check_annotated_definition #|defs| defs prefix.(P.prefix_nfixed)
    (Sort.is_propositional d.(dsort)) Σ.1 (mkInd kn i) []
    (S d.(rarg)) d.(dbody) = true.
Proof.
  intros local formed types typed_body member erased scope raw_at def_at recovered ctor_at prefix_ok
    shape block_shape placed shared_class.
  have classes := reconstructed_common_classes Γ defs d types block_shape shared_class
    ltac:(now eapply nth_error_In).
  destruct (reconstructed_member_entry_inputs Γ raw defs kn mib u prefix i r d component
    types member erased scope raw_at def_at recovered ctor_at prefix_ok shape placed)
    as [raw_case entry_inputs].
  have traced := raw_body_trace _ _ _ _ _ _ _ member.
  pose fixed := prefix.(P.prefix_nfixed).
  pose class := Sort.is_propositional d.(dsort).
  have terminal := reconstructed_entry_terminal Γ defs fixed class (mkInd kn i)
    formed types classes reconstructed_check_scope reconstructed_sort_scope.
  exact (reconstruction_entry_telescope Γ defs fixed class (mkInd kn i)
    terminal _ traced [] [] [] (S d.(rarg)) raw_case entry_inputs).
Qed.

Local Lemma reconstructed_annotations_guarded Γ raw defs :
  wf_local Σ Γ ->
  wf_fixpoint Σ defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  reconstructs Γ raw defs ->
  view raw = map template_erased_definition defs ->
  cast_targets_well_scoped Σ raw defs ->
  P.check_fix_shape Σ.1 defs = true ->
  P.check_common_result_class defs = true ->
  lifts_placed defs ->
  premguard_members_guarded Σ.1 defs.
Proof.
  intros local formed types bodies trace erased cast_scope shape classes placement
    kn mib u prefix recovered.
  have members := split_block_derivation _ _ _ _ _ _ _ trace.
  have placed := placement _ _ _ _ recovered.
  apply forall_nth_error_All. intros i [index d] found.
  rw nth_error_mapi in found.
  destruct (nth_error defs i) as [selected|] eqn:selected_at; [|discriminate].
  injection found as <- <-.
  destruct (All2_nth_error_Some_r _ _ members selected_at) as [r [raw_at member]].
  have typed_signature := All_nth_error _ _ _ _ _ types selected_at.
  have typed_body := All_nth_error _ _ _ _ _ bodies selected_at.
  have placed_body := All_nth_error _ _ _ _ _ placed selected_at.
  destruct (accepted_member_shape Σ.1 defs kn mib u prefix i selected recovered shape selected_at)
    as [component [component_at [prefix_ok body_ok]]].
  split.
  - eapply reconstructed_uniform_scope; try eassumption.
    exact (raw_sort_trace _ _ _ _ _ _ _ member).
  - exists (Sort.is_propositional selected.(dsort)). split.
    + eapply typed_signature_result_class; [exact types|exact shape|].
      now eapply nth_error_In.
    + have guarded_body := reconstructed_entry_guarded Γ raw defs kn mib u prefix i r selected component
        local formed types typed_body member erased cast_scope raw_at selected_at recovered
        component_at prefix_ok body_ok shape placed_body classes.
      split; [|exact guarded_body].
      eapply typed_checked_entry_lifts_from_kernel; [exact wfΣ|exact assumptions|exact typed_body.1|exact guarded_body].
Qed.

End GuardedAnnotations.

Section FixedCallContext.
Context (defs : mfixpoint) (fixed : nat).

(** The caller's fixed binders stay at the start of the body context.
    Every callee has an aligned prefix and a starting residual type. *)
Local Definition fixed_call_context (Γ : context) (tags : P.subterm_context) : Type :=
  ∑ base body newer,
    (Γ = (base ,,, body) ,,, newer) ×
    (#|body| = fixed) × ((#|newer| + fixed)%nat = #|tags|) ×
    (forall index structural_position decl,
      P.is_fix_struct #|defs| defs tags index = Some structural_position ->
      nth_error Γ index = Some decl ->
      ∑ callee, aligned_fixed_domains (Σ := Σ) base body callee ×
        fixed_call_residual (Σ := Σ) base body callee newer fixed
          (lift0 (S index) decl.(decl_type))).

Local Lemma fixed_call_context_extend Γ tags decl :
  fixed_call_context Γ tags ->
  wf_local Σ (Γ ,, decl) ->
  fixed_call_context (Γ ,, decl) ((decl, P.NotSubterm) :: tags).
Proof.
  intros [base [body [newer [context_eq [size [depth initial]]]]]] local.
  subst Γ.
  exists base, body, (decl :: newer).
  split; [reflexivity|]. split; [exact size|]. split; [cbn; lia|].
  intros [|index] structural old_decl registered selected.
  - discriminate.
  - change (nth_error ((base ,,, body) ,,, newer) index = Some old_decl) in selected.
    have previous : P.is_fix_struct #|defs| defs tags index = Some structural.
    { have remove := is_fix_struct_remove_binder #|defs| defs [] [] tags decl (S index)
        eq_refl (Nat.lt_0_succ index).
      cbn in remove. now rw registered in remove. }
    destruct (initial index structural old_decl previous selected) as [callee [aligned residual]].
    exists callee. split; [exact aligned|].
    destruct residual as [signature [s [pending [consumed [tail [prefix [read [sorted raised]]]]]]]].
    exists signature, s, pending, consumed, tail. split; [exact prefix|]. split; [exact read|].
    have sorted' := PCUICWeakeningTyp.weakening (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct) Σ ((base ,,, body) ,,, newer) [decl] _ _ wfΣ local sorted.
    have raised' := raise_weakening (positivity_stable := pst)
      (gcc := PCUICFixPremGuardCorrect.prem_guard_checker_correct)
      wfΣ (Γ' := []) (Γ'' := [decl]) local raised.
    cbn [length lift_context app_context] in sorted', raised' |- *.
    rw !simpl_lift in sorted', raised'; try lia.
    split; [exact sorted'|exact raised'].
Qed.

End FixedCallContext.

Section FixedCallContextExtension.
Context (defs : mfixpoint) (fixed : nat).

Local Lemma fixed_call_context_retag Γ tags tags' :
  #|tags| = #|tags'| ->
  fixed_call_context defs fixed Γ tags ->
  fixed_call_context defs fixed Γ tags'.
Proof.
  intros size [base [body [newer [same [fixed_size [depth residual]]]]]].
  exists base, body, newer. split; [exact same|]. split; [exact fixed_size|].
  split; [now rw -size|].
  intros index rarg decl registered selected.
  apply (residual index rarg decl); [|exact selected].
  unfold P.is_fix_struct in *. now rw size.
Qed.

Local Lemma fixed_call_context_extend_telescope Γ tags Ξ tags' :
  fixed_call_context defs fixed Γ tags ->
  #|tags'| = #|Ξ| ->
  wf_local Σ (Γ ,,, Ξ) ->
  fixed_call_context defs fixed (Γ ,,, Ξ) (tags' ++ tags).
Proof.
  intros base. induction Ξ as [|decl Ξ ih] in tags' |- *;
    destruct tags' as [|tag tags']; cbn [length]; try discriminate.
  - intros _ _. exact base.
  - intros size local. injection size as same.
    have prev := ih tags' same (All_local_env_tip local).1.
    have extended := fixed_call_context_extend defs fixed _ _ decl prev local.
    refine (fixed_call_context_retag _ _ _ _ extended). reflexivity.
Qed.
End FixedCallContextExtension.

Import RecursionSyntax.

(** Prefixes in the recursive context are the declared product prefixes,
    lifted over all members of the block. *)
Local Lemma lift_fixed_prefix_products count t n k :
  strip_prods count (lift n k t) =
  option_map (fun '(ctx, result) =>
    (lift_context n k ctx, lift n (#|ctx| + k) result)) (strip_prods count t).
Proof.
  induction count in t, k |- *; [reflexivity|].
  cbn [strip_prods]. rw fixed_strip_up_lift.
  destruct (strip_up t); cbn [lift obind]; try reflexivity.
  rw IHcount.
  destruct (strip_prods count t0_2) as [[ctx result]|];
    cbn [obind option_map]; [|reflexivity].
  change (ctx ++ [vass na sA t0_1]) with ([vass na sA t0_1] ,,, ctx).
  rw lift_context_app.
  replace (#|[vass na sA t0_1] ,,, ctx| + k) with (#|ctx| + S k); [reflexivity|].
  unfold app_context. rw length_app. cbn. lia.
Qed.

Local Lemma lift_fixed_prefix_domains n caller callee :
  map (fun d => P.prefix_term d.(decl_type)) caller =
    map (fun d => P.prefix_term d.(decl_type)) callee ->
  map (fun d => P.prefix_term d.(decl_type)) (lift_context n 0 caller) =
    map (fun d => P.prefix_term d.(decl_type)) (lift_context n 0 callee).
Proof.
  induction caller as [|d caller ih] in callee |- *; destruct callee as [|e callee];
    cbn [map]; try discriminate; [reflexivity|].
  intros [= head tail].
  have size := f_equal (@length term) tail. rw !length_map in size.
  change (map (fun d => P.prefix_term d.(decl_type)) (lift_context n 0 (caller ,, d)) = map (fun d => P.prefix_term d.(decl_type)) (lift_context n 0 (callee ,, e))).
  rw !lift_context_snoc. cbn [snoc map]. f_equal; [|exact (ih _ tail)].
  rw size. now apply fixed_domain_shape_after_lift.
Qed.

Local Lemma entry_recursive_lookup Γ defs (tags : P.subterm_context) locals index structural decl :
  #|locals| = #|tags| ->
  P.is_fix_struct #|defs| defs tags index = Some structural ->
  nth_error ((Γ ,,, fix_context defs) ,,, locals) index = Some decl ->
  ∑ j d, nth_error defs j = Some d ×
    (lift0 (S index) decl.(decl_type) = lift0 #|locals| (lift0 #|fix_context defs| d.(dtype))).
Proof.
  intros depth active selected.
  unfold P.is_fix_struct in active.
  destruct ((_ <=? _) && (_ <? _)) eqn:window; [|discriminate].
  move/andP: window => [/Nat.leb_le lower /Nat.ltb_lt upper].
  rw -depth in lower, upper, active.
  destruct (nth_error defs (#|defs| - 1 - (index - #|locals|))) as [d|] eqn:found; [|discriminate].
  have below : index - #|locals| < #|fix_context defs| by rw fix_context_length; lia.
  unfold app_context in selected.
  rw (nth_error_app_ge _ _ _ lower) (nth_error_app_lt _ _ _ below) in selected.
  unfold fix_context in below, selected.
  rw List.length_rev in below.
  rw (nth_error_rev_inv _ _ below) mapi_length nth_error_mapi in selected.
  replace (#|defs| - S (index - #|locals|)) with (#|defs| - 1 - (index - #|locals|)) in selected by lia.
  rw found in selected. injection selected as <-.
  eexists. exists d. split; [exact found|].
  cbn [decl_type]. rw fix_context_length !simpl_lift; try lia.
  f_equal. lia.
Qed.

(** At a branch of the distinguished match, the caller's actual fixed
    binders are the outer part of the parsed lambda context. All remaining
    lambdas and the branch declarations are newer than this prefix. *)
Local Lemma entry_fixed_call_context Γ defs kn mib u prefix i d Δ entry Ξ tags :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  P.check_fix_shape Σ.1 defs = true ->
  nth_error defs i = Some d ->
  Σ ⨾ Γ ,,, fix_context defs ⊢ d.(dbody) : lift0 #|fix_context defs| d.(dtype) ->
  annotated_entry_case (S d.(rarg)) d.(dbody) = Some (Δ, entry) ->
  #|Δ| = S d.(rarg) ->
  #|Ξ| + #|Δ| = #|tags| ->
  wf_local Σ (((Γ ,,, fix_context defs) ,,, Δ) ,,, Ξ) ->
  ∥ fixed_call_context defs prefix.(P.prefix_nfixed)
      (((Γ ,,, fix_context defs) ,,, Δ) ,,, Ξ) tags ∥.
Proof.
  intros types recovered shape at_caller body_typed read count depth local.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  destruct (accepted_member_shape Σ.1 defs kn mib u prefix i d recovered shape at_caller)
    as [component [_ [caller_ok _]]].
  have bound := checked_entry_fixed_depth _ _ _ _ _ _ _ caller_ok.
  pose (fixed := prefix.(P.prefix_nfixed)).
  pose (later := S d.(rarg) - fixed).
  have total : later + fixed = S d.(rarg) by unfold later, fixed; lia.
  pose (body := skipn later Δ).
  pose (newer := Ξ ++ firstn later Δ).
  have size : #|body| = fixed by unfold body; rw length_skipn; lia.
  have ctx : (((Γ ,,, fix_context defs) ,,, Δ) ,,, Ξ) =
      (((Γ ,,, fix_context defs) ,,, body) ,,, newer).
  { unfold body, newer, app_context. now rw -app_assoc (app_assoc (firstn later Δ) (skipn later Δ)) firstn_skipn. }
  have depth' : #|newer| + fixed = #|tags|.
  { unfold newer. rw length_app firstn_length. lia. }
  have body_local : wf_local Σ ((Γ ,,, fix_context defs) ,,, body).
  { rw ctx in local. exact (All_local_env_app_inv local).1. }
  have caller_type := All_nth_error _ _ _ _ _ types at_caller.
  have base_wf := typing_wf_local body_typed.
  apply sq. exists (Γ ,,, fix_context defs), body, newer.
  split; [exact ctx|]. split; [exact size|]. split; [exact depth'|].
  intros index structural decl active selected.
  have lookup : nth_error ((Γ ,,, fix_context defs) ,,, (Ξ ++ Δ)) index = Some decl.
  { unfold app_context in *. now rw -app_assoc. }
  destruct (entry_recursive_lookup Γ defs tags (Ξ ++ Δ) index structural decl
    ltac:(now rw length_app) active lookup) as [j [e [at_callee head_type]]].
  destruct (accepted_member_shape Σ.1 defs kn mib u prefix j e recovered shape at_callee)
    as [component' [_ [callee_ok _]]].
  have callee_type := All_nth_error _ _ _ _ _ types at_callee.
  destruct (checked_members_fixed_domains wfΣ injectivity normalization Γ d e mib component component'
    kn u prefix i j (unlift_TypUniv caller_type) (unlift_TypUniv callee_type) caller_ok callee_ok)
    as [caller [callee [rest [tail [[caller_read callee_read] same]]]]].
  pose (n := #|fix_context defs|).
  have read_caller : strip_prods fixed (lift0 n d.(dtype)) =
      Some (lift_context n 0 caller, lift n (#|caller| + 0) rest).
  { unfold fixed. now rw lift_fixed_prefix_products caller_read. }
  have read_callee : strip_prods fixed (lift0 n e.(dtype)) =
      Some (lift_context n 0 callee, lift n (#|callee| + 0) tail).
  { unfold fixed. now rw lift_fixed_prefix_products callee_read. }
  pose proof (sorted := recursive_lifted_type wfΣ base_wf caller_type).
  pose proof (sorted' := recursive_lifted_type wfΣ base_wf callee_type).
  pose proof (aligned := selected_body_fixed_entry_domains wfΣ injectivity normalization _ _ _ _ fixed later
    Δ entry _ _ body_typed sorted ltac:(now rw total) read_caller).
  destruct (typed_fixed_context _ _ _ _ _ _ sorted read_caller) as [caller_local _].
  destruct (typed_fixed_context _ _ _ _ _ _ sorted' read_callee) as [callee_local assumptions_only].
  exists (lift_context n 0 callee). split.
  - exact (aligned_fixed_domains_callee wfΣ injectivity normalization comparison _ _ _ _ aligned
      (lift_fixed_prefix_domains n _ _ same) assumptions_only body_local caller_local callee_local).
  - have typed := type_Rel Σ _ index decl local selected.
    rw ctx in typed. fold fixed. rw -size in read_callee |- *.
    eapply (fixed_call_residual_initial wfΣ _ _ _ _ _ _ _ (tRel index) read_callee); [|exact typed].
    rw size depth' -depth -length_app -head_type. exact typed.
Qed.

(** Advance the callee telescope using the actual argument in the
    reconstruction derivation. Its skeleton identifies the fixed slot. *)
Local Lemma reconstructed_fixed_application Γ body callee newer position
    app_name app_dom_sort app_cod_sort app_dom app_cod app_sort raw arg :
  let Δ := (Γ ,,, body) ,,, newer in
  let n := #|newer| + position in
  let product := tProd app_name app_dom_sort app_cod_sort app_dom app_cod in
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  fixed_call_residual (Σ := Σ) Γ body callee newer (S position) product ->
  Σ ⨾ Δ ⊢ product : tSort app_sort ->
  derives (ej_check Δ raw arg app_dom) ->
  annotation_skeleton arg = tRel n ->
  ∥ (arg = tRel n) ×
  fixed_call_residual (Σ := Σ) Γ body callee newer position (subst0 [arg] app_cod) ∥.
Proof.
  intros Δ n product aligned residual sorted checked visible.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (@fixed_call_residual_step cf pc pst Σ wfΣ injectivity normalization
    (staged_completed_view ds) (staged_direct_signatures ds)
    (staged_split_backend ds (template_universes Σ))
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ) oracle Γ body callee newer position
    app_name app_dom_sort app_cod_sort app_dom app_cod app_sort aligned residual sorted)
    as [literal tail].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  have -> := (checked_literal_from_skeleton
    (declarations := staged_completed_view ds)
    (signature_backend := staged_direct_signatures ds)
    (backend := staged_split_backend ds (template_universes Σ))
    (direct_sortb use_sprop (global_ext_levels Σ))
    (direct_instanceb (global_ext_levels Σ) Σ) oracle wfΣ normalization injectivity comparison
    Δ raw arg app_dom n checked visible literal).
  exact (sq (eq_refl, tail)).
Qed.

(** Traverse the fixed slots in application order, instantiating the
    residual signature after each argument has been shown to be literal. *)
Local Lemma reconstructed_fixed_frames Γ body callee newer remaining frames :
  let Δ := (Γ ,,, body) ,,, newer in
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  forall head T result,
    fixed_call_residual (Σ := Σ) Γ body callee newer remaining T ->
    Σ ⨾ Δ ⊢ head : T ->
    Σ ⨾ Δ ⊢ mkApps head frames : result ->
    All (fun frame => ∑ raw, derives (ej_check Δ raw frame.(aa_arg) frame.(aa_dom)))
      (firstn remaining frames) ->
    map (fun frame => annotation_skeleton frame.(aa_arg)) (firstn remaining frames) =
      map (fun i => tRel (#|newer| + i)) (List.rev (seq 0 remaining)) ->
    map aa_arg (firstn remaining frames) =
      map (fun i => tRel (#|newer| + i)) (List.rev (seq 0 remaining)).
Proof.
  intros Δ aligned.
  revert frames. induction remaining as [|remaining ih];
    intros frames head T result residual typed applied traces skeletal.
  - reflexivity.
  - have positions : List.rev (seq 0 (S remaining)) = remaining :: List.rev (seq 0 remaining).
    { rw seq_S rev_app_distr. reflexivity. }
    rw positions in skeletal |- *.
    destruct frames as [|frame frames]; cbn [firstn map] in traces, skeletal |- *;
      [discriminate skeletal|].
    injection skeletal as visible rest.
    inversion traces as [|? ? [raw checked] tail]; subst.
    cbn [mkApps] in applied.
    destruct (annotated_mkApps_head applied) as [first_type first_typed].
    unfold mkApp in first_typed.
    destruct (inversion_tApp first_typed) as [domain [codomain [typed_head typed_arg]]].
    pose product := tProd frame.(aa_name) frame.(aa_sdom) frame.(aa_scod)
      frame.(aa_dom) frame.(aa_cod).
    have chain := typing_unique wfΣ _ _ _ _ typed typed_head.
    have for_frame := fixed_call_residual_chain Γ body callee newer _ T product residual chain.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed_head) as [sort_product sorted_product].
    destruct (reconstructed_fixed_application Γ body callee newer remaining
       _ _ _ _ _ _ raw frame.(aa_arg) aligned for_frame sorted_product checked visible) as [[literal next]].
    f_equal; [exact literal|].
    have first : Σ ⨾ Δ ⊢ mkApp frame head : subst0 [frame.(aa_arg)] frame.(aa_cod).
    { unfold mkApp. exact (type_App _ _ _ _ _ _ _ _ _ domain codomain typed_head typed_arg). }
    exact (ih frames (mkApp frame head) _ result next first applied tail rest).
Qed.

Local Lemma fixed_nth_error_firstn {A} (xs : list A) n i :
  i < n -> nth_error (firstn n xs) i = nth_error xs i.
Proof.
  induction n in xs, i |- *; [lia|].
  destruct xs, i; cbn [firstn nth_error]; intros bound; try reflexivity.
  apply IHn. lia.
Qed.

Local Lemma fixed_frames_from_skeleton Γ body callee newer remaining frames head T result :
  let Δ := (Γ ,,, body) ,,, newer in
  aligned_fixed_domains (Σ := Σ) Γ body callee ->
  fixed_call_residual (Σ := Σ) Γ body callee newer remaining T ->
  Σ ⨾ Δ ⊢ head : T ->
  Σ ⨾ Δ ⊢ mkApps head frames : result ->
  All (fun frame => ∑ raw, derives (ej_check Δ raw frame.(aa_arg) frame.(aa_dom)))
    (firstn remaining frames) ->
  P.check_fixed_prefix (#|newer| + remaining)
    remaining (map (fun frame => annotation_skeleton frame.(aa_arg)) frames) = true ->
  P.check_fixed_prefix (#|newer| + remaining) remaining (map aa_arg frames) = true.
Proof.
  intros Δ aligned residual typed applied traces skeletal.
  unfold P.check_fixed_prefix in skeletal |- *.
  have shape :
    map (fun frame => annotation_skeleton frame.(aa_arg)) (firstn remaining frames) =
    map (fun i => tRel (#|newer| + i)) (List.rev (seq 0 remaining)).
  { apply nth_error_ext. intro slot.
    destruct (lt_dec slot remaining) as [inside|outside].
    - rw !nth_error_map (fixed_nth_error_firstn _ _ _ inside).
      have at_slot := (proj1 (forallb_forall _ _) skeletal) slot
        ltac:(apply in_seq; lia).
      rw nth_error_map in at_slot.
      destruct (nth_error frames slot) as [frame|] eqn:frame_at; [|discriminate].
      cbn [option_map] in at_slot.
      destruct (annotation_skeleton frame.(aa_arg)) eqn:frame_view; try discriminate at_slot.
      apply eqb_eq in at_slot. subst n.
      rw (nth_error_rev_inv (seq 0 remaining) slot ltac:(rw length_seq; exact inside)).
      rw length_seq nth_error_seq (proj2 (Nat.ltb_lt (remaining - S slot) remaining) ltac:(lia)).
      cbn. rw frame_view. replace (#|newer| + remaining - S slot) with (#|newer| + (remaining - S slot)) by lia. reflexivity.
    - have left_none : nth_error
          (map (fun frame => annotation_skeleton frame.(aa_arg)) (firstn remaining frames)) slot = None
        by apply nth_error_None; rw length_map length_firstn; lia.
      have right_none : nth_error
          (map (fun i => tRel (#|newer| + i)) (List.rev (seq 0 remaining))) slot = None
        by apply nth_error_None; rw length_map List.length_rev length_seq; lia.
      now rw left_none right_none. }
  have literal := reconstructed_fixed_frames _ _ _ _ _ _ aligned _ _ _ residual typed applied traces shape.
  apply forallb_forall. intros slot within.
  apply in_seq in within.
  have at_slot := f_equal (fun args => nth_error args slot) literal.
  destruct (lt_dec slot remaining) as [inside|outside]; [|lia].
  rw !nth_error_map (fixed_nth_error_firstn _ _ _ inside) in at_slot.
  rw (nth_error_rev_inv (seq 0 remaining) slot ltac:(rw length_seq; exact inside)) in at_slot.
  rw length_seq nth_error_seq (proj2 (Nat.ltb_lt (remaining - S slot) remaining) ltac:(lia)) in at_slot.
  change (option_map aa_arg (nth_error frames slot) =
    Some (tRel (#|newer| + (remaining - S slot)))) in at_slot.
  rw nth_error_map at_slot.
  have arithmetic : #|newer| + (remaining - S slot) = #|newer| + remaining - S slot by lia.
  now rw arithmetic eqb_refl.
Qed.

Local Lemma reconstructed_relative_placement defs fixed Γ tags index decl frames result :
  fixed_call_context defs fixed Γ tags ->
  nth_error Γ index = Some decl ->
  Σ ⨾ Γ ⊢ mkApps (tRel index) frames : result ->
  All (fun frame => ∑ raw, derives (ej_check Γ raw frame.(aa_arg) frame.(aa_dom)))
    (firstn fixed frames) ->
  P.guard_fix_body_spine #|defs| defs fixed tags (tRel index)
    (map (fun frame => annotation_skeleton frame.(aa_arg)) frames) = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| (tRel index)
    (map aa_arg frames) = true.
Proof.
  intros context selected typed traces shape.
  cbn [visible_spines_placed_rargs P.guard_fix_body_spine] in shape |- *.
  rw recursive_argument_position_for_tags.
  destruct (P.is_fix_struct #|defs| defs tags index) as [structural|] eqn:recursive;
    [|reflexivity].
  move/andP: shape => [fixed_shape smaller].
  apply/andP. split.
  - rw length_map. apply Nat.ltb_lt.
    rw nth_error_map in smaller.
    destruct (nth_error frames structural) eqn:found; [|discriminate].
    apply nth_error_Some. now rw found.
  - destruct context as [base [body [newer [same [size [depth initial]]]]]].
    destruct (initial index structural decl recursive selected) as [callee [aligned residual]].
    have relative := type_Rel Σ Γ _ _ (typing_wf_local typed) selected.
    subst Γ. rw -depth.
    exact (fixed_frames_from_skeleton base body callee newer fixed frames _ _ _
      aligned residual relative typed traces ltac:(now rw depth)).
Qed.

(** A recursive application keeps its head and its number of arguments
    across reconstruction. Casts and lifts do not consume arguments. *)
Local Fixpoint raw_recursive_application rargs depth (raw : Ast.term) : option (nat * nat) :=
  match raw with
  | Ast.tRel n => option_map (fun rarg => (rarg, 0)) (P.recursive_argument_position rargs depth n)
  | Ast.tCast body _ _ => raw_recursive_application rargs depth body
  | Ast.tApp head args =>
      option_map (fun '(rarg, count) => (rarg, (count + #|args|)%nat))
        (raw_recursive_application rargs depth head)
  | _ => None
  end.

Local Fixpoint annotated_recursive_application rargs depth (t : term) : option (nat * nat) :=
  match t with
  | tRel n => option_map (fun rarg => (rarg, 0)) (P.recursive_argument_position rargs depth n)
  | tUp _ _ t | tUpA _ _ t => annotated_recursive_application rargs depth t
  | tApp _ _ _ _ _ head _ =>
      option_map (fun '(rarg, count) => (rarg, S count))
        (annotated_recursive_application rargs depth head)
  | _ => None
  end.

Local Lemma raw_recursive_application_mkApps rargs depth head args :
  raw_recursive_application rargs depth (Ast.mkApps head args) =
  option_map (fun '(rarg, count) => (rarg, (count + #|args|)%nat))
    (raw_recursive_application rargs depth head).
Proof.
  destruct args as [|arg args].
  - cbn [Ast.mkApps length]. destruct (raw_recursive_application rargs depth head) as [[p n]|];
      cbn; now rw ?Nat.add_0_r.
  - destruct head; try reflexivity.
    cbn [Ast.mkApps raw_recursive_application].
    destruct (raw_recursive_application rargs depth head) as [[p n]|]; cbn; [|reflexivity].
    now rw length_app Nat.add_assoc.
Qed.

Local Lemma annotated_recursive_application_up_at rargs depth T s t :
  annotated_recursive_application rargs depth (up_at T s t) =
  annotated_recursive_application rargs depth t.
Proof. destruct T; reflexivity. Qed.

Local Lemma annotated_recursive_application_moves rargs depth t u :
  R.application_lift_step t u ->
  annotated_recursive_application rargs depth t = annotated_recursive_application rargs depth u.
Proof.
  induction 1; cbn [annotated_recursive_application]; try assumption.
  now rw annotated_recursive_application_up_at.
Qed.

Local Lemma raw_recursive_cast_has_structural rargs depth fixed raw pending :
  recursive_casts_placed rargs fixed depth raw true pending = true ->
  forall rarg count,
    raw_recursive_application rargs depth raw = Some (rarg, count) ->
    rarg < count + #|pending|.
Proof.
  induction raw in pending |- *; cbn [recursive_casts_placed raw_recursive_application];
    intros safe rarg count recursive; try discriminate.
  - destruct (P.recursive_argument_position rargs depth n) as [selected|]; [|discriminate].
    injection recursive as <- <-.
    apply Nat.ltb_lt. exact (proj1 (andb_prop _ _ safe)).
  - specialize (IHraw1 [] safe rarg count recursive). cbn [length] in IHraw1. lia.
  - destruct (raw_recursive_application rargs depth raw) as [[selected argc]|] eqn:head;
      [|discriminate].
    injection recursive as <- <-.
    have enough := IHraw (args ++ pending) (proj2 (andb_prop _ _ safe)) selected argc eq_refl.
    rw length_app in enough. lia.
Qed.

Local Lemma closed_recursive_application rargs depth t :
  closedn 0 t -> annotated_recursive_application rargs depth t = None.
Proof.
  induction t; cbn [annotated_recursive_application closedn]; try reflexivity.
  - discriminate.
  - exact IHt.
  - move/andP => [/andP [_ head] _]. now rw (IHt3 head).
  - move/andP => [_ head]. now apply IHt2.
Qed.

Local Definition reconstruction_recursive_application_goal rargs depth j : Prop :=
  match j with
  | ej_infer _ raw t _ | ej_check _ raw t _ | ej_sort _ raw t _ =>
      raw_recursive_application rargs depth raw = annotated_recursive_application rargs depth t
  | _ => True
  end.

Local Lemma reconstruction_recursive_application rargs depth j :
  derives j -> reconstruction_recursive_application_goal rargs depth j.
Proof.
  induction 1; cbn [reconstruction_recursive_application_goal
    raw_recursive_application annotated_recursive_application] in *; try exact I;
    try reflexivity; try assumption.
  - destruct s as [eta|saturated].
    + have closed := (direct_global_eta_closed _ _ _ eta).1.
      rw (closed_recursive_application _ _ _ closed).
      now inversion eta.
    + have closed := (direct_global_empty_closed _ _ _ _ t0 saturated).1.
      rw (closed_recursive_application _ _ _ closed).
      now inversion saturated.
  - now inversion d.
  - rw raw_recursive_application_mkApps IHX1.
    destruct (annotated_recursive_application rargs depth f) as [[p n]|]; cbn;
      now rw ?Nat.add_1_r.
  - now rw IHX (annotated_recursive_application_moves _ _ _ _ a).
  - now rw IHX (annotated_recursive_application_moves _ _ _ _ a).
  - match goal with
    | origin : TemplateDirectCheckApplication.direct_global_application_trace _ _ _ _ _ |- _ => now inversion origin
    end.
  - destruct s as [->|[factor [_ ->]]]; [exact IHX|].
    now rw annotated_recursive_application_up_at.
  - now destruct co.
Qed.

(** Drop applications outside a cast once both the fixed prefix and the
    structural argument have already been supplied inside it. *)
Local Lemma guard_skeleton_drop_suffix (defs : mfixpoint) fixed tags t pending suffix :
  (forall structural count,
    annotated_recursive_application (map rarg defs) #|tags| t = Some (structural, count) ->
    structural < count + #|pending| /\ fixed <= count + #|pending|) ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) (pending ++ suffix) = true ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) pending = true.
Proof.
  induction t in pending |- *;
    cbn [annotation_skeleton annotated_recursive_application P.guard_fix_body_spine];
    intros enough shape; try exact shape.
  - rw recursive_argument_position_for_tags in enough.
    destruct (P.is_fix_struct #|defs| defs tags n) as [rarg|]; [|reflexivity].
    have [structural bound] := enough rarg 0 eq_refl.
    move/andP: shape => [fixed_shape smaller].
    rw (nth_error_app1 _ _ structural) in smaller.
    apply/andP. split; [|exact smaller].
    unfold P.check_fixed_prefix in fixed_shape |- *.
    apply forallb_forall. intros slot belongs.
    have at_slot := (proj1 (forallb_forall _ _) fixed_shape) slot belongs.
    apply in_seq in belongs.
    have inside : slot < #|pending| by lia.
    now rw (nth_error_app1 _ _ inside) in at_slot.
  - exact (IHt pending enough shape).
  - move/andP: shape => [arg_shape head_shape].
    apply/andP; split; [exact arg_shape|].
    apply (IHt3 (annotation_skeleton t4 :: pending)); [|exact head_shape].
    intros rarg count head.
    rewrite head in enough.
    specialize (enough rarg (S count) eq_refl).
    cbn [length]. lia.
  - exact (IHt2 pending enough shape).
Qed.

Local Lemma reconstructed_cast_guard_body defs fixed Γ tags raw t T suffix :
  derives (ej_check Γ raw t T) ->
  (forall structural count,
    annotated_recursive_application (map rarg defs) #|tags| t = Some (structural, count) ->
    fixed <= structural) ->
  recursive_casts_placed (map rarg defs) fixed #|tags| raw true [] = true ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) suffix = true ->
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true.
Proof.
  intros trace fixed_before casts shape.
  have same := reconstruction_recursive_application (map rarg defs) #|tags| _ trace.
  cbn [reconstruction_recursive_application_goal] in same.
  eapply (guard_skeleton_drop_suffix defs fixed tags t [] suffix); [|exact shape].
  intros rpos count found.
  have enough := raw_recursive_cast_has_structural _ _ _ _ _ casts rpos count (eq_trans same found).
  split; [exact enough|].
  exact (Nat.le_trans _ _ _ (fixed_before _ _ found) (Nat.lt_le_incl _ _ enough)).
Qed.

Local Lemma fixed_bounds_recursive_application defs fixed depth t p count :
  All (fun d : def sort term => fixed <= d.(rarg)) defs ->
  annotated_recursive_application (map rarg defs) depth t = Some (p, count) ->
  fixed <= p.
Proof.
  intros bounds. induction t in count |- *;
    cbn [annotated_recursive_application]; try discriminate.
  - unfold P.recursive_argument_position.
    destruct (_ && _); [|discriminate].
    rw nth_error_map. destruct nth_error as [d|] eqn:member; [|discriminate].
    intros [= <- _]. exact (All_nth_error _ _ _ _ _ bounds member).
  - exact (IHt count).
  - destruct (annotated_recursive_application _ _ t3) as [[p' argc]|] eqn:head;
      [|discriminate].
    intros [= <- _]. exact (IHt3 _ eq_refl).
  - exact (IHt2 count).
Qed.

Section PlacementTraversal.
Context (defs : mfixpoint) (fixed : nat).
Context (fixed_bounds : All (fun d : def sort term => fixed <= d.(rarg)) defs).

Local Notation rargs := (map rarg defs).

Local Definition placement_inference Γ raw t : Prop :=
  forall tags under_cast raw_pending frames result,
    fixed_call_context defs fixed Γ tags ->
    Σ ⨾ Γ ⊢ mkApps t frames : result ->
    All (fun frame => ∑ source, derives (ej_check Γ source frame.(aa_arg) frame.(aa_dom)))
      frames ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t)
      (map (fun frame => annotation_skeleton frame.(aa_arg)) frames) = true ->
    recursive_casts_placed rargs fixed #|tags| raw under_cast raw_pending = true ->
    visible_spines_placed_rargs rargs fixed false #|tags| t (map aa_arg frames) = true.

Local Definition placement_checking Γ raw t : Prop :=
  forall tags under_cast,
    fixed_call_context defs fixed Γ tags ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
    recursive_casts_placed rargs fixed #|tags| raw under_cast [] = true ->
    visible_spines_placed_rargs rargs fixed false #|tags| t [] = true.

Local Lemma placement_under_inferred_application Γ raw_fun raw_arg na sa sb A B f arg :
  derives (ej_check Γ raw_arg arg A) ->
  placement_inference Γ raw_fun f ->
  placement_checking Γ raw_arg arg ->
  placement_inference Γ (Ast.mkApps raw_fun [raw_arg]) (tApp na sa sb A B f arg).
Proof.
  intros arg_trace ih_fun ih_arg tags under_cast raw_pending frames result context applied traces shape casts.
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  move/andP: shape => [arg_shape head_shape].
  rw recursive_casts_placed_mkApps in casts.
  cbn [forallb app] in casts. rw andb_true_r in casts.
  move/andP: casts => [arg_casts head_casts].
  cbn [visible_spines_placed_rargs]. apply/andP. split.
  - exact (ih_arg tags false context arg_shape arg_casts).
  - pose frame := mk_app_annot na sa sb A B arg.
    apply (ih_fun tags under_cast (raw_arg :: raw_pending) (frame :: frames) result
      context applied); [|exact head_shape|exact head_casts].
    constructor; [now exists raw_arg|exact traces].
Qed.

Local Lemma placement_under_cast Γ raw kind target a A :
  derives (ej_check Γ raw a A) ->
  placement_checking Γ raw a ->
  placement_inference Γ (Ast.tCast raw kind target) a.
Proof.
  intros trace ih tags under_cast raw_pending frames result context applied traces shape casts.
  cbn [recursive_casts_placed] in casts.
  have shape_without_suffix :=
    reconstructed_cast_guard_body defs fixed Γ tags raw a A _ trace
      (fun p count found => fixed_bounds_recursive_application defs fixed #|tags| a p count fixed_bounds found)
      casts shape.
  have placed := ih tags true context shape_without_suffix casts.
  exact (visible_spines_placed_promote defs fixed a false #|tags| [] (map aa_arg frames) placed).
Qed.

Local Lemma placement_under_check Γ raw t T chosen A :
  derives (ej_infer Γ raw t T) ->
  placement_inference Γ raw t ->
  ((chosen = t) + (∑ factor : PCUICRaiseLift.raise_factor (Σ := Σ) Γ T A,
      (TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ T factor.π1 × (Chain Σ Γ T A -> False)) ×
      chosen = up_at factor.π1 factor.π2.π2.π1 t)) ->
  Σ ⨾ Γ ⊢ chosen : A ->
  placement_checking Γ raw chosen.
Proof.
  intros trace ih [->|[factor [_ ->]]] typed tags under_cast context shape casts.
  - exact (ih tags under_cast [] [] A context typed All_nil shape casts).
  - pose cache := factor.π1. pose target := factor.π2.π2.π1.
    change (Σ ⨾ Γ ⊢ up_at cache target t : A) in typed.
    have [U inner] := UntypedSpineNormal.up_at_inner_typed typed.
    change (P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (up_at cache target t)) [] = true) in shape.
    have same : annotation_skeleton (up_at cache target t) = annotation_skeleton t
      by destruct cache.
    rw same in shape.
    have placed := ih tags under_cast [] [] U context inner All_nil shape casts.
    change (visible_spines_placed_rargs rargs fixed false #|tags| (up_at cache target t) [] = true).
    now destruct cache.
Qed.

Local Lemma placement_under_moved_lift Γ raw t moved T :
  R.application_lift_step t moved ->
  Σ ⨾ Γ ⊢ t ≡ moved : T ->
  placement_inference Γ raw t ->
  placement_inference Γ raw moved.
Proof.
  intros step converted ih tags under_cast raw_pending frames result context applied traces shape casts.
  have [typed_t typed_moved] := conv_typing wfΣ _ _ _ _ converted.
  have typed_frames : Σ ⨾ Γ ⊢ mkApps t frames : result.
  { eapply typed_pending_head; [exact typed_moved|exact typed_t|exact applied]. }
  have same_shape := application_lift_step_skeleton _ _ step.
  rw -same_shape in shape.
  have before := ih tags under_cast raw_pending frames result context typed_frames traces shape casts.
  exact (strict_placement_moves_outward defs fixed _ _ _ step _ before).
Qed.

Local Lemma placement_under_relative Γ index decl :
  nth_error Γ index = Some decl ->
  placement_inference Γ (Ast.tRel index) (tRel index).
Proof.
  intros selected tags under_cast raw_pending frames result context typed traces shape casts.
  eapply reconstructed_relative_placement; try eassumption.
  now apply All_firstn.
Qed.
Local Lemma placement_inference_closed Γ raw t :
  closed t ->
  placement_inference Γ raw t.
Proof.
  intros closed_t tags under_cast raw_pending frames result context applied traces shape casts.
  apply scoped_visible_spines_placed.
  apply closedn_annotation_skeleton in closed_t.
  eapply on_free_vars_impl; [|exact (closedn_on_free_vars (P := xpred0) closed_t)].
  intros i. now rw shiftnP0.
Qed.

Local Lemma placement_inference_empty Γ raw t :
  placement_inference Γ raw t ->
  forall tags under_cast T,
    fixed_call_context defs fixed Γ tags ->
    Σ ⨾ Γ ⊢ t : T ->
    P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) [] = true ->
    recursive_casts_placed rargs fixed #|tags| raw under_cast [] = true ->
    visible_spines_placed_rargs rargs fixed false #|tags| t [] = true.
Proof.
  intros ih tags under_cast T context typed shape casts.
  exact (ih tags under_cast [] [] T context typed All_nil shape casts).
Qed.

Local Definition placement_sorting Γ raw t : Prop :=
  placement_checking Γ raw t.

Local Lemma placement_from_inferred_sort Γ raw t s :
  Σ ⨾ Γ ⊢ t : tSort s ->
  placement_inference Γ raw t ->
  placement_sorting Γ raw t.
Proof.
  intros typed ih tags under_cast context shape casts.
  exact (placement_inference_empty _ _ _ ih tags under_cast _ context typed shape casts).
Qed.

Local Lemma placement_under_inferred_product Γ na rawA rawB A B sa sb :
  placement_sorting Γ rawA A ->
  placement_sorting (Γ ,, vass na sa A) rawB B ->
  placement_inference Γ (Ast.tProd na rawA rawB) (tProd na sa sb A B).
Proof.
  intros ih_A ih_B tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [T product].
  have local := typing_wf_local ((inversion_tProd product).2).
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  cbn [recursive_casts_placed] in casts.
  move/andP: shape => [domain_shape codomain_shape].
  move/andP: casts => [domain_casts codomain_casts].
  cbn [visible_spines_placed_rargs].
  apply/andP. split.
  - exact (ih_A tags false context domain_shape domain_casts).
  - exact (ih_B (tags ,, (vass na Sort.type0 (annotation_skeleton A), P.NotSubterm)) false
      (fixed_call_context_retag defs fixed _ _ _ eq_refl
        (fixed_call_context_extend defs fixed _ _ (vass na sa A) context local))
      codomain_shape codomain_casts).
Qed.

Local Lemma placement_under_inferred_lambda Γ na rawA raw_body A B body sa sb :
  placement_sorting Γ rawA A ->
  placement_inference (Γ ,, vass na sa A) raw_body body ->
  placement_inference Γ (Ast.tLambda na rawA raw_body) (tLambda na sa sb A B body).
Proof.
  intros ih_A ih_body tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [T lambda].
  destruct (inversion_tLambda lambda) as [_ [_ typed_body]].
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  cbn [recursive_casts_placed] in casts.
  move/andP: shape => [domain_shape body_shape].
  move/andP: casts => [domain_casts body_casts].
  cbn [visible_spines_placed_rargs].
  apply/andP. split; [exact (ih_A tags false context domain_shape domain_casts)|].
  eapply (placement_inference_empty _ _ _ ih_body (tags ,, (vass na Sort.type0 (annotation_skeleton A), P.NotSubterm)) false _);
    [|exact typed_body|exact body_shape|exact body_casts].
  exact (fixed_call_context_retag defs fixed _ _ _ eq_refl
    (fixed_call_context_extend defs fixed _ _ (vass na sa A) context (typing_wf_local typed_body))).
Qed.

Local Lemma placement_under_inferred_let Γ na raw_val rawA raw_body value A body B sa :
  placement_checking Γ raw_val value ->
  placement_sorting Γ rawA A ->
  placement_inference (Γ ,, vdef na sa value A) raw_body body ->
  placement_inference Γ (Ast.tLetIn na raw_val rawA raw_body)
    (tLetIn na sa value A body B).
Proof.
  intros ih_val ih_A ih_body tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [T let_typed].
  destruct (inversion_tLetIn let_typed) as [_ [_ [_ typed_body]]].
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  cbn [recursive_casts_placed] in casts.
  move/andP: shape => [/andP [value_shape type_shape] body_shape].
  move/andP: casts => [/andP [value_casts type_casts] body_casts].
  cbn [visible_spines_placed_rargs]. apply/andP. split.
  - apply/andP; split.
    + exact (ih_val tags false context value_shape value_casts).
    + exact (ih_A tags false context type_shape type_casts).
  - eapply (placement_inference_empty _ _ _ ih_body
      (tags ,, (vdef na Sort.type0 (annotation_skeleton value) (annotation_skeleton A), P.NotSubterm)) false _);
      [|exact typed_body|exact body_shape|exact body_casts].
    exact (fixed_call_context_retag defs fixed _ _ _ eq_refl
      (fixed_call_context_extend defs fixed _ _ (vdef na sa value A) context (typing_wf_local typed_body))).
Qed.

Local Lemma placement_under_inferred_projection Γ p raw c u pars s :
  placement_inference Γ raw c ->
  placement_inference Γ (Ast.tProj p raw) (tProj p u pars s c).
Proof.
  intros ih tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [U projected].
  destruct (inversion_tProj projected) as
    (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted & sort_eq).
  exact (placement_inference_empty _ _ _ ih tags false _ context subject shape casts).
Qed.

Local Definition placement_block Γ Ξ raw (nested : mfixpoint) : Prop :=
  forall i d, nth_error nested i = Some d ->
  exists r, nth_error raw i = Some r /\
    placement_sorting Γ r.(TemplateBasicAst.dtype) d.(dtype) /\
    placement_checking (Γ ,,, Ξ) r.(TemplateBasicAst.dbody) d.(dbody).

Local Lemma placement_in_nested_block Γ raw nested :
  derives (ej_mfix Γ (fix_context nested) raw nested) ->
  placement_block Γ (fix_context nested) raw nested ->
  forall tags,
    fixed_call_context defs fixed Γ tags ->
    P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton (tFix nested 0)) [] = true ->
    recursive_casts_placed rargs fixed #|tags| (Ast.tFix raw 0) false [] = true ->
    visible_spines_placed_rargs rargs fixed false #|tags| (tFix nested 0) [] = true.
Proof.
  intros trace children tags context shape casts.
  have traces := split_block_derivation _ _ _ _ _ _ _ trace.
  have size := All2_length traces.
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  rw forallb_map in shape.
  cbn [recursive_casts_placed] in casts. rw size in casts.
  cbn [visible_spines_placed_rargs].
  apply forallb_forall. intros d member.
  destruct (In_nth_error _ _ member) as [i selected].
  destruct (children _ _ selected) as [r [raw_at [domain body]]].
  have [domain_shape body_shape] := andb_prop _ _ (nth_error_forallb selected shape).
  have [domain_casts body_casts] := andb_prop _ _ (nth_error_forallb raw_at casts).
  apply/andP. split; [exact (domain tags false context domain_shape domain_casts)|].
  destruct (All2_nth_error_Some_r _ _ traces selected) as [r' [raw_at' rec]].
  rw raw_at in raw_at'. injection raw_at' as <-.
  have typed := direct_trace_typing _ (raw_body_trace _ _ _ _ _ _ _ rec).
  pose extra := P.tag_context P.NotSubterm (fix_context (map skeleton_def nested)).
  have depth : #|extra| = #|nested|
    by unfold extra; rw Descent.tag_context_length fix_context_length length_map.
  have subcontext : fixed_call_context defs fixed (Γ ,,, fix_context nested) (extra ++ tags).
  { apply fixed_call_context_extend_telescope; [exact context| |exact (typing_wf_local typed)].
    now rw depth fix_context_length. }
  specialize (body (extra ++ tags) false subcontext).
  rewrite length_app depth in body. rw Nat.add_comm in body.
  exact (body body_shape body_casts).
Qed.

(** Each source argument supplies the placement premise for the
    corresponding PCUIC argument, in the order of the instantiated
    telescope. *)
Local Definition placement_telescope Γ raw values telescope :=
  direct_argument_trace
    (fun r v A => derives (ej_check Γ r v A) * Box (placement_checking Γ r v))
    raw values telescope.

Local Definition placement_telescope_of_trace Γ raw values telescope
    (recurse : forall r v A, derives (ej_check Γ r v A) -> placement_checking Γ r v)
    (trace : direct_argument_trace (fun r v A => derives (ej_check Γ r v A))
      raw values telescope) :
  placement_telescope Γ raw values telescope.
Proof.
  induction trace as [|na sa A r raw v values Ξ checked tail ih|na sa A b raw values Ξ tail ih].
  - constructor.
  - constructor; [exact (checked, box (recurse r v A checked))|exact ih].
  - now constructor.
Defined.

Local Lemma placement_argument_list Γ raw values telescope tags :
  fixed_call_context defs fixed Γ tags ->
  placement_telescope Γ raw values telescope ->
  forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
    (annotation_skeleton v) []) values = true ->
  forallb (fun r => recursive_casts_placed rargs fixed #|tags| r false []) raw = true ->
  forallb (fun v => visible_spines_placed_rargs rargs fixed false #|tags| v []) values = true.
Proof.
  intros context arguments.
  induction arguments as [|na s A r rs v values Ξ [trace [ih]] traces IH|na s A b rs values Ξ traces IH];
    cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    now rw (ih tags false context shape casts) (IH tail_shape tail_casts).
  - exact IH.
Qed.

Local Lemma placement_case_arguments Γ rawp p telescope tags :
  fixed_call_context defs fixed Γ tags ->
  placement_telescope Γ
    (rawp.(Ast.pparams) ++ option_default (fun args => args) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) telescope ->
  forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
    (annotation_skeleton v) []) p.(pparams) = true ->
  forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
    (annotation_skeleton v) []) p.(pindices) = true ->
  forallb (fun r => recursive_casts_placed rargs fixed #|tags| r false [])
    rawp.(Ast.pparams) = true ->
  option_default
    (forallb (fun r => recursive_casts_placed rargs fixed #|tags| r false []))
    rawp.(Ast.pinvert) true = true ->
  forallb (fun v => visible_spines_placed_rargs rargs fixed false #|tags| v [])
    p.(pparams) = true /\
  forallb (fun v => visible_spines_placed_rargs rargs fixed false #|tags| v [])
    p.(pindices) = true.
Proof.
  intros context arguments params_shape indices_shape params_casts indices_casts.
  have indices_list_casts :
    forallb (fun r => recursive_casts_placed rargs fixed #|tags| r false [])
      (option_default (fun r => r) rawp.(Ast.pinvert) []) = true.
  { now destruct rawp.(Ast.pinvert). }
  have args_ok := placement_argument_list _ _ _ _ _ context arguments.
  rw !forallb_app in args_ok.
  exact (andb_prop _ _ (args_ok (andb_true_intro (conj params_shape indices_shape))
    (andb_true_intro (conj params_casts indices_list_casts)))).
Qed.

Local Lemma placement_case_return Γ ci rawp p md id tags :
  fixed_call_context defs fixed Γ tags ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  wf_predicate md id p ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) ->
  placement_checking (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    rawp.(Ast.preturn) p.(preturn) ->
  P.guard_fix_body_spine #|defs| defs fixed
    (P.tag_context P.NotSubterm (erased_context p.(pcontext)) ++ tags)
    (annotation_skeleton p.(preturn)) [] = true ->
  recursive_casts_placed rargs fixed (#|tags| + #|rawp.(Ast.pcontext)|)
    rawp.(Ast.preturn) false [] = true ->
  visible_spines_placed_rargs rargs fixed false (#|tags| + #|p.(pcontext)|) p.(preturn) [] = true.
Proof.
  intros context names pred_wf local motive shape casts.
  pose local_tags := P.tag_context P.NotSubterm (erased_context p.(pcontext)).
  have depth : #|local_tags| = #|p.(pcontext)|
    by unfold local_tags; now rw Descent.tag_context_length /erased_context length_map.
  have extended : fixed_call_context defs fixed
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (local_tags ++ tags).
  { eapply fixed_call_context_extend_telescope; [exact context| |exact local].
    now rw depth (case_predicate_context_length pred_wf). }
  specialize (motive (local_tags ++ tags) false extended shape).
  rw length_app depth Nat.add_comm in motive.
  apply motive. now rw names /forget_types length_map in casts.
Qed.

Local Definition placement_branches Γ ci p md id motive offset
    (constructors : list constructor_body) (raw : list (Ast.branch Ast.term))
    (branches : list (branch term)) : Prop :=
  forall k br, nth_error branches k = Some br ->
  exists r cd, nth_error raw k = Some r /\ nth_error constructors k = Some cd /\
  Ast.bcontext r = forget_types br.(bcontext) /\
  let branch_context := (case_branch_type ci.(ci_ind) md id p br motive (offset + k) cd).1 in
  placement_checking (Γ ,,, branch_context) r.(Ast.bbody) br.(bbody).

(** Only the caller chooses the subterm tags of a branch. Their length
    agrees with the declarations introduced by the branch. *)
Local Lemma placement_case_branches Γ ci p md id motive raw branches tags
    (branch_tags : nat -> branch term -> P.subterm_context) :
  fixed_call_context defs fixed Γ tags ->
  placement_branches Γ ci p md id motive 0 id.(ind_ctors) raw branches ->
  (forall k br, nth_error branches k = Some br ->
    #|branch_tags k br| = #|br.(bcontext)|) ->
  (forall k cd br, nth_error id.(ind_ctors) k = Some cd ->
    nth_error branches k = Some br ->
    let branch_context := (case_branch_type ci.(ci_ind) md id p br motive k cd).1 in
    wf_local Σ (Γ ,,, branch_context) × #|branch_context| = #|br.(bcontext)|) ->
  (forall k br, nth_error branches k = Some br ->
    P.guard_fix_body_spine #|defs| defs fixed (branch_tags k br ++ tags)
      (annotation_skeleton br.(bbody)) [] = true) ->
  forallb (fun br => recursive_casts_placed rargs fixed (#|tags| + #|br.(Ast.bcontext)|)
    br.(Ast.bbody) false []) raw = true ->
  forallb (fun br => visible_spines_placed_rargs rargs fixed false (#|tags| + #|br.(bcontext)|)
    br.(bbody) []) branches = true.
Proof.
  intros context branch_placement branch_depth contexts shapes casts.
  apply forallb_forall. intros br member.
  apply In_nth_error in member as [k selected].
  destruct (branch_placement _ _ selected)
    as [r [cd [raw_found [ctor_found [names checked]]]]].
  destruct (contexts _ _ _ ctor_found selected) as [local context_depth].
  cbn [Nat.add] in checked.
  have extended : fixed_call_context defs fixed
      (Γ ,,, (case_branch_type ci.(ci_ind) md id p br motive k cd).1)
      (branch_tags k br ++ tags).
  { eapply fixed_call_context_extend_telescope; [exact context| |exact local].
    now rw (branch_depth _ _ selected) context_depth. }
  specialize (checked (branch_tags k br ++ tags) false extended (shapes _ _ selected)).
  rw length_app (branch_depth _ _ selected) Nat.add_comm in checked.
  apply checked.
  have here := nth_error_forallb raw_found casts.
  now rw names /forget_types length_map in here.
Qed.

(** The ordinary case gives branch binders no descent information. The
    distinguished entry match calls the same helpers with strict tags. *)
Local Lemma placement_under_inferred_case Γ ci rawp rawc rawbrs p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
  let motive_context := case_predicate_context ci.(ci_ind) md id p in
  placement_checking (Γ ,,, motive_context) rawp.(Ast.preturn) p.(preturn) ->
  placement_checking Γ rawc c ->
  placement_branches Γ ci p md id (case_motive motive_context p)
    0 id.(ind_ctors) rawbrs brs ->
  placement_telescope Γ
    (rawp.(Ast.pparams) ++ option_default (fun args => args) rawp.(Ast.pinvert) [])
    (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
  placement_inference Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs).
Proof.
  cbv zeta.
  intros declared names motive subject branches args tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [T typed].
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      typed_motive & typed_subject & side & [_ typed_branches] & case_result).
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as declared_gen.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  try rename actual_md into md. try rename actual_id into id.
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  subst indices ps.
  cbn [annotation_skeleton P.guard_fix_body_spine pparams pindices pcontext preturn] in shape.
  rw !forallb_map in shape.
  move/andP: shape => [/andP [/andP [/andP [shape_params shape_indices] shape_c] shape_return] shape_branches].
  cbn [recursive_casts_placed Ast.test_predicate] in casts.
  move/andP: casts => [/andP [/andP [/andP [casts_params casts_return] casts_indices] casts_c] casts_branches].
  have [params_ok indices_ok] := placement_case_arguments _ _ _ _ _ context args
    shape_params shape_indices casts_params casts_indices.
  have subject_ok := subject tags false context shape_c casts_c.
  have return_ok :=
    placement_case_return _ _ _ _ _ _ _ context names pred_wf pred_local motive shape_return casts_return.
  cbn [visible_spines_placed_rargs].
  rw params_ok indices_ok subject_ok return_ok.
  pose branch_tags (_ : nat) (br : branch term) :=
    P.tag_context P.NotSubterm (erased_context br.(bcontext)).
  eapply (placement_case_branches Γ ci p md id _ rawbrs brs tags branch_tags);
    [exact context|exact branches| | | |exact casts_branches].
  - intros k br selected. unfold branch_tags.
    now rw Descent.tag_context_length /erased_context length_map.
  - intros k cd br ctor_found selected. cbv zeta.
    destruct (All2i_nth_error typed_branches ctor_found selected)
      as [branch_cache [_ [typed_body _]]].
    rw case_branch_type_fst (case_branch_context_eq branch_cache).
    split; [|exact (inst_case_branch_context_length p br)].
    rw case_branch_type_fst (case_branch_context_eq branch_cache) in typed_body.
    exact (typing_wf_local typed_body).
  - intros k br selected. exact (nth_error_forallb selected shape_branches).
Qed.

Local Lemma guard_skeleton_has_structural tags t pending :
  P.guard_fix_body_spine #|defs| defs fixed tags (annotation_skeleton t) pending = true ->
  forall structural count,
    annotated_recursive_application rargs #|tags| t = Some (structural, count) ->
    structural < count + #|pending|.
Proof.
  induction t in pending |- *;
    cbn [annotation_skeleton annotated_recursive_application P.guard_fix_body_spine];
    intros shape structural count recursive; try discriminate.
  - rw recursive_argument_position_for_tags in recursive.
    destruct (P.is_fix_struct #|defs| defs tags n) as [pos|]; [|discriminate].
    injection recursive as <- <-.
    have enough := proj2 (andb_prop _ _ shape).
    destruct (nth_error pending pos) eqn:found; [|discriminate].
    apply nth_error_Some. now rw found.
  - exact (IHt pending shape _ _ recursive).
  - destruct (annotated_recursive_application _ _ t3) as [[p argc]|] eqn:head;
      [|discriminate].
    injection recursive as <- <-.
    have enough := IHt3 (annotation_skeleton t4 :: pending) (proj2 (andb_prop _ _ shape))
      p argc eq_refl.
    cbn [length] in enough. lia.
  - exact (IHt2 pending shape _ _ recursive).
Qed.

Local Lemma raw_recursive_cast_add_boundary depth raw pending :
  recursive_casts_placed rargs fixed depth raw false pending = true ->
  (forall structural count,
    raw_recursive_application rargs depth raw = Some (structural, count) ->
    structural < count + #|pending|) ->
  recursive_casts_placed rargs fixed depth raw true pending = true.
Proof.
  induction raw in pending |- *; cbn [recursive_casts_placed raw_recursive_application];
    intros safe enough; try exact safe.
  - destruct (P.recursive_argument_position rargs depth n) as [pos|]; [|reflexivity].
    cbn in safe |- *. apply/andP. split; [|exact safe].
    apply Nat.ltb_lt. exact (enough _ _ eq_refl).
  - move/andP: safe => [args_safe head_safe].
    apply/andP. split; [exact args_safe|].
    apply IHraw; [exact head_safe|].
    intros p n found. rw found in enough.
    have bound := enough p (n + #|args|) eq_refl.
    rewrite length_app. lia.
Qed.

Local Lemma placement_under_inferred_string Γ names payload raw x T :
  derives (ej_infer Γ (Ast.tCast raw Cast (Ast.tInd names.(sn_string) [])) x T) ->
  placement_inference Γ (Ast.tCast raw Cast (Ast.tInd names.(sn_string) [])) x ->
  placement_inference Γ (Ast.tStr names payload raw) (tStr names payload x).
Proof.
  intros trace ih tags under_cast raw_pending frames result context applied traces shape casts.
  destruct (annotated_mkApps_head applied) as [U string_typed].
  destruct (inversion_tStr string_typed) as [typed_x _].
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape.
  cbn [recursive_casts_placed visible_spines_placed_rargs] in casts |- *.
  eapply (placement_inference_empty _ _ _ ih tags false _);
    [exact context|exact typed_x|exact shape|].
  cbn [recursive_casts_placed].
  apply raw_recursive_cast_add_boundary; [exact casts|].
  intros p count found.
  have same := reconstruction_recursive_application rargs #|tags| _ trace.
  cbn [reconstruction_recursive_application_goal raw_recursive_application] in same.
  exact (guard_skeleton_has_structural tags x [] shape p count (eq_trans (eq_sym same) found)).
Qed.

Local Lemma placement_under_inferred_fixpoint Γ co raw nested n :
  derives (ej_mfix Γ (fix_context nested) raw nested) ->
  placement_block Γ (fix_context nested) raw nested ->
  placement_inference Γ (if co then Ast.tCoFix raw n else Ast.tFix raw n)
    (if co then tCoFix nested n else tFix nested n).
Proof.
  intros trace children tags under_cast raw_pending frames result context applied traces shape casts.
  destruct co; exact (placement_in_nested_block Γ raw nested trace children tags context shape casts).
Qed.

Local Lemma placement_under_inferred_global Γ raw t T :
  Σ ⨾ Γ ⊢ t : T ->
  (direct_global_eta_trace (Σ := Σ) raw t T +
    direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] t T)%type ->
  placement_inference Γ raw t.
Proof.
  intros typed [eta|saturated]; apply placement_inference_closed.
  - exact (direct_global_eta_closed _ _ _ eta).1.
  - exact (direct_global_empty_closed _ _ _ _ typed saturated).1.
Qed.

Local Lemma placement_under_saturated_inductive Γ ind u raw args telescope :
  placement_telescope Γ raw args telescope ->
  placement_inference Γ (Ast.tApp (Ast.tInd ind u) raw) (tInd ind u args).
Proof.
  intros arguments tags under_cast raw_pending frames result context applied traces shape casts.
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape. rw forallb_map in shape.
  cbn [recursive_casts_placed] in casts.
  move/andP: casts => [arguments_casts _].
  exact (placement_argument_list _ _ _ _ _ context arguments shape arguments_casts).
Qed.

Local Lemma placement_under_saturated_constructor Γ ind k u raw args telescope :
  placement_telescope Γ raw args telescope ->
  placement_inference Γ (Ast.tApp (Ast.tConstruct ind k u) raw) (tConstruct ind k u args).
Proof.
  intros arguments tags under_cast raw_pending frames result context applied traces shape casts.
  cbn [annotation_skeleton P.guard_fix_body_spine] in shape. rw forallb_map in shape.
  cbn [recursive_casts_placed] in casts.
  move/andP: casts => [arguments_casts _].
  exact (placement_argument_list _ _ _ _ _ context arguments shape arguments_casts).
Qed.

Local Definition placement_array_values Γ raw values : Type :=
  All2 (fun r v => Box (placement_checking Γ r v)) raw values.

Local Definition placement_array_values_of_trace Γ A raw values
    (recurse : forall r v, derives (ej_check Γ r v A) -> placement_checking Γ r v)
    (trace : All2 (fun r v => derives (ej_check Γ r v A)) raw values) :
  placement_array_values Γ raw values.
Proof.
  induction trace as [|r v rs vs checked tail ih]; constructor.
  - exact (box (recurse _ _ checked)).
  - exact ih.
Defined.

Local Lemma placement_array_value_list Γ raw values tags :
  fixed_call_context defs fixed Γ tags ->
  placement_array_values Γ raw values ->
  forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
    (annotation_skeleton v) []) values = true ->
  forallb (fun r => recursive_casts_placed rargs fixed #|tags| r false []) raw = true ->
  forallb (fun v => visible_spines_placed_rargs rargs fixed false #|tags| v []) values = true.
Proof.
  intros context arguments.
  induction arguments as [|r v rs vs [ih] arguments IH]; cbn [forallb].
  - reflexivity.
  - move/andP => [shape tail_shape]. move/andP => [casts tail_casts].
    now rw (ih tags false context shape casts) (IH tail_shape tail_casts).
Qed.

Local Lemma placement_under_inferred_array Γ u raw_values raw_default raw_type values default A :
  placement_checking Γ raw_type A ->
  placement_checking Γ raw_default default ->
  placement_array_values Γ raw_values values ->
  placement_inference Γ (Ast.tArray u raw_values raw_default raw_type)
    (array_node u A default values).
Proof.
  intros ih_type ih_default ih_values tags under_cast raw_pending frames result context applied traces shape casts.
  cbn [array_node annotation_skeleton P.guard_fix_body_spine] in shape.
  rw mapu_prim_equation_4 test_prim_equation_4 in shape.
  cbn [mapu_array_model array_value array_default array_type] in shape.
  rw forallb_map in shape.
  move/andP: shape => [/andP [values_shape default_shape] type_shape].
  cbn [recursive_casts_placed] in casts.
  move/andP: casts => [/andP [values_casts default_casts] type_casts].
  cbn [array_node visible_spines_placed_rargs].
  rw test_prim_equation_4.
  cbn [array_value array_default array_type].
  now rw (placement_array_value_list _ _ _ _ context ih_values values_shape values_casts)
    (ih_default tags false context default_shape default_casts)
    (ih_type tags false context type_shape type_casts).
Qed.

Local Lemma placement_under_leaf Γ raw t T :
  direct_leaf_origin (Σ := Σ) raw t T -> placement_inference Γ raw t.
Proof. destruct 1; unfold placement_inference; intros; reflexivity. Qed.

Local Definition reconstruction_placement_judgment (j : elaboration_judgment) : Prop :=
  match j with
  | ej_infer Γ raw t _ => placement_inference Γ raw t
  | ej_check Γ raw t _ => placement_checking Γ raw t
  | ej_sort Γ raw t _ => placement_sorting Γ raw t
  | ej_branches Γ ci p _ md id motive offset ctors raw brs =>
      placement_branches Γ ci p md id motive offset ctors raw brs
  | ej_mfix Γ Ξ raw nested => placement_block Γ Ξ raw nested
  | _ => True
  end.

Local Lemma reconstruction_placement j :
  derives j -> reconstruction_placement_judgment j.
Proof.
  revert j. fix descend 2. intros j trace.
  destruct trace; cbn [reconstruction_placement_judgment] in *.
  - eapply placement_under_inferred_global; eassumption.
  - now eapply placement_under_leaf.
  - now eapply placement_under_relative.
  - unfold placement_inference; intros; reflexivity.
  - exact (placement_under_inferred_projection _ _ _ _ _ _ _ (descend _ trace)).
  - eapply placement_under_inferred_array;
      [exact (descend _ trace1)|exact (descend _ trace2)|].
    eapply placement_array_values_of_trace; [|eassumption].
    intros r v child. exact (descend _ child).
  - eapply placement_under_inferred_string; [exact trace|exact (descend _ trace)].
  - eapply placement_under_inferred_product; [exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply placement_under_inferred_lambda; [exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply placement_under_inferred_let; [exact (descend _ trace2)|exact (descend _ trace1)|exact (descend _ trace3)].
  - eapply placement_under_cast; [exact trace2|exact (descend _ trace2)].
  - eapply placement_under_inferred_application;
      [exact trace2|exact (descend _ trace1)|exact (descend _ trace2)].
  - eapply placement_under_moved_lift; [|eassumption|exact (descend _ trace)].
    eapply R.move_lift_across_application. reflexivity.
  - eapply placement_under_moved_lift; [|eassumption|exact (descend _ trace)].
    eapply R.move_lift_across_application. eassumption.
  - eapply placement_under_moved_lift; [now apply R.move_lift_under_sort|eassumption|exact (descend _ trace)].
  - eapply placement_under_moved_lift; [now apply R.move_lift_under_arity|eassumption|exact (descend _ trace)].
  - lazymatch goal with h : context [@direct_global_application_trace] |- _ => destruct h end.
    + eapply placement_under_saturated_inductive.
      eapply placement_telescope_of_trace; [|eassumption].
      intros r v A child. exact (descend _ child).
    + eapply placement_under_saturated_constructor.
      eapply placement_telescope_of_trace; [|eassumption].
      intros r v A child. exact (descend _ child).
  - intros [|k] br found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [assumption|]. rw Nat.add_0_r. exact (descend _ trace1).
    + destruct (descend _ trace2 k selected found) as [r [ctor [raw_at [ctor_at child]]]].
      exists r, ctor. split; [exact raw_at|]. split; [exact ctor_at|].
      now rewrite Nat.add_succ_r.
  - eapply placement_under_inferred_case;
      [eassumption|eassumption|exact (descend _ trace1)|exact (descend _ trace2)|exact (descend _ trace3)|].
    eapply placement_telescope_of_trace; [|eassumption].
    intros r v A child. exact (descend _ child).
  - eapply placement_from_inferred_sort; [eassumption|exact (descend _ trace)].
  - eapply placement_under_check;
      [exact trace|exact (descend _ trace)|eassumption|eassumption].
  - intros [|k] d found; discriminate.
  - intros [|k] selected found; cbn in found.
    + injection found as <-. eexists. split; [reflexivity|].
      split; [exact (descend _ trace1)|exact (descend _ trace2)].
    + destruct (descend _ trace3 k selected found) as [raw_member [raw_at [domain body]]].
      exists raw_member. split; [exact raw_at|]. now split.
  - eapply placement_under_inferred_fixpoint; [exact trace|exact (descend _ trace)].
Qed.

End PlacementTraversal.

Local Example reconstructed_variable_rejects_redundant_lift Γ n s :
  Σ ⨾ Γ ⊢ tRel n : tSort s ->
  derives (ej_check Γ (Ast.tRel n) (tUp s s (tRel n)) (tSort s)) ->
  False.
Proof.
  intros literal checked.
  discriminate (reconstructed_checked_variable Γ n _ _ checked literal).
Qed.

Local Example reconstructed_variable_with_strict_raise Γ n d a b :
  use_cumulativity = true ->
  wf_local Σ Γ ->
  nth_error Γ n = Some d ->
  lift0 (S n) d.(decl_type) = tSort a ->
  wf_sort Σ a -> wf_sort Σ b ->
  leq_sort (global_ext_constraints Σ) a b ->
  (eq_sort Σ a b -> False) ->
  ∥ derives (ej_check Γ (Ast.tRel n) (tUp a b (tRel n)) (tSort b)) ∥.
Proof.
  intros cumulative local selected domain source_sort target_sort order different.
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  apply sq.
  have relative := type_Rel Σ Γ n d local selected.
  rw domain in relative.
  eapply R.checking with (t := tRel n) (T := tSort a).
  - have trace := R.relative (direct_sortb use_sprop (global_ext_levels Σ))
      (direct_instanceb (global_ext_levels Σ) Σ) oracle Γ n d selected.
    now rw domain in trace.
  - right. unshelve eexists.
    + exists (tSort a), a, b, (Sort.super a).
      split; [exact cumulative|]. split; [reflexivity|]. split; [exact target_sort|]. split; [exact order|].
      split; [exact (type_Sort Σ Γ a local source_sort)|].
      split; [exact (type_Sort Σ Γ b local target_sort)|].
      split; apply chain_nil.
    + split; [split|reflexivity].
      * apply TemplateDirectReconstruction.expose_arity_sort. apply chain_nil.
      * intro chain. apply different.
        exact (PCUICArityRaise.chain_sorts wfΣ normalization injectivity local source_sort chain).
  - exact (type_Up Σ Γ _ a b cumulative relative target_sort order).
Qed.

(** The source check remains valid at the match reached after removing
    the leading casts and consuming the entry lambdas. *)
Local Lemma entry_case_casts rargs fixed depth raw count entry mode :
  raw_entry_case count raw = Some entry ->
  recursive_casts_placed rargs fixed depth raw mode [] = true ->
  forall entry_mode,
    recursive_casts_placed rargs fixed (depth + count) entry entry_mode [] = true.
Proof.
  induction raw in depth, count, entry, mode |- *;
    destruct count; cbn [raw_entry_case entry_cast_core recursive_casts_placed] in *;
    try discriminate.
  - intros read casts enter.
    apply (IHraw1 depth 0 entry true); [exact read|exact casts].
  - intros read casts enter.
    apply (IHraw1 depth (S count) entry true); [exact read|exact casts].
  - move=> read /andP [_ casts] enter.
    have placed := IHraw2 (S depth) count entry false read casts enter.
    now rewrite Nat.add_succ_r.
  - intros [= <-] casts enter.
    now rewrite Nat.add_0_r.
Qed.

(** The lambda domains on the entry telescope have no recursive
    references. Lifts on the telescope itself have an empty pending
    spine, so placement at the selected match is sufficient. *)
Local Lemma placement_on_entry_telescope defs fixed expected tags count body Δ entry :
  annotated_entry_case count body = Some (Δ, entry) ->
  entry_skeleton_shape defs fixed expected tags count body = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false (#|tags| + count) entry [] = true ->
  visible_spines_placed_rargs (map rarg defs) fixed false #|tags| body [] = true.
Proof.
  induction body in tags, count, Δ, entry |- *; destruct count;
    cbn [annotated_entry_case strip_lifts visible_spines_placed_rargs] in *;
    try discriminate.
  - intros read shape placed. exact (IHbody tags 0 Δ entry read shape placed).
  - intros read shape placed. exact (IHbody tags (S count) Δ entry read shape placed).
  - destruct (annotated_entry_case count body3) as [[remaining core]|] eqn:read; [|discriminate].
    intros [= <- <-] shape placed.
    destruct (entry_skeleton_shape_lambda defs fixed expected _ _ _ _ _ _ _ _ shape)
      as [domain_shape body_shape].
    apply/andP; split.
    + now apply scoped_visible_spines_placed.
    + apply (IHbody3 _ _ _ _ read body_shape).
      cbn. now rewrite Nat.add_succ_r in placed.
  - intros [= <- <-] _ placed.
    now rewrite Nat.add_0_r in placed.
  - intros read shape placed. exact (IHbody2 tags 0 Δ entry read shape placed).
  - intros read shape placed. exact (IHbody2 tags (S count) Δ entry read shape placed).
Qed.

(** The selected entry is typed in the context extended by the lambda
    telescope, even if lifts appear around the lambdas or the match. *)
Local Lemma typed_placement_entry Γ body T count Δ entry :
  Σ ⨾ Γ ⊢ body : T ->
  annotated_entry_case count body = Some (Δ, entry) ->
  ∥ ∑ U, Σ ⨾ (Γ ,,, Δ) ⊢ entry : U ∥.
Proof.
  induction body in Γ, T, count, Δ, entry |- *; intros typed read;
    try solve [destruct count; discriminate].
  - destruct (inversion_tUp typed) as [inner _].
    apply (IHbody _ _ count Δ entry inner). now destruct count.
  - destruct count as [|count]; [discriminate|].
    destruct (inversion_tLambda typed) as [domain [sorted native_body]].
    cbn [annotated_entry_case strip_lifts] in read.
    destruct (annotated_entry_case count body3) as [[remaining core]|] eqn:body_read;
      cbn in read; [|discriminate].
    injection read as <- <-.
    unfold app_context. rw -app_assoc.
    exact (IHbody3 _ _ _ _ _ native_body body_read).
  - destruct count; [|discriminate].
    cbn [annotated_entry_case strip_lifts] in read. injection read as <- <-.
    constructor. now exists T.
  - destruct (inversion_tUpA typed) as [na [sa [sb [A [B [leaf [sT [sU
      [cached [inner _]]]]]]]]]].
    apply (IHbody2 _ _ count Δ entry inner). now destruct count.
Qed.

Local Lemma raw_entry_case_form count raw entry :
  raw_entry_case count raw = Some entry ->
  ∑ ci p c brs, entry = Ast.tCase ci p c brs.
Proof.
  induction raw in count, entry |- *;
    destruct count; cbn [raw_entry_case entry_cast_core] in *; try discriminate.
  - exact (IHraw1 0 entry).
  - exact (IHraw1 (S count) entry).
  - exact (IHraw2 count entry).
  - intros [= <-]. do 4 eexists. reflexivity.
Qed.
(** The terminal match uses the constructor-specific tags of the entry
    guard. The fixed prefix can be recovered after typing its scrutinee. *)
Local Definition placement_entry_match_spec defs fixed :=
  forall Γ tags ci rawp rawc rawbrs p c brs T U,
    derives (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs) T) ->
    Σ ⨾ Γ ⊢ tCase ci p c brs : U ->
    (wf_local Σ Γ -> ∥ fixed_call_context defs fixed Γ tags ∥) ->
    P.check_elim_case Σ.1 #|map skeleton_def defs| (map skeleton_def defs) fixed
      tags (annotation_skeleton (tCase ci p c brs)) = true ->
    recursive_casts_placed (map rarg defs) fixed #|tags| (Ast.tCase ci rawp rawc rawbrs) false [] = true ->
    visible_spines_placed_rargs (map rarg defs) fixed false #|tags| (tCase ci p c brs) [] = true.

Local Lemma placement_member_at_entry Γ defs kn mib u prefix i r d :
  placement_entry_match_spec defs prefix.(P.prefix_nfixed) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  reconstruct_member Γ (fix_context defs) r d ->
  nth_error defs i = Some d ->
  P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  P.check_fix_shape Σ.1 defs = true ->
  P.check_one_fix_with_prefix Σ.1 #|defs| (map skeleton_def defs) prefix.(P.prefix_nfixed)
    (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true ->
  recursive_casts_placed (map rarg defs) prefix.(P.prefix_nfixed) 0
    r.(TemplateBasicAst.dbody) false [] = true ->
  member_lifts_placed defs prefix d.
Proof.
  intros terminal types member at_member recovered block_shape shape casts.
  pose fixed := prefix.(P.prefix_nfixed).
  have traced := raw_body_trace _ _ _ _ _ _ _ member.
  have body_typing : Σ ⨾ (Γ ,,, fix_context defs) ⊢ d.(dbody) :
    lift0 #|fix_context defs| d.(dtype) := direct_trace_typing _ traced.
  destruct (checked_raw_member_entry _ _ _ _ _ _ _ _ _ traced shape) as [raw_entry raw_read].
  have matching_shape : P.check_one_fix_with_prefix Σ.1 #|map skeleton_def defs|
    (map skeleton_def defs) fixed (mkInd kn i) d.(rarg) (annotation_skeleton d.(dbody)) = true
    by now rw length_map.
  destruct (accepted_entry_shape Σ.1 (map skeleton_def defs) fixed (mkInd kn i) d.(rarg) d.(dbody)
    matching_shape) as [tags [locals [ci [p [c [branches [[[read_entry ind_eq] branch_tags] branch_shape]]]]]]].
  destruct (checked_body_entry_case _ _ _ _ _ _ traced raw_read)
    as [locals' entry' T read' entry_trace].
  rw read_entry in read'. injection read' as <- <-.
  have count := repair_entry_length _ _ _ _ read_entry.
  have depth : #|tags| = S d.(rarg).
  { have H := f_equal (@length P.subterm_spec) branch_tags.
    rw length_map in H. cbn [length] in H. now rw repeat_length in H. }
  have context : wf_local Σ ((Γ ,,, fix_context defs) ,,, locals) ->
    ∥ fixed_call_context defs fixed ((Γ ,,, fix_context defs) ,,, locals) tags ∥.
  { intros well.
    eapply (entry_fixed_call_context Γ defs kn mib u prefix i d locals
      (tCase ci p c branches) [] tags types recovered block_shape at_member
      body_typing read_entry count).
    - cbn [length]. now rw count depth.
    - exact well. }
  destruct (typed_placement_entry _ _ _ _ _ _ body_typing read_entry) as [[U entry_typed]].
  have case_casts := entry_case_casts (map rarg defs) fixed 0 _ _ _ false raw_read casts false.
  destruct (raw_entry_case_form _ _ _ raw_read) as [rawci [rawp [rawc [rawbrs raw_form]]]].
  subst raw_entry.
  have cases_align : rawci = ci.
  { inversion entry_trace; subst; try reflexivity.
    all: try solve [match goal with H : context [@direct_global_eta_trace] |- _ =>
      destruct H as [global | global]; inversion global
    end].
    all: try solve [destruct co; discriminate].
    all: match goal with H : context [@direct_leaf_origin] |- _ => inversion H end. }
  subst rawci.
  have case_placement := terminal _ tags _ _ _ _ _ _ _ _ _ entry_trace entry_typed context
    branch_shape ltac:(now rw depth).
  unfold member_lifts_placed.
  apply (placement_on_entry_telescope defs fixed (mkInd kn i) [] (S d.(rarg)) _ _ _ read_entry).
  - exact shape.
  - now rw (Nat.add_0_l (S d.(rarg))) -depth.
Qed.

Local Lemma reconstructed_lifts_placed_from_entry Γ raw defs :
  (forall prefix,
    All (fun d : def sort term => prefix.(P.prefix_nfixed) <= d.(rarg)) defs ->
    placement_entry_match_spec defs prefix.(P.prefix_nfixed)) ->
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  reconstructs Γ raw defs ->
  view raw = map template_erased_definition defs ->
  check_raw_fix raw = true ->
  wf_fixpoint Σ defs ->
  lifts_placed defs.
Proof.
  intros terminal local types bodies trace erased raw_checked formed kn mib u prefix recovered.
  have [cast_check shape] := andb_prop _ _ raw_checked.
  rw erased in shape.
  have block_shape := template_premguard_shape Γ defs types bodies shape.
  have bounds : All (fun d : def sort term => prefix.(P.prefix_nfixed) <= d.(rarg)) defs.
  { apply forall_nth_error_All. intros i d selected.
    destruct (accepted_member_shape Σ.1 defs kn mib u prefix i d recovered block_shape selected)
      as [component [_ [prefix_ok _]]].
    exact (checked_entry_fixed_depth _ _ _ _ _ _ _ prefix_ok). }
  unfold check_casts in cast_check.
  rw (recover_source_prefix_correct Γ raw defs types bodies erased) recovered in cast_check.
  have members := split_block_derivation _ _ _ _ _ _ _ trace.
  have same_rargs : map TemplateBasicAst.rarg raw = map rarg defs.
  { have same := f_equal (map TemplateBasicAst.rarg) erased.
    unfold template_guard_view in same. rw !map_map in same. exact same. }
  apply forall_nth_error_All. intros i d selected.
  destruct (All2_nth_error_Some_r _ _ members selected) as [r [raw_at member]].
  destruct (accepted_member_shape Σ.1 defs kn mib u prefix i d recovered block_shape selected)
    as [component [_ [_ body_shape]]].
  have [_ placed] := andb_prop _ _ (nth_error_forallb raw_at cast_check).
  rewrite same_rargs in placed.
  exact (placement_member_at_entry Γ defs kn mib u prefix i r d
    (terminal prefix bounds) types member selected recovered block_shape body_shape placed).
Qed.

Local Lemma placement_entry_terminal defs fixed :
  (forall j, derives j -> reconstruction_placement_judgment defs fixed j) ->
  placement_entry_match_spec defs fixed.
Proof.
  intros place Γ tags ci rawp rawc rawbrs p c brs T U trace typed context shape casts.
  inversion trace; subst; clear trace.
  all: try solve [match goal with H : context [@direct_global_eta_trace] |- _ =>
    destruct H as [global | global]; inversion global end].
  all: try solve [match goal with H : context [@direct_leaf_origin] |- _ => inversion H end].
  all: try solve [destruct co; discriminate].
  match goal with H : declared_inductive _ _ _ _ |- _ => rename H into declared end.
  match goal with H : Ast.pcontext rawp = forget_types p.(pcontext) |- _ => rename H into names_eq end.
  match goal with H : context [ej_sort] |- _ => rename H into motive_trace end.
  match goal with H : context [ej_branches] |- _ => rename H into branches_trace end.
  match goal with H : context [@direct_argument_trace] |- _ => rename H into arguments_trace end.
  have motive := place _ motive_trace.
  have branches := place _ branches_trace.
  cbn [reconstruction_placement_judgment placement_sorting] in motive, branches.
  have args := placement_telescope_of_trace _ _ _ _ _ _
    (fun r v A child => place (ej_check Γ r v A) child) arguments_trace.
  destruct (context (typing_wf_local typed)) as [fixed_context].
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      typed_motive & typed_subject & side & [_ typed_branches] & case_result).
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared) as declared_gen.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  try rename actual_md into md. try rename actual_id into id.
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  subst indices ps.
  have positions : map rarg (map skeleton_def defs) = map rarg defs by now rw map_map.
  have remove_skeleton t Δ :
    P.guard_fix_body_spine #|map skeleton_def defs| (map skeleton_def defs) fixed Δ t [] =
    P.guard_fix_body_spine #|defs| defs fixed Δ t [].
  { rw length_map. now apply PCUICFixPremGuardLemmas.Body.guard_fix_body_spine_signature. }
  have full_shape := shape.
  cbn [annotation_skeleton P.check_elim_case pparams pindices pcontext preturn] in shape.
  destruct (annotation_skeleton c) eqn:subject; try discriminate.
  rw !forallb_map in shape.
  move/andP: shape => [/andP [/andP [/andP [/andP [nonempty at_zero]
    params_shape] indices_shape] return_shape] _].
  have raw_params :
    forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton v) []) p.(pparams) = true.
  { eapply eq_trans; [|exact params_shape]. apply forallb_ext. intros v. symmetry. apply remove_skeleton. }
  have raw_indices :
    forallb (fun v => P.guard_fix_body_spine #|defs| defs fixed tags
      (annotation_skeleton v) []) p.(pindices) = true.
  { eapply eq_trans; [|exact indices_shape]. apply forallb_ext. intros v. symmetry. apply remove_skeleton. }
  rw remove_skeleton in return_shape.
  cbn [recursive_casts_placed Ast.test_predicate] in casts.
  move/andP: casts => [/andP [/andP [/andP [casts_params casts_return] casts_indices] casts_c] casts_branches].
  have [params_ok indices_ok] := placement_case_arguments defs fixed _ _ _ _ _ fixed_context args
    raw_params raw_indices casts_params casts_indices.
  have subject_ok : visible_spines_placed_rargs (map rarg defs) fixed false #|tags| c [] = true.
  { apply scoped_visible_spines_placed.
    rw subject.
    apply eqb_eq in at_zero. subst n.
    change ((0 <? #|tags|) || (#|tags| + #|defs| <=? 0) = true).
    now rw nonempty. }
  have return_ok :=
    placement_case_return defs fixed _ _ _ _ _ _ _ fixed_context names_eq pred_wf pred_local
      motive return_shape casts_return.
  cbn [visible_spines_placed_rargs].
  rw params_ok indices_ok subject_ok return_ok.
  pose branch_tags k (br : branch term) := P.tag_branch_context Σ.1 ci k P.StrictSubterm br.(bcontext).
  eapply (placement_case_branches defs fixed Γ ci p md id _ rawbrs brs tags branch_tags);
    [exact fixed_context|exact branches| | | |exact casts_branches].
  - intros k br selected. apply Descent.tag_branch_context_length.
  - intros k cd br ctor_found selected. cbv zeta.
    destruct (All2i_nth_error typed_branches ctor_found selected)
      as [branch_cache [_ [typed_body _]]].
    rw case_branch_type_fst (case_branch_context_eq branch_cache).
    split; [|exact (inst_case_branch_context_length p br)].
    rw case_branch_type_fst (case_branch_context_eq branch_cache) in typed_body.
    exact (typing_wf_local typed_body).
  - intros k br selected. rw -remove_skeleton.
    exact (entry_skeleton_branch_guard Σ.1 _ fixed _ _ ci p c brs eq_refl full_shape k br selected).
Qed.

(** * Soundness of restricted Template PremGuard *)

Local Lemma reconstructed_lifts_placed Γ raw defs :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  reconstructs Γ raw defs ->
  view raw = map template_erased_definition defs ->
  check_raw_fix raw = true ->
  wf_fixpoint Σ defs ->
  lifts_placed defs.
Proof.
  eapply reconstructed_lifts_placed_from_entry.
  intros prefix bounds.
  apply placement_entry_terminal.
  exact (reconstruction_placement _ _ bounds).
Qed.

Theorem template_premguard_sound Γ raw defs :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  reconstructs Γ raw defs ->
  view raw = map template_erased_definition defs ->
  check_raw_fix raw = true ->
  direct_wf_fixpoint ds (view raw) = true ->
  premguard_result_classes defs ->
  P.check_fix Σ Γ defs = true.
Proof.
  intros local types bodies trace erased raw_checked wellformed classes.
  have [casts shape] := andb_prop _ _ raw_checked.
  rw erased in shape, wellformed.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  have formed : wf_fixpoint Σ defs.
  { exact (direct_wf_fixpoint_sound wfΣ injectivity normalization translated
    types bodies wellformed). }
  have scoped := check_casts_scope Γ raw defs types bodies erased casts.
  have placement := reconstructed_lifts_placed Γ raw defs local types bodies
    trace erased raw_checked formed.
  have checked_shape := template_premguard_shape Γ defs types bodies shape.
  have checked_class := template_premguard_result_class Γ defs types bodies shape classes.
  have members := reconstructed_annotations_guarded Γ raw defs local formed types bodies
    trace erased scoped checked_shape checked_class placement.
  exact (check_annotated_block_from_shape Σ.1 defs checked_shape checked_class members).
Qed.

Corollary template_premguard_type_fix Γ raw defs :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  reconstructs Γ raw defs ->
  view raw = map template_erased_definition defs ->
  check_raw_fix raw = true ->
  direct_wf_fixpoint ds (view raw) = true ->
  premguard_result_classes defs ->
  forall n d, nth_error defs n = Some d -> ∥ Σ ⨾ Γ ⊢ tFix defs n : d.(dtype) ∥.
Proof.
  intros local types bodies trace erased checked wellformed classes n d selected.
  have guarded := template_premguard_sound Γ raw defs local types bodies trace
    erased checked wellformed classes.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  rw erased in wellformed.
  have formed : wf_fixpoint Σ defs.
  { exact (direct_wf_fixpoint_sound wfΣ injectivity normalization translated
    types bodies wellformed). }
  apply sq.
  eapply type_Fix; [exact local|exact guarded|exact selected| | |exact formed|constructor].
  - now apply All_def_type_c_of.
  - now apply All_def_body_c_of.
Qed.

End Soundness.

Module Regression.
Local Existing Instance PCUICFixPremGuardCorrect.prem_guard_checker_correct.
Module Fixtures := PCUICFixElimGuardTests.
Local Open Scope bs_scope.

Local Definition block_name : kername := (MPfile ["TemplatePremGuard"], "mutual").
Local Definition block :=
  Fixtures.make_block []
    [Fixtures.make_component "left" [] []; Fixtures.make_component "right" [] []].
Local Definition environment := Fixtures.make_environment [(block_name, InductiveDecl block)].
Local Definition staged := stage_completed
  (option_default id (trans_global_decls environment.1.(declarations)) []).

Local Definition empty_member component result : def sort term :=
  let na := Fixtures.test_name in
  let ind := mkInd block_name component in
  let arg := tInd ind [] [] in
  let codomain := tSort result in
  let result_sort := Sort.super result in
  let body := tCase (mk_case_info ind 0 Relevant)
    {| puinst := []; psort := result_sort; pparams := []; pindices := [];
       pcontext := [vass na Sort.type0 arg]; preturn := codomain |} (tRel 0) [] in
  {| dname := na; dtype := tProd na Sort.type0 result_sort arg codomain;
     dsort := Sort.sort_of_product Sort.type0 result_sort; rarg := 0;
     dbody := tLambda na Sort.type0 result_sort arg codomain body |}.

Example same_result_sort :
  let defs := [empty_member 0 Sort.type0; empty_member 1 Sort.type0] in
  check_fix staged (map template_erased_definition defs) = true /\
  P.check_fix environment [] defs = true.
Proof. vm_compute. split; reflexivity. Qed.

(** Different informative universes arise even in ordinary mutual
    recursion. Take [Even] and [Odd] in [Type₀], with constructors
    [zero : Even], [next_even : Odd -> Even], [next_odd : Even -> Odd].
    Consider the functions

    [[
    f : Even -> nat
    f zero          := 0
    f (next_even o) := snd (g o)

    g : Odd -> (Type₀ × nat)
    g (next_odd e)  := (nat, f e)
    ]]

    The result type of [f] lives in [Type₀], whereas that of [g] lives
    in [Type₁]. PremGuard can accept both. The current encoder uses
    one exact universe for all motives and refuses the block. A future
    encoding could use a [Type₁] eliminator and a lifted [nat] motive
    for [f], then lower its result to keep [Even -> nat] as the type of
    the encoded [f].

    The fixture below isolates the same universe difference using
    empty inductives. Its signatures return [Type₀] and [Type₁]. *)
Example different_result_sorts :
  let defs := [empty_member 0 Sort.type0; empty_member 1 Sort.type1] in
  check_fix staged (map template_erased_definition defs) = true /\
  P.check_common_result_sort defs = false /\
  P.check_fix environment [] defs = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example different_result_sorts_pass_recursive_check :
  let raw := map template_erased_definition
    [empty_member 0 Sort.type0; empty_member 1 Sort.type1] in
  @template_recursive_guard prem_guard_checker environment.1.(universes)
    environment.2 environment.1.(retroknowledge) staged false []
    (template_guard_view environment staged raw) = true.
Proof. vm_compute. reflexivity. Qed.

(** Re-annotation cannot turn distinct literal result types into inputs
    satisfying the encoder's exact-sort requirement. *)
Lemma different_result_sorts_no_exact_agreement
    {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    (well : @wf pc cf P.prem_guard_checker environment)
    (assumptions : @direct_kernel_assumptions cf P.prem_guard_checker pc pst)
    (consistent_env : consistent (global_ext_constraints environment))
    (chosen : mfixpoint) :
  let raw := map template_erased_definition
    [empty_member 0 Sort.type0; empty_member 1 Sort.type1] in
  reconstructs environment staged [] raw chosen ->
  P.check_common_result_sort chosen = false.
Proof.
  cbv zeta. intros trace.
  destruct (P.check_common_result_sort chosen) eqn:common; [|reflexivity].
  have equal := reconstructed_literal_result_sorts environment staged well assumptions
    [] (template_erased_definition (empty_member 0 Sort.type0))
    (template_erased_definition (empty_member 1 Sort.type1)) [] chosen
    _ _ Sort.type0 _ _ Sort.type1 eq_refl eq_refl
    eq_refl eq_refl trace common.
  destruct consistent_env as [valuation satisfies_constraints].
  change (eq_universe (global_ext_constraints environment)
    (Universe.succ (Universe.make LevelExpr.set))
    (Universe.succ (Universe.make LevelExpr.type1))) in equal.
  specialize (equal valuation satisfies_constraints).
  rw !val_succ !Universe.val_make in equal.
  discriminate equal.
Qed.
(** Cast erasure hides the index in the target of the inner cast. *)
Example uniform_parameter_cast_target_depends_on_index :
  let n := Fixtures.test_name in
  let base := Ast.tSort Sort.type0 in
  let parameter :=
    Ast.tLetIn n base base
      (Ast.tCast base Cast (Ast.tLetIn n (Ast.tRel 1) base base)) in
  let signature := Ast.tProd n base
    (Ast.tProd n (Ast.tApp (Ast.tInd (mkInd block_name 0) []) [parameter; Ast.tRel 0]) base) in
  let member := {| TemplateBasicAst.dname := n; TemplateBasicAst.dtype := signature;
    TemplateBasicAst.dbody := base; TemplateBasicAst.rarg := 1 |} in
  uniform_cast_targets_avoid 1 0 member = false.
Proof. reflexivity. Qed.

Example recursive_reference_in_cast_target_under_binder :
  let n := Fixtures.test_name in
  let base := Ast.tSort Sort.type0 in
  cast_targets_avoid 0 1 (Ast.tLambda n base (Ast.tCast base Cast (Ast.tRel 1))) = false.
Proof. reflexivity. Qed.

Example cast_free_mutual_block :
  let raw := map template_erased_definition
    [empty_member 0 Sort.type0; empty_member 1 Sort.type1] in
  check_raw_fix environment staged raw = true.
Proof. vm_compute. reflexivity. Qed.

Example casts_on_recursive_calls :
  let ty := Ast.tSort Sort.type0 in
  let f := Ast.tRel 2 in
  let p := Ast.tRel 1 in
  let k := Ast.tRel 0 in
  let cast t := Ast.tCast t Cast ty in
  let call := Ast.tApp f [p; k] in
  let accepted t := recursive_casts_placed [1] 1 2 t false [] in
  accepted call = true /\
  accepted (cast call) = true /\
  accepted (Ast.tApp (cast f) [p; k]) = false /\
  accepted (Ast.tApp (cast (Ast.tApp f [p])) [k]) = false /\
  accepted (Ast.tApp f [cast p; k]) = false /\
  accepted (Ast.tApp f [p; cast k]) = false.
Proof. repeat split; reflexivity. Qed.

Example casts_on_outer_calls_in_nested_fixpoint :
  let ty := Ast.tSort Sort.type0 in
  let outer_call head := Ast.tApp head [Ast.tRel 1] in
  let nested body := Ast.tFix
    [{| TemplateBasicAst.dname := Fixtures.test_name; TemplateBasicAst.dtype := ty;
        TemplateBasicAst.dbody := body; TemplateBasicAst.rarg := 0 |}] 0 in
  let checked body := recursive_casts_placed [0] 0 1 (nested body) false [] in
  checked (Ast.tCast (outer_call (Ast.tRel 2)) Cast ty) = true /\
  checked (outer_call (Ast.tCast (Ast.tRel 2) Cast ty)) = false /\
  checked (outer_call (Ast.tCast (Ast.tRel 0) Cast ty)) = true.
Proof. repeat split; reflexivity. Qed.

(** The second fixed argument has a domain that depends on the first. *)
Example dependent_fixed_recursive_call_placement :
  let n := Fixtures.test_name in
  let ty := tSort Sort.type0 in
  let nat := Fixtures.nat_type in
  let tail := tProd n Sort.type0 Sort.type0 nat (tRel 2) in
  let fn := tProd n Sort.type1 Sort.type0 ty
    (tProd n Sort.type0 Sort.type0 (tRel 0) tail) in
  let first := tApp n Sort.type1 Sort.type0 ty
    (tProd n Sort.type0 Sort.type0 (tRel 0) tail) (tRel 4) (tRel 3) in
  let second := tApp n Sort.type0 Sort.type0 (tRel 3)
    (tProd n Sort.type0 Sort.type0 nat (tRel 5)) first (tRel 2) in
  let call := tApp n Sort.type0 Sort.type0 nat (tRel 4) second (tRel 0) in
  let branch := {| bcontext := [Fixtures.nat_argument]; bbody := call |} in
  let match_body := tCase (mk_case_info Fixtures.nat_ind 0 Relevant)
    {| puinst := []; psort := Sort.type0; pparams := []; pindices := [];
       pcontext := [Fixtures.nat_argument]; preturn := tRel 3 |}
    (tRel 0) [{| bcontext := []; bbody := tRel 1 |}; branch] in
  let body := tLambda n Sort.type1 Sort.type0 ty (tProd n Sort.type0 Sort.type0 (tRel 0) tail)
    (tLambda n Sort.type0 Sort.type0 (tRel 0) tail
      (tLambda n Sort.type0 Sort.type0 nat (tRel 2) match_body)) in
  let member := {| dname := n; dtype := fn; dsort := Sort.type0; dbody := body; rarg := 2 |} in
  let nat_env := Fixtures.test_env in
  let nat_staged := stage_completed
    (option_default id (trans_global_decls nat_env.1.(declarations)) []) in
  check_raw_fix nat_env nat_staged [template_erased_definition member] = true /\
  visible_spines_placed_rargs [2] 2 false 0 body [] = true.
Proof. vm_compute. split; reflexivity. Qed.

End Regression.
