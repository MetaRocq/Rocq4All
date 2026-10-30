(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateConversionSimulations]

    The definitions and proofs of [TemplateConversionSimulations] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateConversionSimulationsFuel] is a superset of [TemplateConversionSimulations];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution
  PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations.
From Stdlib Require ssreflect ssrbool Lia.
From Equations.Prop Require DepElim.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAnnotatedTypingUnique PCUICUnivSubst
  PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
From MetaRocq.PCUIC Require PCUICCases PCUICEquality PCUICGlobalEnv PCUICAnnotatedTypingBoundary
  PCUICAnnotatedProjection PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateProjectionCompleteness TemplateAnnotationSearch.
From MetaRocq.PCUIC Require PCUICInduction.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness.
From Equations Require Equations.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require  TemplateFixpointCompleteness PCUICSafeConversionComplete.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateBidirectional.
From MetaRocq.Template Require TemplateBasicAst.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require Export TemplateConversionSimulations.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.LazyLegacy Require TemplateMetadataCompletenessFuel TemplateConversionFuel
  TemplateConversionFoundationsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module TemplateConversionTelescope.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution
  PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
Import PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Lemma template_trans_subst_single t a :
  Ast.subst0 [trans a] (trans t) = trans (subst0 [a] t).
Proof. symmetry. exact (trans_subst t [a] 0). Qed.
(** The first head exposure can spend fuel traversing lets. Subsequent
    exposures retain the original budget of the spine reader. *)
Definition template_apply_type_first
  (first next : Ast.Env.context -> Ast.term -> option Ast.term) Γ A args :=
  match args with
  | [] => Some A
  | a :: args => match first Γ A with
    | Some (Ast.tProd _ _ B) => template_apply_type next Γ (Ast.subst0 [a] B) args
    | _ => None
    end
  end.
Lemma template_apply_type_first_same head Γ A args :
  template_apply_type_first head head Γ A args = template_apply_type head Γ A args.
Proof. destruct args; reflexivity. Qed.
(** A successful finite traversal already has the prescribed source result.
    Fuel bounds are needed for existence, but not for this uniqueness result. *)
Lemma template_source_telescope_result declarations universes tel :
  forall s T σ args C first next Γ raw,
  template_source_telescope tel s T σ args = Some C ->
  template_apply_type_first (template_whnf declarations universes first)
    (template_whnf declarations universes next) (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args) = Some raw ->
  trans C = raw.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args C first next Γ raw computed read.
  - destruct args; [injection computed as <-; now injection read|discriminate computed].
  - destruct args as [|a args]; [injection computed as <-; now injection read|].
    destruct first as [|first]; [discriminate read|].
    cbn [List.rev] in read. rw it_mkProd_or_LetIn_app in read.
    unfold it_mkProd_or_LetIn at 1 in read. cbn in read.
    rw trans_subst in read. cbn [trans Ast.subst template_apply_type_first map] in read.
    cbn [template_whnf] in read.
    rw -(trans_subst body σ 0) template_trans_subst_single in read.
    change (template_apply_type_first (template_whnf declarations universes first)
      (template_whnf declarations universes next) (trans_local Γ)
      (trans ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ body}))
      (map trans (a :: args)) = Some raw) in read.
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in read.
    exact (ih s T (subst0 σ body :: σ) (a :: args) C first next Γ raw computed read).
  - destruct args as [|a args]; [injection computed as <-; now injection read|].
    destruct first as [|first]; [discriminate read|].
    cbn [List.rev] in read. rw it_mkProd_or_LetIn_app in read.
    unfold it_mkProd_or_LetIn at 1 in read. cbn in read.
    rw trans_subst in read. cbn [trans Ast.subst template_apply_type_first map] in read.
    cbn [template_whnf] in read.
    rw -(trans_subst (it_mkProd_or_LetIn (List.rev tel) s T) σ 1) template_trans_subst_single in read.
    change (template_apply_type (template_whnf declarations universes next) (trans_local Γ)
      (trans ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := a}))
      (map trans args) = Some raw) in read.
    rw -template_apply_type_first_same in read.
    rw /subst1 -(subst_app_simpl [a] σ 0) in read.
    exact (ih s T (a :: σ) args C next next Γ raw computed read).
Qed.
(** Successful traversal at any budget has the same typed result as the
    complete telescope interpretation. *)
Theorem template_apply_type_typed_result {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  declarations universes fuel Γ tel s T args (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) raw
  (read : template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
    (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some raw) :
  {C : term & (trans C = raw) *
    cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s)}.
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split.
  - eapply (template_source_telescope_result declarations universes (List.rev tel)
      s T [] args C fuel fuel Γ raw computed).
    rw rev_involutive subst_empty template_apply_type_first_same. exact read.
  - apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
    + now rw subst_telescope_empty.
    + exact made.
    + exact computed.
    + now rw rev_involutive subst_empty.
Qed.
End TemplateConversionTelescope.


Module TemplateConversionGlobalSoundness.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionGlobalSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary
  PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
Import PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section GlobalReaders.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation template_inductive_arity := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionGlobalSoundness.template_inductive_arity wfΣ).
Local Abbreviation template_constructor_arity := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionGlobalSoundness.template_constructor_arity wfΣ).
(** Finite-budget soundness does not require the traversal to have enough
    fuel for every declared argument: any successful result is a valid type. *)
Theorem template_inductive_reader_sound universes n {Γ ind inst args A raw}
  (typed : typing Σ Γ (tInd ind inst args) A)
  (read : template_infer declarations universes (S (S n)) (trans_local Γ)
    (trans (tInd ind inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tInd ind inst args) C}.
Proof.
  destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent)
    as [telescope_wf sort_wf].
  pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
    (subst_instance inst id.(ind_sort)) telescope_wf sort_wf).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  pose proof (found := template_infer_spine_found (declarations := declarations) universes n Γ ind inst args
    ltac:(rw read; discriminate)).
  rw (template_infer_inductive_spine wfΣ translated universes n Γ ind inst args md id declared found)
    (template_inductive_arity declared) in read.
  destruct (template_apply_type_typed_result wfΣ declarations universes (S n)
    Γ _ _ _ args instances arity_sorted raw read) as [C [erased types]].
  change (cumulSpec0 typing Σ Γ Conv C (tSort (subst_instance inst id.(ind_sort)))
    (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
  assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists C. split; [exact erased|].
  eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
  now apply cumul_Sym.
Qed.
Theorem template_constructor_reader_sound universes n {Γ ind k inst args A raw}
  (typed : typing Σ Γ (tConstruct ind k inst args) A)
  (read : template_infer declarations universes (S (S n)) (trans_local Γ)
    (trans (tConstruct ind k inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tConstruct ind k inst args) C}.
Proof.
  destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
  pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  rw (template_infer_constructor_arguments wfΣ translated universes n Γ ind k inst args md id cd
    declared consistent) (template_constructor_arity declared) in read.
  destruct (template_apply_type_typed_result wfΣ declarations universes (S n)
    Γ _ _ _ args instances arity_sorted raw read) as [C [erased types]].
  rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
  assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists C. split; [exact erased|].
  eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
  now apply cumul_Sym.
Qed.
End GlobalReaders.

End TemplateConversionGlobalSoundness.


Module TemplateConversionSpine.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICAlphaAdmissible PCUICAnnotatedSpine
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary
  PCUICConversionChain PCUICCumulativitySpec PCUICEquality.
Import PCUICNormalInjectivity PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate
  PCUICComputationalNormalSound.
Import PCUICClosedTyp.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation TemplateElaborationCompleteness
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReduction.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma template_syntactic_identical_application_components fuel f g xs ys
  (identical : Ast.tApp f xs = Ast.tApp g ys) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  injection identical as <- <-. split; [apply template_syntax_equal_refl|].
  induction xs as [|x xs ih]; [reflexivity|].
  cbn [forallb2]. now rw template_syntax_equal_refl ih.
Qed.
(** Once surface contractions stop, an accepted raw application supplies
    the smaller comparisons used by structural congruence. This also covers
    the exact-syntax shortcut, which can accept before inspecting the fuel. *)
Lemma template_syntactic_application_components fuel f g xs ys
  (left_stopped : template_surface_step (Ast.tApp f xs) = None)
  (right_stopped : template_surface_step (Ast.tApp g ys) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) =
    if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
  { change ((if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      match template_surface_step (Ast.tApp f xs) with
      | Some x => TemplateSyntacticComparison.template_syntax_equal fuel x (Ast.tApp g ys)
      | None => match template_surface_step (Ast.tApp g ys) with
        | Some y => TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp f xs) y
        | None => TemplateSyntacticComparison.template_syntax_equal fuel f g &&
          forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys
        end end) = if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
    now rw left_stopped right_stopped. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (template_syntactic_identical_application_components fuel _ _ _ _ identical).
  - now apply andb_true_iff in accepted.
Qed.

Section SpineCongruence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Local Abbreviation template_mkApps_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_heterogeneous_conversion wfΣ hInj).
Local Abbreviation template_application_spine_no_prefix := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine.template_application_spine_no_prefix wfΣ hInj).
(** This is the structural application step of the syntactic-shortcut
    induction. Recursive soundness is needed only at the smaller budget. *)
Theorem template_syntactic_spines_sound fuel Γ f g args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (heads : TemplateSyntacticComparison.template_syntax_equal fuel (trans f) (trans g) = true)
  (arguments : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map (fun a => trans a.(aa_arg)) args)
    (map (fun a => trans a.(aa_arg)) args') = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  apply template_mkApps_heterogeneous_conversion; [exact (smaller Γ f g heads)|].
  induction args as [|a args ih] in args', arguments |- *;
    destruct args' as [|b args']; cbn in arguments; try discriminate; [constructor|].
  apply andb_true_iff in arguments as [head tail].
  constructor; [exact (smaller Γ a.(aa_arg) b.(aa_arg) head)|exact (ih _ tail)].
Qed.
(** Soundness of the actual structural shortcut on ordinary application
    spines. Saturated global heads retain their separate origin prefix above;
    their bare Template heads are not passed to the typed induction premise. *)
Theorem template_syntactic_stopped_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (left_stopped : template_surface_step (trans (mkApps f args)) = None)
  (right_stopped : template_surface_step (trans (mkApps g args')) = None)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
  pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
  pose proof (left_shape := template_trans_application_spine f args left_head left_prefix left_nonempty).
  pose proof (right_shape := template_trans_application_spine g args' right_head right_prefix right_nonempty).
  rw left_shape in left_stopped. rw right_shape in right_stopped.
  rw left_shape right_shape in accepted.
  destruct (template_syntactic_application_components fuel _ _ _ _
    left_stopped right_stopped accepted) as [heads arguments].
  exact (template_syntactic_spines_sound fuel Γ f g args args' smaller heads arguments T U left right).
Qed.
(** For two source application spines, this step also covers surface
    contractions on either side. Every recursive comparison uses the
    predecessor budget. *)
Theorem template_syntactic_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  destruct (eqb_template_term (trans (mkApps f args)) (trans (mkApps g args')))
    eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
    pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
    rw (template_trans_application_spine f args left_head left_prefix left_nonempty)
      (template_trans_application_spine g args' right_head right_prefix right_nonempty) in identical.
    destruct (template_syntactic_identical_application_components fuel _ _ _ _ identical)
      as [heads arguments].
    exact (template_syntactic_spines_sound fuel Γ f g args args'
      smaller heads arguments T U left right).
  - pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    rw identical in checked.
    destruct (template_surface_step (trans (mkApps f args))) as [raw_left|] eqn:left_step.
    + destruct (template_surface_step_sound wfΣ hInj left left_step)
        as [v [erased converted]].
      rw -erased in checked.
      destruct (smaller Γ v (mkApps g args') checked T U
        (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
      apply sq. eapply cumul_Trans.
      * exact (typing_closed_context (wfΣ := wfΣ) left).
      * exact converted.
      * exact rest.
    + destruct (template_surface_step (trans (mkApps g args'))) as [raw_right|] eqn:right_step.
      * destruct (template_surface_step_sound wfΣ hInj right right_step)
          as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ (mkApps f args) v checked T U left
          (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
        pose proof (back := conversion_retype wfΣ
          (cumul_Sym typing Σ Γ Conv _ _ _ converted)
          (cumul_typing wfΣ _ Conv _ _ _ rest).2).
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact rest.
        -- exact back.
      * exact (template_syntactic_stopped_application_sound fuel Γ f g args args'
          left_head right_head left_nonempty right_nonempty left_step right_step
          smaller accepted T U left right).
Qed.
End SpineCongruence.

Lemma template_global_syntax_equal fuel h g
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel h g = true) :
  h = g.
Proof.
  destruct h; cbn [template_global_head] in left_global; try discriminate.
  all: destruct g; cbn [template_global_head] in right_global; try discriminate.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate.
  all: repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.
Lemma template_global_mkApps h a args
  (global : template_global_head h = true) :
  Ast.mkApps h (a :: args) = Ast.tApp h (a :: args).
Proof. destruct h; try discriminate global; reflexivity. Qed.
Lemma template_global_spine_stopped h args
  (global : template_global_head h = true) :
  template_surface_step (Ast.mkApps h args) = None.
Proof. destruct h; try discriminate global; destruct args; reflexivity. Qed.
Lemma template_global_spine_mismatch fuel h g a args
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel h (Ast.tApp g (a :: args)) = false /\
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp h (a :: args)) g = false.
Proof.
  destruct h; try discriminate left_global.
  all: destruct g; try discriminate right_global.
  all: destruct fuel; split; reflexivity.
Qed.
Lemma template_syntactic_global_components fuel h g args args'
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.mkApps h args) (Ast.mkApps g args') = true) :
  h = g /\ forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) args args' = true.
Proof.
  destruct args as [|a args], args' as [|b args'].
  - split; [exact (template_global_syntax_equal _ _ _ left_global right_global accepted)|reflexivity].
  - rw (template_global_mkApps g b args' right_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj1 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - rw (template_global_mkApps h a args left_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj2 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - pose proof (left_stopped := template_global_spine_stopped h (a :: args) left_global).
    pose proof (right_stopped := template_global_spine_stopped g (b :: args') right_global).
    rw (template_global_mkApps h a args left_global) in left_stopped.
    rw (template_global_mkApps g b args' right_global) in right_stopped.
    rw (template_global_mkApps h a args left_global)
      (template_global_mkApps g b args' right_global) in accepted.
    destruct (template_syntactic_application_components _ _ _ _ _
      left_stopped right_stopped accepted) as [heads arguments].
    split; [exact (template_global_syntax_equal _ _ _ left_global right_global heads)|exact arguments].
Qed.

Section GlobalSyntax.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_syntactic_arguments_sound fuel Γ args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map trans args) (map trans args') = true) :
  All2 (template_heterogeneous_conversion Σ Γ) args args'.
Proof.
  induction args as [|a args ih] in args', accepted |- *;
    destruct args' as [|b args']; cbn in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [head tail].
  constructor; [exact (smaller Γ a b head)|exact (ih _ tail)].
Qed.
Theorem template_syntactic_inductive_sound fuel Γ ind ind' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tInd ind inst args)) (trans (tInd ind' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tInd ind inst) (Ast.tInd ind' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <-.
  apply (template_inductive_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.
Theorem template_syntactic_constructor_sound fuel Γ ind ind' k k' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <- <-.
  apply (template_constructor_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.
End GlobalSyntax.

End TemplateConversionSpine.


Module TemplateConversionBinders.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionBinders.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateSyntaxEquality PCUICConversionCongruence.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** The exact-syntax shortcut also supplies smaller-budget comparisons of
    the domain and body. Binder names are ignored; relevance must agree. *)
Lemma template_syntactic_binder_components fuel is_lambda na na' A A' b b'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') = true) :
  eq_binder_annot na na' /\
  TemplateSyntacticComparison.template_syntax_equal fuel A A' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel b b' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') =
    if eqb_template_term
      (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
      (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b')
    then true else eqb na.(binder_relevance) na'.(binder_relevance) &&
      TemplateSyntacticComparison.template_syntax_equal fuel A A' &&
      TemplateSyntacticComparison.template_syntax_equal fuel b b').
  { destruct is_lambda; reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    destruct is_lambda; injection identical as <- <- <-;
      split; [reflexivity|split; apply template_syntax_equal_refl
             |reflexivity|split; apply template_syntax_equal_refl].
  - repeat rw andb_true_iff in accepted. destruct accepted as [[annots domains] bodies].
    apply ReflectEq.eqb_eq in annots. exact (conj annots (conj domains bodies)).
Qed.

Section BinderCongruence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Local Abbreviation template_product_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionBinders.template_product_heterogeneous_conversion wfΣ hInj hNorm).
Local Abbreviation template_lambda_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionBinders.template_lambda_heterogeneous_conversion wfΣ hInj hNorm).
Theorem template_syntactic_product_sound fuel Γ na na' sa sa' sb sb' A A' B B'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  destruct (template_syntactic_binder_components fuel false na na'
    (trans A) (trans A') (trans B) (trans B') accepted) as [annots [domains bodies]].
  apply template_product_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) B B' bodies).
Qed.
Theorem template_syntactic_lambda_sound fuel Γ na na' sa sa' sb sb' A A' B B' b b'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tLambda na sa sb A B b)) (trans (tLambda na' sa' sb' A' B' b')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  destruct (template_syntactic_binder_components fuel true na na'
    (trans A) (trans A') (trans b) (trans b') accepted) as [annots [domains bodies]].
  apply template_lambda_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) b b' bodies).
Qed.
End BinderCongruence.

End TemplateConversionBinders.


Module TemplateConversionSyntactic.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICAnnotatedSpine PCUICTyping PCUICCumulativitySpec
  PCUICAlphaAdmissible PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICConversionBoundary PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICCtxInst PCUICEquality PCUICWfUniverses.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalSound PCUICNormalComplete
  PCUICUnivSubstitutionConv PCUICAlphaCase PCUICComputationalNormalSound
  PCUICNormalComparisonInduction.
Import PCUICContextConversionTyp PCUICClosedTyp.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateSyntaxEquality TemplateElaborationCompleteness TemplateProjectionCompleteness
  PCUICConversionCongruence
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReduction
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionCoherence
  TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma template_syntactic_projection_components fuel p p' c c'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') = true) :
  p = p' /\ TemplateSyntacticComparison.template_syntax_equal fuel c c' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') =
    if eqb_template_term (Ast.tProj p c) (Ast.tProj p' c') then true else
      eqb p p' && TemplateSyntacticComparison.template_syntax_equal fuel c c').
  { reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <-. split; [reflexivity|apply template_syntax_equal_refl].
  - apply andb_true_iff in accepted as [projections scrutinees].
    apply ReflectEq.eqb_eq in projections. exact (conj projections scrutinees).
Qed.

Section ProjectionSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Local Abbreviation template_projection_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.template_projection_heterogeneous_conversion wfΣ hInj).
Theorem template_syntactic_projection_sound fuel Γ p p' u u' pars pars' s s' c c'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProj p u pars s c)) (trans (tProj p' u' pars' s' c')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p' u' pars' s' c').
Proof.
  destruct (template_syntactic_projection_components fuel p p' (trans c) (trans c') accepted)
    as [<- compared].
  apply template_projection_heterogeneous_conversion. exact (smaller Γ c c' compared).
Qed.
End ProjectionSoundness.

Lemma template_syntactic_case_components fuel ci ci' p p' c c' brs brs'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') = true) :
  ci = ci' /\
  TemplateSyntacticComparison.template_syntax_equal fuel c c' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel p.(Ast.preturn) p'.(Ast.preturn) = true /\
  forallb2 (fun b b' => TemplateSyntacticComparison.template_syntax_equal fuel
    b.(Ast.bbody) b'.(Ast.bbody)) brs brs' = true.
Proof.
  cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
  destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <- <- <-. split; [reflexivity|].
    split; [apply template_syntax_equal_refl|].
    split; [apply template_syntax_equal_refl|].
    induction brs as [|b brs ih]; [reflexivity|].
    cbn [forallb2]. now rw template_syntax_equal_refl ih.
  - cbn [template_surface_step] in accepted.
    repeat rw andb_true_iff in accepted.
    destruct accepted as [[[[[[info params] instances] contexts] returns] scrutinees] branches].
    apply ReflectEq.eqb_eq in info.
    split; [exact info|]. split; [exact scrutinees|]. split; [exact returns|].
    induction brs as [|b brs ih] in brs', branches |- *;
      destruct brs' as [|b' brs']; cbn in branches; try discriminate; [reflexivity|].
    repeat rw andb_true_iff in branches.
    destruct branches as [[branch_contexts body] tail].
    cbn [forallb2]. rw body. cbn. exact (ih _ tail).
Qed.

Section CaseSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Local Abbreviation template_case_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.template_case_heterogeneous_conversion wfΣ hInj hNorm).
Theorem template_syntactic_case_sound fuel Γ ci ci' p p' c c' brs brs'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = true) :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (template_syntactic_case_components fuel ci ci' _ _ _ _ _ _ accepted)
    as [<- [scrutinees [returns branches]]].
  apply template_case_heterogeneous_conversion.
  - exact (smaller Γ c c' scrutinees).
  - intro Δ. exact (smaller Δ p.(preturn) p'.(preturn) returns).
  - induction brs as [|br brs ih] in brs', branches |- *;
      destruct brs' as [|br' brs']; cbn in branches; try discriminate; [constructor|].
    apply andb_true_iff in branches as [body tail].
    constructor; [intro Δ; exact (smaller Δ br.(bbody) br'.(bbody) body)|exact (ih _ tail)].
Qed.
End CaseSoundness.


Section RecursiveSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Local Abbreviation template_recursive_components := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.template_recursive_components (Σ := Σ)).
Local Abbreviation template_recursive_heterogeneous_conversion := (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.template_recursive_heterogeneous_conversion wfΣ hInj hNorm).
Lemma template_syntactic_recursive_components fuel Γ ds es
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (template_definition_syntax fuel)
    (map template_erased_definition ds) (map template_erased_definition es) = true) :
  All2 (template_recursive_components Γ) ds es.
Proof.
  induction ds as [|d ds ih] in es, accepted |- *;
    destruct es as [|e es]; cbn [map forallb2] in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [definition tail].
  change (TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dtype)) (trans e.(dtype)) &&
    TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dbody)) (trans e.(dbody)) &&
    eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) = true) in definition.
  apply andb_true_iff in definition as [prefix names].
  apply andb_true_iff in prefix as [prefix recursive_arguments].
  apply andb_true_iff in prefix as [types bodies].
  apply ReflectEq.eqb_eq in recursive_arguments. apply ReflectEq.eqb_eq in names.
  constructor; [|exact (ih _ tail)].
  split; [exact recursive_arguments|]. split; [exact names|].
  split; [exact (smaller Γ d.(dtype) e.(dtype) types)|].
  intro Δ. exact (smaller Δ d.(dbody) e.(dbody) bodies).
Qed.
Theorem template_syntactic_recursive_sound fuel Γ is_cofix ds es k l
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = true) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l).
Proof.
  assert (raw : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix (map template_erased_definition ds) k
     else Ast.tFix (map template_erased_definition ds) k)
    (if is_cofix then Ast.tCoFix (map template_erased_definition es) l
     else Ast.tFix (map template_erased_definition es) l) = true).
  { destruct is_cofix; exact accepted. }
  destruct (template_recursive_syntax_components fuel is_cofix _ _ _ _ raw) as [<- definitions].
  apply template_recursive_heterogeneous_conversion.
  exact (template_syntactic_recursive_components fuel Γ ds es smaller definitions).
Qed.
End RecursiveSoundness.

Lemma template_syntactic_stopped_tag fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_syntactic_tag x = template_syntactic_tag y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical;
    now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; cbn in accepted; try discriminate; reflexivity.
Qed.
Lemma template_syntactic_stopped_global fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_global_head x = template_global_head y.
Proof.
  pose proof (same := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
  destruct x, y; cbn in same; try discriminate; reflexivity.
Qed.
Lemma template_surface_application_head_stopped h args :
  template_surface_step (Ast.tApp h args) = None -> template_surface_step h = None.
Proof.
  destruct h; try reflexivity; cbn [template_surface_step]; try discriminate.
Qed.
Lemma template_syntactic_stopped_application_origin fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_ordinary_application x = template_ordinary_application y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; try discriminate accepted; try reflexivity.
  apply andb_true_iff in accepted as [heads arguments].
  unfold template_ordinary_application.
  rw (template_syntactic_stopped_global _ _ _
    (template_surface_application_head_stopped _ _ left_stopped)
    (template_surface_application_head_stopped _ _ right_stopped) heads).
  reflexivity.
Qed.
Definition template_syntactic_leaf (t : Ast.term) : bool :=
  match t with Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true | _ => false end.
Lemma template_syntactic_leaf_equal fuel x y
  (left_leaf : template_syntactic_leaf x = true)
  (right_leaf : template_syntactic_leaf y = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) : x = y.
Proof.
  destruct x; try discriminate left_leaf.
  all: destruct y; try discriminate right_leaf.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate;
    repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.

Section StoppedSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Lemma template_syntactic_source_application_sound fuel Γ t u
  (left_app : isApp t = true) (right_app : isApp u = true)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  destruct (decompose_app t) as [f args] eqn:decomposed.
  destruct (decompose_app u) as [g args'] eqn:decomposed'.
  pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
  pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
  pose proof (left_rebuilt := decompose_app_inv decomposed).
  pose proof (right_rebuilt := decompose_app_inv decomposed').
  assert (left_nonempty : args <> []).
  { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
  assert (right_nonempty : args' <> []).
  { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
  rw left_rebuilt right_rebuilt in accepted |- *.
  exact (template_syntactic_application_sound wfΣ hInj fuel Γ f g args args'
    left_head right_head left_nonempty right_nonempty smaller accepted).
Qed.
Lemma template_syntax_equal_refl fuel x : TemplateSyntacticComparison.template_syntax_equal fuel x x = true.
Proof.
  assert (identical : eqb_template_term x x = true) by exact (@ReflectEq.eqb_refl Ast.term template_term_reflect x).
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal]; rw identical; reflexivity.
Qed.

(** Two primitive literals the shortcut accepts convert: scalars are equal,
    arrays convert componentwise (upstream's
    [template_prim_array_heterogeneous_conversion]). *)
Lemma template_syntactic_prim_sound fuel Γ p p'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans (tPrim p)) (trans (tPrim p')) = true) :
  template_heterogeneous_conversion Σ Γ (tPrim p) (tPrim p').
Proof.
  destruct p as [tag m], p' as [tag' m'].
  destruct m as [i|fl|st|a]; destruct m' as [i'|fl'|st'|a'];
    cbn [trans trans_prim projT2 TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical;
    try (apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; discriminate identical);
    cbn [template_surface_step] in accepted; try discriminate accepted.
  1-6: try apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical;
       try apply ReflectEq.eqb_eq in accepted;
       try injection identical as <-; try subst;
       intros T U left right; apply sq; now apply cumul_Refl.
  all: assert (parts : (a.(array_universe) = a'.(array_universe)) /\
      (forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) (map trans a.(array_value)) (map trans a'.(array_value)) = true) /\
      (TemplateSyntacticComparison.template_syntax_equal fuel (trans a.(array_default)) (trans a'.(array_default)) = true) /\
      (TemplateSyntacticComparison.template_syntax_equal fuel (trans a.(array_type)) (trans a'.(array_type)) = true)).
  1: { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
       injection identical as eU eV eD eT. rw eV eD eT. split; [exact eU|]. split; [|split; apply template_syntax_equal_refl].
       clear. induction (map trans a'.(array_value)); cbn; [reflexivity|]. rw template_syntax_equal_refl IHl. reflexivity. }
  2: { repeat rw andb_true_iff in accepted.
       destruct accepted as [[[eU eV] eD] eT]. apply ReflectEq.eqb_eq in eU. now repeat split. }
  all: destruct parts as (eU & eV & eD & eT).
  all: refine (MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic.template_prim_array_heterogeneous_conversion
      wfΣ Γ a a' eU (smaller _ _ _ eT) (smaller _ _ _ eD) _).
  all: clear -smaller eV; revert eV; generalize a'.(array_value) as ys; induction a.(array_value) as [|x xs IH];
    intros [|y ys] eV; cbn in eV; try discriminate eV; [constructor|].
  all: apply andb_true_iff in eV as [ex eys]; constructor; [exact (smaller _ _ _ ex)|exact (IH _ eys)].
Qed.

(** Assemble all structural families under one predecessor-budget premise.
    Surface contractions and exact erasure are handled by the outer induction. *)
Theorem template_syntactic_stopped_sound fuel Γ t u
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (left_stopped : template_surface_step (trans t) = None)
  (right_stopped : template_surface_step (trans u) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  intros T U left right.
  pose proof (origins := template_syntactic_stopped_application_origin _ _ _ left_stopped right_stopped accepted).
  rw (template_source_application_origin wfΣ hInj left)
    (template_source_application_origin wfΣ hInj right) in origins.
  destruct (isApp t) eqn:left_app.
  - assert (right_app : isApp u = true) by congruence.
    exact (template_syntactic_source_application_sound fuel Γ t u left_app right_app
      smaller accepted T U left right).
  - assert (right_app : isApp u = false) by congruence.
    pose proof (supported_left := template_source_supported left).
    pose proof (supported_right := template_source_supported right).
    pose proof (tags := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
    destruct t; try discriminate left_app; try contradiction.
    all: destruct u; try discriminate right_app; try contradiction.
    all: try solve [eapply (template_syntactic_product_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_lambda_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_projection_sound wfΣ hInj); eassumption].
    all: try solve [eapply (template_syntactic_case_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_inductive_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_constructor_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ false); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ true); eassumption].
    all: try discriminate left_stopped; try discriminate right_stopped.
    all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
    all: try solve [
      lazymatch type of accepted with
      | TemplateSyntacticComparison.template_syntax_equal ?n ?x ?y = true =>
        pose proof (same := template_syntactic_leaf_equal n x y eq_refl eq_refl accepted)
      end; injection same; intros; subst; apply sq; now apply cumul_Refl].
    all: try solve [
      lazymatch type of left with typing _ _ ?x _ =>
      lazymatch type of right with typing _ _ ?y _ =>
        destruct (template_syntactic_global_components fuel
          (template_origin_head x) (template_origin_head y)
          (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
          eq_refl eq_refl accepted) as [impossible _]; discriminate impossible
      end end].
    all: repeat match type of tags with
      | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
      end.
    all: repeat match goal with q : prim_val |- _ =>
      destruct q as [? [?|?|?|?]]; cbn [trans_prim projT2 template_syntactic_tag] in tags end.
    all: try discriminate tags.
    all: eapply template_syntactic_prim_sound; eassumption.
Qed.
End StoppedSoundness.


Section SyntacticSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).
(** Every successful syntactic shortcut is sound. Normalization remains a
    logical hypothesis; guard annotation invariance supports exact erasure
    coherence. The executable shortcut constructs no annotations. *)
Theorem template_syntactic_sound fuel Γ t u
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  induction fuel as [|fuel smaller] in Γ, t, u, accepted |- *.
  - intros A B left right.
    cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
    destruct (eqb_template_term _ _) eqn:identical; [|discriminate].
    apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hNorm t u Γ identical A B left right).
  - intros A B left right.
    pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    destruct (eqb_template_term _ _) eqn:identical.
    + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hNorm t u Γ identical A B left right).
    + destruct (template_surface_step (trans t)) as [raw_left|] eqn:left_step.
      * destruct (template_surface_step_sound wfΣ hInj left left_step) as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ v u checked A B (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact converted.
        -- exact rest.
      * destruct (template_surface_step (trans u)) as [raw_right|] eqn:right_step.
        -- destruct (template_surface_step_sound wfΣ hInj right right_step) as [v [erased converted]].
           rw -erased in checked.
           destruct (smaller Γ t v checked A B left (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
           pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ converted)
             (cumul_typing wfΣ _ Conv _ _ _ rest).2).
           apply sq. eapply cumul_Trans.
           ++ exact (typing_closed_context (wfΣ := wfΣ) left).
           ++ exact rest.
           ++ exact back.
        -- exact (template_syntactic_stopped_sound wfΣ hInj hNorm fuel Γ t u
             smaller left_step right_step accepted A B left right).
Qed.
End SyntacticSoundness.

End TemplateConversionSyntactic.


Module TemplateConversionSimulation.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionProjection
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** These are proof-side origins of successful computations. They retain the
    original subject; inferred type annotations need not match its caches. *)
Definition template_head_origin {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t A raw : Type :=
  ∑ u, (trans u = raw) * cumulSpec0 typing Σ Γ Conv t u A.
Definition template_reader_origin {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t raw : Type :=
  ∑ A, (trans A = raw) * typing Σ Γ t A.

Section Spine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Lemma template_apply_type_origin args : forall Γ f T C raw,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ f C ->
 template_apply_type head (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) = Some raw ->
 ∥ template_reader_origin Σ Γ (mkApps f args) raw ∥.
Proof.
 induction args as [|a args ih]; intros Γ f T C raw typed inferred computed.
 - cbn [template_apply_type] in computed. injection computed as <-.
   sq. exists C. split; [reflexivity|exact inferred].
 - cbn [template_apply_type map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [exposed|] eqn:found; [|discriminate].
   destruct exposed; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
   destruct (heads _ _ _ _ sorted found) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape dom] codom]]]]].
   subst H.
   pose proof (new_sorted := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_head : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact new_sorted|exact converted]. }
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
   destruct (template_mkApps_components_typed typed) as [[F prefix] _].
   pose proof (old_head := annotated_app_head prefix).
   pose proof (argument := annotated_app_argument prefix).
   pose proof (new_app := template_application_retyping wfΣ hInj old_head argument new_head).
   rw -codom -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) T (subst0 [a.(aa_arg)] B) raw typed new_app computed).
Qed.
End Spine.


Section ReaderStep.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Lemma template_case_reader_origin_step {Γ ci p c brs T raw}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_infer declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tCase ci p c brs) raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
 destruct (StagedAgree.agree_case_inductive wfΣ translated typed declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_case_motive_sound wfΣ declared returned scrutinee side block body)
   as [R [computed converted]].
 rw template_infer_next /template_infer_step /= in read.
 try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in read.
 rw lookup computed in read. injection read as <-.
 pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
 sq. exists R. split; [reflexivity|].
 eapply type_Cumul.
 - exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id declared returned scrutinee side branches sorted).
 - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
 - exact converted.
Qed.
End ReaderStep.


Section HeadSteps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_head_origin Σ Γ t A raw ∥.
Lemma template_head_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (same : trans t = raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof. sq. exists t. split; [exact same|now apply cumul_Refl]. Qed.
End HeadSteps.

End TemplateConversionSimulation.


Module TemplateConversionReadiness.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReadiness.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import BasicAst Universes.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionApplication
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReduction
  TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
(** Only heads inspected recursively by neutral comparison are constrained.
    Case scrutinees may be retained when a singleton guard rejects. *)
Fixpoint template_head_ready (t : Ast.term) : Prop :=
 match t with
 | Ast.tCast _ _ _ | Ast.tLetIn _ _ _ _ => False
 | Ast.tApp f args => Ast.isApp f = false /\ args <> [] /\
     template_head_ready f /\ Ast.isLambda f = false
 | Ast.tProj _ c => template_head_ready c
 | _ => True
 end.
Lemma template_head_ready_mkApps f args
 (ready : template_head_ready f) (not_app : Ast.isApp f = false)
 (not_lambda : Ast.isLambda f = false) :
 template_head_ready (Ast.mkApps f args).
Proof.
 destruct args as [|a args]; [exact ready|].
 destruct f; cbn [Ast.mkApps template_head_ready Ast.isApp Ast.isLambda] in *;
   try contradiction; try discriminate; repeat split; try assumption; discriminate.
Qed.
Lemma template_head_ready_surface t (ready : template_head_ready t) :
 template_surface_step t = None.
Proof.
 destruct t; try reflexivity; try contradiction.
 destruct ready as [not_app [nonempty [ready not_lambda]]].
 destruct t; cbn [Ast.isApp Ast.isLambda template_head_ready] in *;
   try contradiction; try discriminate; reflexivity.
Qed.
Import TemplateConversionFoundations.TemplateConversionHeadReduction.
Import MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine.
End TemplateConversionReadiness.

Export MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionProjection
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReduction
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionCoherence
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionApplication
  MetaRocq.SafeChecker.TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.
