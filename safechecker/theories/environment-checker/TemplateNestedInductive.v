(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityEvidence *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(** Recover the typed canonical inputs and formation callback for the nested
    checker from the existing direct constructor checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateNestedPositivityChecker TemplateDirectInductive TemplateDirectConstructorCheck TemplateIndCheck.
From MetaRocq.SafeChecker Require Import TemplateRecursiveInstances.
From MetaRocq.PCUIC Require Import PCUICConstructorType PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec TemplatePositivitySpecification
  TemplateInductiveCheck TemplateNestedPositivityInstance.
From Partial Require Import Util Partial.
From Stdlib Require ssreflect ssrbool Lia Program.Equality.
From MetaRocq.PCUIC Require PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGlobalEnv PCUICCumulativitySpec PCUICUnivSubst PCUICCtxInst.
From MetaRocq.SafeChecker Require TemplateConversion TemplateStaged TemplateDirectInductive TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectArityCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateDirectInductiveCorrectness TemplateDirectEnvCheck.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateConstructorCompleteness TemplateCheckCompleteness TemplateNestedPositivityCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheckCompleteness TemplateStagedDirectCheckCompleteness.
From Partial Require PFix.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance PCUICToTemplateRecArgs.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.
Import TemplateConversionEnvironment.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma direct_nested_constructor_evidence_list {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
  (Σ:global_env_ext) kn md i body raws datas (wfAr:wf(arities_env Σ kn md))
  (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
  (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
    (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas) :
  ∑ cds,
    on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
      (map (fun cd=>assumption_sorts cd.(cstr_args)) cds) *
    All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
    All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds.
Proof.
  induction evidence as [|raw data raws datas head tail [cds [[formed encoded] readback]]].
  - exists []. repeat split; constructor.
  - exists (constructor_source _ _ _ _ _ _ _ _ _ _ head :: cds). repeat split.
    + constructor; [|exact formed].
      exact (direct_evidence_on_nested_constructor Σ kn md #|md.(ind_bodies)| i body raw data wfAr head relevant).
    + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
    + constructor; [exact (constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
Qed.

(** * TemplateNestedInductiveAssembly *)

Set Default Goal Selector "1".
Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
Import TemplateNestedPositivitySoundness TemplateConversionFoundations PCUICConstructorType PCUICNestedPositivitySpec.
Import TemplateNestedPositivityTypedChecker.
Import PCUICPrimitiveFree.
(** Nested positivity feeds the existing constructor sort/projection checks and
    declaration assembly. Accepted execution is sound independently of a global
    termination argument for nested inspection. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion TemplateStaged TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance TemplateDirectConstructorCheck TemplateDirectInductive
  TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateIndCheck
  PCUICTelescopeType.
Import TemplateDirectInductiveCorrectness TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.


Section Assembly.
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
  {gcc:GuardCheckerCorrect} (Σ:global_env_ext) kn md (wfAr:wf(arities_env Σ kn md)).

Theorem nested_finish_constructor_checks_sound i body raw datas checked
  (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
  (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
    (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
  (execution:direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas true ↦ Some checked) :
  ∥ ∑ completed,
    direct_same_signature body completed *
    on_ind_body (lift_typing typing) Σ kn md i completed *
    (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed=Some checked) *
    All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
      raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
  rename execution into finish.
  unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
  cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params
    TemplateDirectInductive.u trans_mutual_signature trans_inductive_signature signature_bodies signature_params
    signature_universes signature_finite signature_npars signature_sort signature_indices] in finish.
  rw ?length_map ?trans_local_length in finish. fold(abstract_ind_instance md) in finish.
  cbn [andb] in finish.
  fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ) in finish.
  destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
    (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
  2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
  cbn [andb] in finish.
  destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
    md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
  2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
  destruct finish as [domain finished]. specialize (finished domain). cbn in finished.
  injection finished as same. subst checked.
  destruct (direct_nested_constructor_evidence_list Σ kn md i body _ datas wfAr
    (ind_relevance_compat bodyValid) evidence) as [cds [[constructors encoded] readback]].
  destruct (direct_finished_body_correct Σ kn md i body raw datas cds
    bodyValid encoded constructors readback sorts projections) as [[completed [[[[same formed'] erased] read] _]]].
  apply sq. exists completed. repeat split; assumption.
Qed.
End Assembly.

(** * TemplateNestedInductiveTyping *)

Import TemplateNestedPositivityTypedChecker.
(** Accepted constructor typing and nested positivity assemble checked bodies. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICUnivSubst PCUICGlobalEnv.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplatePositivitySpecification TemplateInductiveCheck TemplateNestedPositivityInstance
  TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectArityCheck
  TemplateIndCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts
  TemplateNestedPositivitySoundness TemplateDirectInductive.
Import TemplateDirectInductiveCorrectness TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma nested_direct_bind_some_inv {A B} (p:partial(option A)) (k:A->partial(option B)) result :
  direct_bind p k ↦ Some result -> exists x,p ↦ Some x /\ k x ↦ Some result.
Proof.
  intro execution. unfold direct_bind in execution.
  apply nested_partial_bind_inv in execution as [[x|] [first rest]].
  - exists x. now split.
  - destruct rest as [domain impossible]. discriminate(impossible domain).
Qed.

Section Body.
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
  {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ}
  kn md (wfAr:wf(arities_env Σ kn md))
  (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md))
  (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
  (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
  ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
  guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).

Theorem nested_inductive_body_sound i body raw checked
  (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
  (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
  (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
  (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
  (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
  (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
  (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
  (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
  (execution : TemplateInductiveCheck.check_inductive_body ds (template_positivity_environment_of Σ.1) (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
    valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked) :
  ∥ ∑ source,
    direct_same_signature body source * on_ind_body (lift_typing typing) Σ kn md i source *
    (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) source=Some checked) *
    All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
      raw.(Ast.Env.ind_ctors) source.(ind_ctors) ∥.
Proof.
  unfold TemplateInductiveCheck.check_inductive_body in execution.
  apply nested_direct_bind_some_inv in execution as [datas [typed finished]].
  cbv beta iota zeta delta [trans_mutual_signature trans_inductive_signature signature_bodies signature_params
    signature_universes signature_indices] in typed.
  rw length_map in typed.
  pose proof (contract:=staged_direct_environment_contract wfAr ds translated).
  destruct (direct_block_constructors_correct wfAr hInj hNorm hComparison contract
    (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md))
    sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
    declared consistent params_identity indices_identity wfparams wfindices) as [result [computed sound]].
  unfold staged_block_constructors_with_cumulativity, staged_prepared_block_constructors_with_cumulativity in typed.
  rw (staged_summary_translated _ _ translated) in typed.
  pose proof (direct_hasdef_unique _ _ _ computed typed) as result_eq. subst result.
  destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
  pose (repaired := direct_staged_projection_metadata ds
    (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
    kn (trans_mutual_signature md) i (trans_inductive_signature body) raw datas).
  assert (samectors : repaired.(Ast.Env.ind_ctors) = raw.(Ast.Env.ind_ctors))
    by apply direct_staged_projection_metadata_ctors.
  rw -samectors in evidence |- *.
  eapply nested_finish_constructor_checks_sound; eassumption.
Qed.
End Body.

Section Bodies.
Context {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
  {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ} kn md
  (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2)
  (hInj:DeepTypeCtorInjStatement(arities_env Σ kn md))
  (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
  (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
  ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
  guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).

Theorem nested_inductive_bodies_sound i bodies raws checked
  (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
  (execution : check_inductive_bodies ds (template_positivity_environment_of Σ.1) (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
    valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked) :
  ∥ ∑ sources,
    All2 direct_same_signature bodies sources *
    Alli (on_ind_body (lift_typing typing) Σ kn md) i sources *
    All2 (fun source raw=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) source=Some raw) sources checked *
    All2 (fun raw source=>All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
      (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) source.(ind_ctors)) raws sources ∥.
Proof.
  induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
    destruct raws as [|raw raws]; cbn [map check_inductive_bodies] in execution.
  - destruct execution as [domain finished]. specialize (finished domain). cbn in finished.
    injection finished as <-. apply sq. exists []; repeat split; constructor.
  - destruct execution as [domain impossible]. discriminate(impossible domain).
  - destruct execution as [domain impossible]. discriminate(impossible domain).
  - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
    apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
    destruct returned as [domain finished]. specialize (finished domain). cbn in finished.
    injection finished as <-.
    destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
      as [[valid declared consistent parameters indices sort wfparams wfindices]].
    destruct (nested_inductive_body_sound Σ kn md wfAr hInj hNorm hComparison
      ds translated valid_sort sorts guard guarded
      i body raw head valid declared consistent parameters indices sort wfparams wfindices executed)
      as [[source [[[same formed] erased] readback]]].
    destruct (ih raws tail executed_tail) as [[sources [[[same_tail formed_tail] erased_tail] readback_tail]]].
    apply sq. exists(source::sources). repeat split; constructor; assumption.
Qed.
End Bodies.

(** * TemplateNestedInductiveCorrectness *)

(** Soundness of accepted nested-inductive declaration checking under the
    existing checker resources. No additional normalization premise is used. *)
Import utils.
Import config BasicAst Universes.
Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
Import TemplatePositivitySpecification TemplateInductiveCheck TemplateNestedPositivityInstance
  TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateStaged TemplateDirectArityCheck
  TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectCheckCompleteness TemplateNestedPositivityChecker TemplateDirectConversionModel.
Import TemplateDirectInductiveCorrectness TemplatePositivitySpecification TemplateInductiveCheck
  TemplateNestedPositivityInstance.
Import TemplateDirectDeclarationCheck.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nested_inductive_bodies_length ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws checked :
  check_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
  #|bodies|=#|raws|.
Proof.
  induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
    cbn [check_inductive_bodies]; intro execution.
  - reflexivity.
  - destruct execution as [domain impossible]. discriminate(impossible domain).
  - destruct execution as [domain impossible]. discriminate(impossible domain).
  - apply nested_direct_bind_some_inv in execution as [head [first rest]].
    apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
    cbn. f_equal. exact (ih (S i) raws tail executed).
Qed.

Lemma nested_staged_completed_prefix decls kn signature :
  direct_freshb kn decls=true -> staged_completed_view(stage_arities decls kn signature)=decls.
Proof.
  intro fresh. unfold stage_arities.
  change (filter (fun kd => negb (eqb kn kd.1))
   (staged_completed_view (stage_completed decls)) = decls).
  rw staged_completed_view_completed.
  unfold direct_freshb in fresh.
  induction decls as [|[name decl] decls ih]; cbn in fresh |- *; [reflexivity|].
  apply andb_and in fresh as [different fresh].
  destruct(eqb_spec kn name) as [same|other].
  - subst name. rw eqb_refl in different. discriminate.
  - cbn. now rw ih.
Qed.

(** Formation of the checked block before its positivity decision. *)
Record prefix_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) (base : global_env_ext) : Prop := {
  prefix_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
  prefix_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  prefix_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  prefix_guard : forall (Σ : global_env_ext) ds,
    (Σ = base \/ exists name md, Σ = arities_env base name md) -> wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    direct_recursive_guard_spec (Σ := Σ)
      (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds)
}.

Lemma resources_at {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} guard (resources : direct_inductive_resources guard) Σ :
  prefix_resources guard Σ.
Proof.
  destruct resources as [inj norm cmp guarded].
  constructor; [exact inj|exact norm|exact cmp|].
  intros Θ ds _. exact (guarded Θ ds).
Qed.

Lemma nested_checked_bodies_formation_at
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} guard
 (Σ : global_env_ext)
    (resources : prefix_resources guard Σ) {hretroW : RetroknowledgeWellformed Σ} decls (wfΣ : wf Σ)
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw signature bodies
    (own : raw.(Ast.Env.ind_universes) = Σ.2)
    (arity_formation : (direct_freshb kn decls = true) /\
      ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
        (md.(ind_universes) = Σ.2) *
        (forall b, In b md.(ind_bodies) ->
          Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
            (md.(ind_params) ,,, b.(ind_indices))) ∥)
    (checkedBodies:
      check_inductive_bodies (stage_arities decls kn signature)
        (template_positivity_environment_of Σ.1) (global_ext_levels Σ) Σ
        (direct_sortb use_sprop (global_ext_levels Σ))
        (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_arities decls kn signature))
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies) ↦ Some bodies)
    (formation : template_inductive_formation_okb kn (direct_finished_block signature bodies) = true) :
  ∥ ∑ src, wf (arities_env Σ kn src) * (lookup_env Σ kn = None) *
    (trans_minductive_body kn src = Some (direct_finished_block signature bodies)) *
    (src.(ind_universes) = Σ.2) *
    Alli (on_ind_body (lift_typing typing) Σ kn src) 0 src.(ind_bodies) *
    inductive_surface src *
    (positive_inductive Σ kn src -> on_inductive (lift_typing typing) Σ kn src) ∥.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct arity_formation as [rawFresh accepted].
  assert (fresh : lookup_env Σ kn = None).
  { apply fresh_global_iff_lookup_global_None. exact (proj1 (direct_freshb_spec _ _ _ translated) rawFresh). }
  destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ (or_intror (ex_intro _ kn (ex_intro _ md eq_refl))) wfAr pending) as guardPending.
  destruct (nested_inductive_bodies_sound Σ kn md wfΣ wfAr sameUniverses
    hInjAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) bodies (direct_all_bodies_selected md.(ind_bodies)) checkedBodies)
    as [[sources [[[same formed] erased] readback]]].
  pose proof (completed_erasure := direct_finished_block_erasure kn md sources bodies same erased).
  pose proof (completed_formation := Alli_impl _ formed
    (fun i body valid => direct_finished_body_transport Σ kn md sources same i body valid)).
  pose proof (completed_env := direct_finished_block_environment Σ kn md sources same).
  assert (completed_wf : wf (arities_env Σ kn (direct_source_finished_block md sources)))
    by now rewrite completed_env.
  apply sq. exists (direct_source_finished_block md sources).
  refine ((((((completed_wf, fresh), completed_erasure), sameUniverses), completed_formation), _), _).
  - exact (direct_finished_block_surface Σ kn md sources wfAr hNormAr hInjAr surfaceMd same formed).
  - intro positive. apply andb_true_iff in formation as [formation instances].
    apply andb_true_iff in formation as [variance independence].
    refine (direct_finished_block_correct Σ kn md sources same
      (direct_arities_formation Σ kn md sameUniverses wfAr) formed _ _ positive _).
    + now rw -(template_variance_okb_trans _ _ _ completed_erasure).
    + now rw -(template_rec_args_independentb_trans _ _ _ completed_erasure).
    + exact (direct_finished_block_recursive_instances kn md sources bodies same erased instances).
Qed.

(** Combine arity and constructor checking with positivity soundness to recover the
    completed PCUIC declaration. *)
Lemma nested_inductive_with_arities_sound_at
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} guard

    positivity (psound : template_positivity_sound positivity)
 (Σ : global_env_ext)
    (resources : prefix_resources guard Σ) {hretroW : RetroknowledgeWellformed Σ} decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw checked (own : raw.(Ast.Env.ind_universes) = Σ.2)
    check_arities
    (recover_arities : forall signature,
        check_arities decls Σ.1.(universes)
          (prepare_universes (direct_ext_constraints Σ.1.(universes) raw.(Ast.Env.ind_universes)))
          Σ.1.(retroknowledge) (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes)))
          (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
          kn raw ↦ Some signature ->
        (direct_freshb kn decls = true) /\
        ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
          (md.(ind_universes) = Σ.2) *
          (forall b, In b md.(ind_bodies) ->
            Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
              (md.(ind_params) ,,, b.(ind_indices))) ∥)
    (execution : check_inductive_with_arities_and_flags check_arities cf guard positivity
      (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
  ∥ ∑ source, on_inductive (lift_typing typing) Σ kn source *
    (trans_minductive_body kn source = Some checked) * (source.(ind_universes) = Σ.2) *
    inductive_surface source ∥.
Proof.
  unfold check_inductive_with_arities_and_flags, direct_raw_ext, direct_prefix in execution.
  cbv zeta in execution. cbn in execution.
  apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
  apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
  rewrite own in checkedBodies.
  rewrite check_prepared_inductive_bodies_prepare in checkedBodies.
  destruct (template_inductive_formation_okb kn (direct_finished_block signature bodies)) eqn : formation.
  2:{ destruct returned as [domain impossible]. discriminate (impossible domain). }
  apply nested_partial_bind_inv in returned as [[|] [accepted returned]];
    destruct returned as [domain finished]; specialize (finished domain);
    cbn in finished; [injection finished as <-|discriminate finished].

  destruct (nested_checked_bodies_formation_at guard Σ resources decls wfΣ translated kn raw
    signature bodies own (recover_arities signature arities) checkedBodies formation)
    as [[source [[[[[[wfAr fresh] erased] source_own] checked_bodies] surface] formed]]].
  assert (kernel : direct_kernel_assumptions).
  { destruct resources as [injectivity normalization comparison guarded].
    exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
      kernel_comparison := comparison |}. }
  destruct (psound Σ kn source decls _ wfΣ hretroW kernel fresh source_own wfAr
    checked_bodies translated erased accepted) as [positive].
  apply sq. exists source. exact (((formed positive, erased), source_own), surface).
Qed.

Lemma nested_direct_prepared_arities_formation_at
  {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
  guard (Σ : global_env_ext)
    (resources : prefix_resources guard Σ) {hretroW : RetroknowledgeWellformed Σ} decls
  (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
  kn raw (own:raw.(Ast.Env.ind_universes)=Σ.2) signature
  (arities : direct_prepared_arities_worker_with_cumulativity use_cumulativity decls Σ.1.(universes)
    (prepare_universes (direct_ext_constraints Σ.1.(universes) raw.(Ast.Env.ind_universes)))
    Σ.1.(retroknowledge) (direct_sortb use_sprop (direct_ext_levels Σ.1.(universes) raw.(Ast.Env.ind_universes)))
    (guard Σ.1.(universes) raw.(Ast.Env.ind_universes) Σ.1.(retroknowledge) (stage_completed decls))
    kn raw ↦ Some signature) :
  (direct_freshb kn decls = true) /\
  ∥ ∑ md, wf (arities_env Σ kn md) * (trans_mutual_signature md = signature) *
    (md.(ind_universes) = Σ.2) *
    (forall b, In b md.(ind_bodies) ->
      Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type))
        (md.(ind_params) ,,, b.(ind_indices))) ∥.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
  pose proof (prefix:=staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ (or_introl eq_refl) wfΣ prefix) as guardPrefix.
  unfold direct_prepared_arities_worker_with_cumulativity in arities.
