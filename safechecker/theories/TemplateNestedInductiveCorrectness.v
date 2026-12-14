(* Distributed under the terms of the MIT license. *)
(** Soundness of accepted nested-inductive declaration checking under the
    existing checker resources. No additional normalization premise is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveTyping TemplateNestedInductiveCheck
 TemplateDirectInductiveAssembly TemplateDirectInductiveCorrectness TemplateDirectInductiveTyping
 TemplateDirectInductiveCheck TemplateStagedEnvironment TemplateDirectArityCheck TemplateDirectEnvCheck
 TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
 TemplateNestedPositivity TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelCore TemplateNestedPositivityLinks
 TemplateDirectInductiveCompleteness TemplateNestedPositivityTypedCorrectness PCUICNestedPositivityConstructorShape
 TemplateConversionFoundations TemplateDirectCheckCompleteness TemplateUniformityPrimitives
 TemplateNestedPositivityRawSoundness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nested_inductive_bodies_length ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws checked :
 nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
 #|bodies|=#|raws|.
Proof.
 induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
   cbn[nested_inductive_bodies]; intro execution.
 - reflexivity.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [first rest]].
   apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
   cbn. f_equal. exact(ih (S i) raws tail executed).
Qed.
Lemma nested_staged_completed_prefix decls kn signature :
 direct_freshb kn decls=true -> staged_completed_view(stage_arities decls kn signature)=decls.
Proof.
 intro fresh. unfold stage_arities. cbn[staged_completed_view]. rw staged_completed_view_completed.
 unfold direct_freshb in fresh.
 induction decls as [|[name decl] decls ih]; cbn in fresh |- *; [reflexivity|].
 apply andb_and in fresh as [different fresh].
 destruct(eqb_spec kn name) as [same|other].
 - subst name. rw eqb_refl in different. discriminate.
 - cbn. now rw ih.
Qed.

Lemma nested_checked_block_inputs {cf:checker_flags} {gc:GuardChecker} Σ kn md checked
    (completed_bodies : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies))
    (erased : trans_minductive_body kn md = Some checked) :
  All2i (fun i raw body => All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies).
Proof.
 assert (collect : forall source_bodies raw_bodies start,
   All2 (fun body raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) body = Some raw) source_bodies raw_bodies ->
   Alli (on_ind_body (lift_typing typing) Σ kn md) start source_bodies ->
   All2i (fun i raw body => All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
     raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start raw_bodies source_bodies).
 { intros source_bodies raw_bodies start bodies.
   induction bodies as [|body raw bodies raws erasure related ih] in start |- *;
     intro formed; [constructor|].
   inversion formed as [|? ? valid tail]; subst. constructor; [|now apply ih].
   unfold trans_one_ind_body in erasure.
   destruct body.(ind_kelim); [|discriminate].
   cbn in erasure. injection erasure as <-. cbn.
   pose proof (constructors := onConstructors valid).
   induction constructors as [|cd sorts cds sortss typed_constructor rest complete];
     cbn; constructor; [|exact complete].
   split; [split|].
   - destruct (on_ctype typed_constructor) as [_ [r [typed _]]]. now exists (tSort r).
   - reflexivity.
   - rewrite (cstr_eq typed_constructor). apply nested_constructor_telescope_products,
       nested_constructor_telescope_products, nct_conclusion. }
 exact (collect _ _ _ (direct_translated_bodies kn md checked erased) completed_bodies).
Qed.

Lemma nested_checked_block_shapes {cf:checker_flags} {gc:GuardChecker} Σ kn md :
 Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies) ->
 Alli (fun i body=>All (nested_constructor_shape kn md i) body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro formed. eapply Alli_impl; [exact formed|].
 intros i body valid. pose proof (constructors := onConstructors valid).
 induction constructors as [|cd sorts cds sortss typed_constructor rest ih]; constructor; [|exact ih].
 now exists body.(ind_sort); exact (cstr_eq typed_constructor).
Qed.

Lemma nested_checked_bodies_formation
    {cf:checker_flags} {gc:GuardChecker} {pc:PositivityCriterion} {pst:PositivityStable}
    {gcc:GuardCheckerCorrect} guard (resources:direct_inductive_resources guard)
    (Σ:global_env_ext) {hretroW:RetroknowledgeWellformed Σ} decls (wfΣ:wf Σ)
    (translated:trans_global_decls Σ.1.(declarations)=Some decls)
    kn raw signature bodies
    (own:raw.(Ast.Env.ind_universes)=Σ.2)
    (arities:direct_arities_worker decls Σ.1.(universes) Σ.1.(retroknowledge)
      (direct_sortb use_sprop (global_ext_levels Σ))
      (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) kn raw ↦ Some signature)
    (checkedBodies:
      nested_inductive_bodies (stage_arities decls kn signature)
        (nested_positivity_environment_of Σ.1) (global_ext_levels Σ) Σ
        (direct_sortb use_sprop (global_ext_levels Σ))
        (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_arities decls kn signature))
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies) ↦ Some bodies)
    (variance:template_variance_okb (direct_finished_block signature bodies)=true) :
  ∥ ∑ src, wf (arities_env Σ kn src) * (lookup_env Σ kn=None) *
    (trans_minductive_body kn src=Some (direct_finished_block signature bodies)) *
    (src.(ind_universes)=Σ.2) * (context_assumptions src.(ind_params)=src.(ind_npars)) *
    All2i (fun i raw body=>All2 (nested_typed_constructor_input (Σ:=Σ) kn src i)
      raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 bodies src.(ind_bodies) *
    Alli (fun i body=>All (nested_constructor_shape kn src i) body.(ind_ctors)) 0 src.(ind_bodies) *
    (positive_inductive Σ kn src -> on_inductive (lift_typing typing) Σ kn src) ∥.
Proof.
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 destruct(guarded Σ _ wfΣ prefix) as [guardPrefix].
 unfold direct_arities_worker, direct_prepared_arities_worker in arities.
 rewrite direct_arities_with_prepared_universes own in arities.
 rewrite (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated) in arities.
 assert(rawFresh:direct_freshb kn decls=true).
 { unfold direct_arities, direct_arities_with_universe_check in arities. destruct(direct_freshb kn decls); [reflexivity|].
   destruct arities as [arity_domain impossible]. discriminate(impossible arity_domain). }
 assert(fresh:lookup_env Σ kn=None).
 { apply fresh_global_iff_lookup_global_None. exact(proj1(direct_freshb_spec _ _ _ translated) rawFresh). }
 destruct(direct_arities_correct wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
   (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
   as [result [computed accepted]].

 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 destruct accepted as [[md [[wfAr erased] sameUniverses]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr],(guarded _ _ wfAr pending) as [guardPending].
 destruct (nested_inductive_bodies_sound Σ kn md wfΣ wfAr sameUniverses
   hInjAr hNormAr hComparisonAr _ pending
   (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
   (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
   raw.(Ast.Env.ind_bodies) bodies (direct_all_bodies_selected md.(ind_bodies)) checkedBodies)
   as [[sources [[[same formed] erased] readback]]].
 pose proof (completed_erasure := direct_finished_block_erasure kn md sources bodies same erased).
 pose proof (completed_formation := Alli_impl _ formed
   (fun i body valid => direct_finished_body_transport Σ kn md sources same i body valid)).
 pose proof (inputs := nested_checked_block_inputs Σ kn _ _ completed_formation completed_erasure).
 pose proof (completed_env := direct_finished_block_environment Σ kn md sources same).
 assert (completed_wf : wf (arities_env Σ kn (direct_source_finished_block md sources)))
   by now rewrite completed_env.
 apply sq. exists (direct_source_finished_block md sources).
 refine (((((((completed_wf, fresh), completed_erasure), sameUniverses), _), inputs), _), _).
 - exact (onNpars (direct_arities_formation Σ kn md sameUniverses wfAr)).
 - exact (nested_checked_block_shapes Σ kn _ completed_formation).
 - intro positive. refine (direct_finished_block_correct Σ kn md sources same
     (direct_arities_formation Σ kn md sameUniverses wfAr) formed _ positive).
   now rewrite <- (template_variance_okb_trans _ _ _ completed_erasure).
Qed.

Theorem nested_inductive_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 (execution:nested_inductive use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 ∥ ∑ source,on_inductive (lift_typing typing) Σ kn source *
   (trans_minductive_body kn source=Some checked) * (source.(ind_universes)=Σ.2) ∥.
Proof.
 unfold nested_inductive, direct_raw_ext, direct_prefix in execution.
 cbv zeta in execution. cbn in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 rewrite own in arities.
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 rewrite own in checkedBodies.
 rewrite nested_prepared_inductive_bodies_prepare in checkedBodies.
 destruct (template_variance_okb (direct_finished_block signature bodies)) eqn:variance.
 2:{ destruct returned as [domain impossible]. discriminate (impossible domain). }
 apply nested_partial_bind_inv in returned as [[|] [accepted returned]];
   destruct returned as [domain finished]; specialize (finished domain);
   cbn in finished; [injection finished as <-|discriminate finished].

 destruct (nested_checked_bodies_formation guard resources Σ decls wfΣ translated kn raw
   signature bodies own ltac:(unfold direct_arities_worker; rewrite own; exact arities) checkedBodies variance)
   as [[source [[[[[[[wfAr fresh] erased] source_own] count] inputs] shapes] formed]]].
 assert (kernel : direct_kernel_assumptions).
 { destruct resources as [injectivity normalization comparison guarded].
   exact {| kernel_injectivity := injectivity; kernel_normalization := normalization;
     kernel_comparison := comparison |}. }
 destruct (psound Σ wfΣ hretroW kernel kn source wfAr fresh decls translated _
   erased inputs source_own count shapes accepted) as [positive].
 apply sq. exists source. exact ((formed positive, erased), source_own).
Qed.
