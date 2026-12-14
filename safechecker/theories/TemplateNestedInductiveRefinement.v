From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivityTypedExhaustive.
(* Distributed under the terms of the MIT license. *)
(** Acceptance by ordinary positivity is preserved by the nested declaration path. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICCumulativitySpec PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCheck TemplateNestedInductiveTyping TemplateNestedInductiveCorrectness
 TemplateDirectInductiveCheck TemplateDirectInductiveAssembly TemplateDirectBlockConstructors
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateNestedPositivity
 TemplateNestedPositivityTypedOrdinary TemplateNestedPositivityRawSoundness
 TemplateDirectCheckAcceptanceHelpers TemplateConversionEnvironmentModel TemplateStagedEnvironment
 TemplateDirectConversionModel TemplateStagedBlockConstructors TemplateDirectCheck TemplateDirectCheckRecursive
 TemplateDirectArityCheck TemplateIndCheck TemplateConversionTwoContexts TemplateDirectInductiveMetadata
 TemplateDirectInductiveCorrectness TemplateDirectInductiveTyping TemplateDirectEnvCheck.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Finish.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md (wfAr:wf(arities_env Σ kn md))
 (hInj:Property1(arities_env Σ kn md)) (hHeads:DeclarativeNeutralInjectivity(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 ds (view:template_environment_view (arities_env Σ kn md) (staged_completed_view ds))
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)).
Theorem nested_finish_preserves_direct_acceptance rawmd i body raw datas checked
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas ↦ Some checked) :
 direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas true ↦ Some checked /\
 nested_typed_exhaustive_check_constructors (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i
   checked.(Ast.Env.ind_ctors) ↦ true.
Proof.
 unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks in execution.
 apply nested_partial_bind_inv in execution as [answer [accepted finish]].
 destruct answer.
 2:{ unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish. cbn in finish.
     destruct finish as [domain impossible]. discriminate(impossible domain). }
 cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params
   TemplateDirectInductiveCheck.u TemplateDirectInductiveCheck.arities trans_mutual_signature
   trans_inductive_signature signature_bodies signature_params signature_universes] in accepted.
 rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md formed) in accepted.
 fold(abstract_ind_instance md) in accepted.
 destruct(direct_constructor_evidence_list Σ kn md #|md.(ind_bodies)| i body _ datas wfAr
   (ind_relevance_compat bodyValid) evidence) as [cds [[[inputs encoded] _] _]].
 destruct(direct_block_positivity_correct wfAr hInj hHeads hNorm view kn md #|md.(ind_bodies)|
   #|md.(ind_params)| i cds datas inputs) as [result [computed sound]].
 pose proof(direct_hasdef_unique _ _ _ computed accepted) as same. subst result.
 destruct(sound eq_refl) as [positive].
 split; [exact finish|].
 assert (checked_ctors : checked.(Ast.Env.ind_ctors) = map direct_constructor_checked datas).
 { unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
   destruct (_ && _ && _); destruct finish as [domain result]; specialize (result domain);
     [injection result as <-; reflexivity|discriminate]. }
 rewrite checked_ctors.
 eapply template_nested_typed_exhaustive_ordinary_checked_constructors_complete; try eassumption.
 now rw bodycount.
Qed.
End Finish.

Section Body.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfAr:wf(arities_env Σ kn md))
 (hInj:Property1(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard)
 (formed:on_inductive (lift_typing typing) Σ kn (arities_decl md)).
Theorem nested_body_preserves_direct_acceptance rawmd i body raw checked
 (instance:TemplateNestedPositivity.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
 (consistent:consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
 (params_identity:md.(ind_params)@[abstract_ind_instance md]=md.(ind_params))
 (indices_identity:body.(ind_indices)@[abstract_ind_instance md]=body.(ind_indices))
 (sort_identity:body.(ind_sort)@[abstract_ind_instance md]=body.(ind_sort))
 (wfparams:wf_local (arities_env Σ kn md) md.(ind_params))
 (wfindices:wf_local (arities_env Σ kn md) (md.(ind_params),,,body.(ind_indices)))
 (execution:direct_inductive_body ds (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   Σ.1.(retroknowledge) valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked) :
 nested_inductive_body ds (nested_positivity_environment_of Σ.1)
   (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some checked /\
 nested_typed_exhaustive_check_constructors (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i
   checked.(Ast.Env.ind_ctors) ↦ true.
Proof.
 unfold direct_inductive_body, direct_prepared_inductive_body in execution.
 apply nested_direct_bind_some_inv in execution as [datas [typed finished]].
 pose proof typed as original_typed.
 cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.u TemplateDirectInductiveCheck.params trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_indices] in typed.
 rw length_map in typed.
 pose proof(contract:=staged_direct_environment_contract wfAr ds translated).
 destruct(direct_block_constructors_correct wfAr hInj hNorm hComparison contract
   (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
   valid_sort (direct_instanceb (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md))
   sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
   md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
   declared consistent params_identity indices_identity wfparams wfindices) as [result [computed sound]].
 unfold staged_prepared_block_constructors in typed.
 rw (staged_quot_names_translated _ _ translated) in typed.
 pose proof(direct_hasdef_unique _ _ _ computed typed) as result_eq. subst result.
 destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
 destruct (nested_finish_preserves_direct_acceptance Σ kn md wfAr hInj
   (comparison_neutral_injectivity hComparison) hNorm ds
   (@direct_environment_view _ _ _ _ contract) formed rawmd i body _ datas checked
   instance bodycount bodyValid evidence finished) as [metadata positive].
 split; [|exact positive]. unfold nested_inductive_body.
 eapply direct_bind_some; [exact original_typed|exact metadata].
Qed.
End Body.

Section Bodies.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} kn md
 (wfΣ:wf Σ) (wfAr:wf(arities_env Σ kn md)) (own:md.(ind_universes)=Σ.2)
 (hInj:Property1(arities_env Σ kn md)) (hNorm:TypingCertificates.DeepNormalizationIn(arities_env Σ kn md))
 (hComparison:DeclarativeComparisonInjectivity(arities_env Σ kn md))
 ds (translated:staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
 (valid_sort:sort->bool) (sorts:forall s,valid_sort s=true <-> wf_sort(arities_env Σ kn md) s)
 guard (guarded:direct_recursive_guard_spec (Σ:=arities_env Σ kn md) guard).
Theorem nested_bodies_preserves_direct_acceptance rawmd i bodies raws checked
 (instance:TemplateNestedPositivity.nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (selected:Alli (fun j body=>nth_error md.(ind_bodies) j=Some body) i bodies)
 (execution:direct_inductive_bodies ds (global_ext_levels(arities_env Σ kn md)) (arities_env Σ kn md)
   Σ.1.(retroknowledge) valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked) :
 nested_inductive_bodies ds (nested_positivity_environment_of Σ.1)
   (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
   valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some checked /\
 nested_typed_exhaustive_check_bodies (staged_completed_view ds)
   (nested_positivity_environment_of Σ.1) kn rawmd (map ind_realargs md.(ind_bodies)) i checked ↦ true.
Proof.
 induction selected as [i|i body bodies found selected ih] in raws,checked,execution |- *;
   destruct raws as [|raw raws]; cbn [map direct_inductive_bodies direct_prepared_inductive_bodies] in execution.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-. split; apply hasdef_ret.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [executed remaining]].
   apply nested_direct_bind_some_inv in remaining as [tail [executed_tail returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished.
   injection finished as <-.
   destruct(direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
     as [[valid declared consistent parameters indices sort wfparams wfindices]].
   destruct (nested_body_preserves_direct_acceptance Σ kn md wfAr hInj hNorm hComparison
     ds translated valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr)
     rawmd i body raw head instance bodycount valid declared consistent parameters indices sort
     wfparams wfindices executed) as [completed positive].
   destruct (ih raws tail executed_tail) as [completed_tail positive_tail].
   split.
   + cbn [map nested_inductive_bodies]. eapply direct_bind_some; [exact completed|].
     eapply direct_bind_some; [exact completed_tail|apply hasdef_ret].
   + cbn [nested_typed_exhaustive_check_bodies]. eapply hasdef_bind; eassumption.
Qed.
End Bodies.

Lemma direct_inductive_bodies_length ds levels constraints retro valid_sort guard kn signature i bodies raws checked :
 direct_inductive_bodies ds levels constraints retro valid_sort guard kn signature i bodies raws ↦ Some checked ->
 #|checked|=#|bodies|.
Proof.
 induction bodies as [|body bodies ih] in i,raws,checked |- *; destruct raws as [|raw raws];
   cbn[direct_inductive_bodies direct_prepared_inductive_bodies]; intro execution.
 - destruct execution as [domain result]. specialize (result domain). now injection result as <-.
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - destruct execution as [domain impossible]. discriminate(impossible domain).
 - apply nested_direct_bind_some_inv in execution as [head [first rest]].
   apply nested_direct_bind_some_inv in rest as [tail [executed returned]].
   destruct returned as [domain result]. specialize (result domain). injection result as <-.
   cbn. f_equal. exact(ih (S i) raws tail executed).
Qed.

(** Finishing the bodies preserves the staged signature. *)
Lemma nested_inductive_bodies_signatures ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws checked :
 nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws ↦ Some checked ->
 map completed_inductive_signature checked = bodies.
Proof.
 induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
   cbn [nested_inductive_bodies]; intro execution.
 - destruct execution as [domain result]. now specialize (result domain); injection result as <-.
 - destruct execution as [domain impossible]. discriminate (impossible domain).
 - destruct execution as [domain impossible]. discriminate (impossible domain).
 - apply nested_direct_bind_some_inv in execution as [out [head tail]].
   apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
   destruct returned as [domain result]. specialize (result domain). injection result as <-.
   cbn. rewrite (ih _ _ _ tail). f_equal.
   unfold nested_inductive_body in head.
   apply nested_direct_bind_some_inv in head as [datas [_ finished]].
   unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finished.
   destruct (_ && _ && _); destruct finished as [finish_domain finish_result]; specialize (finish_result finish_domain);
     [injection finish_result as <-; now destruct body|discriminate].
Qed.

Theorem nested_inductive_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (Σ:global_env_ext) {hretroW : RetroknowledgeWellformed Σ} decls
 (wfΣ:wf Σ) (translated:trans_global_decls Σ.1.(declarations)=Some decls)
 kn raw checked (own:raw.(Ast.Env.ind_universes)=Σ.2)
 (execution:direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some checked) :
 nested_inductive use_sprop guard template_nested_positivity_check (direct_raw_ext Σ decls) kn raw ↦ Some checked.
Proof.
 destruct resources as [injectivity normalization comparison guarded].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 pose proof(prefix:=staged_translation_completed _ _ translated).
 destruct(guarded Σ _ wfΣ prefix) as [guardPrefix].
 unfold direct_inductive,direct_raw_ext,direct_prefix in execution. cbn in execution.
 unfold direct_arities_worker, direct_prepared_arities_worker in execution. rw direct_arities_with_prepared_universes in execution. rw own in execution.
 apply nested_direct_bind_some_inv in execution as [signature [arities rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checkedBodies returned]].
 destruct returned as [domain finished]. specialize(finished domain).
 destruct(template_variance_okb(direct_finished_block signature bodies)) eqn:variance;
   cbn in finished; [injection finished as <-|discriminate finished].
 destruct(direct_arities_correct wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated
   (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
   (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
   (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
   as [result [computed accepted]].
 rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated) in arities.
 pose proof(direct_hasdef_unique _ _ _ computed arities) as same_result. subst result.
 destruct accepted as [[md [[wfAr erased] sameUniverses]]]. subst signature.
 pose proof(pending:=stage_arities_translation Σ decls kn md translated).
 destruct(injectivity _ wfAr) as [hInjAr],(normalization _ wfAr) as [hNormAr],
   (comparison _ wfAr) as [hComparisonAr],(guarded _ _ wfAr pending) as [guardPending].
 pose (completed := direct_finished_block (trans_mutual_signature md) bodies).
 assert (instance : nested_template_instance completed = abstract_ind_instance md) by reflexivity.
 assert (bodycount : #|completed.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|).
 { change (#|bodies| = #|md.(ind_bodies)|).
   pose proof (direct_inductive_bodies_length _ _ _ _ _ _ _ _ _ _ _ _ checkedBodies) as size.
   now rewrite length_map in size. }
 destruct (nested_bodies_preserves_direct_acceptance Σ kn md wfΣ wfAr sameUniverses
   hInjAr hNormAr hComparisonAr _ pending
   (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
   (direct_sortb_spec (arities_env Σ kn md)) _ guardPending completed 0 md.(ind_bodies)
   raw.(Ast.Env.ind_bodies) bodies instance bodycount
   (direct_all_bodies_selected md.(ind_bodies)) checkedBodies) as [checked_nested positive].
 assert (fresh : direct_freshb kn decls = true).
 { unfold direct_arities, direct_arities_with_universe_check in arities.
   destruct (direct_freshb kn decls); [reflexivity|].
   destruct arities as [fresh_domain impossible]. discriminate (impossible fresh_domain). }
 rewrite (nested_staged_completed_prefix _ _ _ fresh) in positive.
 pose proof (nested_inductive_bodies_signatures _ _ _ _ _ _ _ _ _ _ _ _ checked_nested) as signature.
 assert (counts : map (fun body => (completed.(Ast.Env.ind_npars) +
     template_assumptions body.(Ast.Env.ind_indices))%nat) completed.(Ast.Env.ind_bodies) =
     map ind_realargs md.(ind_bodies)).
 { rewrite <- (direct_arities_signature_counts Σ kn md (direct_arities_formation Σ kn md sameUniverses wfAr)).
   rewrite <- signature, map_map.
   apply map_ext. intros body.
   unfold direct_signature_realargs. cbn.
   rewrite direct_context_assumptions_trans.
   exact (f_equal (fun count => count + template_assumptions body.(Ast.Env.ind_indices))%nat
     (eq_sym (onNpars (direct_arities_formation Σ kn md sameUniverses wfAr)))). }
 unfold nested_inductive, direct_raw_ext, direct_prefix.
 cbv zeta. cbn.
 unfold direct_arities_worker, direct_prepared_arities_worker. rewrite direct_arities_with_prepared_universes own.
 rewrite (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
 eapply direct_bind_some; [exact arities|].
 rewrite nested_prepared_inductive_bodies_prepare.
 eapply direct_bind_some; [exact checked_nested|].
 cbv beta. rewrite variance.
 eapply hasdef_bind with (w := true); [|apply hasdef_ret].
 unfold template_nested_positivity_check, template_nested_typed_positive_block.
 rewrite counts. exact positive.
Qed.
