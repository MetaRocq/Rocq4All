(* Distributed under the terms of the MIT license. *)
(** Typing the actual output of mutual-record assembly. Arity judgments establish
    the staging environment before constructor judgments are used. Local context,
    result/index, positivity and universe/elimination obligations remain explicit;
    they are not inferred from the source block by this module. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICPositivityDefault PCUICComparisonPositivity PCUICContextSubst.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require Import NestedMutualAssembly NestedSharedParameters NestedGenericAssembly.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Record assembled_block_layout target md := {
 abl_parameters : md.(ind_npars) = context_assumptions md.(ind_params);
 abl_bodies : Alli (fun i body => Box (nested_assembly_body_metadata md.(ind_params) target (abstract_ind_instance md) i body)) 0 md.(ind_bodies);
 abl_projections : All (fun body => Box (body.(ind_projs) = [])) md.(ind_bodies);
 abl_variance : md.(ind_variance) = None
}.
Lemma nested_assembly_layout_checked target finite universes params candidates output :
 nested_assemble_mutual target finite universes params candidates = Some output ->
 assembled_block_layout target output.
Proof.
 intro built. destruct (nested_assemble_mutual_metadata _ _ _ _ _ _ built)
   as [[finiteness [univs [parameters count]]] bodies].
 constructor.
 - now rw parameters count.
 - rw parameters. clear built. induction bodies as [n|n family body families rest property cert IH].
   + exact (@Alli_nil _ _ _).
   + refine (@Alli_cons _ _ _ _ _ _ _); [exact (box (proj2 (proj2 (proj2 property))))|exact IH].
 - eapply All2i_All_right; [exact bodies|]. intros i family body [_ [_ [same _]]]. apply box; now rw same.
 - unfold nested_assemble_mutual in built. destruct (nested_assemble_families _ _ _ _ _); inversion built; reflexivity.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Record assembled_arity_input (Σ : global_env_ext) md body := {
 aai_context : wf_local Σ (md.(ind_params) ,,, body.(ind_indices));
 aai_sort : wf_sort Σ body.(ind_sort);
 aai_relevance : isSortRel body.(ind_sort) body.(ind_relevance)
}.
Lemma assembled_arity_typed (Σ : global_env_ext) (wfΣ : wf Σ) target md i body :
 nested_assembly_body_metadata md.(ind_params) target (abstract_ind_instance md) i body ->
 assembled_arity_input Σ md body ->
 typing Σ [] body.(ind_type) (tSort body.(ind_type_sort)).
Proof.
 intros [arity [sorts _]] [context_ok sort_ok relevance]. rw arity sorts.
 exact (type_ind_arity wfΣ context_ok sort_ok).
Qed.
Lemma assembled_arities_checked (Σ : global_env_ext) (wfΣ : wf Σ) target md :
 assembled_block_layout target md -> wf_local Σ md.(ind_params) ->
 All (assembled_arity_input Σ md) md.(ind_bodies) ->
 on_inductive (lift_typing typing) Σ target (arities_decl md).
Proof.
 intros [parameters bodies projections variance] params_typed arities.
 constructor; cbn.
 - clear projections. induction bodies in arities |- *; cbn.
   + constructor.
   + inversion arities; subst. constructor; [|now apply IHbodies].
     destruct (unbox p) as [arity [sorts _]]. destruct X as [context_ok sort_ok relevance].
     refine {| ind_cunivs := [] |}; cbn.
     * exact arity.
     * exact sorts.
     * rw arity. exact (arity_on_type_rel wfΣ context_ok sort_ok).
     * constructor.
     * exact tt.
     * apply check_ind_sorts_none.
     * exact relevance.
 - exact params_typed.
 - symmetry. exact parameters.
 - destruct md; cbn in *; subst; reflexivity.
Qed.

Record assembled_constructor_input (Σ : global_env_ext) target md i body cd := {
 aci_context : wf_local (arities_env Σ target md) (md.(ind_params) ,,, cd.(cstr_args));
 aci_result : typing (arities_env Σ target md) (md.(ind_params) ,,, cd.(cstr_args))
   (cstr_concl target md i cd) (tSort body.(ind_sort));
 aci_indices : ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target md) Γ (TermTyp t T))
   (md.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
   (List.rev (lift_context #|cd.(cstr_args)| 0 body.(ind_indices)));
 aci_positive : positive_cstr Σ target md i [] cd.(cstr_type)
}.
Lemma assembled_constructor_typed (Σ : global_env_ext) target md i body cd
 (wfstage : wf (arities_env Σ target md)) :
 cd.(cstr_type) = nested_assembly_constructor_type md.(ind_params) target
   (abstract_ind_instance md) i body.(ind_sort) cd ->
 assembled_constructor_input Σ target md i body cd ->
 typing (arities_env Σ target md) [] cd.(cstr_type)
   (tSort (it_sort_of_prod md.(ind_params) (it_sort_of_prod cd.(cstr_args) body.(ind_sort)))).
Proof.
 intros shape [context_ok result indices positivity]. rw shape.
 unfold nested_assembly_constructor_type.
 assert (full : wf_local (arities_env Σ target md) ([] ,,, md.(ind_params) ,,, cd.(cstr_args))).
 { now rw app_context_nil_l. }
 eapply (type_it_mkProd_or_LetIn wfstage md.(ind_params)); [exact (All_local_env_app_inv full).1|].
 eapply (type_it_mkProd_or_LetIn wfstage cd.(cstr_args)); [exact full|].
 now rw app_context_nil_l.
Qed.
Lemma assembled_constructor_checked (Σ : global_env_ext) target md i body cd
 (wfstage : wf (arities_env Σ target md)) :
 cd.(cstr_arity) = context_assumptions cd.(cstr_args) ->
 cd.(cstr_type) = nested_assembly_constructor_type md.(ind_params) target
   (abstract_ind_instance md) i body.(ind_sort) cd ->
 isSortRel body.(ind_sort) body.(ind_relevance) ->
 assembled_constructor_input Σ target md i body cd ->
 on_constructor (lift_typing typing) Σ target md i body body.(ind_indices) cd (assumption_sorts cd.(cstr_args)).
Proof.
 intros count shape relevance input. constructor.
 - symmetry; exact count.
 - exact shape.
 - split; [exact tt|]. exists (it_sort_of_prod md.(ind_params) (it_sort_of_prod cd.(cstr_args) body.(ind_sort))).
   split; [eapply assembled_constructor_typed; eassumption|].
   apply box. split; [exact I|]. now rw !relevance_it_sort_of_prod.
 - apply sorts_local_ctx_of_wf_local. exact (aci_context _ _ _ _ _ _ input).
 - exact (aci_indices _ _ _ _ _ _ input).
 - apply positive_constructor_is_comparison_nested. exact (aci_positive _ _ _ _ _ _ input).
 - exact I.
Qed.

Record assembled_body_input (Σ : global_env_ext) target md i body := {
 abi_arity : assembled_arity_input Σ md body;
 abi_constructors : All (assembled_constructor_input Σ target md i body) body.(ind_ctors);
 abi_sorts : check_ind_sorts Σ body.(ind_kelim) body.(ind_ctors)
   (map (fun cd => assumption_sorts cd.(cstr_args)) body.(ind_ctors)) md.(ind_finite) body.(ind_sort)
}.
Lemma assembled_body_checked (Σ : global_env_ext) (wfΣ : wf Σ) target md i body
 (wfstage : wf (arities_env Σ target md)) :
 nested_assembly_body_metadata md.(ind_params) target (abstract_ind_instance md) i body ->
 body.(ind_projs) = [] -> assembled_body_input Σ target md i body ->
 on_ind_body (lift_typing typing) Σ target md i body.
Proof.
 intros [arity [sorts [_ metadata]]] projections [arity_input constructors sorts_ok].
 destruct arity_input as [context_ok sort_ok relevance].
 refine {| ind_cunivs := map (fun cd => assumption_sorts cd.(cstr_args)) body.(ind_ctors) |}.
 - exact arity.
 - exact sorts.
 - rw arity. exact (arity_on_type_rel wfΣ context_ok sort_ok).
 - unfold on_constructors. clear sorts_ok.
   induction constructors as [|cd cds checked rest IH] in metadata |- *; [constructor|].
   constructor.
   + destruct (Forall_inv metadata) as [count [shape _]]. eapply assembled_constructor_checked; eassumption.
   + apply IH. exact (Forall_inv_tail metadata).
 - now rw projections.
 - exact sorts_ok.
 - exact relevance.
Qed.
Theorem assembled_arities_environment base target md :
 wf base -> fresh_global target base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 assembled_block_layout target md -> wf_local (base,md.(ind_universes)) md.(ind_params) ->
 All (assembled_arity_input (base,md.(ind_universes)) md) md.(ind_bodies) ->
 wf (arities_env (base,md.(ind_universes)) target md).
Proof.
 intros wfbase fresh valid layout parameters arities.
 pose proof (assembled_arities_checked (base,md.(ind_universes)) wfbase target md layout parameters arities) as checked.
 destruct base as [univs rest retro]. destruct wfbase as [wu wd].
 split; [exact wu|]. constructor; [exact wd|]. constructor; [exact fresh|exact valid|exact checked].
Qed.
Theorem assembled_block_checked base target md :
 wf base -> fresh_global target base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 assembled_block_layout target md -> wf_local (base,md.(ind_universes)) md.(ind_params) ->
 Alli (assembled_body_input (base,md.(ind_universes)) target md) 0 md.(ind_bodies) ->
 on_inductive (lift_typing typing) (base,md.(ind_universes)) target md.
Proof.
 intros wfbase fresh valid layout parameters inputs.
 assert (arities : All (assembled_arity_input (base,md.(ind_universes)) md) md.(ind_bodies)).
 { clear layout. induction inputs; [constructor|constructor; [exact (abi_arity _ _ _ _ _ p)|exact IHinputs]]. }
 pose proof (assembled_arities_environment _ _ _ wfbase fresh valid layout parameters arities) as wfstage.
 destruct layout as [count metadata projections variance].
 constructor.
 - apply forall_nth_error_Alli. intros i body lookup.
   eapply assembled_body_checked; [exact wfbase|exact wfstage| | |].
   + exact (unbox (Alli_nth_error _ _ _ _ _ _ metadata lookup)).
   + exact (unbox (All_nth_error _ _ _ _ _ projections lookup)).
   + exact (Alli_nth_error _ _ _ _ _ _ inputs lookup).
 - exact parameters.
 - symmetry; exact count.
 - destruct md; cbn in *; subst; reflexivity.
Qed.
Theorem assembled_environment_checked base target md :
 wf base -> fresh_global target base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 assembled_block_layout target md -> wf_local (base,md.(ind_universes)) md.(ind_params) ->
 Alli (assembled_body_input (base,md.(ind_universes)) target md) 0 md.(ind_bodies) ->
 wf (mk_global_env base.(universes) ((target,InductiveDecl md)::base.(declarations)) base.(retroknowledge)).
Proof.
 intros wfbase fresh valid layout parameters inputs.
 pose proof (assembled_block_checked _ _ _ wfbase fresh valid layout parameters inputs) as checked.
 destruct base as [univs rest retro]. destruct wfbase as [wu wd]. split; [exact wu|]. constructor; [exact wd|].
 constructor; [exact fresh|exact valid|exact checked].
Qed.
Lemma generic_assembled_layout Σ owner target source u protected candidate output :
 generic_assemble_candidate Σ owner target source u protected candidate = Some output ->
 assembled_block_layout target output.
Proof.
 unfold generic_assemble_candidate. destruct (generic_assembly_candidates _ _ _ _ _ _ _) eqn:candidates; [|discriminate].
 apply nested_assembly_layout_checked.
Qed.
Theorem generic_assembled_block_checked Σ owner target source u protected candidate output base :
 generic_assemble_candidate Σ owner target source u protected candidate = Some output ->
 wf base -> fresh_global target base.(declarations) -> on_udecl base.(universes) output.(ind_universes) ->
 wf_local (base,output.(ind_universes)) output.(ind_params) ->
 Alli (assembled_body_input (base,output.(ind_universes)) target output) 0 output.(ind_bodies) ->
 on_inductive (lift_typing typing) (base,output.(ind_universes)) target output.
Proof.
 intros built wfbase fresh valid parameters inputs. eapply assembled_block_checked; try eassumption.
 eapply generic_assembled_layout; exact built.
Qed.
Theorem generic_assembled_environment_checked Σ owner target source u protected candidate output base :
 generic_assemble_candidate Σ owner target source u protected candidate = Some output ->
 wf base -> fresh_global target base.(declarations) -> on_udecl base.(universes) output.(ind_universes) ->
 wf_local (base,output.(ind_universes)) output.(ind_params) ->
 Alli (assembled_body_input (base,output.(ind_universes)) target output) 0 output.(ind_bodies) ->
 wf (mk_global_env base.(universes) ((target,InductiveDecl output)::base.(declarations)) base.(retroknowledge)).
Proof.
 intros built wfbase fresh valid parameters inputs. eapply assembled_environment_checked; try eassumption.
 eapply generic_assembled_layout; exact built.
Qed.
End Typing.
