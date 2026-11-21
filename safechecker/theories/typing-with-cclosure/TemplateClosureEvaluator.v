(* Distributed under the terms of the MIT license. *)
(** A recursively scheduled closure evaluator.  The finite closure pass hands
    residual syntax to the reference action, not to a second opaque fixed point.
    Existing certified proposals retain priority at every recursive request. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateCertifiedStrategy TemplateClosureSyntax
 TemplateClosureMachine TemplateClosureStack TemplateClosureShortcut TemplateClosureKernel TemplateClosureEquivalence
 TemplateClosureBounds TemplateClosureKernelBounds TemplateClosureConversion.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Lia ssreflect.
Module TemplateClosureEvaluator.
Import TemplateClosure TemplateClosureBounds.
Section Evaluator.
Context (declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (proposal:forall q,partial(option(template_split_response q)))
 (selected:template_split_request->bool)(budget:nat)(stop:closure->bool).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
(* Preserve existing proposals' priority; conversion is only a fallback. *)
Definition fallback q :=
 match TemplateClosureConversion.attempt declarations stop budget q with
 |Some result=>o_ret result|None=>reference q end.
Definition handoff q := if selected q then
 o_grd(defined(proposal q))(fun witness=>match value(proposal q)witness with
 |Some result=>o_ret result|None=>fallback q end)else fallback q.
Definition core q : orec template_split_request template_split_response(template_split_response q) :=
 match q as q return orec template_split_request template_split_response(template_split_response q) with
 |split_local(request_whnf context t)=>
   match TemplateClosureEquivalence.resume_until declarations context stop budget(raw t) with
   |TemplateClosureEquivalence.finished value=>o_ret(Some value)
   |TemplateClosureEquivalence.remaining c=>handoff(TemplateClosureMachine.query context c)
   end
 |q=>handoff q
 end.
Definition step := core.
Definition run q := computational_pfix step q.
Context
 (sound:forall q result,proposal q ↦ Some result -> graph reference q result)
 (total:forall q,defined(proposal q)).
Lemma handoff_sound q result : orec_returns reference(handoff q)result -> graph reference q result.
Proof.
 intro execution;apply orec_returns_graph in execution.
 assert (fallback_sound : orec_graph reference(fallback q)result -> graph reference q result).
 { unfold fallback;destruct(TemplateClosureConversion.attempt declarations stop budget q)as[answer|]eqn:computed.
   - intro traced;apply shortcut_graph_view in traced;subst result.
     now apply(TemplateClosureConversion.attempt_sound _ _ _ _ _ _ computed).
   - exact(fun traced=>traced). }
 unfold handoff in execution;destruct(selected q);[|now apply fallback_sound].
 apply shortcut_graph_view in execution;destruct execution as[witness execution].
 destruct(value(proposal q)witness)as[answer|]eqn:computed;[|now apply fallback_sound].
 apply shortcut_graph_view in execution;subst result;apply sound.
 split;[exact witness|];intro other;rewrite(isprop(defined(proposal q))other witness);exact computed.
Qed.
Lemma core_sound q result : orec_returns reference(core q)result -> graph reference q result.
Proof.
 destruct q as[request| |];try(apply handoff_sound).
 destruct request as[context t| | | |];try(apply handoff_sound).
 cbn[core]. destruct(TemplateClosureEquivalence.resume_until declarations context stop budget(raw t))as[value|next]eqn:stopped.
 - intro execution;apply orec_returns_ret_inv in execution;subst result.
   exact(@TemplateClosureKernel.evaluate_reference declarations universes context budget(raw t)value
    (TemplateClosureEquivalence.until_finished declarations context stop budget(raw t)value stopped)).
 - intro execution. apply(proj2(TemplateClosureEquivalence.until_remaining
    declarations universes context stop budget(raw t)next stopped result)).
   now apply handoff_sound.
Qed.
Lemma step_sound q result : orec_graph reference(step q)result -> graph reference q result.
Proof. intro execution;apply core_sound;now apply orec_graph_returns. Qed.
Theorem graph_sound q result : graph step q result -> graph reference q result.
Proof.
 intro execution.
 assert(replay:forall a(operation:orec template_split_request template_split_response(template_split_response a))answer,
  orec_graph step operation answer -> orec_graph reference operation answer).
 { intros a operation answer traced;induction traced.
   - constructor.
   - econstructor;exact IHtraced.
   - econstructor;[now apply step_sound|exact IHtraced2]. }
 apply step_sound. now apply replay.
Qed.
Lemma handoff_complete q result limit
 (calls:forall a value n,n<limit -> bounded reference n(reference a)value -> graph step a value) :
 bounded reference limit(reference q)result -> orec_returns step(handoff q)result.
Proof.
 intro execution.
 assert(replay:orec_returns step(fallback q)result).
 { unfold fallback;destruct(TemplateClosureConversion.attempt declarations stop budget q)as[answer|]eqn:computed.
   - pose proof(TemplateClosureConversion.attempt_sound declarations universes stop budget q answer computed)as known.
     pose proof(orec_returns_graph reference _ _ _ (bounded_returns execution))as original.
     pose proof(graph_functional _ _ _ _ original known)as same;subst answer;constructor.
   - eapply (@bounded_replay template_split_request template_split_response reference step limit calls _ limit _ result);[exact execution|lia]. }
 unfold handoff;destruct(selected q).
 - apply returns_guard with(h:=total q).
   destruct(value(proposal q)(total q))as[answer|]eqn:computed.
   + assert(known:graph reference q answer).
     { apply sound;split;[apply total|]. intro h.
       now rewrite(isprop(defined(proposal q))h(total q)). }
     pose proof(orec_returns_graph reference _ _ _ (bounded_returns execution))as original.
     pose proof(graph_functional _ _ _ _ original known)as same;subst answer;constructor.
   + exact replay.
 - exact replay.
Qed.
Lemma core_complete q result limit
 (calls:forall a value n,n<limit -> bounded reference n(reference a)value -> graph step a value) :
 bounded reference limit(reference q)result -> orec_returns step(core q)result.
Proof.
 destruct q as[request| |];try(intro execution;eapply handoff_complete;[exact calls|exact execution]).
 destruct request as[context t| | | |];try(intro execution;eapply handoff_complete;[exact calls|exact execution]).
 intro execution;cbn[core].
 destruct(TemplateClosureEquivalence.resume_until declarations context stop budget(raw t))as[value|next]eqn:stopped.
 - assert(known:graph reference(split_local(request_whnf context t))(Some value)).
   { exact(@TemplateClosureKernel.evaluate_reference declarations universes context budget(raw t)value
      (TemplateClosureEquivalence.until_finished declarations context stop budget(raw t)value stopped)). }
   pose proof(orec_returns_graph reference _ _ _ (bounded_returns execution))as original.
   pose proof(graph_functional _ _ _ _ original known)as same;subst result;constructor.
 - apply (@handoff_complete (TemplateClosureMachine.query context next) result limit calls).
   exact(TemplateClosureKernelBounds.until_bound declarations universes context stop budget(raw t)next stopped limit result execution).
Qed.
Theorem graph_complete q result : graph reference q result -> graph step q result.
Proof.
 intro execution;apply graph_bounded in execution as[n execution].
 revert q result execution. induction n using lt_wf_ind;intros q result execution.
 apply orec_returns_graph;eapply core_complete;[|exact execution].
 intros a value smaller less first. exact(H smaller less a value first).
Qed.
Theorem run_reference q result : run q ↦ result <-> template_split_run declarations universes q ↦ result.
Proof.
 unfold run,template_split_run. rewrite <-!computational_pfix_graph_iff.
 split;[apply graph_sound|apply graph_complete].
Qed.
(** Complete evaluation also accepts suspended syntax and explicit stacks. *)
Definition run_closure context c : partial(option term) :=
 match TemplateClosureEquivalence.resume_until declarations context stop budget c with
 |TemplateClosureEquivalence.finished value=>p_ret(Some value)
 |TemplateClosureEquivalence.remaining next=>run(TemplateClosureMachine.query context next)
 end.
Theorem run_closure_reference context c result : run_closure context c ↦ result <->
 template_split_run declarations universes(TemplateClosureMachine.query context c) ↦ result.
Proof.
 unfold run_closure.
 destruct(TemplateClosureEquivalence.resume_until declarations context stop budget c)as[value|next]eqn:stopped.
 - pose proof(@TemplateClosureKernel.evaluate_reference declarations universes context budget c value
    (TemplateClosureEquivalence.until_finished declarations context stop budget c value stopped))as known.
   split.
   + intro returned;apply TemplateClosureShortcut.return_observe in returned;subst result.
     now apply(proj1(computational_pfix_graph_iff _ _ _)).
   + intro observed. apply(proj2(computational_pfix_graph_iff _ _ _))in observed.
     pose proof(graph_functional _ _ _ _ observed known)as same;subst result;apply hasdef_ret.
 - rewrite (@run_reference (TemplateClosureMachine.query context next) result). unfold template_split_run. rewrite <-!computational_pfix_graph_iff.
   symmetry. exact(TemplateClosureEquivalence.until_remaining declarations universes context stop budget c next stopped result).
Qed.
Definition run_state context state := run_closure context
 (TemplateClosureStack.plug state.(TemplateClosureStack.focus)state.(TemplateClosureStack.pending)).
Theorem run_state_reference context state result : run_state context state ↦ result <->
 template_split_run declarations universes
 (split_local(request_whnf context(TemplateClosureStack.state_readback state))) ↦ result.
Proof. unfold run_state;rewrite run_closure_reference.
 unfold TemplateClosureMachine.query,TemplateClosureStack.state_readback.
 now rewrite TemplateClosureStack.plug_exact. Qed.
Theorem run_state_ready context state :
 defined(template_split_run declarations universes
 (split_local(request_whnf context(TemplateClosureStack.state_readback state)))) ->
 defined(run_state context state).
Proof.
 intro witness. assert(observed:template_split_run declarations universes
 (split_local(request_whnf context(TemplateClosureStack.state_readback state))) ↦ value _ witness)
 by(split;[exact witness|intro other;apply unique_value]).
 apply(proj2(run_state_reference context state _))in observed. exact(proj1 observed).
Qed.
Definition driver selected_terms : template_split_driver declarations universes :=
 let prior:=template_shortcut_driver declarations universes (template_completed_backend declarations universes)proposal selected selected_terms in
 {|template_backend_completed:=true;
   template_backend_prefer_split:=false;
   template_backend_execute_selected:=selected;
   template_backend_conversion_probe:=@template_backend_conversion_probe declarations universes prior;
   template_split_body:=reference;
   template_split_execute:=run|}.
(** Both execution choices satisfy the same complete reference relation.
    The native CLI may opt in without changing selectors or conversion probes. *)
Definition driver_mode enabled selected_terms : template_split_driver declarations universes :=
 let prior:=template_shortcut_driver declarations universes (template_completed_backend declarations universes)proposal selected selected_terms in
 {|template_backend_completed:=true;template_backend_prefer_split:=false;
   template_backend_execute_selected:=selected;
   template_backend_conversion_probe:=@template_backend_conversion_probe declarations universes prior;
   template_split_body:=reference;
   template_split_execute:=if enabled then run else @template_split_execute declarations universes prior|}.
Definition backend_mode (enabled:bool)(selected_terms:term->term->bool):template_split_backend declarations universes.
Proof.
 pose(prior:=template_shortcut_backend declarations universes (template_completed_backend declarations universes)
   proposal selected selected_terms sound total).
 refine{|template_backend_driver:=driver_mode enabled selected_terms|}.
 - intros;reflexivity.
 - intros q witness;destruct enabled.
   + apply(proj2(computational_pfix_graph_iff _ _ _)).
     apply(proj1(run_reference q(value(run q)witness))).
     split;[exact witness|intro other;apply unique_value].
   + exact(@template_split_execute_graph declarations universes prior q witness).
 - intros q result execution;destruct enabled.
   + apply(proj2(run_reference q result));now apply(proj1(computational_pfix_graph_iff _ _ _)).
   + exact(@template_split_graph_execute declarations universes prior q result execution).
Defined.
Definition backend (selected_terms:term->term->bool) : template_split_backend declarations universes.
Proof.
 refine {|template_backend_driver:=driver selected_terms|}.
 - intros;reflexivity.
 - intros q witness. apply(proj2(computational_pfix_graph_iff _ _ _)).
   apply(proj1(run_reference q(value(run q)witness))).
   split;[exact witness|]. intro other;apply unique_value.
 - intros q result execution. apply(proj2(run_reference q result)).
   now apply(proj1(computational_pfix_graph_iff _ _ _)).
Defined.
End Evaluator.
End TemplateClosureEvaluator.
