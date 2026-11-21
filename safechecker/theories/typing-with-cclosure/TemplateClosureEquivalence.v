(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine
 TemplateClosureProjection TemplateClosureKernel TemplateClosureShortcut.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations.
Module TemplateClosureEquivalence.
Import TemplateClosure.
Section Reference.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) (context : Ast.Env.context).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
Local Abbreviation query := (TemplateClosureMachine.query context).
Lemma graph_unfold q result : graph reference q result <-> orec_returns reference (reference q) result.
Proof. split; [apply orec_graph_returns|apply orec_returns_graph]. Qed.
Lemma tail_call c (result:option term) :
 orec_returns reference (o_rec (query c) o_ret) result <-> graph reference (query c) result.
Proof.
 split.
 - intro execution. apply orec_returns_call_inv in execution as [value [first last]].
   apply orec_returns_ret_inv in last. now subst value.
 - intro execution. econstructor; [exact execution|constructor].
Qed.
Lemma known_call {C} q (value:template_split_response q)
 (next:template_split_response q -> orec template_split_request template_split_response C) result :
 graph reference q value ->
 (orec_returns reference (o_rec q next) result <-> orec_returns reference (next value) result).
Proof.
 intro known. split.
 - intro execution. apply orec_returns_call_inv in execution as [answer [first last]].
   pose proof (graph_functional _ _ _ _ first known) as same. now subst answer.
 - intro execution. econstructor; eassumption.
Qed.
Lemma cast_equivalent value kind ty (result:option term) :
 graph reference (split_local(request_whnf context(tCast value kind ty))) result <->
 graph reference (query(raw value)) result.
Proof.
 rewrite graph_unfold. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf]. exact (tail_call (raw value) result).
Qed.
Lemma let_equivalent name value ty body (result:option term) :
 graph reference (split_local(request_whnf context(tLetIn name value ty body))) result <->
 graph reference (query(raw(Ast.subst [value] 0 body))) result.
Proof.
 rewrite graph_unfold. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf]. rewrite shared_subst_exact.
 exact (tail_call (raw(Ast.subst [value] 0 body)) result).
Qed.
Lemma beta_equivalent name ty body arg rest (result:option term) :
 graph reference (split_local(request_whnf context(tApp(tLambda name ty body)(arg::rest)))) result <->
 graph reference (query(raw(Ast.mkApps(Ast.subst [arg] 0 body)rest))) result.
Proof.
 rewrite graph_unfold. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind].
 rewrite (known_call (split_local(request_whnf context(tLambda name ty body)))
  (Some(tLambda name ty body)) _ result ltac:(unfold graph;constructor)).
 cbn [AstUtils.decompose_app TemplatePartial.p_application_step
 template_split_import TemplatePartial.call_whnf app shared_subst0].
 rewrite shared_subst_exact. exact (tail_call (raw(Ast.mkApps(Ast.subst [arg] 0 body)rest)) result).
Qed.
Lemma machine_advance_equivalent c next (result:option term) :
 TemplateClosureMachine.advance c = Some next ->
 (graph reference(query c)result <-> graph reference(query next)result).
Proof.
 unfold TemplateClosureMachine.advance. pose proof(expose_exact c)as same.
 destruct(expose c);cbn in same;try discriminate;intro moved.
 - injection moved as <-. unfold query,TemplateClosureMachine.query in *. rewrite <-same.
   cbn [head_readback readback]. rewrite beta_exact. apply let_equivalent.
 - injection moved as <-. unfold query,TemplateClosureMachine.query in *. rewrite <-same.
   cbn [head_readback]. apply cast_equivalent.
 - destruct arguments as [|arg rest];[discriminate|].
   pose proof(expose_exact function)as fn. destruct(expose function);try discriminate.
   injection moved as <-. unfold query,TemplateClosureMachine.query in *. rewrite <-same,<-fn.
   destruct flatten;cbn [head_readback Ast.mkApps readback map];rewrite beta_exact;apply beta_equivalent.
 - injection moved as <-. unfold query,TemplateClosureMachine.query in *. now rewrite <-same.
Qed.

Lemma projection_equivalent p value head field (result:option term) :
 TemplateClosureProjection.constructor_view value = Some head ->
 eqb head.(TemplateClosureProjection.family) p.(proj_ind) = true ->
 nth_error head.(TemplateClosureProjection.fields)(p.(proj_npars)+p.(proj_arg)) = Some field ->
 (graph reference(split_local(request_whnf context(tProj p(readback value))))result <->
 graph reference(query field)result).
Proof.
 intros viewed matches selected. rewrite graph_unfold.
 cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
  TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind template_split_import].
 rewrite (known_call (query value)
  (Some(Ast.mkApps(tConstruct head.(TemplateClosureProjection.family)
    head.(TemplateClosureProjection.ordinal)head.(TemplateClosureProjection.instance))
    (map readback head.(TemplateClosureProjection.fields)))) _ result
  (TemplateClosureProjection.constructor_view_reference declarations universes context value head viewed)).
 cbn. unfold TemplatePartial.p_projection_step.
 rewrite (AstUtils.decompose_app_mkApps
  (tConstruct head.(TemplateClosureProjection.family)head.(TemplateClosureProjection.ordinal)head.(TemplateClosureProjection.instance))
  (map readback head.(TemplateClosureProjection.fields)) eq_refl).
 rewrite matches nth_error_map selected.
 cbn [template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind
 TemplatePartial.lift_option orec_bind option_map]. exact (tail_call field result).
Qed.
Lemma select_equivalent c field (result:option term) :
 TemplateClosureProjection.select c = Some field ->
 (graph reference(query c)result <-> graph reference(query field)result).
Proof.
 unfold TemplateClosureProjection.select. pose proof(expose_exact c)as same.
 destruct(expose c);try discriminate.
 destruct(TemplateClosureProjection.constructor_view value)as[head|]eqn:viewed;[|discriminate].
 destruct(eqb head.(TemplateClosureProjection.family)projection.(proj_ind))eqn:matches;[|discriminate].
 intro selected. unfold query,TemplateClosureMachine.query. rewrite <-same. cbn[head_readback].
 eapply projection_equivalent;eassumption.
Qed.
Lemma atomic_equivalent c next (result:option term) :
 TemplateClosureKernel.atomic declarations context c = Some next ->
 (graph reference(query c)result <-> graph reference(query next)result).
Proof.
 unfold TemplateClosureKernel.atomic.
 destruct(TemplateClosureProjection.select c)as[field|]eqn:selected.
 - intro moved;injection moved as <-. now apply select_equivalent.
 - destruct(TemplateClosureMachine.advance c)as[value|]eqn:advanced.
   + intro moved;injection moved as <-. now apply machine_advance_equivalent.
   + destruct(TemplateClosureKernel.normalize_application c)as[value|]eqn:normalized.
     * intro moved;injection moved as <-. unfold query,TemplateClosureMachine.query.
       now rewrite (TemplateClosureKernel.normalize_application_exact _ _ normalized).
     * pose proof(expose_exact c)as same. destruct(expose c);try discriminate.
       -- destruct(nth_error context index)as[d|]eqn:found;[|discriminate].
          destruct d.(TemplateBasicAst.decl_body)as[body|]eqn:defined;[|discriminate].
          intro moved;injection moved as <-. unfold query,TemplateClosureMachine.query. rewrite <-same.
          cbn [head_readback]. rewrite graph_unfold.
          cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
          rewrite found defined. cbn [template_split_import TemplatePartial.call_whnf].
          rewrite shared_lift_exact. exact (tail_call (shifted (S index) 0 (raw body)) result).
       -- destruct value;try discriminate.
          ++ match goal with |-context[template_lookup declarations ?key]=>
             destruct(template_lookup declarations key)as[[d|d]|]eqn:found end;try discriminate.
             destruct d.(Ast.Env.cst_body)as[body|]eqn:defined;[|discriminate].
             intro moved;injection moved as <-. unfold query,TemplateClosureMachine.query. rewrite <-same.
             cbn[head_readback]. rewrite graph_unfold.
             cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
             rewrite found. cbn[TemplatePartial.lift_option TemplatePartial.action_bind orec_bind].
             rewrite defined. cbn[template_split_import TemplatePartial.call_whnf].
             exact (tail_call (raw(shared_instance u body)) result).
          ++ intro moved;injection moved as <-. unfold query,TemplateClosureMachine.query. rewrite <-same.
             cbn[head_readback]. rewrite graph_unfold.
             cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
               template_split_import TemplatePartial.call_whnf].
             exact (tail_call (raw(Ast.native_nat_constructor ind value)) result).
Qed.

Lemma application_equivalent f next args (result:option term) :
 (forall value,graph reference(query f)value <-> graph reference(query next)value) ->
 (graph reference(split_local(request_whnf context(tApp(readback f)(map readback args))))result <->
 graph reference(split_local(request_whnf context(tApp(readback next)(map readback args))))result).
Proof.
 intro same;split;intro execution.
 - eapply (@TemplateClosureKernel.under_application declarations universes context next f args result).
   + intros value first. now apply (proj1(same value)).
   + exact execution.
 - eapply (@TemplateClosureKernel.under_application declarations universes context f next args result).
   + intros value first. now apply (proj2(same value)).
   + exact execution.
Qed.
Lemma projection_context_equivalent p c next (result:option term) :
 (forall value,graph reference(query c)value <-> graph reference(query next)value) ->
 (graph reference(split_local(request_whnf context(tProj p(readback c))))result <->
 graph reference(split_local(request_whnf context(tProj p(readback next))))result).
Proof.
 intro same;split;intro execution.
 - eapply (@TemplateClosureKernel.under_projection declarations universes context p next c result).
   + intros value first. now apply (proj1(same value)).
   + exact execution.
 - eapply (@TemplateClosureKernel.under_projection declarations universes context p c next result).
   + intros value first. now apply (proj2(same value)).
   + exact execution.
Qed.
Theorem advance_equivalent depth c next :
 TemplateClosureKernel.advance declarations context depth c = Some next ->
 forall result, graph reference(query c)result <-> graph reference(query next)result.
Proof.
 induction depth as[|depth IH]in c,next|-*;cbn[TemplateClosureKernel.advance];
 destruct(TemplateClosureKernel.atomic declarations context c)as[value|]eqn:advanced.
 all:try(intro moved;injection moved as <-;intro result;now apply atomic_equivalent).
 - discriminate.
 - pose proof(expose_exact c)as same. destruct(expose c);try discriminate.
   + destruct flatten;[discriminate|].
     destruct(TemplateClosureKernel.advance declarations context depth function)as[value|]eqn:computed;[|discriminate].
     intro moved;injection moved as <-;intro result. unfold query,TemplateClosureMachine.query. rewrite <-same.
     cbn[head_readback readback]. apply application_equivalent. now apply IH.
   + destruct(TemplateClosureKernel.advance declarations context depth value)as[next_field|]eqn:computed;[|discriminate].
     intro moved;injection moved as <-;intro result. unfold query,TemplateClosureMachine.query. rewrite <-same.
     cbn[head_readback readback]. apply projection_context_equivalent. now apply IH.
Qed.
Inductive outcome := finished (value:term) | remaining (c:closure).
Fixpoint resume budget c :=
 match TemplateClosureKernel.terminal declarations context c with
 |Some value=>finished value
 |None=>match budget with
   |0=>remaining c
   |S budget=>match TemplateClosureKernel.advance declarations context budget c with
     |Some next=>resume budget next|None=>remaining c end
   end
 end.
Definition continue_with (execute:forall q,partial(template_split_response q)) budget c : partial(option term) :=
 match resume budget c with
 |finished value=>p_ret(Some value)
 |remaining next=>execute(query next)
 end.
Theorem continue_reference (execute:forall q,partial(template_split_response q))
 (agreement:forall c result,execute(query c) ↦ result <-> graph reference(query c)result) budget c result :
 continue_with execute budget c ↦ result <-> graph reference(query c)result.
Proof.
 induction budget as[|budget IH]in c|-*;unfold continue_with;cbn[resume];
 destruct(TemplateClosureKernel.terminal declarations context c)as[value|]eqn:done.
 all:try(split;[intro returned;apply TemplateClosureShortcut.return_observe in returned;
   subst result;now apply TemplateClosureKernel.terminal_reference|intro observed;
   pose proof(TemplateClosureKernel.terminal_reference declarations universes context c value done)as known;
   pose proof(graph_functional _ _ _ _ observed known)as same;subst result;apply hasdef_ret]).
 - apply agreement.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[next|]eqn:moved.
   + change(continue_with execute budget next ↦ result <-> graph reference(query c)result).
     rewrite IH. symmetry. exact (advance_equivalent budget c next moved result).
   + apply agreement.
Qed.

Lemma finished_evaluate budget c value : resume budget c = finished value ->
 TemplateClosureKernel.evaluate declarations context budget c = Some value.
Proof.
 induction budget as[|budget IH]in c|-*;cbn[resume TemplateClosureKernel.evaluate];
 destruct(TemplateClosureKernel.terminal declarations context c);try(intro same;now injection same as <-).
 - discriminate.
 - destruct(TemplateClosureKernel.advance declarations context budget c);[apply IH|discriminate].
Qed.
Lemma remaining_reference budget c next : resume budget c = remaining next ->
 forall result,graph reference(query c)result <-> graph reference(query next)result.
Proof.
 induction budget as[|budget IH]in c,next|-*;cbn[resume];
 destruct(TemplateClosureKernel.terminal declarations context c);try discriminate.
 - intro same;injection same as <-;tauto.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[advanced|]eqn:moved.
   + intro stopped;intro result. transitivity(graph reference(query advanced)result).
     * exact(advance_equivalent budget c advanced moved result).
     * exact(IH advanced next stopped result).
   + intro same;injection same as <-;tauto.
Qed.

(** Stop before a recognized scheduler opportunity.  The supplied predicate
    chooses only where to hand off, never which result is accepted. *)
Fixpoint resume_until (stop:closure->bool) budget c :=
 if stop c then remaining c else
 match TemplateClosureKernel.terminal declarations context c with
 |Some value=>finished value
 |None=>match budget with
   |0=>remaining c
   |S budget=>match TemplateClosureKernel.advance declarations context budget c with
     |Some next=>resume_until stop budget next|None=>remaining c end
   end
 end.
Lemma until_finished stop budget c value : resume_until stop budget c=finished value ->
 TemplateClosureKernel.evaluate declarations context budget c=Some value.
Proof.
 induction budget as[|budget IH]in c|-*;cbn[resume_until];destruct(stop c);try discriminate;
 cbn[TemplateClosureKernel.evaluate];destruct(TemplateClosureKernel.terminal declarations context c);
 try(intro same;now injection same as <-).
 - discriminate.
 - destruct(TemplateClosureKernel.advance declarations context budget c);[apply IH|discriminate].
Qed.
Lemma until_remaining stop budget c next : resume_until stop budget c=remaining next ->
 forall result,graph reference(query c)result <-> graph reference(query next)result.
Proof.
 induction budget as[|budget IH]in c,next|-*;cbn[resume_until];destruct(stop c);
 try(intro same;injection same as <-;tauto);
 destruct(TemplateClosureKernel.terminal declarations context c);try discriminate.
 - intro same;injection same as <-;tauto.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[advanced|]eqn:moved.
   + intros stopped result. transitivity(graph reference(query advanced)result).
     * exact(advance_equivalent budget c advanced moved result).
     * exact(IH advanced next stopped result).
   + intro same;injection same as <-;tauto.
Qed.
End Reference.
End TemplateClosureEquivalence.
