(* Distributed under the terms of the MIT license. *)
(** Closure preprocessing does not increase the depth of a finite reference
    execution.  This proof index is never used as runtime checker fuel. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine
 TemplateClosureProjection TemplateClosureKernel TemplateClosureEquivalence TemplateClosureBounds.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List Lia ssreflect.
Import ListNotations.
Module TemplateClosureKernelBounds.
Import TemplateClosure TemplateClosureBounds.
Section Reference.
Context (declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
Local Abbreviation query := (TemplateClosureMachine.query context).
Definition observed n c result := bounded reference n (reference(query c)) result.
Lemma observed_graph n c result : observed n c result -> graph reference(query c)result.
Proof. intro execution;apply orec_returns_graph;now apply bounded_returns in execution. Qed.
Lemma observed_mono n c result : observed n c result -> forall m,n<=m -> observed m c result.
Proof. apply bounded_mono. Qed.
Lemma cast_bound n value kind ty (result:option term) :
 observed n (raw(tCast value kind ty))result -> observed n (raw value)result.
Proof.
 unfold observed,query,TemplateClosureMachine.query.
 cbn[readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf]. exact (@tail_bounded template_split_request template_split_response reference n (query(raw value)) result).
Qed.
Lemma let_bound n name value ty body (result:option term) :
 observed n (raw(tLetIn name value ty body))result ->
 observed n (raw(Ast.subst[value]0 body))result.
Proof.
 unfold observed,query,TemplateClosureMachine.query.
 cbn[readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf]. rewrite shared_subst_exact. exact (@tail_bounded template_split_request template_split_response reference n (query(raw(Ast.subst[value]0 body))) result).
Qed.
Lemma beta_bound n name ty body arg rest (result:option term) :
 observed n (raw(tApp(tLambda name ty body)(arg::rest)))result ->
 observed n (raw(Ast.mkApps(Ast.subst[arg]0 body)rest))result.
Proof.
 unfold observed,query,TemplateClosureMachine.query.
 cbn[readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind].
 intro execution.
 pose proof(@known_bounded_call template_split_request template_split_response reference (option term) n
  (split_local(request_whnf context(tLambda name ty body))) _
  (Some(tLambda name ty body)) result ltac:(unfold graph;constructor) execution)
  as[m[smaller last]].
 cbn[AstUtils.decompose_app TemplatePartial.p_application_step
 template_split_import TemplatePartial.call_whnf app shared_subst0]in last.
 rewrite shared_subst_exact in last.
 pose proof(@tail_bounded template_split_request template_split_response reference m
   (query(raw(Ast.mkApps(Ast.subst[arg]0 body)rest))) result last) as reduced.
 eapply bounded_mono;[exact reduced|lia].
Qed.
Lemma machine_bound c next n (result:option term) :
 TemplateClosureMachine.advance c=Some next -> observed n c result -> observed n next result.
Proof.
 unfold TemplateClosureMachine.advance;pose proof(expose_exact c)as same.
 destruct(expose c);cbn in same;try discriminate;intro moved.
 - injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same.
   cbn[head_readback readback]. rewrite beta_exact. apply let_bound.
 - injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same.
   cbn[head_readback]. apply cast_bound.
 - destruct arguments as[|arg rest];[discriminate|].
   pose proof(expose_exact function)as fn. destruct(expose function);try discriminate.
   injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same,<-fn.
   destruct flatten;cbn[head_readback Ast.mkApps readback map];rewrite beta_exact;apply beta_bound.
 - injection moved as <-. unfold observed,query,TemplateClosureMachine.query. now rewrite <-same.
Qed.
Lemma selected_bound c field n (result:option term) :
 TemplateClosureProjection.select c=Some field -> observed n c result -> observed n field result.
Proof.
 unfold TemplateClosureProjection.select;pose proof(expose_exact c)as same.
 destruct(expose c);try discriminate.
 destruct(TemplateClosureProjection.constructor_view value)as[head|]eqn:viewed;[|discriminate].
 destruct(eqb head.(TemplateClosureProjection.family)projection.(proj_ind))eqn:matches;[|discriminate].
 intros selected execution. unfold observed,query,TemplateClosureMachine.query in execution.
 rewrite <-same in execution;cbn[head_readback]in execution.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step TemplatePartial.call_whnf
 TemplatePartial.action_bind orec_bind template_split_import]in execution.
 pose proof(@known_bounded_call template_split_request template_split_response reference (option term) n (query value) _
  (Some(Ast.mkApps(tConstruct head.(TemplateClosureProjection.family)
    head.(TemplateClosureProjection.ordinal)head.(TemplateClosureProjection.instance))
    (map readback head.(TemplateClosureProjection.fields)))) result
  (TemplateClosureProjection.constructor_view_reference declarations universes context value head viewed) execution)
  as[m[smaller last]].
 cbn in last;unfold TemplatePartial.p_projection_step in last.
 rewrite(AstUtils.decompose_app_mkApps
  (tConstruct head.(TemplateClosureProjection.family)head.(TemplateClosureProjection.ordinal)head.(TemplateClosureProjection.instance))
  (map readback head.(TemplateClosureProjection.fields))eq_refl)in last.
 rewrite matches nth_error_map selected in last.
 cbn[template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind
 TemplatePartial.lift_option orec_bind option_map]in last.
 pose proof(@tail_bounded template_split_request template_split_response reference m (query field) result last)as reduced.
 eapply bounded_mono;[exact reduced|lia].
Qed.

Lemma atomic_bound c next n (result:option term) :
 TemplateClosureKernel.atomic declarations context c=Some next ->
 observed n c result -> observed n next result.
Proof.
 unfold TemplateClosureKernel.atomic.
 destruct(TemplateClosureProjection.select c)as[field|]eqn:selected.
 - intro moved;injection moved as <-. now apply selected_bound.
 - destruct(TemplateClosureMachine.advance c)as[value|]eqn:advanced.
   + intro moved;injection moved as <-. now apply machine_bound.
   + destruct(TemplateClosureKernel.normalize_application c)as[value|]eqn:normalized.
     * intro moved;injection moved as <-. unfold observed,query,TemplateClosureMachine.query.
       now rewrite(TemplateClosureKernel.normalize_application_exact _ _ normalized).
     * pose proof(expose_exact c)as same. destruct(expose c);try discriminate.
       -- destruct(nth_error context index)as[d|]eqn:found;[|discriminate].
          destruct d.(TemplateBasicAst.decl_body)as[body|]eqn:defined;[|discriminate].
          intro moved;injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same.
          cbn[head_readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
          rewrite found defined. cbn[template_split_import TemplatePartial.call_whnf].
          rewrite shared_lift_exact. exact (@tail_bounded template_split_request template_split_response reference n (query(shifted(S index)0(raw body))) result).
       -- destruct value;try discriminate.
          ++ match goal with |-context[template_lookup declarations ?key]=>
             destruct(template_lookup declarations key)as[[d|d]|]eqn:found end;try discriminate.
             destruct d.(Ast.Env.cst_body)as[body|]eqn:defined;[|discriminate].
             intro moved;injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same.
             cbn[head_readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
             rewrite found. cbn[TemplatePartial.lift_option TemplatePartial.action_bind orec_bind].
             rewrite defined. cbn[template_split_import TemplatePartial.call_whnf]. exact (@tail_bounded template_split_request template_split_response reference n (query(raw(shared_instance u body))) result).
          ++ intro moved;injection moved as <-. unfold observed,query,TemplateClosureMachine.query. rewrite <-same.
             cbn[head_readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
               template_split_import TemplatePartial.call_whnf]. exact (@tail_bounded template_split_request template_split_response reference n (query(raw(Ast.native_nat_constructor ind value))) result).
Qed.
Lemma application_bound f next args n (result:option term) :
 (forall n answer,observed n f answer -> observed n next answer) ->
 observed n (raw_applied f args)result -> observed n (raw_applied next args)result.
Proof.
 intros changed execution. unfold observed,query,TemplateClosureMachine.query in execution|-*.
 cbn[readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind template_split_import]in execution|-*.
 apply bounded_call_inv in execution as[m[value[same[first last]]]]. subst n.
 econstructor;[apply changed;exact first|exact last].
Qed.
Lemma projection_context_bound p c next n (result:option term) :
 (forall n answer,observed n c answer -> observed n next answer) ->
 observed n (projected p c)result -> observed n (projected p next)result.
Proof.
 intros changed execution. unfold observed,query,TemplateClosureMachine.query in execution|-*.
 cbn[readback TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind template_split_import]in execution|-*.
 apply bounded_call_inv in execution as[m[value[same[first last]]]]. subst n.
 econstructor;[apply changed;exact first|exact last].
Qed.
Theorem advance_bound depth c next :
 TemplateClosureKernel.advance declarations context depth c=Some next ->
 forall n result,observed n c result -> observed n next result.
Proof.
 induction depth as[|depth IH]in c,next|-*;cbn[TemplateClosureKernel.advance];
 destruct(TemplateClosureKernel.atomic declarations context c)as[value|]eqn:advanced.
 all:try(intro moved;injection moved as <-;intros n result;now apply atomic_bound).
 - discriminate.
 - pose proof(expose_exact c)as same. destruct(expose c);try discriminate.
   + destruct flatten;[discriminate|].
     destruct(TemplateClosureKernel.advance declarations context depth function)as[value|]eqn:computed;[|discriminate].
     intro moved;injection moved as <-;intros n result. unfold observed,query,TemplateClosureMachine.query.
     rewrite <-same. cbn[head_readback readback]. apply application_bound. now apply IH.
   + destruct(TemplateClosureKernel.advance declarations context depth value)as[next_field|]eqn:computed;[|discriminate].
     intro moved;injection moved as <-;intros n result. unfold observed,query,TemplateClosureMachine.query.
     rewrite <-same. cbn[head_readback readback]. apply projection_context_bound. now apply IH.
Qed.
Theorem remaining_bound budget c next :
 TemplateClosureEquivalence.resume declarations context budget c = TemplateClosureEquivalence.remaining next ->
 forall n result,observed n c result -> observed n next result.
Proof.
 induction budget as[|budget IH]in c,next|-*;cbn[TemplateClosureEquivalence.resume];
 destruct(TemplateClosureKernel.terminal declarations context c);try discriminate.
 - intro same;injection same as <-;auto.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[advanced|]eqn:moved.
   + intros stopped n result execution. apply(IH advanced next stopped n result).
     eapply advance_bound;[exact moved|exact execution].
   + intro same;injection same as <-;auto.
Qed.

Theorem until_bound stop budget c next :
 TemplateClosureEquivalence.resume_until declarations context stop budget c=TemplateClosureEquivalence.remaining next ->
 forall n result,observed n c result -> observed n next result.
Proof.
 induction budget as[|budget IH]in c,next|-*;cbn[TemplateClosureEquivalence.resume_until];
 destruct(stop c);try(intro same;injection same as <-;auto);
 destruct(TemplateClosureKernel.terminal declarations context c);try discriminate.
 - intro same;injection same as <-;auto.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[advanced|]eqn:moved.
   + intros stopped n result execution. apply(IH advanced next stopped n result).
     eapply advance_bound;[exact moved|exact execution].
   + intro same;injection same as <-;auto.
Qed.
End Reference.
End TemplateClosureKernelBounds.
