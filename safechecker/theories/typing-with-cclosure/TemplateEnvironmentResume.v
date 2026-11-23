(* Distributed under the terms of the MIT license. *)
(** A normalization slice preserves its residual configuration and scoped memo.
    Exhaustion yields to the caller; unsupported transitions remain declines. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateEnvironmentClosure TemplateEnvironmentMachine
 TemplateEnvironmentReference TemplateEnvironmentMemoTypes TemplateEnvironmentMemoState
 TemplateEnvironmentFix.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List.
Import ListNotations TemplateEnvironmentMachine TemplateEnvironmentMemoTypes.
Module TemplateEnvironmentResume.
Inductive outcome:=finished(value:process)|suspended(residual:configuration)|blocked(residual:configuration).
Definition equivalent declarations universes context first second:=
 forall reference:forall q,orec template_split_request template_split_response(template_split_response q),
 (forall t,reference(split_local(request_whnf context t))=
   TemplateSplit.step declarations universes(split_local(request_whnf context t)))->
 forall answer,graph reference(split_local(request_whnf context(configuration_readback first)))answer<->
 graph reference(split_local(request_whnf context(configuration_readback second)))answer.
Definition correct declarations universes context original result:=match result with
 |finished value=>certified declarations universes context original value
 |suspended residual|blocked residual=>equivalent declarations universes context original residual end.
Section Slices.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)(stop:kername->Instance.t->bool).
Local Definition store:=TemplateEnvironmentMemoState.state declarations universes context.
Fixpoint slice(work:nat)(c:configuration)(memo:store){struct work}:
 sig(fun result=>correct declarations universes context c result)*store.
Proof.
 destruct(TemplateEnvironmentMemoState.lookup declarations universes context c memo)as[[e identical]|].
 - refine(@exist _ _ (finished(answer e)) _,memo);cbn[correct];rewrite identical;exact(TemplateEnvironmentMemoTypes.correct e).
 - destruct(result declarations universes context c)as[p|]eqn:terminal.
   + assert(certified declarations universes context c p)as sound.
     { intros reference rules;eapply TemplateEnvironmentReference.result_sound;[exact rules|exact terminal]. }
     exact(@exist _ _ (finished p) sound,TemplateEnvironmentMemoState.add declarations universes context
       {|key:=c;answer:=p;TemplateEnvironmentMemoTypes.correct:=sound|}memo).
   + destruct work as[|work].
     * refine(@exist _ _ (suspended c) _,memo);intros reference rules answer;reflexivity.
     * destruct(TemplateEnvironmentFix.advance declarations universes context stop work c)as[[next moved]|].
       2:{ refine(@exist _ _ (blocked c) _,memo);intros reference rules answer;reflexivity. }
       destruct(slice work next memo)as[[following follows]updated].
       destruct following as[p|residual|residual];cbn[correct]in follows.
       -- assert(certified declarations universes context c p)as sound.
          { intros reference rules;apply(proj2(moved reference rules(Some(process_readback p))));exact(follows reference rules). }
          exact(@exist _ _ (finished p) sound,TemplateEnvironmentMemoState.add declarations universes context
            {|key:=c;answer:=p;TemplateEnvironmentMemoTypes.correct:=sound|}updated).
       -- refine(@exist _ _ (suspended residual) _,updated);intros reference rules answer.
          transitivity(graph reference(split_local(request_whnf context(configuration_readback next)))answer);
          [exact(moved reference rules answer)|exact(follows reference rules answer)].
       -- refine(@exist _ _ (blocked residual) _,updated);intros reference rules answer.
          transitivity(graph reference(split_local(request_whnf context(configuration_readback next)))answer);
          [exact(moved reference rules answer)|exact(follows reference rules answer)].
Defined.
Section Scheduled.
Context{Q:Type}{R:Q->Type}(pause:orec Q R unit)(work:nat).
Fixpoint resume(rounds:nat)(c:configuration)(memo:store){struct rounds}:
 orec Q R(option(sig(fun p=>certified declarations universes context c p))*store).
Proof.
 destruct(slice work c memo)as[[progress sound]updated].
 destruct progress as[p|residual|residual];cbn[correct]in sound.
 - exact(o_ret(Some(@exist _ _ p sound),updated)).
 - destruct rounds as[|rounds];[exact(o_ret(None,updated))|].
   refine(orec_bind pause(fun _=>orec_bind(resume rounds residual updated)(fun answer=>_))).
   destruct answer as[[[p follows]|]following_store];[|exact(o_ret(None,following_store))].
   assert(certified declarations universes context c p)as complete.
   { intros reference rules;apply(proj2(sound reference rules(Some(process_readback p))));exact(follows reference rules). }
   exact(o_ret(Some(@exist _ _ p complete),TemplateEnvironmentMemoState.add declarations universes context
     {|key:=c;answer:=p;TemplateEnvironmentMemoTypes.correct:=complete|}following_store)).
 - exact(o_ret(None,updated)).
Defined.
Definition pair(rounds:nat)(first second:configuration):
 orec Q R(option(sig(fun p:process*process=>
 certified declarations universes context first(fst p)/\
 certified declarations universes context second(snd p)))).
Proof.
 refine(orec_bind(resume rounds first(TemplateEnvironmentMemoState.empty declarations universes context))(fun answer=>_)).
 destruct answer as[[[first_answer first_correct]|]memo];[|exact(o_ret None)].
 refine(orec_bind(resume rounds second memo)(fun answer=>_)).
 destruct answer as[[[second_answer second_correct]|]updated];[|exact(o_ret None)].
 exact(o_ret(Some(@exist _ _ (first_answer,second_answer)(conj first_correct second_correct)))).
Defined.
End Scheduled.
End Slices.
End TemplateEnvironmentResume.
