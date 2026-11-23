(* Distributed under the terms of the MIT license. *)
(** A suspended request machine retains both normalization and demanded-argument
    continuations. All successful responses carry their reference certificate. *)
From MetaRocq.Utils Require Import utils PartialFixpoint BoundedRequestMachine.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentReference TemplateEnvironmentMemoTypes
 TemplateEnvironmentMemoState TemplateEnvironmentFix TemplateEnvironmentResume TemplateEnvironmentDemand.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List.
Import ListNotations TemplateEnvironmentMachine TemplateEnvironmentMemoTypes.
Module TemplateEnvironmentSchedule.
Module B:=BoundedRequestMachine.
Module D:=TemplateEnvironmentDemand.
Section Normalization.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)(stop:kername->Instance.t->bool).
Local Definition store:=TemplateEnvironmentMemoState.state declarations universes context.
Local Definition certificate c p:=certified declarations universes context c p.
Local Definition equivalent c next:=TemplateEnvironmentResume.equivalent declarations universes context c next.
Inductive request:=normalize(c:configuration)(memo:store).
Definition response(q:request):Type:=match q with normalize c _=>option(sig(fun p=>certificate c p))*store end.
Definition remember c p (sound:certificate c p)memo:response(normalize c memo):=
 (Some(@exist _ _ p sound),TemplateEnvironmentMemoState.add declarations universes context
   {|key:=c;answer:=p;TemplateEnvironmentMemoTypes.correct:=sound|}memo).
(** Unsupported work stops the whole optional normalization, rather than
    draining parent continuations that would all return the same decline. *)
Definition decline c memo:orec request response(response(normalize c memo)):=
 o_grd hTrue(fun _=>o_ret(None,memo)).
Definition follow c next(moved:equivalent c next)memo:orec request response(response(normalize c memo)).
Proof.
 refine(o_rec(normalize next memo)(fun answer=>_)).
 destruct answer as[[[p sound]|]updated];[|exact(decline c updated)].
 refine(o_ret(remember c p _ updated));intros reference rules.
 apply(proj2(moved reference rules(Some(process_readback p))));exact(sound reference rules).
Defined.
Definition body(q:request):orec request response(response q).
Proof.
 destruct q as[c memo];cbn[response].
 destruct(TemplateEnvironmentMemoState.lookup declarations universes context c memo)as[[e identical]|].
 - refine(o_ret(Some(@exist _ _ (answer e) _),memo));rewrite identical;exact(TemplateEnvironmentMemoTypes.correct e).
 - destruct(result declarations universes context c)as[p|]eqn:terminal.
   + refine(o_ret(remember c p _ memo));intros reference rules.
     exact(TemplateEnvironmentReference.result_sound declarations universes context reference rules c p terminal).
   + destruct(TemplateEnvironmentMachine.step declarations universes context stop c)as[next|]eqn:moved.
     * refine(follow c next _ memo);intros reference rules answer.
       exact(TemplateEnvironmentReference.step_equivalent declarations universes context reference rules stop c next moved answer).
     * destruct(TemplateEnvironmentFix.admission c)as[next|]eqn:admitted.
       -- refine(follow c next _ memo);intros reference rules answer.
          now rewrite(TemplateEnvironmentFix.admission_exact c next admitted).
       -- destruct(D.prepare declarations universes context c)as[pending|];[|exact(decline c memo)].
          refine(o_rec(normalize(seeking pending.(D.argument)[])memo)(fun answer=>_)).
          destruct answer as[[[p sound]|]updated];[|exact(decline c updated)].
          destruct(pending.(D.continue) p sound)as[[next equivalent]|];[|exact(decline c updated)].
          exact(follow c next equivalent updated).
Defined.
(** One call and its return each consume a trampoline credit. *)
Definition credits work:=S(2*work).
Section Scheduled.
Context{Q:Type}{R:Q->Type}(pause:orec Q R unit)(work:nat).
Fixpoint resume_state(rounds:nat)c(memo:store)(current:@B.state request response(response(normalize c memo))){struct rounds}:
 orec Q R(response(normalize c memo)).
Proof.
 destruct(B.run_slice body(credits work)current)as[answer|remaining|remaining].
 - exact(o_ret answer).
 - destruct rounds as[|rounds];[exact(o_ret(None,memo))|].
   exact(orec_bind pause(fun _=>resume_state rounds c memo remaining)).
 - exact(o_ret(None,memo)).
Defined.
Definition resume rounds c memo:=resume_state rounds c memo(B.current(body(normalize c memo))B.halt).
(** A nondependent observation for native tests and debugging. *)
Definition evaluate rounds c memo:orec Q R(option process*store):=
 orec_bind(resume rounds c memo)(fun answer=>o_ret
  (match fst answer with Some p=>Some(proj1_sig p)|None=>None end,snd answer)).
Definition pair(rounds:nat)(first second:configuration):
 orec Q R(option(sig(fun p:process*process=>certificate first(fst p)/\certificate second(snd p)))).
Proof.
 refine(orec_bind(resume rounds first(TemplateEnvironmentMemoState.empty declarations universes context))(fun answer=>_)).
 destruct answer as[[[first_answer first_correct]|]memo];[|exact(o_ret None)].
 refine(orec_bind(resume rounds second memo)(fun answer=>_)).
 destruct answer as[[[second_answer second_correct]|]updated];[|exact(o_ret None)].
 exact(o_ret(Some(@exist _ _ (first_answer,second_answer)(conj first_correct second_correct)))).
Defined.
End Scheduled.
End Normalization.
End TemplateEnvironmentSchedule.
