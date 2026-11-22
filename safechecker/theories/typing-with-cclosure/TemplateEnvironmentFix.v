(* Distributed under the terms of the MIT license. *)
(** Closed recursive code binds recursive closures without substituting its body.
    The demanded argument is normalized by the existing head/spine machine. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateClosureEnvironment TemplateEnvironmentClosure TemplateEnvironmentFusion TemplateEnvironmentMachine
 TemplateEnvironmentReference.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureEnvironment TemplateEnvironmentFusion.
Module TemplateEnvironmentFix.
Module C:=TemplateEnvironmentClosure.
Module M:=TemplateEnvironmentMachine.
Definition closed t:=syntax_with_state(fun state=>proj1_sig(syntax_supported_cached state 0 t)).
Lemma closed_exact t:closed t=syntax_supported 0 t.
Proof. reflexivity. Qed.
Fixpoint recursive_closures definitions count:list C.closure:=match count with
 |0=>[]|S count=>C.fresh(tFix definitions count)::recursive_closures definitions count end.
Lemma recursive_length definitions count:length(recursive_closures definitions count)=count.
Proof. induction count;cbn;congruence. Qed.
Lemma recursive_values definitions count:
 syntax_supported 0(tFix definitions 0)=true->
 map C.readback(recursive_closures definitions count)=
 (let fix walk n:=match n with 0=>[]|S k=>tFix definitions k::walk k end in walk count).
Proof.
 intro checked;induction count;[reflexivity|].
 cbn[recursive_closures map C.fresh C.readback];rewrite IHcount.
 f_equal;apply instantiate_supported;exact checked.
Qed.
Definition unfold definitions index:option(nat*C.closure):=
 match nth_error definitions index with
 |Some d=>Some(d.(rarg),C.code d.(dbody)(capture_many(recursive_closures definitions(length definitions))(C.identity 0)))
 |None=>None end.
Lemma unfold_exact definitions index recursive content:
 closed(tFix definitions index)=true->
 unfold definitions index=Some(recursive,content)->
 template_unfold false definitions index=Some(recursive,C.readback content).
Proof.
 rewrite closed_exact;intros checked found;unfold unfold in found.
 destruct(nth_error definitions index)as[d|]eqn:selected;[|discriminate].
 injection found as <- <-;unfold template_unfold;rewrite selected;f_equal;f_equal.
 rewrite capture_many_exact recursive_length.
 assert(syntax_supported(length definitions)d.(dbody)=true)as body_checked.
 { cbn[syntax_supported]in checked;apply forallb_forall with(x:=d)in checked.
   - apply andb_true_iff in checked;rewrite Nat.add_0_r in checked;exact(proj2 checked).
   - eapply nth_error_In;exact selected. }
 rewrite(instantiate_supported _ _ _ body_checked).
 rewrite(recursive_values definitions(length definitions)checked).
 reflexivity.
Qed.
Definition step declarations universes context stop work c:option M.configuration:=
 match M.normalize c with
 |M.ready(C.code(tFix definitions index)environment)inputs frames=>
   if M.raw_top frames && closed(tFix definitions index)then
    match unfold definitions index,template_fix_relevance definitions index with
    |Some(recursive,content),Some Relevant=>
      match nth_error inputs recursive with
      |Some argument=>match M.run declarations universes context stop work(M.seeking argument[])with
        |Some{|M.head:=C.code(tConstruct _ _ _)_;M.spine:=_|}as normalized=>
          match normalized with
          |Some value=>Some(M.seeking(application content
            (firstn recursive inputs++application value.(M.head)value.(M.spine)::skipn(S recursive)inputs))frames)
          |None=>None end
        |_=>None end
      |None=>None end
    |_,_=>None end
   else None
 | _=>None end.

Section Reference.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)
 (reference:forall q,orec template_split_request template_split_response(template_split_response q))
 (reference_whnf:forall t,reference(split_local(request_whnf context t))=
   TemplateSplit.step declarations universes(split_local(request_whnf context t))).
Local Abbreviation whnf t result:=(graph reference(split_local(request_whnf context t))result).
Lemma step_equivalent stop work c next:
 step declarations universes context stop work c=Some next->forall result,
 whnf(M.configuration_readback c)result<->whnf(M.configuration_readback next)result.
Proof.
 unfold step;destruct(M.normalize c)as[focus frames|focus inputs frames]eqn:normalized;[discriminate|].
 destruct focus as[body environment|index|amount cutoff value];try discriminate.
 destruct body as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|key u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];try discriminate.
 destruct(M.raw_top frames&&closed(tFix defs idx))eqn:allowed;[|discriminate].
 apply andb_true_iff in allowed as[top checked].
 destruct(unfold defs idx)as[[recursive content]|]eqn:unfolded;[|discriminate].
 destruct(template_fix_relevance defs idx)as[relevance|]eqn:relevant;[|discriminate].
 destruct relevance;try discriminate.
 destruct(nth_error inputs recursive)as[argument|]eqn:selected;[|discriminate].
 destruct(M.run declarations universes context stop work(M.seeking argument[]))as[[focus fields]|]eqn:reduced;[|discriminate].
 destruct focus as[head environment'|index'|amount' cutoff' value'];try discriminate.
 destruct head as[i'|v'|ev' args'|u'|a' kind' ty'|na' ty' body'|na' ty' body'|na' value' ty' body'|fn' args'|key' u'|ind' u'|family ordinal instance|ci' p' discr' brs'|p' value'|defs' idx'|defs' idx'|i'|fl'|str'|u' arr' default' ty'|ind' value'];try discriminate.
 intro found;injection found as <-;intro result.
 assert(TemplateEnvironmentReference.tail_condition(M.normalize c))as tail by(destruct c;apply TemplateEnvironmentReference.normalize_tail).
 rewrite normalized in tail;cbn[TemplateEnvironmentReference.tail_condition]in tail.
 pose proof(TemplateEnvironmentReference.frames_raw frames tail top)as raw.
 rewrite <-(M.normalize_exact c);rewrite normalized;cbn[M.configuration_readback].
 apply(TemplateEnvironmentReference.raw_context declarations universes context reference reference_whnf frames raw);intro answer.
 rewrite closed_exact in checked;cbn[C.readback];rewrite(instantiate_supported _ _ _ checked).
 rewrite application_exact map_app;cbn[map];rewrite application_exact.
 rewrite <-firstn_map;rewrite <-skipn_map.
 pose proof(TemplateEnvironmentReference.run_sound declarations universes context reference reference_whnf stop work(M.seeking argument[])
  {|M.head:=C.code(tConstruct family ordinal instance)environment';M.spine:=fields|}reduced)as known.
 cbn[M.configuration_readback M.stack_readback]in known.
 eapply(TemplateEnvironmentReference.fixpoint_application declarations universes context reference reference_whnf).
 - apply(unfold_exact defs idx recursive content);[now rewrite closed_exact|exact unfolded].
 - rewrite nth_error_map selected;reflexivity.
 - exact relevant.
 - exact known.
 - cbn[M.process_readback M.head M.spine C.readback instantiate];apply AstUtils.decompose_app_mkApps;reflexivity.
Qed.
End Reference.

(** An exact nonempty application of a recursive head exposes its spine
    before the guarded reduction. Empty/malformed applications are untouched. *)
Definition admission c:option M.configuration:=match M.normalize c with
 |M.ready(C.code(tFix definitions index)environment)[](M.arguments false(first::rest)::frames)=>
   Some(M.ready(C.code(tFix definitions index)environment)(first::rest)frames)
 |_=>None end.
Lemma admission_exact c next:admission c=Some next->M.configuration_readback next=M.configuration_readback c.
Proof.
 unfold admission;destruct(M.normalize c)as[focus frames|focus inputs frames]eqn:normalized;[discriminate|].
 destruct focus as[body environment|index|amount cutoff value];try discriminate.
 destruct body;try discriminate.
 destruct inputs;[|discriminate];destruct frames as[|[flatten inputs|info]frames];try discriminate.
 destruct flatten;[discriminate|];destruct inputs as[|first rest];[discriminate|].
 intro found;injection found as <-;rewrite <-(M.normalize_exact c);rewrite normalized.
 cbn[M.configuration_readback M.stack_readback M.frame_readback C.readback instantiate map Ast.mkApps];reflexivity.
Qed.
Definition advance(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)(stop:kername->Instance.t->bool)(work:nat)(c:M.configuration):
 option(sig(fun next=>forall
 (reference:forall q,orec template_split_request template_split_response(template_split_response q)),
 (forall t,reference(split_local(request_whnf context t))=TemplateSplit.step declarations universes(split_local(request_whnf context t)))->
 forall result,graph reference(split_local(request_whnf context(M.configuration_readback c)))result<->
 graph reference(split_local(request_whnf context(M.configuration_readback next)))result)).
Proof.
 destruct(M.step declarations universes context stop c)as[next|]eqn:moved.
 - refine(Some(@exist _ _ next _));intros reference rules result.
   exact(TemplateEnvironmentReference.step_equivalent declarations universes context reference rules stop c next moved result).
 - destruct(admission c)as[next|]eqn:admitted.
   + refine(Some(@exist _ _ next _));intros reference rules result.
     now rewrite(admission_exact c next admitted).
   + destruct(step declarations universes context stop work c)as[next|]eqn:moved_fix;[|exact None].
     refine(Some(@exist _ _ next _));intros reference rules result.
     exact(step_equivalent declarations universes context reference rules stop work c next moved_fix result).
Defined.
End TemplateEnvironmentFix.
