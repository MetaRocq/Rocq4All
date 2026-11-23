(* Distributed under the terms of the MIT license. *)
(** Native fixpoint demand with a certified continuation. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateClosureEnvironment TemplateEnvironmentClosure TemplateEnvironmentFusion TemplateEnvironmentMachine
 TemplateEnvironmentReference TemplateEnvironmentMemoTypes TemplateEnvironmentFix TemplateEnvironmentResume.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureEnvironment TemplateEnvironmentFusion.
Module TemplateEnvironmentDemand.
Module C:=TemplateEnvironmentClosure.
Module M:=TemplateEnvironmentMachine.
Module F:=TemplateEnvironmentFix.
Section Requests.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)(context:Ast.Env.context).
Record demand(original:M.configuration):Type:={
 argument:C.closure;
 continue:forall normalized:M.process,
   TemplateEnvironmentMemoTypes.certified declarations universes context(M.seeking argument[])normalized->
   option(sig(fun next=>TemplateEnvironmentResume.equivalent declarations universes context original next))
}.
Definition prepare(c:M.configuration):option(demand c).
Proof.
 destruct(M.normalize c)as[focus frames|focus inputs frames]eqn:normal;[exact None|].
 destruct focus as[body environment|index|amount cutoff value];[|exact None|exact None].
 destruct body as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|key u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value].
 all:tryif(match goal with normal:_=M.ready(C.code(tFix _ _)_)_ _|-_=>idtac end)then idtac else exact None.
 destruct(M.raw_top frames&&F.closed(tFix defs idx))eqn:allowed;[|exact None].
 destruct(F.unfold defs idx)as[[recursive content]|]eqn:unfolded;[|exact None].
 destruct(template_fix_relevance defs idx)as[relevance|]eqn:relevant;[|exact None].
 destruct relevance;[|exact None].
 destruct(nth_error inputs recursive)as[selected|]eqn:selected_argument;[|exact None].
 refine(Some{|argument:=selected;continue:=fun normalized normalized_correct=>_|}).
 destruct normalized as[focus fields];destruct focus as[head environment'|index'|amount' cutoff' value'];[|exact None|exact None].
 destruct head as[i'|v'|ev' args'|u'|a' kind' ty'|na' ty' body'|na' ty' body'|na' value' ty' body'|fn' args'|key' u'|ind' u'|family ordinal instance|ci' p' discr' brs'|p' value'|defs' idx'|defs' idx'|i'|fl'|str'|u' arr' default' ty'|ind' value'].
 all:tryif(match goal with normalized_correct:TemplateEnvironmentMemoTypes.certified _ _ _ _
   {|M.head:=C.code(tConstruct _ _ _)_;M.spine:=_|}|-_=>idtac end)then idtac else exact None.
 refine(Some(@exist _ _ (M.seeking(application content
   (firstn recursive inputs++application(C.code(tConstruct family ordinal instance)environment')fields::skipn(S recursive)inputs))frames) _)).
 intros reference rules result.
 apply andb_true_iff in allowed as[top checked].
 assert(TemplateEnvironmentReference.tail_condition(M.normalize c))as tail by(destruct c;apply TemplateEnvironmentReference.normalize_tail).
 rewrite normal in tail;cbn[TemplateEnvironmentReference.tail_condition]in tail.
 pose proof(TemplateEnvironmentReference.frames_raw frames tail top)as raw.
 rewrite <-(M.normalize_exact c);rewrite normal;cbn[M.configuration_readback].
 apply(TemplateEnvironmentReference.raw_context declarations universes context reference rules frames raw);intro answer.
 rewrite F.closed_exact in checked;cbn[C.readback];rewrite(instantiate_supported _ _ _ checked).
 rewrite application_exact map_app;cbn[map];rewrite application_exact.
 rewrite <-firstn_map;rewrite <-skipn_map.
 pose proof(normalized_correct reference rules)as known.
 cbn[M.configuration_readback M.stack_readback]in known.
 eapply(TemplateEnvironmentReference.fixpoint_application declarations universes context reference rules).
 - apply(F.unfold_exact defs idx recursive content);[now rewrite F.closed_exact|exact unfolded].
 - rewrite nth_error_map selected_argument;reflexivity.
 - exact relevant.
 - exact known.
 - cbn[M.process_readback M.head M.spine C.readback instantiate];apply AstUtils.decompose_app_mkApps;reflexivity.
Defined.
End Requests.
Arguments argument {declarations universes context original} _.
Arguments continue {declarations universes context original} _ _ _.
End TemplateEnvironmentDemand.
