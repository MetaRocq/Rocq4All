(* Distributed under the terms of the MIT license. *)
(** Recursive positive comparison over persistent environments and spines.
    Every unsupported operation and exhausted optimization declines. *)
From MetaRocq.Utils Require Import utils PartialFixpoint BoundedRequestMachine ReflectEq.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureCanonicalCache TemplateClosureSubstitution
 TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentReference
 TemplateEnvironmentComparison TemplateEnvironmentEquality TemplateEnvironmentMemo TemplateEnvironmentMemoTypes TemplateEnvironmentMemoState TemplateEnvironmentResume TemplateEnvironmentSchedule
 TemplateEnvironmentReadback TemplateEnvironmentShape.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedEnvironment UntypedEnvironmentRelevance.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import List ssreflect.
Import ListNotations.
Module UntypedEnvironmentRecursive.
Module C:=TemplateEnvironmentClosure.
Module M:=TemplateEnvironmentMachine.
Module V:=TemplateEnvironmentComparison.
Module E:=TemplateEnvironmentEquality.
Module R:=TemplateEnvironmentReadback.
Module S:=TemplateEnvironmentShape.
Module Memo:=TemplateEnvironmentMemo.
Local Opaque E.identity_witness.
Inductive request:=convert(context:Ast.Env.context)(first second:M.process)
 |neutral(context:Ast.Env.context)(first second:M.process)
 |convert_root(context:Ast.Env.context)(first second:M.process)
 |yield_normalization.
Definition response(_:request):=option bool.
Definition action:=orec request response(option bool).
Definition pure answer:action:=o_ret answer.
Definition call q:action:=o_rec q o_ret.
Definition and_then(first second:action):action:=orec_bind first(fun answer=>
 match answer with Some true=>second|_=>pure None end).
Definition positive answer:=match answer with Some true=>pure(Some true)|_=>pure None end.
Definition operand focus:M.process:={|M.head:=focus;M.spine:=[]|}.
Definition configuration p:=M.seeking p.(M.head)(match p.(M.spine)with
 |[]=>[]|args=>[M.arguments true args]end).
(** Compare stored code and environments first; recursive conversion handles
    unequal representations without repeatedly traversing their readbacks. *)
Definition fast_environment(first second:C.environment):=
 if E.identity_hint first second then true else match first,second with
 |C.identity offset,C.identity other=>Nat.eqb offset other|_,_=>false end.
Fixpoint fast_closure(first second:C.closure){struct first}:bool:=
 if E.identity_hint first second then true else match first,second with
 |C.code body environment,C.code other tail=>E.identity_hint body other&&fast_environment environment tail
 |C.variable index,C.variable other=>Nat.eqb index other
 |C.relocated amount cutoff value,C.relocated other cut tail=>
    Nat.eqb amount other&&Nat.eqb cutoff cut&&fast_closure value tail
 |_,_=>false end.
Fixpoint fast_fields(first second:list C.closure):bool:=match first,second with
 |[],[]=>true|x::xs,y::ys=>fast_closure x y&&fast_fields xs ys|_,_=>false end.
Definition fast_processes(first second:M.process):=
 fast_closure first.(M.head)second.(M.head)&&fast_fields first.(M.spine)second.(M.spine).
Definition normalized_equal work(deep:bool)(first second:M.process):=
 if deep then V.processes work first second else fast_processes first second.
Definition eta p:M.process:={|M.head:=C.relocate 1 0 p.(M.head);
 M.spine:=map(C.relocate 1 0)p.(M.spine)++[C.variable 0]|}.
Fixpoint arguments context(first second:list C.closure):action:=match first,second with
 |[],[]=>pure(Some true)
 |x::xs,y::ys=>orec_bind(call(convert context(operand x)(operand y)))
    (fun answer=>match answer with Some true=>arguments context xs ys|_=>pure None end)
 |_,_=>pure None end.
Inductive form(X:Type):=function_form(name:binder_annot name)(domain content:X)
 |product_form(name:binder_annot name)(domain content:X)
 |sort_form(value:sort)|other_form.
Arguments function_form{X}_ _ _.
Arguments product_form{X}_ _ _.
Arguments sort_form{X}_ .
Arguments other_form{X}.
Definition map_form{X Y}(f:X->Y)(shape:form X):form Y:=match shape with
 |function_form name domain content=>function_form name(f domain)(f content)
 |product_form name domain content=>product_form name(f domain)(f content)
 |sort_form value=>sort_form value|other_form=>other_form end.
Definition term_form t:form term:=match t with
 |tLambda name domain content=>function_form name domain content
 |tProd name domain content=>product_form name domain content
 |tSort value=>sort_form value|_=>other_form end.
Definition classify work p:form C.closure:=match p.(M.spine)with
 |[]=>match V.view work p.(M.head)with
   |Some(V.hlambda name domain content)=>function_form name domain content
   |Some(V.hprod name domain content)=>product_form name domain content
   |Some(V.boundary(tSort value))=>sort_form value
   |_=>other_form end
 |_=>other_form end.
Section Computation.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 `{driver:template_split_driver declarations universes}
 (stop:kername->Instance.t->bool)(work:nat).
Definition pause:orec request response unit:=o_rec yield_normalization(fun _=>o_ret tt).
Definition resume_rounds(work:nat):nat:=1.
Definition empty_view p:=match p.(M.spine)with
 |[]=>V.view work p.(M.head)|_=>None end.
Definition under context name domain first second:action:=match R.run work domain with
 |Some raw=>call(convert(Ast.Env.vass name raw::context)first second)
 |None=>pure None end.
Definition infer_type context p:option M.process:=match R.process work p with
 |None=>None
 |Some raw=>match BoundedRequestMachine.execute
   (@template_split_body declarations universes driver)work(split_local(request_infer context raw))with
   |Some(Some inferred)=>if TemplateClosureCanonicalCache.check inferred then
      match fst(Memo.run declarations universes context stop work
       (M.seeking(C.fresh inferred)[])(TemplateEnvironmentMemoState.empty declarations universes context))with
      |Some answer=>Some(proj1_sig answer)|None=>None end
     else None
   |_=>None end end.
(** A result of [Some None] certifies the ordinary, nonproduct/nonrecord type
    branch. [Some (Some ...)] retains a dependent function type as closures. *)
Definition type_view p:option(option(binder_annot name*C.closure*C.closure)):=
 if S.nonapplication work p.(M.head)then
 match V.view work p.(M.head),p.(M.spine)with
 |Some(V.hprod name domain content),[]=>Some(Some(name,domain,content))
 |Some(V.boundary(tInd family _)),_=>
    match template_inductive declarations family with
    |Some(_,body)=>if template_eta_record body then None else Some None
    |None=>Some None end
 |_,_=>Some None end else None.
Definition default context first second:action:=match infer_type context first with
 |Some inferred=>match type_view inferred with
   |Some(Some(name,domain,_))=>under context name domain(eta first)(eta second)
   |Some None=>call(neutral context first second)
   |None=>pure None end
 |None=>pure None end.
Definition heads_unchecked context first second:action:=
 match classify work first,classify work second with
 |function_form name domain content,function_form _ _ other=>
   under context name domain(operand content)(operand other)
 |function_form name domain content,_=>under context name domain(operand content)(eta second)
 |_,function_form name domain content=>under context name domain(eta first)(operand content)
 |product_form name domain content,product_form other other_domain other_content=>
   if eqb name.(binder_relevance)other.(binder_relevance)then
    and_then(call(convert context(operand domain)(operand other_domain)))
      (under context name domain(operand content)(operand other_content))
   else pure None
 |sort_form first_sort,sort_form second_sort=>positive(universes.(template_sort_compare) first_sort second_sort)
 |product_form _ _ _,_|_,product_form _ _ _|sort_form _,_|_,sort_form _=>pure None
 |_,_=>default context first second end.
Definition heads context first second:action:=
 if S.nonapplication work first.(M.head)&&S.nonapplication work second.(M.head)
 then heads_unchecked context first second else pure None.
Definition conversion(deep:bool)context first second:action:=
 if fast_processes first second then pure(Some true)else
 match UntypedEnvironmentRelevance.inspect declarations work context first.(M.head)with
 |Some Irrelevant=>pure(Some true)
 |Some Relevant=>
  if orb(S.process_nonnatural work first)(S.process_nonnatural work second)then
   orec_bind(TemplateEnvironmentSchedule.pair declarations universes context stop pause work(resume_rounds work)
     (configuration first)(configuration second))(fun normalized=>match normalized with
   |Some certificate=>let values:=proj1_sig certificate in
     if normalized_equal work deep(fst values)(snd values)then pure(Some true)
     else heads context(fst values)(snd values)
   |None=>pure None end)
  else pure None
 |None=>pure None end.
Definition neutrals context first second:action:=
 if S.nonapplication work first.(M.head)&&S.nonapplication work second.(M.head)then
 match R.run work first.(M.head),R.run work second.(M.head)with
 |Some first_head,Some second_head=>match first.(M.spine),second.(M.spine)with
   |[],[]=>match Untyped.neutral_step declarations universes context first_head second_head with
      |o_ret answer=>positive answer|_=>pure None end
   |_::_,_::_=>
      if Nat.eqb(length first.(M.spine))(length second.(M.spine))then
       match Untyped.global_heads universes first_head second_head with
       |Some(Some true)=>arguments context first.(M.spine)second.(M.spine)
       |Some _=>pure None
       |None=>and_then(call(neutral context(operand first.(M.head))(operand second.(M.head))))
           (arguments context first.(M.spine)second.(M.spine))end else pure None
   |_,_=>pure None end
 |_,_=>pure None end else pure None.
Definition step q:=match q with
 |convert context first second=>conversion false context first second
 |neutral context first second=>neutrals context first second
 |convert_root context first second=>conversion true context first second
 |yield_normalization=>pure(Some true)end.
Definition attempt context first second:option bool:=
 if E.term_equal first second then Some true else
 if TemplateClosureCanonicalCache.check first&&TemplateClosureCanonicalCache.check second then
 match BoundedRequestMachine.execute step(4*work)(convert_root context(operand(C.fresh first))(operand(C.fresh second)))with
 |Some(Some true)=>Some true|_=>None end else None.
End Computation.
Section Correctness.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 `{backend:template_split_backend declarations universes}
 (stop:kername->Instance.t->bool)(work:nat).
Local Abbreviation reference:=(Untyped.step declarations universes).
Local Abbreviation split:=(@template_split_body declarations universes backend).
Definition valid q:=match q with
 |convert context first second|convert_root context first second=>graph reference(untyped_conv context(M.process_readback first)(M.process_readback second))(Some true)
 |neutral context first second=>graph reference(untyped_neutral context(M.process_readback first)(M.process_readback second))(Some true)
 |yield_normalization=>True end.
Definition models{X:Type}(tree:orec request response X)(answer:X):=
 BoundedRequestMachine.models(fun q a=>a=Some true->valid q)tree answer.
Lemma call_sound q:models(call q)(Some true)->valid q.
Proof.
 unfold call;intro found;depelim found;apply BoundedRequestMachine.models_ret in found;subst;now apply H.
Qed.
Lemma and_then_sound first second:models(and_then first second)(Some true)->
 models first(Some true)/\models second(Some true).
Proof.
 unfold and_then;intro found;apply BoundedRequestMachine.models_bind in found as[answer[called last]].
 destruct answer as[[|]|];[split;assumption| |];
 apply BoundedRequestMachine.models_ret in last;discriminate.
Qed.
Lemma positive_sound answer:models(positive answer)(Some true)->answer=Some true.
Proof.
 destruct answer as[[|]|];cbn[positive];intro found;try reflexivity;
 apply BoundedRequestMachine.models_ret in found;discriminate.
Qed.
Lemma configuration_exact p:M.configuration_readback(configuration p)=M.process_readback p.
Proof. destruct p as[focus prefix];destruct prefix;reflexivity. Qed.
Lemma operand_exact c:M.process_readback(operand c)=C.readback c.
Proof. reflexivity. Qed.
Lemma fast_environment_sound first second:fast_environment first second=true->first=second.
Proof.
 unfold fast_environment;destruct(E.identity_hint first second)eqn:physical.
 - intros _;now apply E.identity_hint_sound.
 - destruct first,second;try discriminate;intro equal;apply Nat.eqb_eq in equal;now subst.
Qed.
Lemma fast_closure_unfold first second:
 fast_closure first second=
 if E.identity_hint first second then true else match first,second with
 |C.code body environment,C.code other tail=>E.identity_hint body other&&fast_environment environment tail
 |C.variable index,C.variable other=>Nat.eqb index other
 |C.relocated amount cutoff value,C.relocated other cut tail=>
    Nat.eqb amount other&&Nat.eqb cutoff cut&&fast_closure value tail
 |_,_=>false end.
Proof. destruct first,second;reflexivity. Qed.
Lemma fast_closure_sound first second:fast_closure first second=true->first=second.
Proof.
 revert first second;fix IH 1;intros first second;rewrite fast_closure_unfold.
 destruct(E.identity_hint first second)eqn:physical.
 - intros _;now apply E.identity_hint_sound.
 - destruct first as[body environment|index|amount cutoff value];
   destruct second as[other tail|ordinal|shift cut rest].
   + change(E.identity_hint body other&&fast_environment environment tail=true->
      C.code body environment=C.code other tail).
     intro found;apply andb_true_iff in found as[bodies environments].
     apply E.identity_hint_sound in bodies;apply fast_environment_sound in environments;now subst.
   + discriminate.
   + discriminate.
   + discriminate.
   + intro found;apply Nat.eqb_eq in found;now subst.
   + discriminate.
   + discriminate.
   + discriminate.
   + intro found;apply andb_true_iff in found as[metadata values].
     apply andb_true_iff in metadata as[amounts cuts].
     apply Nat.eqb_eq in amounts;apply Nat.eqb_eq in cuts;apply IH in values;now subst.

Qed.
Lemma fast_fields_sound first second:fast_fields first second=true->first=second.
Proof.
 induction first as[|x xs IH]in second|-*;destruct second as[|y ys];cbn[fast_fields];try discriminate;try reflexivity.
 intro found;apply andb_true_iff in found as[heads tails];apply fast_closure_sound in heads;apply IH in tails;now subst.
Qed.
Lemma fast_processes_sound first second:
 fast_processes first second=true->M.process_readback first=M.process_readback second.
Proof.
 unfold fast_processes;intro found;apply andb_true_iff in found as[heads tails].
 apply fast_closure_sound in heads;apply fast_fields_sound in tails.
 unfold M.process_readback;now rewrite heads tails.
Qed.
Lemma normalized_equal_sound deep first second:
 normalized_equal work deep first second=true->M.process_readback first=M.process_readback second.
Proof. unfold normalized_equal;destruct deep;[apply V.processes_sound|apply fast_processes_sound]. Qed.
Lemma eta_exact p:M.process_readback(eta p)=Ast.mkApps(Ast.lift 1 0(M.process_readback p))[tRel 0].
Proof.
 unfold eta,M.process_readback;cbn[M.head M.spine];rewrite map_app map_map C.relocate_exact.
 rewrite TemplateClosureSubstitution.lift_mkApps TemplateClosureSubstitution.mkApps_assoc.
 f_equal;f_equal;rewrite map_map;apply map_ext;intro c;apply C.relocate_exact.
Qed.
Lemma pair_graph context first second certificate:
 Memo.pair_states declarations universes context stop work(configuration first)(configuration second)=Some certificate->
 graph reference(untyped_local(request_whnf context(M.process_readback first)))(Some(M.process_readback(fst(proj1_sig certificate))))/\
 graph reference(untyped_local(request_whnf context(M.process_readback second)))(Some(M.process_readback(snd(proj1_sig certificate)))).
Proof.
 intros _;destruct certificate as[[first_answer second_answer][first_correct second_correct]];cbn.
 assert(forall t,split(split_local(request_whnf context t))=TemplateSplit.step declarations universes(split_local(request_whnf context t)))as rules.
 { intro t;apply template_split_body_step;reflexivity. }
 split;apply UntypedEnvironment.transfer_local;
 [pose proof(first_correct split rules)as sound|pose proof(second_correct split rules)as sound];
 now rewrite configuration_exact in sound.
Qed.
Lemma certificate_graph context first second
 (certificate:sig(fun p:M.process*M.process=>
 TemplateEnvironmentMemoTypes.certified declarations universes context(configuration first)(fst p)/\
 TemplateEnvironmentMemoTypes.certified declarations universes context(configuration second)(snd p))):
 graph reference(untyped_local(request_whnf context(M.process_readback first)))(Some(M.process_readback(fst(proj1_sig certificate))))/\
 graph reference(untyped_local(request_whnf context(M.process_readback second)))(Some(M.process_readback(snd(proj1_sig certificate)))).
Proof.
 destruct certificate as[[first_answer second_answer][first_correct second_correct]];cbn.
 assert(forall t,split(split_local(request_whnf context t))=TemplateSplit.step declarations universes(split_local(request_whnf context t)))as rules.
 { intro t;apply template_split_body_step;reflexivity. }
 split;apply UntypedEnvironment.transfer_local;
 [pose proof(first_correct split rules)as sound|pose proof(second_correct split rules)as sound];
 now rewrite configuration_exact in sound.
Qed.
Lemma reduced_heads context first second first_value second_value:
 Untyped.template_relevance declarations context first=Some Relevant->template_native_disjoint first second=false->
 graph reference(untyped_local(request_whnf context first))(Some first_value)->
 graph reference(untyped_local(request_whnf context second))(Some second_value)->
 orec_returns reference(Untyped.head_step declarations universes context first_value second_value)(Some true)->
 graph reference(untyped_conv context first second)(Some true).
Proof.
 intros relevant binary left right heads;unfold graph;apply orec_returns_graph.
 change(orec_returns reference(Untyped.conv_step declarations universes context first second)(Some true)).
 unfold Untyped.conv_step;destruct(template_partial_shortcut first second);[constructor|].
 unfold Untyped.is_proof;rewrite relevant;cbn[Untyped.bind Untyped.pure];rewrite binary.
 cbn[Untyped.whnf Untyped.bind];rewrite(UntypedEnvironment.known_call _ _ _ _ _ _ left).
 cbn[Untyped.bind];rewrite(UntypedEnvironment.known_call _ _ _ _ _ _ right).
 cbn[Untyped.bind];destruct(template_partial_shortcut first_value second_value);[constructor|exact heads].
Qed.
Lemma under_sound context name domain first second:
 models(under work context name domain first second)(Some true)->
 valid(convert(Ast.Env.vass name(C.readback domain)::context)first second).
Proof.
 unfold under;destruct(R.run work domain)as[raw|]eqn:reified.
 - intro found;apply call_sound in found;rewrite(R.run_exact _ _ _ reified);exact found.
 - intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
Qed.
Lemma arguments_sound context first second:
 models(arguments context first second)(Some true)->
 orec_returns reference(Untyped.all_conv context(map C.readback first)(map C.readback second))(Some true).
Proof.
 induction first as[|x xs IH]in second|-*;destruct second as[|y ys];cbn[arguments].
 - intros _;constructor.
 - intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
 - intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
 - intro found;apply and_then_sound in found as[called rest];apply call_sound in called.
   cbn[valid operand_exact]in called.
   cbn[map Untyped.all_conv Untyped.and_then Untyped.conv Untyped.bind].
   econstructor;[exact called|exact(IH _ rest)].
Qed.
Lemma empty_view_exact p h:empty_view work p=Some h->V.head_readback h=M.process_readback p.
Proof.
 destruct p as[focus prefix];unfold empty_view,M.process_readback;cbn.
 destruct prefix;[apply V.view_exact|discriminate].
Qed.
Lemma infer_type_sound context p inferred:infer_type declarations universes stop work context p=Some inferred->
 exists A,
 graph reference(untyped_local(request_infer context(M.process_readback p)))(Some A)/\
 graph reference(untyped_local(request_whnf context A))(Some(M.process_readback inferred)).
Proof.
 unfold infer_type;destruct(R.process work p)as[raw|]eqn:reified;[|discriminate].
 destruct(BoundedRequestMachine.execute split work(split_local(request_infer context raw)))as[[A|]|]eqn:typed;try discriminate.
 destruct(TemplateClosureCanonicalCache.check A)eqn:canonical;[|discriminate].
 destruct(fst(Memo.run declarations universes context stop work(M.seeking(C.fresh A)[])
   (TemplateEnvironmentMemoState.empty declarations universes context)))as[[answer correct]|]eqn:reduced;[|discriminate].
 cbn[proj1_sig];intro found;injection found as <-;exists A;split.
 - rewrite(R.process_exact _ _ _ reified);apply UntypedEnvironment.transfer_local;now apply BoundedRequestMachine.execute_sound in typed.
 - apply UntypedEnvironment.transfer_local.
   assert(forall t,split(split_local(request_whnf context t))=TemplateSplit.step declarations universes(split_local(request_whnf context t)))as rules.
   { intro t;apply template_split_body_step;reflexivity. }
   pose proof(correct split rules)as sound;cbn[M.configuration_readback]in sound.
   rewrite TemplateClosureCanonicalCache.check_exact in canonical.
   rewrite(C.fresh_exact _ canonical)in sound;exact sound.
Qed.
Lemma classify_exact p:S.nonapplication work p.(M.head)=true->
 term_form(M.process_readback p)=map_form C.readback(classify work p).
Proof.
 destruct p as[focus prefix];unfold classify,M.process_readback;cbn[M.head M.spine].
 destruct prefix as[|arg prefix].
 - intro flat;destruct(V.view work focus)as[h|]eqn:seen.
   2:{ unfold S.nonapplication in flat;rewrite seen in flat;discriminate. }
   cbn[map Ast.mkApps];rewrite <-(V.view_exact _ _ _ seen).
   destruct h;cbn[V.head_readback map_form term_form];try reflexivity.
   + unfold S.nonapplication in flat;rewrite seen in flat;discriminate.
   + pose proof(S.boundary_atom _ _ _ seen)as atomic;destruct value;try reflexivity;discriminate atomic.
 - intros _;destruct(C.readback focus);reflexivity.
Qed.
Definition raw_heads context first second(first_form second_form:form term):Untyped.action bool:=
 match first_form,second_form with
 |function_form name domain content,function_form _ _ other=>Untyped.conv(Ast.Env.vass name domain::context)content other
 |function_form name domain content,_=>Untyped.conv(Ast.Env.vass name domain::context)content(Ast.mkApps(TemplateSyntaxSharing.shared_lift 1 0 second)[tRel 0])
 |_,function_form name domain content=>Untyped.conv(Ast.Env.vass name domain::context)(Ast.mkApps(TemplateSyntaxSharing.shared_lift 1 0 first)[tRel 0])content
 |product_form name domain content,product_form other other_domain other_content=>
   if eqb name.(binder_relevance)other.(binder_relevance)then
    Untyped.and_then(Untyped.conv context domain other_domain)(fun _=>Untyped.conv(Ast.Env.vass name domain::context)content other_content)
   else Untyped.pure(Some false)
 |sort_form first_sort,sort_form second_sort=>Untyped.pure(universes.(template_sort_compare)first_sort second_sort)
 |product_form _ _ _,_|_,product_form _ _ _|sort_form _,_|_,sort_form _=>Untyped.pure(Some false)
 |_,_=>Untyped.head_default declarations context first second end.
Lemma head_dispatch context first second:
 Untyped.head_step declarations universes context first second=
 raw_heads context first second(term_form first)(term_form second).
Proof. destruct first;destruct second;reflexivity. Qed.
Lemma product_application function args name domain content:
 Ast.mkApps function args=tProd name domain content->args=[]/\function=tProd name domain content.
Proof. destruct args;[intro found;split;[reflexivity|exact found]|];destruct function;discriminate. Qed.
Lemma type_product_exact p name domain content:
 type_view declarations work p=Some(Some(name,domain,content))->
 M.process_readback p=tProd name(C.readback domain)(C.readback content).
Proof.
 destruct p as[focus prefix];unfold type_view;cbn[M.head M.spine].
 destruct(S.nonapplication work focus);[|discriminate].
 destruct(V.view work focus)as[h|]eqn:seen;
 try(destruct prefix;discriminate).
 destruct h;try(destruct prefix;discriminate).
 destruct prefix;[|discriminate];intro found;injection found as <- <- <-.
 unfold M.process_readback;cbn;rewrite <-(V.view_exact _ _ _ seen);reflexivity.
 all:destruct value;try(destruct prefix;discriminate).
 all:destruct(template_inductive declarations ind)as[[mutual body]|];try(destruct prefix;discriminate).
 all:destruct(template_eta_record body);destruct prefix;discriminate.
Qed.
Lemma type_ordinary_exact p:type_view declarations work p=Some None->
 (forall name domain content,M.process_readback p<>tProd name domain content)/\
 Untyped.record_projections_of declarations(M.process_readback p)=None.
Proof.
 destruct p as[focus prefix];unfold type_view;cbn[M.head M.spine].
 destruct(S.nonapplication work focus)eqn:flat;[|discriminate].
 pose proof(S.nonapplication_exact _ _ flat)as flat_term.
 destruct(V.view work focus)as[h|]eqn:seen.
 2:{ unfold S.nonapplication in flat;rewrite seen in flat;discriminate. }
 intro found;split.
 - intros name domain content impossible.
   destruct(product_application(C.readback focus)(map C.readback prefix)name domain content impossible)as[empty head_product].
   clear impossible;rename head_product into impossible.
   destruct prefix as[|arg prefix];[|discriminate empty].
   rewrite <-(V.view_exact _ _ _ seen)in impossible.
   destruct h;cbn[V.head_readback]in impossible;try discriminate.
   + unfold S.nonapplication in flat;rewrite seen in flat;discriminate.
   + pose proof(S.boundary_atom _ _ _ seen)as atomic;destruct value;discriminate.
 - unfold Untyped.record_projections_of,M.process_readback;cbn[M.head M.spine].
   assert(negb(Ast.isApp(C.readback focus))=true)as not_app by now rewrite flat_term.
   rewrite(AstUtils.decompose_app_mkApps _ _ not_app).
   rewrite <-(V.view_exact _ _ _ seen);destruct h;cbn[V.head_readback];try reflexivity.
   + unfold S.nonapplication in flat;rewrite seen in flat;discriminate.
   + destruct value;try reflexivity.
     destruct(template_inductive declarations ind)as[[mutual body]|]eqn:lookup;[|reflexivity].
     destruct(template_eta_record body)eqn:eta_record;[discriminate found|reflexivity].
Qed.
Lemma without_product{X:Type}(t:term)(product:binder_annot name->term->term->X)(other:X):
 (forall name domain content,t<>tProd name domain content)->
 (match t with tProd name domain content=>product name domain content|_=>other end)=other.
Proof. intro excluded;destruct t;try reflexivity;exfalso;eapply excluded;reflexivity. Qed.
Lemma conv_returns context first second:
 graph reference(untyped_conv context first second)(Some true)->
 orec_returns reference(Untyped.conv context first second)(Some true).
Proof. intro called;cbn[Untyped.conv];econstructor;[exact called|constructor]. Qed.
Lemma neutral_returns context first second:
 graph reference(untyped_neutral context first second)(Some true)->
 orec_returns reference(Untyped.neutral context first second)(Some true).
Proof. intro called;cbn[Untyped.neutral];econstructor;[exact called|constructor]. Qed.
Lemma default_sound context first second:
 models(default declarations universes stop work context first second)(Some true)->
 orec_returns reference(Untyped.head_default declarations context(M.process_readback first)(M.process_readback second))(Some true).
Proof.
 unfold default;destruct(infer_type declarations universes stop work context first)as[inferred|]eqn:typed.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 destruct(type_view declarations work inferred)as[shape|]eqn:classified.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 intro found;destruct(infer_type_sound _ _ _ typed)as[A[infer_correct reduce_correct]].
 unfold Untyped.head_default;cbn[Untyped.infer Untyped.bind];rewrite(UntypedEnvironment.known_call _ _ _ _ _ _ infer_correct).
 cbn[Untyped.whnf Untyped.bind];rewrite(UntypedEnvironment.known_call _ _ _ _ _ _ reduce_correct).
 cbn[Untyped.bind];destruct shape as[[[name domain]content]|].
 - rewrite(type_product_exact _ _ _ _ classified).
   apply under_sound in found;cbn[valid]in found;repeat rewrite eta_exact in found.
   repeat rewrite TemplateSyntaxSharing.shared_lift_exact;apply conv_returns;exact found.
 - destruct(type_ordinary_exact _ classified)as[nonproduct nonrecord].
   rewrite(without_product _ _ _ nonproduct)nonrecord.
   apply neutral_returns;exact(call_sound _ found).
Qed.
Lemma heads_sound context first second:
 models(heads declarations universes stop work context first second)(Some true)->
 orec_returns reference(Untyped.head_step declarations universes context(M.process_readback first)(M.process_readback second))(Some true).
Proof.
 unfold heads;destruct(S.nonapplication work first.(M.head)&&S.nonapplication work second.(M.head))eqn:flat.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 apply andb_true_iff in flat as[first_flat second_flat].
 rewrite head_dispatch(classify_exact _ first_flat)(classify_exact _ second_flat).
 unfold heads_unchecked;destruct(classify work first)as[name domain content|name domain content|first_sort|];
 destruct(classify work second)as[other other_domain other_content|other other_domain other_content|second_sort|];
 cbn[map_form raw_heads];intro found.
 all:try solve[apply BoundedRequestMachine.models_ret in found;discriminate].
 all:try solve[
   apply under_sound in found;cbn[valid]in found;repeat rewrite eta_exact in found;
   repeat rewrite TemplateSyntaxSharing.shared_lift_exact;apply conv_returns;exact found].
 - destruct(eqb name.(binder_relevance)other.(binder_relevance))eqn:relevant.
   + apply and_then_sound in found as[domain_compared bodies_compared].
     apply call_sound in domain_compared;apply under_sound in bodies_compared.
     cbn[valid]in domain_compared,bodies_compared.
     cbn[Untyped.and_then Untyped.conv Untyped.bind].
     econstructor;[exact domain_compared|].
     cbn[Untyped.conv];econstructor;[exact bodies_compared|constructor].
   + apply BoundedRequestMachine.models_ret in found;discriminate.
 - apply positive_sound in found;rewrite found;constructor.
 - now apply default_sound.
Qed.
Lemma application_exact function args:Ast.isApp function=false->args<>[]->
 Ast.mkApps function args=tApp function args.
Proof. intros flat nonempty;destruct args;[contradiction|];destruct function;try reflexivity;discriminate flat. Qed.
Lemma neutral_step_graph context first second:
 orec_returns reference(Untyped.neutral_step declarations universes context first second)(Some true)->
 graph reference(untyped_neutral context first second)(Some true).
Proof. intro found;unfold graph;apply orec_returns_graph;exact found. Qed.
Lemma neutrals_sound context first second:
 models(neutrals declarations universes work context first second)(Some true)->valid(neutral context first second).
Proof.
 destruct first as[first_focus first_prefix];destruct second as[second_focus second_prefix].
 unfold neutrals;cbn[M.head M.spine].
 destruct(S.nonapplication work first_focus&&S.nonapplication work second_focus)eqn:flat.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 apply andb_true_iff in flat as[first_flat second_flat].
 destruct(R.run work first_focus)as[first_raw|]eqn:first_reified.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 destruct(R.run work second_focus)as[second_raw|]eqn:second_reified.
 2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
 pose proof(R.run_exact _ _ _ first_reified)as first_exact.
 pose proof(R.run_exact _ _ _ second_reified)as second_exact.
 pose proof(S.nonapplication_exact _ _ first_flat)as first_not_app.
 pose proof(S.nonapplication_exact _ _ second_flat)as second_not_app.
 rewrite first_exact in first_not_app;rewrite second_exact in second_not_app.
 cbn[valid];unfold M.process_readback;cbn[M.head M.spine];rewrite first_exact second_exact.
 destruct first_prefix as[|x xs];destruct second_prefix as[|y ys].
 - cbn[Ast.mkApps map];destruct(Untyped.neutral_step declarations universes context first_raw second_raw)as[answer|guard continuation|query continuation]eqn:original;
   intro found;try solve[apply BoundedRequestMachine.models_ret in found;discriminate].
   apply positive_sound in found;apply neutral_step_graph;rewrite original found;constructor.
 - intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
 - intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
 - destruct(Nat.eqb(length(x::xs))(length(y::ys)))eqn:arity.
   2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
   assert(map C.readback(x::xs)<>[])as first_nonempty by discriminate.
   assert(map C.readback(y::ys)<>[])as second_nonempty by discriminate.
   rewrite(application_exact _ _ first_not_app first_nonempty)(application_exact _ _ second_not_app second_nonempty).
   intro found;apply neutral_step_graph;unfold Untyped.neutral_step.
   destruct(template_partial_shortcut(tApp first_raw(map C.readback(x::xs)))(tApp second_raw(map C.readback(y::ys)))&&
     Untyped.untyped_stuck(tApp first_raw(map C.readback(x::xs)))&&Untyped.untyped_stuck(tApp second_raw(map C.readback(y::ys))));[constructor|].
   change(Nat.eqb(length xs)(length ys)=true)in arity.
   cbn;rewrite !map_length arity.
   destruct(Untyped.global_heads universes first_raw second_raw)as[[[|]|]|]eqn:global.
   + apply arguments_sound in found;exact found.
   + apply BoundedRequestMachine.models_ret in found;discriminate.
   + apply BoundedRequestMachine.models_ret in found;discriminate.
   + apply and_then_sound in found as[head_compared rest];apply call_sound in head_compared.
     change(graph reference(untyped_neutral context(M.process_readback(operand first_focus))
       (M.process_readback(operand second_focus)))(Some true))in head_compared.
     rewrite !operand_exact first_exact second_exact in head_compared.
     apply arguments_sound in rest.
     cbn[Untyped.and_then Untyped.neutral Untyped.bind];econstructor;[exact head_compared|exact rest].
Qed.
Lemma process_relevance context p:
 Untyped.template_relevance declarations context(M.process_readback p)=
 Untyped.template_relevance declarations context(C.readback p.(M.head)).
Proof. unfold M.process_readback;apply UntypedEnvironmentRelevance.relevance_apps. Qed.
Lemma convertible_equal context first second:first=second->
 graph reference(untyped_conv context first second)(Some true).
Proof.
 intro equal;subst second;apply UntypedEnvironment.syntactic_accepts.
 exact(@ReflectEq.eqb_refl term template_term_reflect first).
Qed.
Lemma conversion_sound deep context first second:
 models(conversion declarations universes stop work deep context first second)(Some true)->valid(convert context first second).
Proof.
 unfold conversion;destruct(fast_processes first second)eqn:equal.
 - intros _;apply convertible_equal;now apply fast_processes_sound in equal.
 - destruct(UntypedEnvironmentRelevance.inspect declarations work context first.(M.head))as[[|]|]eqn:relevance.
   + destruct(orb(S.process_nonnatural work first)(S.process_nonnatural work second))eqn:binary.
     2:{ intro found;apply BoundedRequestMachine.models_ret in found;discriminate. }
     intro normalized_tree;apply BoundedRequestMachine.models_bind in normalized_tree as[certificate[normalizing found]].
     destruct certificate as[[[first_value second_value]correct]|].
     2:{ apply BoundedRequestMachine.models_ret in found;discriminate. }
     cbn[proj1_sig fst snd]in found.
     pose proof(UntypedEnvironmentRelevance.inspect_exact _ _ _ _ _ relevance)as relevant.
     rewrite <-process_relevance in relevant.
     apply S.disjoint_false in binary.
     destruct(certificate_graph context first second(@exist _ _ (first_value,second_value)correct))as[first_correct second_correct].
     cbn[proj1_sig fst snd]in first_correct,second_correct.
     destruct(normalized_equal work deep first_value second_value)eqn:normalized.
     * apply normalized_equal_sound in normalized.
       eapply UntypedEnvironment.reduced_equal;[exact relevant|exact binary|exact first_correct|].
       rewrite normalized;exact second_correct.
     * eapply reduced_heads;[exact relevant|exact binary|exact first_correct|exact second_correct|].
       now apply heads_sound.
   + intros _;apply UntypedEnvironment.irrelevant_accepts.
     rewrite process_relevance;now apply UntypedEnvironmentRelevance.inspect_exact in relevance.
   + intro found;apply BoundedRequestMachine.models_ret in found;discriminate.
Qed.
Lemma step_model q answer:models(step declarations universes stop work q)answer->answer=Some true->valid q.
Proof. intros found equal;subst answer;destruct q;[eapply(conversion_sound false);exact found|now apply neutrals_sound|eapply(conversion_sound true);exact found|exact I]. Qed.
Theorem attempt_sound context first second answer:
 attempt declarations universes stop work context first second=Some answer->
 graph reference(untyped_conv context first second)(Some answer).
Proof.
 unfold attempt;destruct(E.term_equal first second)eqn:equal.
 - intro found;injection found as <-;apply UntypedEnvironment.syntactic_accepts.
   now rewrite <-E.term_equal_exact.
 - destruct(TemplateClosureCanonicalCache.check first&&TemplateClosureCanonicalCache.check second)eqn:canonical;[|discriminate].
   destruct(BoundedRequestMachine.execute(step declarations universes stop work)(4*work)
     (convert_root context(operand(C.fresh first))(operand(C.fresh second))))as[[[|]|]|]eqn:executed;try discriminate.
   intro found;injection found as <-.
   pose proof(BoundedRequestMachine.execute_model(step declarations universes stop work)
     (fun q a=>a=Some true->valid q)step_model(4*work)
     (convert_root context(operand(C.fresh first))(operand(C.fresh second)))(Some true)executed eq_refl)as sound.
   apply andb_true_iff in canonical as[first_canonical second_canonical].
   rewrite TemplateClosureCanonicalCache.check_exact in first_canonical.
   rewrite TemplateClosureCanonicalCache.check_exact in second_canonical.
   change(graph reference(untyped_conv context(M.process_readback(operand(C.fresh first)))
      (M.process_readback(operand(C.fresh second))))(Some true))in sound.
   rewrite !operand_exact(C.fresh_exact _ first_canonical)(C.fresh_exact _ second_canonical)in sound;exact sound.
Qed.
End Correctness.
End UntypedEnvironmentRecursive.
