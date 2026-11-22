(* Distributed under the terms of the MIT license. *)
(** Bounded reification for context/inference boundaries. Operand comparison
    retains closures; a boundary never performs an unbounded DAG traversal. *)
From MetaRocq.Utils Require Import utils PartialFixpoint BoundedRequestMachine.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateClosureCanonicalCache
 TemplateEnvironmentClosure TemplateEnvironmentComparison TemplateEnvironmentMachine.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentComparison TemplateEnvironmentMachine.
Module TemplateEnvironmentReadback.
Definition action X:=orec closure(fun _=>option term)(option X).
Definition bind{X Y}(tree:action X)(k:X->action Y):action Y:=
 orec_bind tree(fun answer=>match answer with Some value=>k value|None=>o_ret None end).
Definition call c:action term:=o_rec c o_ret.
Fixpoint fields(cs:list closure):action(list term):=match cs with
 |[]=>o_ret(Some[])
 |c::cs=>bind(call c)(fun value=>bind(fields cs)(fun values=>o_ret(Some(value::values))))end.
Definition fast c:=match c with
 |variable index=>Some(tRel index)
 |code body(identity 0)=>if TemplateClosureCanonicalCache.check body then Some body else None
 |_=>None end.
Lemma fast_exact c value:fast c=Some value->readback c=value.
Proof.
 destruct c as[body environment|index|amount cutoff value0];cbn[fast];try discriminate.
 - destruct environment;try discriminate;destruct offset;try discriminate.
   destruct(TemplateClosureCanonicalCache.check body)eqn:checked;try discriminate.
   intro found;injection found as <-;apply fresh_exact;now rewrite <-TemplateClosureCanonicalCache.check_exact.
 - intro found;now injection found as <-.
Qed.
Definition body exposure c:action term:=match fast c with
 |Some value=>o_ret(Some value)
 |None=>match view exposure c with
   |Some(hrel index)=>o_ret(Some(tRel index))
   |Some(hlambda name domain content)=>bind(call domain)(fun A=>bind(call content)(fun b=>o_ret(Some(tLambda name A b))))
   |Some(hprod name domain content)=>bind(call domain)(fun A=>bind(call content)(fun b=>o_ret(Some(tProd name A b))))
   |Some(hlet name value domain content)=>bind(call value)(fun v=>bind(call domain)(fun A=>bind(call content)(fun b=>o_ret(Some(tLetIn name v A b)))))
   |Some(hcast value kind domain)=>bind(call value)(fun v=>bind(call domain)(fun A=>o_ret(Some(tCast v kind A))))
   |Some(happ function args)=>bind(call function)(fun f=>bind(fields args)(fun args=>o_ret(Some(Ast.mkApps f args))))
   |Some(hproj projection value)=>bind(call value)(fun v=>o_ret(Some(tProj projection v)))
   |Some(boundary value)=>o_ret(Some value)
   |None=>o_ret None end end.
Definition model{X:Type}(tree:action X)(answer:option X):=
 BoundedRequestMachine.models(fun (c:closure)(answer:option term)=>forall value,answer=Some value->readback c=value)tree answer.
Lemma bind_some{X Y:Type}(tree:action X)(k:X->action Y)value:
 model(bind tree k)(Some value)->exists x,model tree(Some x)/\model(k x)(Some value).
Proof.
 unfold bind;intro found;apply BoundedRequestMachine.models_bind in found as[answer[first last]].
 destruct answer as[x|];[exists x;split;assumption|].
 apply BoundedRequestMachine.models_ret in last;discriminate.
Qed.
Lemma call_some c value:model(call c)(Some value)->readback c=value.
Proof.
 unfold call;intro found;depelim found;apply BoundedRequestMachine.models_ret in found;subst;now apply H.
Qed.
Lemma fields_some cs values:model(fields cs)(Some values)->map readback cs=values.
Proof.
 induction cs as[|c cs IH]in values|-*;cbn[fields].
 - intro found;apply BoundedRequestMachine.models_ret in found;now injection found as <-.
 - intro found;apply bind_some in found as[x[first rest]].
   apply bind_some in rest as[xs[tail last]].
   apply BoundedRequestMachine.models_ret in last;injection last as <-.
   cbn[map];now rewrite(call_some _ _ first)(IH _ tail).
Qed.
Lemma body_sound exposure c answer:model(body exposure c)answer->
 forall value,answer=Some value->readback c=value.
Proof.
 intros found value same;subst answer;unfold body in found;destruct(fast c)as[quick|]eqn:fast_seen.
 - apply BoundedRequestMachine.models_ret in found;injection found as <-;now apply fast_exact.
 - destruct(view exposure c)as[h|]eqn:seen.
   + rewrite <-(view_exact _ _ _ seen);destruct h;cbn[head_readback]in *.
     all:repeat match goal with H:model(bind _ _)(Some _)|-_=>apply bind_some in H as[?[? H]]end.
     all:apply BoundedRequestMachine.models_ret in found;injection found as <-.
     all:repeat match goal with H:model(call _)(Some _)|-_=>apply call_some in H end.
     all:repeat match goal with H:model(fields _)(Some _)|-_=>apply fields_some in H end.
     all:congruence.
   + apply BoundedRequestMachine.models_ret in found;discriminate.
Qed.
Definition run work c:=match BoundedRequestMachine.execute(body work)work c with
 |Some answer=>answer|None=>None end.
Theorem run_exact work c value:run work c=Some value->readback c=value.
Proof.
 unfold run;destruct(BoundedRequestMachine.execute(body work)work c)as[answer|]eqn:found;[|discriminate].
 intro same;pose proof(BoundedRequestMachine.execute_model(body work)
   (fun (c:closure)(answer:option term)=>forall value,answer=Some value->readback c=value)
   (body_sound work)work c answer found)as checked;exact(checked value same).
Qed.
Definition process_body(p:TemplateEnvironmentMachine.process):action term:=
 bind(call p.(TemplateEnvironmentMachine.head))(fun function=>
 bind(fields p.(TemplateEnvironmentMachine.spine))(fun arguments=>o_ret(Some(Ast.mkApps function arguments)))).
Lemma process_body_exact p value:model(process_body p)(Some value)->
 TemplateEnvironmentMachine.process_readback p=value.
Proof.
 unfold process_body;intro found;apply bind_some in found as[f[first last]].
 apply bind_some in last as[args[rest last]].
 apply BoundedRequestMachine.models_ret in last;injection last as <-.
 unfold TemplateEnvironmentMachine.process_readback;now rewrite(call_some _ _ first)(fields_some _ _ rest).
Qed.
Definition process work p:=match BoundedRequestMachine.run(body work)work
 (BoundedRequestMachine.current(process_body p)BoundedRequestMachine.halt)with
 |Some answer=>answer|None=>None end.
Theorem process_exact work p value:process work p=Some value->
 TemplateEnvironmentMachine.process_readback p=value.
Proof.
 unfold process;destruct(BoundedRequestMachine.run(body work)work
 (BoundedRequestMachine.current(process_body p)BoundedRequestMachine.halt))as[answer|]eqn:found;[|discriminate].
 intro same;subst answer;apply process_body_exact.
 exact(BoundedRequestMachine.run_model(body work)
 (fun (c:closure)(answer:option term)=>forall value,answer=Some value->readback c=value)
 (body_sound work)work(process_body p)(Some value)found).
Qed.
End TemplateEnvironmentReadback.
