(* Distributed under the terms of the MIT license. *)
(** Positive equality under arbitrary captured environments, without readback. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Reflect.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateClosureEnvironment TemplateEnvironmentClosure
 TemplateEnvironmentEquality TemplateEnvironmentMachine.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateClosureEnvironment.
Module TemplateEnvironmentComparison.
Inductive head:=
 |hrel(index:nat)
 |hlambda(name:binder_annot name)(domain body:closure)
 |hprod(name:binder_annot name)(domain body:closure)
 |hlet(name:binder_annot name)(value domain body:closure)
 |hcast(value:closure)(kind:cast_kind)(domain:closure)
 |happ(function:closure)(arguments:list closure)
 |hproj(projection:projection)(value:closure)
 |boundary(value:term).
Definition head_readback h:=match h with
 |hrel index=>tRel index
 |hlambda name domain body=>tLambda name(readback domain)(readback body)
 |hprod name domain body=>tProd name(readback domain)(readback body)
 |hlet name value domain body=>tLetIn name(readback value)(readback domain)(readback body)
 |hcast value kind domain=>tCast(readback value)kind(readback domain)
 |happ function arguments=>Ast.mkApps(readback function)(map readback arguments)
 |hproj projection value=>tProj projection(readback value)
 |boundary value=>value end.
Fixpoint view work c:=match work with
 |0=>None
 |S work=>match c with
   |variable index=>Some(hrel index)
   |relocated _ _ _=>None
   |code body environment=>match body with
     |tRel index=>view work(lookup index environment)
     |tLambda name domain body=>Some(hlambda name(make domain environment)(make body(under_binder environment)))
     |tProd name domain body=>Some(hprod name(make domain environment)(make body(under_binder environment)))
     |tLetIn name value domain body=>Some(hlet name(make value environment)(make domain environment)(make body(under_binder environment)))
     |tCast value kind domain=>Some(hcast(make value environment)kind(make domain environment))
     |tApp function arguments=>Some(happ(make function environment)(map(fun t=>make t environment)arguments))
     |tProj projection value=>Some(hproj projection(make value environment))
     |tVar _|tSort _|tConst _ _|tInd _ _|tConstruct _ _ _|tInt _|tFloat _|tString _|tNat _ _=>Some(boundary body)
     |_=>None end end end.
Lemma binder_values environment body:instantiate(values(under_binder environment))0 body=instantiate(values environment)1 body.
Proof. exact(under_binder_exact body environment). Qed.
Lemma view_exact work c h:view work c=Some h->head_readback h=readback c.
Proof.
 induction work as[|work IH]in c,h|-*;[discriminate|].
 destruct c as[body environment|index|amount cutoff value];cbn[view];try discriminate.
 - destruct body;cbn[view];try discriminate;
   try(intro found;injection found as <-;cbn[head_readback];
    rewrite ?make_exact ?binder_values;
    cbn[readback instantiate];try reflexivity).
   + intro found;rewrite(IH _ _ found)lookup_exact.
     cbn[readback instantiate];now rewrite Nat.sub_0_r syntax_zero_lift.
   + rewrite map_map;f_equal;apply map_ext;intro t;apply make_exact.
 - intro found;injection found as <-;reflexivity.
Qed.
Definition agrees (pair:closure*closure) := readback(fst pair)=readback(snd pair).
Fixpoint pairs (xs ys:list closure) : option(list(closure*closure)) :=
 match xs,ys with
 |[],[]=>Some []
 |x::xs,y::ys=>option_map(cons(x,y))(pairs xs ys)
 |_,_=>None
 end.
Lemma pairs_sound xs ys todo : pairs xs ys=Some todo ->
 Forall agrees todo -> map readback xs=map readback ys.
Proof.
 induction xs as[|x xs IH]in ys,todo|-*;destruct ys as[|y ys];cbn[pairs];try discriminate.
 - intros same _;reflexivity.
 - destruct(pairs xs ys)as[rest|]eqn:paired;[|discriminate].
   intro same;injection same as <-;intro equal;inversion equal;subst.
   cbn[map];f_equal;[assumption|now apply(IH ys rest)].
Qed.

Definition leaf t := match t with
 |tVar _|tSort _|tConst _ _|tInd _ _|tConstruct _ _ _|tInt _|tFloat _|tString _|tNat _ _=>true
 |_=>false end.
Definition heads (h k:head) : option(list(closure*closure)) :=
 match h,k with
 |hrel i,hrel j=>if Nat.eqb i j then Some [] else None
 |hlambda na a b,hlambda nb a' b'|hprod na a b,hprod nb a' b'=>
   if eqb na nb then Some[(a,a');(b,b')]else None
 |hlet na v a b,hlet nb v' a' b'=>
   if eqb na nb then Some[(v,v');(a,a');(b,b')]else None
 |hcast v kind a,hcast v' kind' a'=>
   if eqb kind kind' then Some[(v,v');(a,a')]else None
 |happ f xs,happ g ys=>option_map(cons(f,g))(pairs xs ys)
 |hproj p v,hproj q w=>if eqb p q then Some[(v,w)]else None
 |boundary t,boundary u=>if leaf t && eqb_template_term t u then Some []else None
 |_,_=>None
 end.
Lemma heads_sound h k todo : heads h k=Some todo ->
 Forall agrees todo -> head_readback h=head_readback k.
Proof.
 destruct h;destruct k;cbn[heads];
 cbn[heads];try discriminate.
 all:try(match goal with|-context[Nat.eqb ?i ?j]=>destruct(Nat.eqb i j)eqn:same end;
   [apply Nat.eqb_eq in same;subst;intros;reflexivity|discriminate]).
 all:try(match goal with|-context[eqb ?i ?j]=>destruct(eqb i j)eqn:same end;
   [apply ReflectEq.eqb_eq in same;subst|discriminate]).
 all:try(intro found;injection found as <-;intro equal;
   repeat match goal with h:Forall _ (_::_)|-_=>inversion h;clear h end;
   unfold agrees in *;cbn[fst snd]in *;cbn[head_readback];congruence).
 - destruct(pairs arguments arguments0)as[rest|]eqn:paired;[|discriminate].
   intro found;injection found as <-;intro equal;inversion equal;subst.
   unfold agrees in *;cbn[fst snd]in *;cbn[head_readback];f_equal;[assumption|now apply(pairs_sound _ _ _ paired)].
 - destruct(leaf value);[cbn|discriminate].
   destruct(eqb_template_term value value0)eqn:same;[|discriminate].
   destruct(eqb_template_term_spec value value0);[subst;intros;reflexivity|discriminate].
Qed.

Definition obligations budget first second:=
 if TemplateEnvironmentEquality.equal first second then Some[]else
 match view budget first,view budget second with Some h,Some k=>heads h k|_,_=>None end.
Lemma obligations_sound budget first second todo:obligations budget first second=Some todo->
 Forall agrees todo->readback first=readback second.
Proof.
 unfold obligations;destruct(TemplateEnvironmentEquality.equal first second)eqn:equal.
 - apply TemplateEnvironmentEquality.equal_sound in equal;now subst.
 - destruct(view budget first)as[h|]eqn:first_view;[|discriminate].
   destruct(view budget second)as[k|]eqn:second_view;[|discriminate].
   intros found same;pose proof(heads_sound _ _ _ found same)as result.
   now rewrite(view_exact _ _ _ first_view)(view_exact _ _ _ second_view)in result.
Qed.
Fixpoint close budget exposure pending : bool :=
 match pending with
 |[]=>true
 |(first,second)::rest=>match budget with
   |0=>false
   |S budget=>match obligations exposure first second with
     |Some todo=>close budget exposure(todo++rest)|None=>false end
   end
 end.
Lemma close_sound budget exposure pending : close budget exposure pending=true -> Forall agrees pending.
Proof.
 induction budget as[|budget IH]in pending|-*;destruct pending as[|[left right]rest];
 cbn[close];try(intros;exact(Forall_nil agrees));try discriminate.
 destruct(obligations exposure left right)as[todo|]eqn:next;[|discriminate].
 intro equal;apply IH in equal;apply Forall_app in equal as[first last].
 constructor;[now apply(obligations_sound _ _ _ _ next)|exact last].
Qed.
Definition same budget left right := close budget budget[(left,right)].
Theorem same_sound budget left right : same budget left right=true -> readback left=readback right.
Proof. intro equal;apply close_sound in equal;now inversion equal. Qed.
Definition processes budget(first second:TemplateEnvironmentMachine.process):bool:=
 match pairs first.(TemplateEnvironmentMachine.spine)second.(TemplateEnvironmentMachine.spine)with
 |Some rest=>close budget budget((first.(TemplateEnvironmentMachine.head),second.(TemplateEnvironmentMachine.head))::rest)
 |None=>false end.
Lemma processes_sound budget first second:processes budget first second=true->
 TemplateEnvironmentMachine.process_readback first=TemplateEnvironmentMachine.process_readback second.
Proof.
 unfold processes;destruct(pairs _ _)as[rest|]eqn:paired;[|discriminate].
 intro accepted;pose proof(close_sound _ _ _ accepted)as all;inversion all;subst.
 unfold agrees in *;cbn[fst snd]in *;unfold TemplateEnvironmentMachine.process_readback.
 f_equal;[assumption|now apply(pairs_sound _ _ _ paired)].
Qed.
End TemplateEnvironmentComparison.
