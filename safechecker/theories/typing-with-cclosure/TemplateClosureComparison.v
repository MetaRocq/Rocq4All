(* Distributed under the terms of the MIT license. *)
(** Positive equality certificates for suspended syntax.  The work list bounds
    actual closure comparisons, rather than independently bounding every path.
    A failed attempt is a decline, never a negative conversion answer. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Reflect.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateClosureSyntax TemplateClosureKernel.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateClosure.
Module TemplateClosureComparison.

(** Expose a syntactic constructor without reducing beta/zeta redexes or
    reading back the children.  Flattened applications and redirects require
    another exact exposure; unsupported suspended boundaries decline. *)
Fixpoint view budget c : option head :=
 match budget with
 |0=>None
 |S budget=>match expose c with
   |redirect next=>view budget next
   |happ true _ _=>match TemplateClosureKernel.normalize_application c with
     |Some next=>view budget next|None=>None end
   |deferred _=>None
   |h=>Some h
   end
 end.
Lemma view_exact budget c h : view budget c=Some h -> head_readback h=readback c.
Proof.
 induction budget as[|budget IH]in c,h|-*;[discriminate|].
 cbn[view]. pose proof(expose_exact c)as same.
 destruct(expose c);try(intro found;injection found as <-;exact same).
 - destruct flatten;[|intro found;injection found as <-;exact same].
   destruct(TemplateClosureKernel.normalize_application c)as[next|]eqn:moved;[|discriminate].
   intro found;rewrite(IH next h found). now apply TemplateClosureKernel.normalize_application_exact.
 - intro found;rewrite(IH value h found);exact same.
 - discriminate.
Qed.
Definition plain h := match h with happ true _ _|redirect _|deferred _=>False|_=>True end.
Lemma view_plain budget c h : view budget c=Some h -> plain h.
Proof.
 induction budget as[|budget IH]in c,h|-*;[discriminate|].
 cbn[view];destruct(expose c);try(intro found;injection found as <-;exact I).
 - destruct flatten;[|intro found;injection found as <-;exact I].
   destruct(TemplateClosureKernel.normalize_application c);[apply IH|discriminate].
 - apply IH.
 - discriminate.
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
 |happ false f xs,happ false g ys=>option_map(cons(f,g))(pairs xs ys)
 |hproj p v,hproj q w=>if eqb p q then Some[(v,w)]else None
 |boundary t,boundary u=>if leaf t && eqb_template_term t u then Some []else None
 |_,_=>None
 end.
Lemma heads_sound h k todo : heads h k=Some todo ->
 Forall agrees todo -> head_readback h=head_readback k.
Proof.
 destruct h;destruct k;cbn[heads];try destruct flatten;try destruct flatten0;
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

Definition obligations budget left right :=
 match view budget left,view budget right with
 |Some h,Some k=>heads h k|_,_=>None
 end.
Lemma obligations_sound budget left right todo : obligations budget left right=Some todo ->
 Forall agrees todo -> readback left=readback right.
Proof.
 unfold obligations.
 repeat match goal with |-context[view ?b ?c]=>let seen:=fresh "seen" in destruct(view b c)eqn:seen end;
 try discriminate;
 intros found equal;pose proof(heads_sound _ _ _ found equal)as same;
 repeat match goal with seen:view _ _=Some _|-_=>rewrite(view_exact _ _ _ seen)in same;clear seen end;
 exact same.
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
End TemplateClosureComparison.
