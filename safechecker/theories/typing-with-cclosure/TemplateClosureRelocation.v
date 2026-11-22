(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateClosureSubstitution TemplateClosureEnvironment.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureSubstitution TemplateClosureEnvironment.
Module TemplateClosureRelocation.
(** Moving a captured environment shifts values on lookup, without traversing
    its raw body or any captured syntax. *)
Fixpoint instantiate_lift t n rho k {struct t}:
 Ast.lift n k(instantiate rho k t)=instantiate(fun index=>Ast.lift n 0(rho index))k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 cbn[instantiate Ast.lift];try reflexivity.
 - destruct(Nat.leb k i)eqn:inside;cbn[Ast.lift].
   + pose proof(lift_embedding(rho(i-k))n k 0)as first.
     rewrite Nat.add_0_r in first;rewrite first lift_fusion.
     replace(k+n)with(n+k)by lia;reflexivity.
   + now rewrite inside.
 - f_equal;apply map_compose_checked with(test:=fun _=>true);
   [intros x _;apply instantiate_lift|apply forallb_true].
 - f_equal;apply instantiate_lift.
 - f_equal;apply instantiate_lift.
 - f_equal;apply instantiate_lift.
 - f_equal;apply instantiate_lift.
 - rewrite lift_mkApps(instantiate_lift fn n rho k).
   f_equal;apply map_compose_checked with(test:=fun _=>true);
   [intros x _;apply instantiate_lift|apply forallb_true].
 - f_equal;[|apply instantiate_lift|].
   + apply predicate_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
     * intros x _;apply instantiate_lift.
     * intros x _;apply instantiate_lift.
     * apply predicate_true.
   + apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
     intros b _.
     change(map_branch(Ast.lift n(length(bcontext b)+k))
       (map_branch(instantiate rho(length(bcontext b)+k))b)=
       map_branch(instantiate(fun index=>Ast.lift n 0(rho index))(length(bcontext b)+k))b).
     apply(branch_compose_checked(fun _ _=>true)
       (fun count=>Ast.lift n(count+k))
       (fun count=>instantiate rho(count+k))
       (fun count=>instantiate(fun index=>Ast.lift n 0(rho index))(count+k))).
     * intros count x _;apply instantiate_lift.
     * apply branch_true.
 - f_equal;apply instantiate_lift.
 - f_equal;rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _;apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply instantiate_lift.
   + intros x _;apply instantiate_lift.
   + apply def_true.
 - f_equal;rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _;apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply instantiate_lift.
   + intros x _;apply instantiate_lift.
   + apply def_true.
 - f_equal;try apply instantiate_lift.
   apply map_compose_checked with(test:=fun _=>true);
   [intros x _;apply instantiate_lift|apply forallb_true].
Defined.

Fixpoint map_equal {A B}(f g:A->B)(same:forall x,f x=g x)xs:
 map f xs=map g xs.
Proof. destruct xs as[|x xs];[reflexivity|];cbn;now rewrite(same x)(map_equal A B f g same xs). Defined.
Definition predicate_equal(f1 f2 g1 g2:term->term)
 (first:forall x,f1 x=g1 x)(second:forall x,f2 x=g2 x)p:
 map_predicate id f1 f2 p=map_predicate id g1 g2 p.
Proof. destruct p as[u params context ret inv];unfold map_predicate;cbn.
 rewrite(map_equal f1 g1 first params)(second ret).
 destruct inv as[args|];cbn;[now rewrite(map_equal f1 g1 first args)|reflexivity]. Defined.
Definition def_equal(f1 f2 g1 g2:term->term)
 (first:forall x,f1 x=g1 x)(second:forall x,f2 x=g2 x)d:
 map_def f1 f2 d=map_def g1 g2 d.
Proof. destruct d;unfold map_def;cbn;now rewrite first second. Defined.
Definition branch_equal(f g:term->term)(same:forall x,f x=g x)b:
 map_branch f b=map_branch g b.
Proof. destruct b;unfold map_branch;cbn;now rewrite same. Defined.
Fixpoint instantiate_ext t rho sigma k(same:forall index,rho index=sigma index){struct t}:
 instantiate rho k t=instantiate sigma k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 cbn[instantiate];try reflexivity.
 - destruct(Nat.leb k i);[now rewrite same|reflexivity].
 - f_equal;apply map_equal;intro x;apply instantiate_ext;exact same.
 - f_equal;apply instantiate_ext;exact same.
 - f_equal;apply instantiate_ext;exact same.
 - f_equal;apply instantiate_ext;exact same.
 - f_equal;apply instantiate_ext;exact same.
 - rewrite(instantiate_ext fn rho sigma k same);f_equal;apply map_equal;intro x;apply instantiate_ext;exact same.
 - f_equal;[|apply instantiate_ext;exact same|].
   + apply predicate_equal;intro x;apply instantiate_ext;exact same.
   + apply map_equal;intro b;apply branch_equal;intro x;apply instantiate_ext;exact same.
 - f_equal;apply instantiate_ext;exact same.
 - f_equal;apply map_equal;intro d;apply def_equal;intro x;apply instantiate_ext;exact same.
 - f_equal;apply map_equal;intro d;apply def_equal;intro x;apply instantiate_ext;exact same.
 - f_equal;try(apply instantiate_ext;exact same).
   apply map_equal;intro x;apply instantiate_ext;exact same.
Defined.
Fixpoint instantiate_under t rho k {struct t}:
 instantiate(extend(tRel 0)(fun index=>Ast.lift 1 0(rho index)))k t=instantiate rho(S k)t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 cbn[instantiate];try reflexivity.
 - destruct(Nat.leb k i)eqn:inside.
   + apply Nat.leb_le in inside;destruct(Nat.eq_dec i k)as[eq|different].
     * subst i;rewrite Nat.sub_diag.
       assert(Nat.leb(S k)k=false)as outside by(apply Nat.leb_gt;lia).
       rewrite outside;cbn[extend Ast.lift];now rewrite Nat.add_0_r.
     * assert(i-k=S(i-S k))as next by lia.
       assert(Nat.leb(S k)i=true)as outside by(apply Nat.leb_le;lia).
       rewrite next outside;cbn[extend];rewrite lift_fusion.
       replace(k+1)with(S k)by lia;reflexivity.
   + apply Nat.leb_gt in inside.
     assert(Nat.leb(S k)i=false)as outside by(apply Nat.leb_gt;lia).
     now rewrite outside.
 - f_equal;apply map_equal;intro x;apply instantiate_under.
 - f_equal;apply instantiate_under.
 - f_equal;apply instantiate_under.
 - f_equal;apply instantiate_under.
 - f_equal;apply instantiate_under.
 - rewrite(instantiate_under fn rho k);f_equal;apply map_equal;intro x;apply instantiate_under.
 - f_equal;[|apply instantiate_under|].
   + apply predicate_equal.
     * intro x;apply instantiate_under.
     * intro x;replace(length(pcontext p)+S k)with(S(length(pcontext p)+k))by lia;apply instantiate_under.
   + apply map_equal;intro b;apply branch_equal;intro x.
     change(instantiate(extend(tRel 0)(fun index=>Ast.lift 1 0(rho index)))(length(bcontext b)+k)x=
       instantiate rho(length(bcontext b)+S k)x).
     replace(length(bcontext b)+S k)with(S(length(bcontext b)+k))by lia;apply instantiate_under.
 - f_equal;apply instantiate_under.
 - f_equal;apply map_equal;intro d;apply def_equal.
   + intro x;apply instantiate_under.
   + intro x;replace(length defs+S k)with(S(length defs+k))by lia;apply instantiate_under.
 - f_equal;apply map_equal;intro d;apply def_equal.
   + intro x;apply instantiate_under.
   + intro x;replace(length defs+S k)with(S(length defs+k))by lia;apply instantiate_under.
 - f_equal;try apply instantiate_under.
   apply map_equal;intro x;apply instantiate_under.
Defined.
End TemplateClosureRelocation.
