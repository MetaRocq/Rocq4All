(* Distributed under the terms of the MIT license. *)
(** Algebra for flat captured environments.  Substitution normalizes malformed
    application spines, so cancellation requires canonical captured syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateBasicAst TemplateSyntaxSharing.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations.
Module TemplateClosureSubstitution.
Fixpoint map_compose_checked {A B C} (test:A->bool)(f:B->C)(g:A->B)(h:A->C)
 (same:forall x,test x=true->f(g x)=h x) xs:
 forall checked:forallb test xs=true,map f(map g xs)=map h xs.
Proof.
 destruct xs as[|x xs];intro checked;[reflexivity|].
 cbn in checked|-*;apply andb_true_iff in checked as[head tail].
 now rewrite(same x head)(map_compose_checked A B C test f g h same xs tail).
Defined.
Definition predicate_compose_checked (p1 p2:term->bool) (f1 f2 g1 g2 h1 h2:term->term)
 (same1:forall x,p1 x=true->f1(g1 x)=h1 x)
 (same2:forall x,p2 x=true->f2(g2 x)=h2 x)(p:predicate term):
 test_predicate(fun _=>true)p1 p2 p=true ->
 map_predicate id f1 f2(map_predicate id g1 g2 p)=map_predicate id h1 h2 p.
Proof.
 destruct p as[u ps ctx ret inv];unfold test_predicate,map_predicate;cbn.
 intro checked;repeat rewrite andb_true_iff in checked;destruct checked as[[params body]inversion].
 rewrite(map_compose_checked p1 f1 g1 h1 same1 ps params)(same2 ret body).
 destruct inv as[inv|];cbn in inversion|-*;[rewrite(map_compose_checked p1 f1 g1 h1 same1 inv inversion)|];reflexivity.
Defined.
Definition def_compose_checked (p1 p2:term->bool) (f1 f2 g1 g2 h1 h2:term->term)
 (same1:forall x,p1 x=true->f1(g1 x)=h1 x)
 (same2:forall x,p2 x=true->f2(g2 x)=h2 x)(d:def term):
 test_def p1 p2 d=true ->
 map_def f1 f2(map_def g1 g2 d)=map_def h1 h2 d.
Proof.
 destruct d as[na ty body arg];unfold test_def,map_def;cbn;intro checked.
 apply andb_true_iff in checked as[tyok bodyok];now rewrite(same1 ty tyok)(same2 body bodyok).
Defined.
Definition branch_compose_checked (test:nat->term->bool) (f g h:nat->term->term)
 (same:forall k x,test k x=true->f k(g k x)=h k x) (b:branch term):
 test_branch(test(length(bcontext b)))b=true ->
 map_branch(f(length(bcontext b)))(map_branch(g(length(bcontext b)))b)=
 map_branch(h(length(bcontext b)))b.
Proof. destruct b as[ctx body];unfold test_branch,map_branch;cbn;intro checked;now rewrite(same _ body checked). Defined.
Fixpoint cancel_lift bound t {struct t}:forall values amount start cutoff,
 syntax_supported bound t=true -> start<=cutoff -> cutoff+length values<=start+amount ->
 Ast.subst values cutoff(Ast.lift amount start t)=Ast.lift(amount-length values)start t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros values amount start cutoff checked order enough;cbn[Ast.lift Ast.subst syntax_supported]in checked|-*;try reflexivity.
 - destruct(Nat.leb start i)eqn:below.
   + apply Nat.leb_le in below.
     assert(Nat.leb cutoff(amount+i)=true)as hit by(apply Nat.leb_le;lia).
     rewrite hit. assert(nth_error values(amount+i-cutoff)=None)as absent by(apply nth_error_None;lia).
     rewrite absent. f_equal;lia.
   + apply Nat.leb_gt in below.
     assert(Nat.leb cutoff i=false)as before by(apply Nat.leb_gt;lia).
     now rewrite before.
 - rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough) args checked);reflexivity.
 - apply andb_true_iff in checked as[ca ct].
   now rewrite(cancel_lift bound a values amount start cutoff ca order enough)(cancel_lift bound ty values amount start cutoff ct order enough).
 - apply andb_true_iff in checked as[ct cb].
   rewrite(cancel_lift bound ty values amount start cutoff ct order enough).
   rewrite(cancel_lift(S bound)body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - apply andb_true_iff in checked as[ct cb].
   rewrite(cancel_lift bound ty values amount start cutoff ct order enough).
   rewrite(cancel_lift(S bound)body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[cv ct]cb].
   rewrite(cancel_lift bound value values amount start cutoff cv order enough)(cancel_lift bound ty values amount start cutoff ct order enough).
   rewrite(cancel_lift(S bound)body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[[head nonempty]cf]ca].
   rewrite(cancel_lift bound fn values amount start cutoff cf order enough).
   rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough)args ca).
   apply negb_true_iff in head;destruct args;[discriminate nonempty|].
   destruct fn;cbn[Ast.isApp]in head;try discriminate;reflexivity.
 - apply andb_true_iff in checked as[left cb];apply andb_true_iff in left as[cp cc].
   rewrite(predicate_compose_checked _ _ _ _ _ _ _ _
    (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough)
    (fun x hx=>cancel_lift(length(pcontext p)+bound)x values amount(length(pcontext p)+start)(length(pcontext p)+cutoff)hx ltac:(lia) ltac:(lia))p cp).
   rewrite(cancel_lift bound discr values amount start cutoff cc order enough).
   rewrite(map_compose_checked
    (fun b=>test_branch(syntax_supported(length(bcontext b)+bound))b)
    (fun b=>map_branch(Ast.subst values(length(bcontext b)+cutoff))b)
    (fun b=>map_branch(Ast.lift amount(length(bcontext b)+start))b)
    (fun b=>map_branch(Ast.lift(amount-length values)(length(bcontext b)+start))b)
    (branch_compose_checked (fun count=>syntax_supported(count+bound))
      (fun count=>Ast.subst values(count+cutoff))
      (fun count=>Ast.lift amount(count+start))
      (fun count=>Ast.lift(amount-length values)(count+start))
      (fun count x hx=>cancel_lift(count+bound)x values amount(count+start)(count+cutoff)hx ltac:(lia) ltac:(lia)))brs cb);reflexivity.
 - now rewrite(cancel_lift bound value values amount start cutoff checked order enough).
 - rewrite map_length.
   rewrite(map_compose_checked
    (test_def(syntax_supported bound)(syntax_supported(length defs+bound)))
    (map_def(Ast.subst values cutoff)(Ast.subst values(length defs+cutoff)))
    (map_def(Ast.lift amount start)(Ast.lift amount(length defs+start)))
    (map_def(Ast.lift(amount-length values)start)(Ast.lift(amount-length values)(length defs+start)))
    (def_compose_checked _ _ _ _ _ _ _ _
      (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough)
      (fun x hx=>cancel_lift(length defs+bound)x values amount(length defs+start)(length defs+cutoff)hx ltac:(lia) ltac:(lia)))defs checked);reflexivity.
 - rewrite map_length.
   rewrite(map_compose_checked
    (test_def(syntax_supported bound)(syntax_supported(length defs+bound)))
    (map_def(Ast.subst values cutoff)(Ast.subst values(length defs+cutoff)))
    (map_def(Ast.lift amount start)(Ast.lift amount(length defs+start)))
    (map_def(Ast.lift(amount-length values)start)(Ast.lift(amount-length values)(length defs+start)))
    (def_compose_checked _ _ _ _ _ _ _ _
      (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough)
      (fun x hx=>cancel_lift(length defs+bound)x values amount(length defs+start)(length defs+cutoff)hx ltac:(lia) ltac:(lia)))defs checked);reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[ca cd]ct].
   rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift bound x values amount start cutoff hx order enough)arr ca).
   now rewrite(cancel_lift bound default values amount start cutoff cd order enough)(cancel_lift bound ty values amount start cutoff ct order enough).
Defined.
Lemma mkApps_assoc f xs ys :
 Ast.mkApps (Ast.mkApps f xs) ys = Ast.mkApps f (xs ++ ys).
Proof.
 destruct xs as [|x xs].
 - reflexivity.
 - destruct ys as [|y ys].
   + change (Ast.mkApps f (x::xs) = Ast.mkApps f ((x::xs) ++ [])).
     now rewrite app_nil_r.
   + destruct f; cbn [Ast.mkApps app]; try reflexivity. now rewrite <- app_assoc.
Qed.
Lemma lift_mkApps n k f args :
 Ast.lift n k (Ast.mkApps f args) =
 Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
 destruct args as [|a args]; [reflexivity|].
 destruct f; cbn [Ast.mkApps Ast.lift]; try reflexivity. now rewrite map_app.
Qed.
Lemma subst_mkApps values k f args :
 Ast.subst values k (Ast.mkApps f args) =
 Ast.mkApps (Ast.subst values k f) (map (Ast.subst values k) args).
Proof.
 destruct args as [|a args]; [cbn [Ast.mkApps map]; reflexivity|].
 destruct f; cbn [Ast.mkApps Ast.subst]; try reflexivity.
 rewrite map_app. rewrite <- mkApps_assoc. reflexivity.
Qed.



Fixpoint map_compose_all {A B C}(f:B->C)(g:A->B)(h:A->C)
 (same:forall x,f(g x)=h x)xs:map f(map g xs)=map h xs.
Proof. destruct xs as[|x xs];cbn;[reflexivity|]. now rewrite(same x)(map_compose_all A B C f g h same xs). Defined.
Definition predicate_compose_all(f1 f2 g1 g2 h1 h2:term->term)
 (same1:forall x,f1(g1 x)=h1 x)(same2:forall x,f2(g2 x)=h2 x)(p:predicate term):
 map_predicate id f1 f2(map_predicate id g1 g2 p)=map_predicate id h1 h2 p.
Proof.
 destruct p as[u ps ctx ret inv];unfold map_predicate;cbn.
 rewrite(map_compose_all _ _ _ same1 ps)(same2 ret).
 destruct inv as[inv|];cbn;[rewrite(map_compose_all _ _ _ same1 inv)|];reflexivity.
Defined.
Definition def_compose_all(f1 f2 g1 g2 h1 h2:term->term)
 (same1:forall x,f1(g1 x)=h1 x)(same2:forall x,f2(g2 x)=h2 x)(d:def term):
 map_def f1 f2(map_def g1 g2 d)=map_def h1 h2 d.
Proof. destruct d;unfold map_def;cbn;now rewrite same1 same2. Defined.
Definition branch_compose_all(f g h:nat->term->term)
 (same:forall k x,f k(g k x)=h k x)(b:branch term):
 map_branch(f(length(bcontext b)))(map_branch(g(length(bcontext b)))b)=map_branch(h(length(bcontext b)))b.
Proof. destruct b;unfold map_branch;cbn;now rewrite same. Defined.
Lemma all_nth{A}(test:A->bool)xs i value:
 forallb test xs=true -> nth_error xs i=Some value -> test value=true.
Proof. intros checked found;apply forallb_forall with(x:=value)in checked;[exact checked|now apply nth_error_In in found]. Qed.
Fixpoint subst_append bound t {struct t}:forall outer inner k,
 forallb(syntax_supported bound)inner=true ->
 Ast.subst outer k(Ast.subst inner(k+length outer)t)=Ast.subst(outer++inner)k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros outer inner k checked;cbn[Ast.subst];try reflexivity.
 - destruct(Nat.leb(k+length outer)i)eqn:later.
   + apply Nat.leb_le in later.
     assert(Nat.leb k i=true)as after by(apply Nat.leb_le;lia).
     rewrite after. rewrite(@nth_error_app2 term outer inner(i-k) ltac:(lia)).
     replace(i-k-length outer)with(i-(k+length outer))by lia.
     destruct(nth_error inner(i-(k+length outer)))as[value|]eqn:item.
     * rewrite(cancel_lift bound value outer(k+length outer)0 k(all_nth _ _ _ _ checked item)ltac:(lia)ltac:(lia)).
       now rewrite Nat.add_sub.
     * apply nth_error_None in item. cbn [Ast.subst].
       assert(Nat.leb k(i-length inner)=true)as after' by(apply Nat.leb_le;lia).
       rewrite after'. assert(nth_error outer(i-length inner-k)=None)as absent by(apply nth_error_None;lia).
       rewrite absent length_app;f_equal;lia.
   + apply Nat.leb_gt in later. cbn [Ast.subst].
     destruct(Nat.leb k i)eqn:first.
     * apply Nat.leb_le in first;rewrite(@nth_error_app1 term outer inner(i-k) ltac:(lia)).
       destruct(nth_error outer(i-k))eqn:item;[reflexivity|].
       apply nth_error_None in item;lia.
     * reflexivity.
 - rewrite(map_compose_all _ _ _ (fun x=>subst_append bound x outer inner k checked)args);reflexivity.
 - now rewrite(subst_append bound a outer inner k checked)(subst_append bound ty outer inner k checked).
 - now rewrite(subst_append bound ty outer inner k checked)(subst_append bound body outer inner(S k)checked).
 - now rewrite(subst_append bound ty outer inner k checked)(subst_append bound body outer inner(S k)checked).
 - now rewrite(subst_append bound value outer inner k checked)(subst_append bound ty outer inner k checked)(subst_append bound body outer inner(S k)checked).
 - rewrite subst_mkApps.
   now rewrite(subst_append bound fn outer inner k checked)(map_compose_all _ _ _ (fun x=>subst_append bound x outer inner k checked)args).
 - replace(length(pcontext p)+(k+length outer))with((length(pcontext p)+k)+length outer)by lia.
   rewrite(predicate_compose_all _ _ _ _ _ _
    (fun x=>subst_append bound x outer inner k checked)
    (fun x=>subst_append bound x outer inner(length(pcontext p)+k)checked)p).
   rewrite(subst_append bound discr outer inner k checked).
   rewrite(map_compose_all
    (fun b=>map_branch(Ast.subst outer(length(bcontext b)+k))b)
    (fun b=>map_branch(Ast.subst inner(length(bcontext b)+(k+length outer)))b)
    (fun b=>map_branch(Ast.subst(outer++inner)(length(bcontext b)+k))b)
    (branch_compose_all
     (fun count=>Ast.subst outer(count+k))
     (fun count=>Ast.subst inner(count+(k+length outer)))
     (fun count=>Ast.subst(outer++inner)(count+k))
     (fun count x=>eq_trans
      (f_equal(fun index=>Ast.subst outer(count+k)(Ast.subst inner index x))
       (ltac:(lia):count+(k+length outer)=(count+k)+length outer))
      (subst_append bound x outer inner(count+k)checked)))brs);reflexivity.
 - now rewrite(subst_append bound value outer inner k checked).
 - rewrite map_length.
   replace(length defs+(k+length outer))with((length defs+k)+length outer)by lia.
   rewrite(map_compose_all
    (map_def(Ast.subst outer k)(Ast.subst outer(length defs+k)))
    (map_def(Ast.subst inner(k+length outer))(Ast.subst inner((length defs+k)+length outer)))
    (map_def(Ast.subst(outer++inner)k)(Ast.subst(outer++inner)(length defs+k)))
    (def_compose_all _ _ _ _ _ _
     (fun x=>subst_append bound x outer inner k checked)
     (fun x=>subst_append bound x outer inner(length defs+k)checked))defs);reflexivity.
 - rewrite map_length.
   replace(length defs+(k+length outer))with((length defs+k)+length outer)by lia.
   rewrite(map_compose_all
    (map_def(Ast.subst outer k)(Ast.subst outer(length defs+k)))
    (map_def(Ast.subst inner(k+length outer))(Ast.subst inner((length defs+k)+length outer)))
    (map_def(Ast.subst(outer++inner)k)(Ast.subst(outer++inner)(length defs+k)))
    (def_compose_all _ _ _ _ _ _
     (fun x=>subst_append bound x outer inner k checked)
     (fun x=>subst_append bound x outer inner(length defs+k)checked))defs);reflexivity.
 - rewrite(map_compose_all _ _ _ (fun x=>subst_append bound x outer inner k checked)arr).
   now rewrite(subst_append bound default outer inner k checked)(subst_append bound ty outer inner k checked).
Defined.

End TemplateClosureSubstitution.
