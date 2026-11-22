(* Distributed under the terms of the MIT license. *)
(** Environments bind arbitrary closures. Instantiation below is a specification;
    native evaluation uses environment lookup and never calls this traversal. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateBasicAst TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateClosureSubstitution.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureSubstitution.
Module TemplateClosureEnvironment.

Fixpoint canonical (t:term):bool :=
 match t with
 |tEvar _ xs=>forallb canonical xs
 |tLambda _ a b|tProd _ a b=>canonical a && canonical b
 |tApp f xs=>negb(Ast.isApp f) && (match xs with []=>false|_=>true end) && canonical f && forallb canonical xs
 |tCast a _ b=>canonical a && canonical b
 |tLetIn _ v a b=>canonical v && canonical a && canonical b
 |tCase _ p c bs=>test_predicate(fun _=>true)canonical canonical p && canonical c &&
   forallb(fun b=>test_branch canonical b)bs
 |tProj _ c=>canonical c
 |tFix ds _|tCoFix ds _=>forallb(test_def canonical canonical)ds
 |tArray _ xs d a=>forallb canonical xs && canonical d && canonical a
 |_=>true
 end.

Fixpoint instantiate (rho:nat->term)(k:nat)(t:term):term :=
 match t with
 |tRel i=>if Nat.leb k i then Ast.lift k 0(rho(i-k))else tRel i
 |tEvar e xs=>tEvar e(map(instantiate rho k)xs)
 |tLambda na a b=>tLambda na(instantiate rho k a)(instantiate rho(S k)b)
 |tProd na a b=>tProd na(instantiate rho k a)(instantiate rho(S k)b)
 |tLetIn na v a b=>tLetIn na(instantiate rho k v)(instantiate rho k a)(instantiate rho(S k)b)
 |tCast v kind a=>tCast(instantiate rho k v)kind(instantiate rho k a)
 |tApp f xs=>Ast.mkApps(instantiate rho k f)(map(instantiate rho k)xs)
 |tCase ci p c bs=>tCase ci
   (map_predicate id(instantiate rho k)(instantiate rho(length(pcontext p)+k))p)
   (instantiate rho k c)(map_branches_k(fun k=>instantiate rho k)k bs)
 |tProj p c=>tProj p(instantiate rho k c)
 |tFix ds i=>tFix(map(map_def(instantiate rho k)(instantiate rho(length ds+k)))ds)i
 |tCoFix ds i=>tCoFix(map(map_def(instantiate rho k)(instantiate rho(length ds+k)))ds)i
 |tArray u xs d a=>tArray u(map(instantiate rho k)xs)(instantiate rho k d)(instantiate rho k a)
 |_=>t
 end.

Fixpoint cancel_lift t {struct t}:forall values amount start cutoff,
 canonical t=true -> start<=cutoff -> cutoff+length values<=start+amount ->
 Ast.subst values cutoff(Ast.lift amount start t)=Ast.lift(amount-length values)start t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros values amount start cutoff checked order enough;cbn[Ast.lift Ast.subst canonical]in checked|-*;try reflexivity.
 - destruct(Nat.leb start i)eqn:below.
   + apply Nat.leb_le in below.
     assert(Nat.leb cutoff(amount+i)=true)as hit by(apply Nat.leb_le;lia).
     rewrite hit. assert(nth_error values(amount+i-cutoff)=None)as absent by(apply nth_error_None;lia).
     rewrite absent. f_equal;lia.
   + apply Nat.leb_gt in below.
     assert(Nat.leb cutoff i=false)as before by(apply Nat.leb_gt;lia).
     now rewrite before.
 - rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift x values amount start cutoff hx order enough) args checked);reflexivity.
 - apply andb_true_iff in checked as[ca ct].
   now rewrite(cancel_lift a values amount start cutoff ca order enough)(cancel_lift ty values amount start cutoff ct order enough).
 - apply andb_true_iff in checked as[ct cb].
   rewrite(cancel_lift ty values amount start cutoff ct order enough).
   rewrite(cancel_lift body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - apply andb_true_iff in checked as[ct cb].
   rewrite(cancel_lift ty values amount start cutoff ct order enough).
   rewrite(cancel_lift body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[cv ct]cb].
   rewrite(cancel_lift value values amount start cutoff cv order enough)(cancel_lift ty values amount start cutoff ct order enough).
   rewrite(cancel_lift body values amount(S start)(S cutoff)cb ltac:(lia) ltac:(lia));reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[[head nonempty]cf]ca].
   rewrite(cancel_lift fn values amount start cutoff cf order enough).
   rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift x values amount start cutoff hx order enough)args ca).
   apply negb_true_iff in head;destruct args;[discriminate nonempty|].
   destruct fn;cbn[Ast.isApp]in head;try discriminate;reflexivity.
 - apply andb_true_iff in checked as[left cb];apply andb_true_iff in left as[cp cc].
   rewrite(predicate_compose_checked _ _ _ _ _ _ _ _
    (fun x hx=>cancel_lift x values amount start cutoff hx order enough)
    (fun x hx=>cancel_lift x values amount(length(pcontext p)+start)(length(pcontext p)+cutoff)hx ltac:(lia) ltac:(lia))p cp).
   rewrite(cancel_lift discr values amount start cutoff cc order enough).
   rewrite(map_compose_checked
    (fun b=>test_branch canonical b)
    (fun b=>map_branch(Ast.subst values(length(bcontext b)+cutoff))b)
    (fun b=>map_branch(Ast.lift amount(length(bcontext b)+start))b)
    (fun b=>map_branch(Ast.lift(amount-length values)(length(bcontext b)+start))b)
    (branch_compose_checked (fun count=>canonical)
      (fun count=>Ast.subst values(count+cutoff))
      (fun count=>Ast.lift amount(count+start))
      (fun count=>Ast.lift(amount-length values)(count+start))
      (fun count x hx=>cancel_lift x values amount(count+start)(count+cutoff)hx ltac:(lia) ltac:(lia)))brs cb);reflexivity.
 - now rewrite(cancel_lift value values amount start cutoff checked order enough).
 - rewrite map_length.
   rewrite(map_compose_checked
    (test_def(canonical)(canonical))
    (map_def(Ast.subst values cutoff)(Ast.subst values(length defs+cutoff)))
    (map_def(Ast.lift amount start)(Ast.lift amount(length defs+start)))
    (map_def(Ast.lift(amount-length values)start)(Ast.lift(amount-length values)(length defs+start)))
    (def_compose_checked _ _ _ _ _ _ _ _
      (fun x hx=>cancel_lift x values amount start cutoff hx order enough)
      (fun x hx=>cancel_lift x values amount(length defs+start)(length defs+cutoff)hx ltac:(lia) ltac:(lia)))defs checked);reflexivity.
 - rewrite map_length.
   rewrite(map_compose_checked
    (test_def(canonical)(canonical))
    (map_def(Ast.subst values cutoff)(Ast.subst values(length defs+cutoff)))
    (map_def(Ast.lift amount start)(Ast.lift amount(length defs+start)))
    (map_def(Ast.lift(amount-length values)start)(Ast.lift(amount-length values)(length defs+start)))
    (def_compose_checked _ _ _ _ _ _ _ _
      (fun x hx=>cancel_lift x values amount start cutoff hx order enough)
      (fun x hx=>cancel_lift x values amount(length defs+start)(length defs+cutoff)hx ltac:(lia) ltac:(lia)))defs checked);reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[ca cd]ct].
   rewrite(map_compose_checked _ _ _ _ (fun x hx=>cancel_lift x values amount start cutoff hx order enough)arr ca).
   now rewrite(cancel_lift default values amount start cutoff cd order enough)(cancel_lift ty values amount start cutoff ct order enough).
Defined.

Fixpoint test_map {A B}(p:A->bool)(q:B->bool)(f:A->B)
 (same:forall x,q(f x)=p x)xs:forallb q(map f xs)=forallb p xs.
Proof. destruct xs;cbn;[reflexivity|]. now rewrite same(test_map A B p q f same xs). Defined.
Definition predicate_map_test f g
 (hf:forall t,canonical(f t)=canonical t)(hg:forall t,canonical(g t)=canonical t)p:
 test_predicate(fun _=>true)canonical canonical(map_predicate id f g p)=
 test_predicate(fun _=>true)canonical canonical p.
Proof.
 destruct p as[u ps ctx ret inv];unfold test_predicate,map_predicate;cbn.
 rewrite(test_map _ _ _ hf)hg;destruct inv;cbn;[now rewrite(test_map _ _ _ hf)|reflexivity].
Defined.
Definition def_map_test f g
 (hf:forall t,canonical(f t)=canonical t)(hg:forall t,canonical(g t)=canonical t)d:
 test_def canonical canonical(map_def f g d)=test_def canonical canonical d.
Proof. destruct d;unfold test_def,map_def;cbn;now rewrite hf hg. Defined.
Definition branch_map_test f (hf:forall t,canonical(f t)=canonical t)b:
 test_branch canonical(map_branch f b)=test_branch canonical b.
Proof. destruct b;unfold test_branch,map_branch;cbn;apply hf. Defined.
Lemma isApp_lift n k t:Ast.isApp(Ast.lift n k t)=Ast.isApp t.
Proof. destruct t;reflexivity. Defined.
Fixpoint canonical_lift t {struct t}:forall n k,canonical(Ast.lift n k t)=canonical t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros n k;cbn[Ast.lift canonical];try reflexivity.
 - apply test_map;intro x;apply canonical_lift.
 - now rewrite(canonical_lift a n k)(canonical_lift ty n k).
 - now rewrite(canonical_lift ty n k)(canonical_lift body n(S k)).
 - now rewrite(canonical_lift ty n k)(canonical_lift body n(S k)).
 - now rewrite(canonical_lift value n k)(canonical_lift ty n k)(canonical_lift body n(S k)).
 - rewrite isApp_lift(canonical_lift fn n k)(test_map _ _ _ (fun x=>canonical_lift x n k)).
   destruct args;reflexivity.
 - rewrite(predicate_map_test _ _(fun x=>canonical_lift x n k)(fun x=>canonical_lift x n(length(pcontext p)+k))p).
   rewrite(canonical_lift discr n k);f_equal.
   apply test_map;intro b;apply branch_map_test;intro x;apply canonical_lift.
 - apply canonical_lift.
 - apply test_map;intro d;apply def_map_test;intro x;apply canonical_lift.
 - apply test_map;intro d;apply def_map_test;intro x;apply canonical_lift.
 - now rewrite(test_map _ _ _ (fun x=>canonical_lift x n k))(canonical_lift default n k)(canonical_lift ty n k).
Defined.
Lemma canonical_mkApps f xs:canonical f=true->forallb canonical xs=true->canonical(Ast.mkApps f xs)=true.
Proof.
 intros cf ca;destruct xs as[|x xs];[exact cf|].
 destruct f;cbn[Ast.mkApps canonical]in cf|-*;try(now rewrite cf ca);
 cbn[Ast.isApp]in *;try(now rewrite ca).
 repeat rewrite andb_true_iff in cf;destruct cf as[[[head nonempty]cf]cargs].
 rewrite head cf;destruct args as[|y ys];[discriminate nonempty|].
 change(forallb canonical((y::ys)++x::xs)=true).
 now rewrite forallb_app cargs ca.
Defined.
Lemma forallb_true {A}(xs:list A):forallb(fun _=>true)xs=true.
Proof. induction xs;cbn;congruence. Defined.
Definition predicate_map_all (f g:term->term)
 (hf:forall t,canonical(f t)=true)(hg:forall t,canonical(g t)=true)p:
 test_predicate(fun _=>true)canonical canonical(map_predicate id f g p)=true.
Proof.
 destruct p as[u ps ctx ret inv];unfold test_predicate,map_predicate;cbn.
 rewrite(test_map _ _ _ hf)forallb_true hg;destruct inv;cbn;[now rewrite(test_map _ _ _ hf)forallb_true|reflexivity].
Defined.
Definition def_map_all (f g:term->term)
 (hf:forall t,canonical(f t)=true)(hg:forall t,canonical(g t)=true)d:
 test_def canonical canonical(map_def f g d)=true.
Proof. destruct d;unfold test_def,map_def;cbn;now rewrite hf hg. Defined.
Definition branch_map_all (f:term->term)(hf:forall t,canonical(f t)=true)b:test_branch canonical(map_branch f b)=true.
Proof. destruct b;unfold test_branch,map_branch;cbn;apply hf. Defined.
Fixpoint canonical_instantiate t {struct t}:forall rho k,
 (forall i,canonical(rho i)=true)->canonical(instantiate rho k t)=true.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros rho k checked;cbn[instantiate canonical];try reflexivity.
 - destruct(Nat.leb k i);[rewrite canonical_lift;apply checked|reflexivity].
 - rewrite(test_map _ _ _ (fun x=>canonical_instantiate x rho k checked));apply forallb_true.
 - now rewrite(canonical_instantiate a rho k checked)(canonical_instantiate ty rho k checked).
 - now rewrite(canonical_instantiate ty rho k checked)(canonical_instantiate body rho(S k)checked).
 - now rewrite(canonical_instantiate ty rho k checked)(canonical_instantiate body rho(S k)checked).
 - now rewrite(canonical_instantiate value rho k checked)(canonical_instantiate ty rho k checked)(canonical_instantiate body rho(S k)checked).
 - apply canonical_mkApps;[apply canonical_instantiate;exact checked|].
   rewrite(test_map _ _ _ (fun x=>canonical_instantiate x rho k checked));apply forallb_true.
 - rewrite(predicate_map_all _ _(fun x=>canonical_instantiate x rho k checked)(fun x=>canonical_instantiate x rho(length(pcontext p)+k)checked)p).
   rewrite(canonical_instantiate discr rho k checked);cbn.
   rewrite(test_map _ _ _ (fun b=>branch_map_all _(fun x=>canonical_instantiate x rho(length(bcontext b)+k)checked)b));apply forallb_true.
 - apply canonical_instantiate;exact checked.
 - rewrite(test_map _ _ _ (fun d=>def_map_all _ _(fun x=>canonical_instantiate x rho k checked)(fun x=>canonical_instantiate x rho(length defs+k)checked)d));apply forallb_true.
 - rewrite(test_map _ _ _ (fun d=>def_map_all _ _(fun x=>canonical_instantiate x rho k checked)(fun x=>canonical_instantiate x rho(length defs+k)checked)d));apply forallb_true.
 - rewrite(test_map _ _ _ (fun x=>canonical_instantiate x rho k checked))forallb_true.
   now rewrite(canonical_instantiate default rho k checked)(canonical_instantiate ty rho k checked).
Defined.

Lemma predicate_true (p:predicate term):test_predicate(fun _=>true)(fun _=>true)(fun _=>true)p=true.
Proof. destruct p as[u ps ctx ret inv];unfold test_predicate;cbn.
 rewrite forallb_true;destruct inv;cbn;[now rewrite forallb_true|reflexivity]. Defined.
Lemma branch_true (b:branch term):test_branch(fun _=>true)b=true.
Proof. destruct b;reflexivity. Defined.
Lemma def_true (d:def term):test_def(fun _=>true)(fun _=>true)d=true.
Proof. destruct d;reflexivity. Defined.
Lemma subst_lift_insert t value k:canonical t=true->
 Ast.subst[value]k(Ast.lift(S k)0 t)=Ast.lift k 0 t.
Proof. intro checked;pose proof(cancel_lift t[value](S k)0 k checked ltac:(lia)ltac:(cbn;lia))as same.
 cbn in same;now rewrite Nat.sub_0_r in same. Defined.
Definition extend (value:term)(rho:nat->term)i :=match i with 0=>value|S i=>rho i end.
Fixpoint instantiate_beta t {struct t}:forall rho value k,
 (forall i,canonical(rho i)=true)->
 Ast.subst[value]k(instantiate rho(S k)t)=instantiate(extend value rho)k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value0 ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value0|defs idx|defs idx|i|fl|str|u arr default ty|ind value0];
 intros rho value k checked;cbn[instantiate Ast.subst];try reflexivity.
 - destruct(Nat.leb(S k)i)eqn:outside.
   + apply Nat.leb_le in outside.
     assert(Nat.leb k i=true)as after by(apply Nat.leb_le;lia);rewrite after.
     replace(i-k)with(S(i-S k))by lia;cbn[extend].
     apply subst_lift_insert;apply checked.
   + apply Nat.leb_gt in outside;destruct(Nat.leb k i)eqn:inside.
     * apply Nat.leb_le in inside;assert(i=k)by lia;subst i.
       cbn[Ast.subst];rewrite Nat.leb_refl Nat.sub_diag;reflexivity.
     * cbn[Ast.subst];now rewrite inside.
 - rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_beta x rho value k checked)args(forallb_true args));reflexivity.
 - now rewrite(instantiate_beta a rho value k checked)(instantiate_beta ty rho value k checked).
 - now rewrite(instantiate_beta ty rho value k checked)(instantiate_beta body rho value(S k)checked).
 - now rewrite(instantiate_beta ty rho value k checked)(instantiate_beta body rho value(S k)checked).
 - now rewrite(instantiate_beta value0 rho value k checked)(instantiate_beta ty rho value k checked)(instantiate_beta body rho value(S k)checked).
 - rewrite TemplateClosureSubstitution.subst_mkApps(instantiate_beta fn rho value k checked).
   now rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_beta x rho value k checked)args(forallb_true args)).
 - replace(length(pcontext p)+S k)with(S(length(pcontext p)+k))by lia.
   rewrite(predicate_compose_checked(fun _=>true)(fun _=>true)_ _ _ _ _ _
    (fun x _=>instantiate_beta x rho value k checked)
    (fun x _=>instantiate_beta x rho value(length(pcontext p)+k)checked)p(predicate_true p)).
   rewrite(instantiate_beta discr rho value k checked).
   rewrite(map_compose_checked(fun b=>test_branch(fun _=>true)b)_ _ _
    (branch_compose_checked(fun _ _=>true)
     (fun n=>Ast.subst[value](n+k))
     (fun n=>instantiate rho(n+S k))
     (fun n=>instantiate(extend value rho)(n+k))
     (fun n x _=>ltac:(change(Ast.subst[value](n+k)(instantiate rho(n+S k)x)=instantiate(extend value rho)(n+k)x);replace(n+S k)with(S(n+k))by lia;apply instantiate_beta;exact checked)))brs
    ltac:(change(forallb(fun _=>true)brs=true);apply forallb_true));reflexivity.
 - now rewrite(instantiate_beta value0 rho value k checked).
 - rewrite map_length;replace(length defs+S k)with(S(length defs+k))by lia.
   rewrite(map_compose_checked(test_def(fun _=>true)(fun _=>true))_ _ _
    (def_compose_checked(fun _=>true)(fun _=>true)
     (Ast.subst[value]k)(Ast.subst[value](length defs+k))
     (instantiate rho(S k))(instantiate rho(S(length defs+k)))
     (instantiate(extend value rho)k)(instantiate(extend value rho)(length defs+k))
     (fun x _=>instantiate_beta x rho value k checked)
     (fun x _=>instantiate_beta x rho value(length defs+k)checked))defs
    ltac:(change(forallb(fun _=>true)defs=true);apply forallb_true));reflexivity.
 - rewrite map_length;replace(length defs+S k)with(S(length defs+k))by lia.
   rewrite(map_compose_checked(test_def(fun _=>true)(fun _=>true))_ _ _
    (def_compose_checked(fun _=>true)(fun _=>true)
     (Ast.subst[value]k)(Ast.subst[value](length defs+k))
     (instantiate rho(S k))(instantiate rho(S(length defs+k)))
     (instantiate(extend value rho)k)(instantiate(extend value rho)(length defs+k))
     (fun x _=>instantiate_beta x rho value k checked)
     (fun x _=>instantiate_beta x rho value(length defs+k)checked))defs
    ltac:(change(forallb(fun _=>true)defs=true);apply forallb_true));reflexivity.
 - rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_beta x rho value k checked)arr(forallb_true arr)).
   now rewrite(instantiate_beta default rho value k checked)(instantiate_beta ty rho value k checked).
Defined.

Fixpoint map_identity_checked {A}(test:A->bool)(f:A->A)
 (same:forall x,test x=true->f x=x)xs:
 forallb test xs=true->map f xs=xs.
Proof. destruct xs as[|x xs];cbn;[reflexivity| ]. intro checked.
 apply andb_true_iff in checked as[h t];now rewrite(same x h)(map_identity_checked A test f same xs t). Defined.
Definition predicate_identity_checked (p1 p2:term->bool)(f g:term->term)
 (hf:forall x,p1 x=true->f x=x)(hg:forall x,p2 x=true->g x=x)p:
 test_predicate(fun _=>true)p1 p2 p=true->map_predicate id f g p=p.
Proof. destruct p as[u ps ctx ret inv];unfold test_predicate,map_predicate;cbn;intro checked.
 repeat rewrite andb_true_iff in checked;destruct checked as[[cp cr]ci].
 rewrite(map_identity_checked p1 f hf ps cp)(hg ret cr).
 destruct inv;cbn in *;[now rewrite(map_identity_checked p1 f hf l ci)|reflexivity]. Defined.
Definition def_identity_checked (p1 p2:term->bool)(f g:term->term)
 (hf:forall x,p1 x=true->f x=x)(hg:forall x,p2 x=true->g x=x)d:
 test_def p1 p2 d=true->map_def f g d=d.
Proof. destruct d;unfold test_def,map_def;cbn;intro checked.
 apply andb_true_iff in checked as[ct cb];now rewrite(hf _ ct)(hg _ cb). Defined.
Definition branch_identity_checked(test:nat->term->bool)(f:nat->term->term)
 (hf:forall n x,test n x=true->f n x=x)b:
 test_branch(test(length(bcontext b)))b=true->map_branch(f(length(bcontext b)))b=b.
Proof. destruct b;unfold test_branch,map_branch;cbn;intro checked;now rewrite(hf _ _ checked). Defined.
Fixpoint instantiate_identity t {struct t}:forall k,
 canonical t=true->instantiate(fun i=>tRel i)k t=t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros k checked;cbn[instantiate canonical]in checked|-*;try reflexivity.
 - destruct(Nat.leb k i)eqn:hit;[apply Nat.leb_le in hit;change(tRel(k+(i-k))=tRel i);f_equal;lia|reflexivity].
 - now rewrite(map_identity_checked canonical _ (fun x hx=>instantiate_identity x k hx)args checked).
 - apply andb_true_iff in checked as[ca ct].
   now rewrite(instantiate_identity a k ca)(instantiate_identity ty k ct).
 - apply andb_true_iff in checked as[ct cb].
   now rewrite(instantiate_identity ty k ct)(instantiate_identity body(S k)cb).
 - apply andb_true_iff in checked as[ct cb].
   now rewrite(instantiate_identity ty k ct)(instantiate_identity body(S k)cb).
 - repeat rewrite andb_true_iff in checked;destruct checked as[[cv ct]cb].
   now rewrite(instantiate_identity value k cv)(instantiate_identity ty k ct)(instantiate_identity body(S k)cb).
 - repeat rewrite andb_true_iff in checked;destruct checked as[[[head nonempty]cf]ca].
   rewrite(instantiate_identity fn k cf)(map_identity_checked canonical _ (fun x hx=>instantiate_identity x k hx)args ca).
   apply negb_true_iff in head;destruct args;[discriminate nonempty|].
   destruct fn;cbn[Ast.isApp]in head;try discriminate;reflexivity.
 - apply andb_true_iff in checked as[left cb];apply andb_true_iff in left as[cp cc].
   rewrite(predicate_identity_checked canonical canonical _ _
    (fun x hx=>instantiate_identity x k hx)(fun x hx=>instantiate_identity x(length(pcontext p)+k)hx)p cp).
   rewrite(instantiate_identity discr k cc).
   rewrite(map_identity_checked(fun b=>test_branch canonical b)_
    (branch_identity_checked(fun _=>canonical)(fun n=>instantiate(fun i=>tRel i)(n+k))
      (fun n x hx=>instantiate_identity x(n+k)hx))brs cb);reflexivity.
 - now rewrite(instantiate_identity value k checked).
 - rewrite(map_identity_checked(test_def canonical canonical)_
    (def_identity_checked canonical canonical _ _
      (fun x hx=>instantiate_identity x k hx)(fun x hx=>instantiate_identity x(length defs+k)hx))defs checked);reflexivity.
 - rewrite(map_identity_checked(test_def canonical canonical)_
    (def_identity_checked canonical canonical _ _
      (fun x hx=>instantiate_identity x k hx)(fun x hx=>instantiate_identity x(length defs+k)hx))defs checked);reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[ca cd]ct].
   now rewrite(map_identity_checked canonical _ (fun x hx=>instantiate_identity x k hx)arr ca)
      (instantiate_identity default k cd)(instantiate_identity ty k ct).
Defined.


Fixpoint lift_fusion t n m k {struct t} :
 Ast.lift n k(Ast.lift m k t)=Ast.lift(n+m)k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];cbn[Ast.lift];try reflexivity.
 - destruct(Nat.leb k i)eqn:inside;cbn[Ast.lift].
   + apply Nat.leb_le in inside.
     assert(Nat.leb k(m+i)=true)as moved by(apply Nat.leb_le;lia).
     rewrite moved;f_equal;lia.
   + apply Nat.leb_gt in inside.
     assert(Nat.leb k i=false)as moved by(apply Nat.leb_gt;lia).
     rewrite moved;reflexivity.
 - f_equal. exact(map_compose_checked(fun _=>true)_ _ _ (fun x _=>lift_fusion x n m k) args(forallb_true _)).
 - f_equal;apply lift_fusion.
 - f_equal;[apply lift_fusion|apply lift_fusion].
 - f_equal;[apply lift_fusion|apply lift_fusion].
 - f_equal;[apply lift_fusion|apply lift_fusion|apply lift_fusion].
 - f_equal;[apply lift_fusion|].
   apply map_compose_checked with(test:=fun _=>true);[intros x _;apply lift_fusion|apply forallb_true].
 - f_equal;[|apply lift_fusion|].
   +
     apply predicate_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
     * intros x _;apply lift_fusion.
     * intros x _;apply lift_fusion.
     * apply predicate_true.
   + apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
     intros b _.
     change(map_branch(Ast.lift n(length(bcontext b)+(k)))
       (map_branch(Ast.lift m(length(bcontext b)+k))b)=
       map_branch(Ast.lift(n+m)(length(bcontext b)+k))b).
     apply(branch_compose_checked(fun _ _=>true)
       (fun count=>Ast.lift n(count+(k)))
       (fun count=>Ast.lift m(count+k))
       (fun count=>Ast.lift(n+m)(count+k))).
     * intros count x _. apply lift_fusion.
     * apply branch_true.
 - f_equal;apply lift_fusion.
 - f_equal. rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _.
   apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply lift_fusion.
   + intros x _;apply lift_fusion.
   + apply def_true.
 - f_equal. rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _.
   apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply lift_fusion.
   + intros x _;apply lift_fusion.
   + apply def_true.
 - f_equal;try apply lift_fusion.
   apply map_compose_checked with(test:=fun _=>true);[intros x _;apply lift_fusion|apply forallb_true].
Defined.

Fixpoint lift_embedding t n m k {struct t} :
 Ast.lift n(m+k)(Ast.lift m k t)=Ast.lift(n+m)k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];cbn[Ast.lift];try reflexivity.
 - destruct(Nat.leb k i)eqn:inside;cbn[Ast.lift].
   + apply Nat.leb_le in inside.
     assert(Nat.leb(m+k)(m+i)=true)as moved by(apply Nat.leb_le;lia).
     rewrite moved;f_equal;lia.
   + apply Nat.leb_gt in inside.
     assert(Nat.leb(m+k)i=false)as moved by(apply Nat.leb_gt;lia).
     rewrite moved;reflexivity.
 - f_equal. exact(map_compose_checked(fun _=>true)_ _ _ (fun x _=>lift_embedding x n m k) args(forallb_true _)).
 - f_equal;apply lift_embedding.
 - f_equal;[apply lift_embedding|replace(S(m+k))with(m+S k)by lia;apply lift_embedding].
 - f_equal;[apply lift_embedding|replace(S(m+k))with(m+S k)by lia;apply lift_embedding].
 - f_equal;[apply lift_embedding|apply lift_embedding|replace(S(m+k))with(m+S k)by lia;apply lift_embedding].
 - f_equal;[apply lift_embedding|].
   apply map_compose_checked with(test:=fun _=>true);[intros x _;apply lift_embedding|apply forallb_true].
 - f_equal;[|apply lift_embedding|].
   +
     apply predicate_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
     * intros x _;apply lift_embedding.
     * intros x _;change(Ast.lift n(length(pcontext p)+(m+k))(Ast.lift m(length(pcontext p)+k)x)=Ast.lift(n+m)(length(pcontext p)+k)x);replace(length(pcontext p)+(m+k))with(m+(length(pcontext p)+k))by lia;apply lift_embedding.
     * apply predicate_true.
   + apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
     intros b _.
     change(map_branch(Ast.lift n(length(bcontext b)+(m+k)))
       (map_branch(Ast.lift m(length(bcontext b)+k))b)=
       map_branch(Ast.lift(n+m)(length(bcontext b)+k))b).
     apply(branch_compose_checked(fun _ _=>true)
       (fun count=>Ast.lift n(count+(m+k)))
       (fun count=>Ast.lift m(count+k))
       (fun count=>Ast.lift(n+m)(count+k))).
     * intros count x _. replace(count+(m+k))with(m+(count+k))by lia;apply lift_embedding.
     * apply branch_true.
 - f_equal;apply lift_embedding.
 - f_equal. rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _.
   apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply lift_embedding.
   + intros x _;replace(length defs+(m+k))with(m+(length defs+k))by lia;apply lift_embedding.
   + apply def_true.
 - f_equal. rewrite map_length.
   apply map_compose_checked with(test:=fun _=>true);[|apply forallb_true].
   intros d _.
   apply def_compose_checked with(p1:=fun _=>true)(p2:=fun _=>true).
   + intros x _;apply lift_embedding.
   + intros x _;replace(length defs+(m+k))with(m+(length defs+k))by lia;apply lift_embedding.
   + apply def_true.
 - f_equal;try apply lift_embedding.
   apply map_compose_checked with(test:=fun _=>true);[intros x _;apply lift_embedding|apply forallb_true].
Defined.
End TemplateClosureEnvironment.
