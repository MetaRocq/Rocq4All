(* Distributed under the terms of the MIT license. *)
(** Suspensions for a closure reduction machine.  Read-back is a specification,
    not the operation used to inspect a suspended lambda/application spine.
    Unknown heads retain the original syntax operations at the boundary. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateBasicAst TemplateSyntaxSharing.
From Stdlib Require Import List ssreflect.
Import ListNotations.

From MetaRocq.SafeChecker Require Import TemplateClosureSubstitution.
Module TemplateClosure.
Definition capture_bound : nat := 1024.

Inductive closure : Type :=
| raw (t : term)
| shifted (amount cutoff : nat) (value : closure)
| suspended (values : list closure) (cutoff : nat) (value : closure)
| applied (function : closure) (arguments : list closure)
| raw_applied (function : closure) (arguments : list closure)
| projected (projection : projection) (value : closure)
| flat_environment (values:list term)(cutoff:nat)(value:closure)
  (canonical:forallb(syntax_supported capture_bound)values=true).

(** The values stay suspended even at a raw boundary.  In particular a closed
    constant must not force the captured arguments merely to discard them. *)
Definition supported k t := syntax_with_state(fun state=>proj1_sig(syntax_supported_cached state k t)).
Lemma supported_exact k t : supported k t = syntax_supported k t.
Proof. unfold supported,syntax_with_state;exact(proj2_sig(syntax_supported_cached tt k t)). Qed.
Definition instantiate (values:unit->list term) (k:nat) (t:term) : term.
Proof.
 refine(syntax_equal (fun _=>Ast.subst(values tt)k t)
  (fun _=>if supported k t then t else Ast.subst(values tt)k t) _).
 intro unused;destruct(supported k t)eqn:unchanged;cbn;[|reflexivity].
 symmetry;apply syntax_supported_subst;now rewrite <-supported_exact.
Defined.
Lemma instantiate_exact values k t : instantiate values k t = Ast.subst(values tt)k t.
Proof. reflexivity. Qed.

Fixpoint readback (c : closure) : term :=
 match c with
 | raw t => t
 | shifted n k c => Ast.lift n k (readback c)
 | suspended values k c => instantiate (fun _=>map readback values) k (readback c)
 | applied fn args => Ast.mkApps (readback fn) (map readback args)
 | raw_applied fn args => tApp (readback fn) (map readback args)
 | projected p value => tProj p (readback value)
 | flat_environment values k c _ => instantiate(fun _=>values)k(readback c)
 end.

(** Keep raw application syntax separate from [mkApps]: their behavior differs
    on empty and nested, noncanonical spines. *)
Inductive head : Type :=
| hrel (index : nat)
| hlambda (name : aname) (domain body : closure)
| hprod (name : aname) (domain body : closure)
| hlet (name : aname) (value ty body : closure)
| hcast (value : closure) (kind : cast_kind) (ty : closure)
| happ (flatten : bool) (function : closure) (arguments : list closure)
| hproj (projection : projection) (value : closure)
| redirect (value : closure)
| boundary (value : term)
| deferred (value : closure).

Definition head_readback h : term :=
 match h with
 | hrel i => tRel i
 | hlambda na a b => tLambda na (readback a) (readback b)
 | hprod na a b => tProd na (readback a) (readback b)
 | hlet na v a b => tLetIn na (readback v) (readback a) (readback b)
 | hcast v k a => tCast (readback v) k (readback a)
 | happ flatten fn args =>
   if flatten then Ast.mkApps (readback fn) (map readback args)
   else tApp (readback fn) (map readback args)
 | hproj p v => tProj p (readback v)
 | redirect v => readback v
 | boundary t => t
 | deferred c => readback c
 end.

Definition raw_head t : head :=
 match t with
 | tRel i => hrel i
 | tLambda na a b => hlambda na (raw a) (raw b)
 | tProd na a b => hprod na (raw a) (raw b)
 | tLetIn na v a b => hlet na (raw v) (raw a) (raw b)
 | tCast v k a => hcast (raw v) k (raw a)
 | tApp fn args => happ false (raw fn) (map raw args)
 | tProj p v => hproj p (raw v)
 | t => boundary t
 end.

Lemma map_readback_raw xs : map readback (map raw xs) = xs.
Proof. induction xs; cbn; congruence. Qed.
Lemma raw_head_exact t : head_readback (raw_head t) = t.
Proof. destruct t; cbn; try reflexivity. now rewrite map_readback_raw. Qed.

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

Definition shift_head n k h :=
 match h with
 | hrel i => hrel (if Nat.leb k i then n+i else i)
 | hlambda na a b => hlambda na (shifted n k a) (shifted n (S k) b)
 | hprod na a b => hprod na (shifted n k a) (shifted n (S k) b)
 | hlet na v a b => hlet na (shifted n k v) (shifted n k a) (shifted n (S k) b)
 | hcast v kind a => hcast (shifted n k v) kind (shifted n k a)
 | happ flatten fn args => happ flatten (shifted n k fn) (map (shifted n k) args)
 | hproj p v => hproj p (shifted n k v)
 | redirect v => redirect (shifted n k v)
 | boundary t => raw_head (Ast.lift n k t)
 | deferred c => deferred(shifted n k c)
 end.

Definition subst_head values k h :=
 match h with
 | hrel i =>
   if Nat.leb k i then
     match nth_error values (i-k) with
     | Some value => redirect (shifted k 0 value)
     | None => hrel (i - length values)
     end
   else hrel i
 | hlambda na a b => hlambda na (suspended values k a) (suspended values (S k) b)
 | hprod na a b => hprod na (suspended values k a) (suspended values (S k) b)
 | hlet na v a b => hlet na (suspended values k v) (suspended values k a) (suspended values (S k) b)
 | hcast v kind a => hcast (suspended values k v) kind (suspended values k a)
 | happ _ fn args => happ true (suspended values k fn) (map (suspended values k) args)
 | hproj p v => hproj p (suspended values k v)
 | redirect v => redirect (suspended values k v)
 | boundary t => if supported k t then raw_head t else deferred(suspended values k(raw t))
 | deferred c => deferred(suspended values k c)
 end.

Lemma map_shifted n k xs :
 map readback (map (shifted n k) xs) = map (Ast.lift n k) (map readback xs).
Proof. induction xs; cbn; congruence. Qed.
Lemma map_suspended values k xs :
 map readback (map (suspended values k) xs) =
 map (Ast.subst (map readback values) k) (map readback xs).
Proof. induction xs; cbn [map readback]; [reflexivity|].
 rewrite instantiate_exact IHxs;reflexivity. Qed.

Lemma shift_head_exact n k h :
 head_readback (shift_head n k h) = Ast.lift n k (head_readback h).
Proof.
 destruct h; cbn [shift_head head_readback readback]; try reflexivity.
 - destruct flatten; cbn [head_readback readback]; rewrite map_shifted;
   [symmetry; apply lift_mkApps|reflexivity].
 - apply raw_head_exact.
Qed.
Lemma subst_head_exact values k h :
 head_readback (subst_head values k h) =
 Ast.subst (map readback values) k (head_readback h).
Proof.
 destruct h; cbn [subst_head head_readback readback instantiate syntax_equal]; try reflexivity.
 - cbn [Ast.subst]. destruct (Nat.leb k index); [|reflexivity].
   rewrite nth_error_map. destruct (nth_error values (index-k)); cbn;
   [reflexivity|now rewrite map_length].
 - destruct flatten; cbn [head_readback readback]; rewrite map_suspended;
   [symmetry; apply subst_mkApps|reflexivity].
 - destruct(supported k value)eqn:unchanged;[rewrite raw_head_exact|reflexivity].
   symmetry;apply syntax_supported_subst;now rewrite <-supported_exact.
Qed.

(** Keep a flat capture flat when pushing it below binders/spines. *)
Definition flat_head values k (canonical:forallb(syntax_supported capture_bound)values=true) h:head:=
 match h with
 |hrel i=>if Nat.leb k i then
   match nth_error values(i-k)with
   |Some value=>redirect(shifted k 0(raw value))
   |None=>hrel(i-length values) end else hrel i
 |hlambda na a b=>hlambda na(flat_environment values k a canonical)(flat_environment values(S k)b canonical)
 |hprod na a b=>hprod na(flat_environment values k a canonical)(flat_environment values(S k)b canonical)
 |hlet na v a b=>hlet na(flat_environment values k v canonical)(flat_environment values k a canonical)(flat_environment values(S k)b canonical)
 |hcast v kind a=>hcast(flat_environment values k v canonical)kind(flat_environment values k a canonical)
 |happ _ fn args=>happ true(flat_environment values k fn canonical)(map(fun c=>flat_environment values k c canonical)args)
 |hproj p v=>hproj p(flat_environment values k v canonical)
 |redirect v=>redirect(flat_environment values k v canonical)
 |boundary t=>if supported k t then raw_head t else deferred(flat_environment values k(raw t)canonical)
 |deferred c=>deferred(flat_environment values k c canonical)
 end.
Lemma map_flat_readback values k canonical xs:
 map readback(map(fun c=>flat_environment values k c canonical)xs)=map(Ast.subst values k)(map readback xs).
Proof. induction xs;cbn[map readback];[reflexivity|]. now rewrite instantiate_exact IHxs. Qed.
Lemma flat_head_exact values k canonical h:
 head_readback(flat_head values k canonical h)=Ast.subst values k(head_readback h).
Proof.
 destruct h;cbn[flat_head head_readback readback instantiate syntax_equal];try reflexivity.
 - cbn[Ast.subst];destruct(Nat.leb k index);[|reflexivity].
   destruct(nth_error values(index-k));reflexivity.
 - destruct flatten;cbn[head_readback readback];rewrite map_flat_readback;
   [symmetry;apply subst_mkApps|reflexivity].
 - destruct(supported k value)eqn:unchanged;[rewrite raw_head_exact|reflexivity].
   symmetry;apply syntax_supported_subst;now rewrite <-supported_exact.
Qed.

(** One head exposure is structural in the suspension, with no evaluation fuel.
    A redirect is followed by the eventual machine, not recursively here. *)
Fixpoint expose c : head :=
 match c with
 | raw t => raw_head t
 | shifted n k c => shift_head n k (expose c)
 | suspended values k c => subst_head values k (expose c)
 | applied fn args => happ true fn args
 | raw_applied fn args => happ false fn args
 | projected p value => hproj p value
 | flat_environment values k c canonical => flat_head values k canonical(expose c)
 end.

Theorem expose_exact c : head_readback (expose c) = readback c.
Proof.
 induction c; cbn [expose readback instantiate syntax_equal].
 - apply raw_head_exact.
 - now rewrite shift_head_exact IHc.
 - now rewrite subst_head_exact IHc.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - now rewrite flat_head_exact IHc.
Qed.

(** Flat environments fuse successive beta binders only for certified canonical
    captured syntax.  Arbitrary/malformed inputs retain the original suspension. *)
Definition capture(value:term)(body:closure)
 (canonical:syntax_supported capture_bound value=true):closure.
Proof.
 assert(single:forallb(syntax_supported capture_bound)[value]=true)by(cbn;now rewrite canonical).
 pose(base:=flat_environment[value]0 body single).
 destruct body as[t|n k c|vs k c|fn args|fn args|p c|vs k c good];
 [exact base|exact base|exact base|exact base|exact base|exact base|].
 destruct k as[|k];[exact base|]. destruct k as[|k];[|exact base].
 refine(flat_environment(value::vs)0 c _);cbn;now rewrite canonical good.
Defined.
Lemma capture_exact value body canonical:
 readback(capture value body canonical)=Ast.subst[value]0(readback body).
Proof.
 unfold capture;destruct body as[t|n k c|vs k c|fn args|fn args|p c|vs k c good];try reflexivity.
 destruct k as[|[|k]];try reflexivity.
 cbn[readback instantiate syntax_equal].
 symmetry;exact(TemplateClosureSubstitution.subst_append capture_bound (readback c)[value]vs 0 good).
Qed.
Definition canonical_decision value:{syntax_supported capture_bound value=true}+{True}.
Proof.
 destruct(supported capture_bound value)eqn:checked.
 - left;now rewrite <-supported_exact.
 - right;exact I.
Defined.
Definition flat_value(values:list term)(k:nat)(body:closure)(fallback:unit->option term):option term:=
 match k,body with
 |0,raw(tRel index)=>Some(match nth_error values index with Some value=>value|None=>tRel(index-length values)end)
 |_,_=>fallback tt
 end.
Lemma flat_value_exact values k body fallback:
 (forall value,fallback tt=Some value->Ast.subst values k(readback body)=value)->
 forall value,flat_value values k body fallback=Some value->Ast.subst values k(readback body)=value.
Proof.
 intro correct;destruct k;destruct body;try exact correct.
 destruct t;try exact correct.
 cbn[flat_value readback Ast.subst];try rewrite Nat.sub_0_r;
 match goal with|-context[nth_error values ?i]=>destruct(nth_error values i)end;intros answer found;injection found as <-;
 [apply syntax_zero_lift|reflexivity].
Qed.
(** Recover syntactically unchanged captures without reading their environments. *)
Fixpoint concrete c:option term:=
 match c with
 |raw value=>Some value
 |suspended _ k body=>
   match concrete body with Some value=>if supported k value then Some value else None|None=>None end
 |flat_environment values k body _=>flat_value values k body(fun _=>
   match concrete body with Some value=>if supported k value then Some value else None|None=>None end)
 |shifted 0 _ body=>concrete body
 |_=>None
 end.
Lemma concrete_exact c value:concrete c=Some value ->readback c=value.
Proof.
 induction c in value|-*;cbn[concrete readback];try discriminate;intro found.
 - now injection found.
 - destruct amount;[|discriminate]. rewrite syntax_zero_lift;now apply IHc.
 - destruct(concrete c)as[t|]eqn:body;[|discriminate].
   destruct(supported cutoff t)eqn:unchanged;[|discriminate];injection found as <-.
   rewrite(IHc t eq_refl)instantiate_exact;apply syntax_supported_subst;now rewrite <-supported_exact.
 - rewrite instantiate_exact. eapply flat_value_exact;[|exact found].
   intros answer ran;destruct(concrete c)as[t|]eqn:body;[|discriminate].
   destruct(supported cutoff t)eqn:unchanged;[|discriminate];injection ran as <-.
   rewrite(IHc t eq_refl);apply syntax_supported_subst;now rewrite <-supported_exact.
Qed.
Definition beta_capture(argument body:closure):closure:=
 match concrete argument with
 |Some value=>match canonical_decision value with
              |left canonical=>capture value body canonical
              |right _=>suspended[argument]0 body end
 |None=>suspended[argument]0 body
 end.
Lemma beta_capture_exact argument body:
 readback(beta_capture argument body)=Ast.subst[readback argument]0(readback body).
Proof.
 unfold beta_capture;destruct(concrete argument)as[value|]eqn:available;[|reflexivity].
 destruct(canonical_decision value);[rewrite capture_exact(concrete_exact _ _ available);reflexivity|reflexivity].
Qed.
(** An unused binder must not inspect or materialize its supplied argument. *)
Definition beta(argument body:closure):closure:=
 match concrete body with
 |Some value=>if supported 0 value then body else beta_capture argument body
 |None=>beta_capture argument body
 end.
Lemma beta_exact argument body:
 readback(beta argument body)=Ast.subst[readback argument]0(readback body).
Proof.
 unfold beta;destruct(concrete body)as[value|]eqn:available;[|apply beta_capture_exact].
 destruct(supported 0 value)eqn:unused;[|apply beta_capture_exact].
 rewrite(concrete_exact body value available);symmetry.
 apply syntax_supported_subst;now rewrite <-supported_exact.
Qed.
End TemplateClosure.
