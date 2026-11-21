(* Distributed under the terms of the MIT license. *)
(** Suspensions for a closure reduction machine.  Read-back is a specification,
    not the operation used to inspect a suspended lambda/application spine.
    Unknown heads retain the original syntax operations at the boundary. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From Stdlib Require Import List ssreflect.
Import ListNotations.

Module TemplateClosure.

Inductive closure : Type :=
| raw (t : term)
| shifted (amount cutoff : nat) (value : closure)
| suspended (values : list closure) (cutoff : nat) (value : closure)
| applied (function : closure) (arguments : list closure)
| raw_applied (function : closure) (arguments : list closure)
| projected (projection : projection) (value : closure).

Fixpoint readback (c : closure) : term :=
 match c with
 | raw t => t
 | shifted n k c => Ast.lift n k (readback c)
 | suspended values k c => Ast.subst (map readback values) k (readback c)
 | applied fn args => Ast.mkApps (readback fn) (map readback args)
 | raw_applied fn args => tApp (readback fn) (map readback args)
 | projected p value => tProj p (readback value)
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
| boundary (value : term).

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
 | boundary t => raw_head (Ast.subst (map readback values) k t)
 end.

Lemma map_shifted n k xs :
 map readback (map (shifted n k) xs) = map (Ast.lift n k) (map readback xs).
Proof. induction xs; cbn; congruence. Qed.
Lemma map_suspended values k xs :
 map readback (map (suspended values k) xs) =
 map (Ast.subst (map readback values) k) (map readback xs).
Proof. induction xs; cbn; congruence. Qed.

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
 destruct h; cbn [subst_head head_readback readback]; try reflexivity.
 - cbn [Ast.subst]. destruct (Nat.leb k index); [|reflexivity].
   rewrite nth_error_map. destruct (nth_error values (index-k)); cbn;
   [reflexivity|now rewrite map_length].
 - destruct flatten; cbn [head_readback readback]; rewrite map_suspended;
   [symmetry; apply subst_mkApps|reflexivity].
 - apply raw_head_exact.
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
 end.

Theorem expose_exact c : head_readback (expose c) = readback c.
Proof.
 induction c; cbn [expose readback].
 - apply raw_head_exact.
 - now rewrite shift_head_exact IHc.
 - now rewrite subst_head_exact IHc.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.

(** Beta/zeta construction extends a suspension; neither body nor argument is
    traversed at construction time.  No substitutions are silently composed. *)
Definition beta argument body := suspended [argument] 0 body.
Lemma beta_exact argument body :
 readback (beta argument body) = Ast.subst [readback argument] 0 (readback body).
Proof. reflexivity. Qed.

End TemplateClosure.
