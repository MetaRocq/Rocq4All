(* Distributed under the terms of the MIT license. *)
(** Exact structural equality of closure representations. The native sharing
    shortcut is justified by [equal_reflexive]/[environment_reflexive]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateEnvironmentClosure.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure.
Module TemplateEnvironmentEquality.
(** A conservative positive identity hint. Native extraction can return true
    for physically identical immutable data; only the equality witness matters. *)
Definition identity_witness{A:Type}(first second:A):{b:bool|b=true->first=second}.
Proof. refine(@exist _ _ false _);discriminate. Defined.
Definition identity_hint{A:Type}(first second:A):bool:=proj1_sig(identity_witness first second).
Lemma identity_hint_sound{A:Type}(first second:A):identity_hint first second=true->first=second.
Proof. exact(proj2_sig(identity_witness first second)). Qed.
Definition share_equality{A:Type}(first second:A)(compute:unit->bool):bool:=compute tt.
Definition share_term(first second:term)(compute:unit->bool):bool:=compute tt.
Definition term_equal first second:=share_term first second(fun _=>eqb_template_term first second).
Lemma term_equal_exact first second:term_equal first second=eqb_template_term first second.
Proof. reflexivity. Qed.
Lemma term_equal_reflexive body:term_equal body body=true.
Proof. rewrite term_equal_exact;destruct(eqb_template_term_spec body body);[reflexivity|contradiction]. Qed.
Fixpoint equal(first second:closure){struct first}:bool:=
 share_equality first second(fun _=>match first,second with
 |code body env,code other tail=>term_equal body other&&equal_environment env tail
 |variable index,variable other=>Nat.eqb index other
 |relocated amount cutoff value,relocated other cut tail=>
   Nat.eqb amount other&&Nat.eqb cutoff cut&&equal value tail
 |_,_=>false end)
with equal_environment(first second:environment){struct first}:bool:=
 share_equality first second(fun _=>match first,second with
 |identity offset,identity other=>Nat.eqb offset other
 |captured value tail,captured other rest=>equal value other&&equal_environment tail rest
 |shifted amount tail,shifted other rest=>Nat.eqb amount other&&equal_environment tail rest
 |_,_=>false end).
Fixpoint equal_sound first second{struct first}:equal first second=true->first=second
with environment_sound first second{struct first}:equal_environment first second=true->first=second.
Proof.
 - destruct first,second;cbn[equal share_equality term_equal share_term];try discriminate;intro checked.
   + apply andb_true_iff in checked as[bodies tails_equal].
     change(eqb_template_term body body0=true)in bodies.
     destruct(eqb_template_term_spec body body0)as[same|different];[subst body0|discriminate bodies].
     now rewrite(environment_sound _ _ tails_equal).
   + apply Nat.eqb_eq in checked;now subst.
   + repeat rewrite andb_true_iff in checked;destruct checked as[[amounts cutoffs]values_equal].
     apply Nat.eqb_eq in amounts;apply Nat.eqb_eq in cutoffs;subst.
     now rewrite(equal_sound _ _ values_equal).
 - destruct first,second;cbn[equal_environment share_equality];try discriminate;intro checked.
   + apply Nat.eqb_eq in checked;now subst.
   + apply andb_true_iff in checked as[values_equal tails_equal].
     now rewrite(equal_sound _ _ values_equal)(environment_sound _ _ tails_equal).
   + apply andb_true_iff in checked as[amounts tails_equal];apply Nat.eqb_eq in amounts;subst.
     now rewrite(environment_sound _ _ tails_equal).
Defined.
Fixpoint equal_reflexive first{struct first}:equal first first=true
with environment_reflexive first{struct first}:equal_environment first first=true.
Proof.
 - destruct first;cbn[equal share_equality term_equal share_term].
   + rewrite term_equal_reflexive;cbn;apply environment_reflexive.
   + apply Nat.eqb_refl.
   + now rewrite !Nat.eqb_refl equal_reflexive.
 - destruct first;cbn[equal_environment share_equality].
   + apply Nat.eqb_refl.
   + now rewrite equal_reflexive environment_reflexive.
   + now rewrite Nat.eqb_refl environment_reflexive.
Defined.
End TemplateEnvironmentEquality.
