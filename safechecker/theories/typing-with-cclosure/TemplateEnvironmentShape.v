(* Distributed under the terms of the MIT license. *)
(** Small shape certificates. No closure's descendants are materialized. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentComparison.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentComparison.
Module TemplateEnvironmentShape.
Definition atom t:=match t with
 |tVar _|tSort _|tConst _ _|tInd _ _|tConstruct _ _ _|tInt _|tFloat _|tString _|tNat _ _=>true
 |_=>false end.
Lemma boundary_atom work c value:view work c=Some(boundary value)->atom value=true.
Proof.
 induction work as[|work IH]in c,value|-*;[discriminate|].
 destruct c as[body environment|index|amount cutoff inner];cbn[view];try discriminate.
 destruct body;cbn[view];try discriminate;
 try(intro found;injection found as <-;reflexivity).
 apply IH.
Qed.
Definition nonapplication work c:=match view work c with
 |Some(happ _ _)|None=>false|Some(boundary value)=>negb(Ast.isApp value)|_=>true end.
Lemma nonapplication_exact work c:nonapplication work c=true->Ast.isApp(readback c)=false.
Proof.
 unfold nonapplication;destruct(view work c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(view_exact _ _ _ seen);destruct h;cbn[head_readback Ast.isApp];try discriminate;try reflexivity.
 apply Bool.negb_true_iff.
Qed.
Fixpoint nonnatural work c:=match work with
 |0=>false
 |S work=>match view(S work)c with
   |None=>false
   |Some(happ function [])=>nonnatural work function
   |Some(boundary(tNat _ _))=>false
   |_=>true end end.
Lemma apps_nonnatural function arguments:arguments<>[]->forall family value,
 Ast.mkApps function arguments<>tNat family value.
Proof. destruct arguments;[contradiction|];destruct function;discriminate. Qed.
Lemma nonnatural_exact work c:nonnatural work c=true->forall family value,readback c<>tNat family value.
Proof.
 induction work as[|work IH]in c|-*;[discriminate|].
 cbn[nonnatural];destruct(view(S work)c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(view_exact _ _ _ seen);destruct h;cbn[head_readback];try solve[intros checked family literal impossible;discriminate impossible].
 - destruct arguments0 as[|arg arguments0];[cbn[Ast.mkApps];apply IH|].
   intros _;apply apps_nonnatural;discriminate.
 - destruct value;cbn;try discriminate;intros _ family literal;discriminate.
Qed.
Definition process_nonnatural work p:=match p.(spine)with
 |[]=>nonnatural work p.(TemplateEnvironmentMachine.head)|_=>true end.
Lemma process_nonnatural_exact work p:process_nonnatural work p=true->
 forall family value,process_readback p<>tNat family value.
Proof.
 destruct p as[focus prefix];unfold process_nonnatural,process_readback;cbn.
 destruct prefix as[|arg prefix];[apply nonnatural_exact|].
 intros _;apply apps_nonnatural;discriminate.
Qed.
Lemma disjoint_false work first second:
 orb(process_nonnatural work first)(process_nonnatural work second)=true->
 template_native_disjoint(process_readback first)(process_readback second)=false.
Proof.
 intro checked;apply orb_true_iff in checked as[checked|checked].
 - pose proof(process_nonnatural_exact _ _ checked)as not_nat.
   unfold template_native_disjoint;destruct(process_readback first);try reflexivity.
   exfalso;eapply not_nat;reflexivity.
 - pose proof(process_nonnatural_exact _ _ checked)as not_nat.
   unfold template_native_disjoint;destruct(process_readback second);try(destruct(process_readback first);reflexivity).
   exfalso;eapply not_nat;reflexivity.
Qed.
End TemplateEnvironmentShape.
