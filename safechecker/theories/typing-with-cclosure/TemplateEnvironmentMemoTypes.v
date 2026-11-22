(* Distributed under the terms of the MIT license. *)
(** Cache certificates quantify over every reference body with the same WHNF
    rules. Store types retain declarations, universes and context as indices;
    these logical indices and certificates are erased by extraction. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentEquality.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentMachine TemplateEnvironmentClosure.
Module TemplateEnvironmentMemoTypes.
Fixpoint equal_closures first second:=match first,second with
 |[],[]=>true|x::xs,y::ys=>TemplateEnvironmentEquality.equal x y&&equal_closures xs ys|_,_=>false end.
Lemma equal_closures_sound first second:equal_closures first second=true->first=second.
Proof.
 induction first as[|x xs IH]in second|-*;destruct second as[|y ys];try discriminate;[reflexivity|].
 cbn[equal_closures];rewrite andb_true_iff;intros[heads tails].
 now rewrite(TemplateEnvironmentEquality.equal_sound _ _ heads)(IH _ tails).
Qed.
Fixpoint equal_frames(first second:list frame):bool:=match first,second with
 |[],[]=>true
 |arguments flat xs::first,arguments other ys::second=>Bool.eqb flat other&&equal_closures xs ys&&equal_frames first second
 |projection_frame info::first,projection_frame other::second=>eqb info other&&equal_frames first second
 |_,_=>false end.
Lemma equal_frames_sound first second:equal_frames first second=true->first=second.
Proof.
 induction first as[|[flat xs|info]first IH]in second|-*;
 destruct second as[|[other ys|other]second];try discriminate;[reflexivity| |].
 - cbn[equal_frames];repeat rewrite andb_true_iff;intros[[flags values]frames].
   destruct flat,other;try discriminate flags;
   now rewrite(equal_closures_sound _ _ values)(IH _ frames).
 - cbn[equal_frames];rewrite andb_true_iff;intros[infos frames].
   apply ReflectEq.eqb_eq in infos;subst other;now rewrite(IH _ frames).
Qed.
Definition equal_configuration first second:=match first,second with
 |seeking x xs,seeking y ys=>TemplateEnvironmentEquality.equal x y&&equal_frames xs ys
 |ready x xs fs,ready y ys gs=>TemplateEnvironmentEquality.equal x y&&equal_closures xs ys&&equal_frames fs gs
 |_,_=>false end.
Lemma equal_configuration_sound first second:equal_configuration first second=true->first=second.
Proof.
 destruct first,second;cbn[equal_configuration];try discriminate;repeat rewrite andb_true_iff.
 - intros[heads frames];now rewrite(TemplateEnvironmentEquality.equal_sound _ _ heads)(equal_frames_sound _ _ frames).
 - intros[[heads values]frames];now rewrite(TemplateEnvironmentEquality.equal_sound _ _ heads)
   (equal_closures_sound _ _ values)(equal_frames_sound _ _ frames).
Qed.
Definition certified declarations universes context c p:=
 forall reference:forall q,orec template_split_request template_split_response(template_split_response q),
 (forall t,reference(split_local(request_whnf context t))=
   TemplateSplit.step declarations universes(split_local(request_whnf context t)))->
 graph reference(split_local(request_whnf context(configuration_readback c)))(Some(process_readback p)).
Record entry declarations universes context:Type:={
 key:configuration;answer:process;
 correct:certified declarations universes context key answer }.
Arguments key{declarations universes context}_ .
Arguments answer{declarations universes context}_ .
Arguments correct{declarations universes context}_ .
End TemplateEnvironmentMemoTypes.
