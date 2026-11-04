(* Distributed under the terms of the MIT license. *)
(** Finite enumeration of every raw constructor abstraction. Owner-free syntax
    contributes its identity abstraction as well as the alternatives obtained
    by visiting children or selected reducts. Uniformity reuses the existing
    worker. Source accessibility proves termination, and list membership is
    equivalent to the original raw abstraction relation. No execution bound
    or normal-source hypothesis is used. This module supplies a fallback
    primitive; the public positivity worker is integrated separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityAbstraction PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_candidate_request := (list Ast.term * Ast.term)%type.
Definition nested_candidate_response (_:nested_candidate_request) := list Ast.term.
Definition nested_candidate_call {C} parameters t
 (next:list Ast.term -> orec nested_candidate_request nested_candidate_response C) :=
 @o_rec nested_candidate_request nested_candidate_response C (parameters,t) next.
Definition nested_candidate_pairs {A B C}(f:A->B->C)(left:list A)(right:list B) :=
 flat_map(fun x=>map(f x)right)left.
Fixpoint nested_candidate_arguments parameters args :
 orec nested_candidate_request nested_candidate_response (list(list Ast.term)) :=
 match args with
 | []=>o_ret [[]]
 | arg::args=>nested_candidate_call parameters arg(fun first=>
   orec_bind(nested_candidate_arguments parameters args)(fun rest=>
     o_ret(nested_candidate_pairs (@cons Ast.term)first rest)))
 end.
Lemma nested_candidate_lift_returns {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 p ↦ result -> orec_returns worker (o_lift p) result.
Proof.
 intros [domain computed]. unfold o_lift. apply returns_guard with(h:=domain).
 rw(computed domain). constructor.
Qed.
Lemma nested_candidate_pairs_member {A B C}(f:A->B->C)left right result :
 In result(nested_candidate_pairs f left right) <->
 exists x y, In x left /\ In y right /\ result=f x y.
Proof.
 unfold nested_candidate_pairs. rw in_flat_map. split.
 - intros[x [member mapped]]. apply in_map_iff in mapped as [y [same present]].
   exists x,y. repeat split; auto.
 - intros[x [y [member [present same]]]]. exists x. split; [exact member|].
   subst result. now apply in_map.
Qed.
Lemma nested_candidate_pairs_All {A B C}(P:A->Type)(Q:B->Type)(R:C->Type)
 (f:A->B->C)left right : All P left -> All Q right ->
 (forall x y,P x -> Q y -> R(f x y)) -> All R(nested_candidate_pairs f left right).
Proof.
 intros first second combine. induction first as [|x xs hx first ih]; unfold nested_candidate_pairs in *; cbn.
 - constructor.
 - apply All_app_inv; [|exact ih]. apply All_map.
   eapply All_impl; [exact second|]. intros y hy. now apply combine.
Qed.
Section Soundness.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let relation:=nested_raw_abstraction declarations owner marker u nrec.
Definition nested_candidate_post(q:nested_candidate_request)(results:nested_candidate_response q) : Prop :=
 ∥All(relation q.1 q.2)results∥.
Lemma nested_candidate_add_identity parameters source results :
 All(relation parameters source)results ->
 nested_candidate_post(parameters,source)
 ((if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++results).
Proof.
 intro checked. apply sq,All_app_inv; [|exact checked].
 destruct(template_no_ind_occ owner.(inductive_mind)source)eqn:absent; constructor.
 - now apply nra_closed.
 - constructor.
Qed.
Lemma nested_candidate_args_sound parameters args a
 (k:list(list Ast.term)->orec nested_candidate_request nested_candidate_response(nested_candidate_response a)) :
 (forall results,All(All2(relation parameters)args)results ->
   orec_ind_step a (fun _=>True)nested_candidate_post(k results)) ->
 orec_ind_step a (fun _=>True)nested_candidate_post(orec_bind(nested_candidate_arguments parameters args)k).
Proof.
 revert k. induction args as [|arg args ih]; intros k accepted;
 cbn[nested_candidate_arguments nested_candidate_call orec_bind orec_ind_step].
 - apply accepted. constructor; constructor.
 - split; [exact I|]. intros results [checked].
   apply nested_ind_bind_assoc. apply ih. intros tails ready. apply accepted.
   eapply nested_candidate_pairs_All; [exact checked|exact ready|].
   intros x xs head tail. now constructor.
Qed.
End Soundness.
Lemma nested_candidate_lift_inv {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 orec_returns worker(o_lift p)result -> p ↦ result.
Proof.
 intro execution. unfold o_lift in execution. depelim execution.
 apply(proj2(hasdef_equiv _ _ h)). now apply orec_returns_ret_inv in execution.
Qed.
