(* Distributed under the terms of the MIT license. *)
(** First certified closure machine: delayed beta/zeta and administrative head
    exposure.  Remaining heads delegate to the unchanged full split evaluator,
    including its typed singleton, fixpoint, quotient and primitive rules.
    This module is not installed as the production backend. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateClosureSyntax
 TemplateConversionPartial TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import List ssreflect.
Import ListNotations.
Local Open Scope type_scope.

Module TemplateClosureMachine.
Import TemplateClosure.

Definition advance c : option closure :=
 match expose c with
 | redirect next => Some next
 | hcast value _ _ => Some value
 | hlet _ value _ body => Some (beta value body)
 | happ _ fn (arg::rest) =>
   match expose fn with
   | hlambda _ _ body => Some (applied (beta arg body) rest)
   | _ => None
   end
 | _ => None
 end.

Section Reference.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) (context : Ast.Env.context).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
Definition query c := split_local (request_whnf context (readback c)).
Definition reference_run c := template_split_run declarations universes (query c).

Lemma reference_cast value kind ty result :
 graph reference (split_local (request_whnf context value)) result ->
 graph reference (split_local (request_whnf context (tCast value kind ty))) result.
Proof.
 intro execution. unfold graph. cbn [TemplateSplit.step TemplatePartial.step
   TemplatePartial.whnf_step template_split_import TemplatePartial.call_whnf].
 econstructor; [exact execution|constructor].
Qed.
Lemma reference_let name value ty body result :
 graph reference (split_local (request_whnf context (Ast.subst [value] 0 body))) result ->
 graph reference (split_local (request_whnf context (tLetIn name value ty body))) result.
Proof.
 intro execution. unfold graph. cbn [TemplateSplit.step TemplatePartial.step
   TemplatePartial.whnf_step template_split_import TemplatePartial.call_whnf].
 rewrite shared_subst_exact. econstructor; [exact execution|constructor].
Qed.
Lemma reference_beta name ty body arg rest result :
 graph reference (split_local (request_whnf context
   (Ast.mkApps (Ast.subst [arg] 0 body) rest))) result ->
 graph reference (split_local (request_whnf context
   (tApp (tLambda name ty body) (arg::rest)))) result.
Proof.
 intro execution. unfold graph. cbn [TemplateSplit.step TemplatePartial.step
   TemplatePartial.whnf_step template_split_import TemplatePartial.call_whnf
   TemplatePartial.action_bind orec_bind].
 apply orec_returns_graph. refine (@returns_call template_split_request template_split_response reference
   (option term) (split_local (request_whnf context (tLambda name ty body))) _
   (Some (tLambda name ty body)) result _ _).
 - unfold graph. constructor.
 - cbn [AstUtils.decompose_app TemplatePartial.p_application_step
     template_split_import TemplatePartial.call_whnf app shared_subst0].
   rewrite shared_subst_exact. econstructor; [exact execution|constructor].
Qed.

Theorem advance_reference c next result :
 advance c = Some next -> graph reference (query next) result ->
 graph reference (query c) result.
Proof.
 unfold advance. pose proof (expose_exact c) as same.
 destruct (expose c) eqn:exposed; cbn in same; try discriminate;
   intros moved execution.
 - injection moved as <-. unfold query in *. cbn [readback] in execution; rewrite ?beta_exact in execution. rewrite <- same.
   apply reference_let. exact execution.
 - injection moved as <-. unfold query in *. cbn [readback] in execution; rewrite ?beta_exact in execution. rewrite <- same.
   apply reference_cast. exact execution.
 - destruct arguments as [|arg rest]; [discriminate|].
   pose proof (expose_exact function) as function_same.
   destruct (expose function); try discriminate.
   injection moved as <-. unfold query in *. cbn [readback] in execution; rewrite ?beta_exact in execution. rewrite <- same.
   rewrite <- function_same. destruct flatten; cbn [Ast.mkApps];
   apply reference_beta; exact execution.
 - injection moved as <-. unfold query in *. now rewrite <- same.
Qed.

Definition response (_ : closure) := option term.
Definition step c : orec closure response (response c) :=
 match advance c with
 | Some next => o_rec next o_ret
 | None => o_lift (reference_run c)
 end.
Definition run c := computational_pfix step c.

(** Translate machine requests into the reference requests they denote. *)
Fixpoint import {A} (tree : orec closure response A) :
 orec template_split_request template_split_response A :=
 match tree with
 | o_ret value => o_ret value
 | o_grd ready next => o_grd ready (fun h => import (next h))
 | o_rec c next => o_rec (query c) (fun value => import (next value))
 end.

Lemma import_lift {A} (value : partial A) : import (o_lift value) = o_lift value.
Proof. reflexivity. Qed.
Lemma lift_observe {X} (p : partial X) result :
 orec_returns reference (o_lift p) result -> p ↦ result.
Proof.
 destruct p as [P v]. cbn [o_lift]. intro execution.
 depelim execution. depelim execution.
 split; [exact h|]. intro other. apply unique_value.
Qed.
Lemma reference_observe c result :
 orec_returns reference (o_lift (reference_run c)) result ->
 graph reference (query c) result.
Proof.
 intro execution. apply (proj2 (computational_pfix_graph_iff _ _ _)).
 now apply lift_observe in execution.
Qed.

Lemma step_reference c result :
 orec_returns reference (import (step c)) result ->
 graph reference (query c) result.
Proof.
 unfold step. destruct (advance c) as [next|] eqn:moved; cbn [import].
 - intro execution. apply orec_returns_call_inv in execution.
   destruct execution as [value [first last]].
   apply orec_returns_ret_inv in last. subst result.
   eapply advance_reference; eassumption.
 - rewrite import_lift. apply reference_observe.
Qed.

Theorem graph_sound c result :
 graph step c result -> graph reference (query c) result.
Proof.
 intro execution.
 assert (replay : forall root (tree : orec closure response (response root)) value,
   orec_graph step tree value -> orec_returns reference (import tree) value).
 { intros root tree value traced. induction traced; cbn [import].
   - constructor.
   - econstructor. exact IHtraced.
   - econstructor; [apply step_reference; exact IHtraced1|exact IHtraced2]. }
 apply step_reference. exact (replay c _ _ execution).
Qed.

Lemma run_advance c next result :
 advance c = Some next -> run next ↦ result -> run c ↦ result.
Proof.
 intros moved computed. unfold run in *.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 change (orec_graph step (step c) result). unfold step at 2. rewrite moved.
 refine (@rec_graph closure response step c next (fun answer => o_ret answer)
   result result _ _).
 - apply (proj2 (computational_pfix_graph_iff _ _ _)). exact computed.
 - exact (@ret_graph closure response step c result).
Qed.
Lemma run_delegate c result :
 advance c = None -> reference_run c ↦ result -> run c ↦ result.
Proof.
 intros stopped computed. unfold run.
 apply (proj1 (computational_pfix_graph_iff _ _ _)).
 apply orec_returns_graph. unfold step. rewrite stopped. unfold o_lift.
 apply returns_guard with (h:=proj1 computed).
 replace (value (reference_run c) (proj1 computed)) with result.
 - constructor.
 - symmetry. apply (proj2 computed).
Qed.

Theorem run_sound c result : run c ↦ result -> reference_run c ↦ result.
Proof.
 unfold run,reference_run,template_split_run.
 rewrite <- !computational_pfix_graph_iff. apply graph_sound.
Qed.

End Reference.
End TemplateClosureMachine.
