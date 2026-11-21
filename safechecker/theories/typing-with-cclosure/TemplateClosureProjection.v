(* Distributed under the terms of the MIT license. *)
(** Select a record field while it is still a closure.  Neither siblings nor
    the selected field are read back to find that field.  The source reference
    still decides all other projection/cofix/failure cases. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateClosureSyntax
 TemplateClosureMachine TemplateConversionPartial TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations.

Module TemplateClosureProjection.
Import TemplateClosure.

Record constructor_head := ConstructorHead {
 family : Kernames.inductive; ordinal : nat; instance : Instance.t; fields : list closure
}.
Definition constructor_view c :=
 match expose c with
 | boundary (tConstruct ind idx u) => Some (ConstructorHead ind idx u [])
 | happ _ fn args =>
   match expose fn with
   | boundary (tConstruct ind idx u) => Some (ConstructorHead ind idx u args)
   | _ => None
   end
 | _ => None
 end.
Definition select c :=
 match expose c with
 | hproj p value =>
   match constructor_view value with
   | Some head =>
     if eqb head.(family) p.(proj_ind) then
       nth_error head.(fields) (p.(proj_npars)+p.(proj_arg))
     else None
   | None => None
   end
 | _ => None
 end.

Section Reference.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) (context : Ast.Env.context).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
Local Abbreviation query := (TemplateClosureMachine.query context).
Local Abbreviation reference_run := (TemplateClosureMachine.reference_run declarations universes context).

Lemma constructor_application ind idx u args :
 graph reference (split_local (request_whnf context (tApp (tConstruct ind idx u) args)))
   (Some (Ast.mkApps (tConstruct ind idx u) args)).
Proof.
 unfold graph. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
   TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind template_split_import].
 apply orec_returns_graph.
 refine (@returns_call template_split_request template_split_response reference
   (option term) (split_local (request_whnf context (tConstruct ind idx u))) _
   (Some (tConstruct ind idx u)) _ _ _).
 - unfold graph. constructor.
 - cbn [AstUtils.decompose_app TemplatePartial.p_application_step app
     template_split_import TemplatePartial.lift_option]. constructor.
Qed.
Lemma constructor_view_reference c head : constructor_view c = Some head ->
 graph reference (query c)
   (Some (Ast.mkApps (tConstruct head.(family) head.(ordinal) head.(instance))
      (map readback head.(fields)))).
Proof.
 unfold constructor_view. pose proof (expose_exact c) as same.
 destruct (expose c); try discriminate.
 - pose proof (expose_exact function) as fn_same.
   destruct (expose function); try discriminate.
   destruct value; try discriminate. intro found. injection found as <-.
   unfold query,TemplateClosureMachine.query. rewrite <- same. cbn [head_readback].
   rewrite <- fn_same. cbn [head_readback family ordinal instance fields].
   destruct flatten; [destruct arguments; cbn [Ast.mkApps map]|];
     try apply constructor_application; unfold graph; constructor.
 - destruct value; try discriminate. intro found. injection found as <-.
   unfold query,TemplateClosureMachine.query. rewrite <- same.
   cbn [head_readback family ordinal instance fields map Ast.mkApps]. unfold graph. constructor.
Qed.

Lemma projection_reference p value head field result :
 constructor_view value = Some head -> eqb head.(family) p.(proj_ind) = true ->
 nth_error head.(fields) (p.(proj_npars)+p.(proj_arg)) = Some field ->
 graph reference (query field) result ->
 graph reference (split_local (request_whnf context (tProj p (readback value)))) result.
Proof.
 intros viewed family_equal selected execution.
 unfold graph. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
   TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind template_split_import].
 apply orec_returns_graph.
 refine (@returns_call template_split_request template_split_response reference
   (option term) (query value) _
   (Some (Ast.mkApps (tConstruct head.(family) head.(ordinal) head.(instance))
      (map readback head.(fields)))) result _ _).
 - now apply constructor_view_reference.
 - cbn. unfold TemplatePartial.p_projection_step.
   rewrite (AstUtils.decompose_app_mkApps
     (tConstruct head.(family) head.(ordinal) head.(instance))
     (map readback head.(fields)) eq_refl).
   rewrite family_equal nth_error_map selected.
   cbn [template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind
     TemplatePartial.lift_option orec_bind option_map].
   econstructor; [exact execution|constructor].
Qed.

Theorem select_reference c field result :
 select c = Some field -> graph reference (query field) result -> graph reference (query c) result.
Proof.
 unfold select. pose proof (expose_exact c) as same.
 destruct (expose c); try discriminate.
 destruct (constructor_view value) as [head|] eqn:viewed; [|discriminate].
 destruct (eqb head.(family) projection.(proj_ind)) eqn:matches; [|discriminate].
 intros selected execution. unfold query,TemplateClosureMachine.query. rewrite <- same.
 cbn [head_readback]. eapply projection_reference; eassumption.
Qed.

Definition run c :=
 match select c with
 | Some field => TemplateClosureMachine.run declarations universes context field
 | None => TemplateClosureMachine.run declarations universes context c
 end.
Theorem run_sound c result : run c ↦ result -> reference_run c ↦ result.
Proof.
 unfold run. destruct (select c) as [field|] eqn:selected.
 - intro execution. pose proof (@TemplateClosureMachine.run_sound declarations universes context field result execution) as replayed.
   apply (proj1 (computational_pfix_graph_iff _ _ _)).
   eapply select_reference; [exact selected|].
   apply (proj2 (computational_pfix_graph_iff _ _ _)). exact replayed.
 - exact (@TemplateClosureMachine.run_sound declarations universes context c result).
Qed.
End Reference.
End TemplateClosureProjection.
