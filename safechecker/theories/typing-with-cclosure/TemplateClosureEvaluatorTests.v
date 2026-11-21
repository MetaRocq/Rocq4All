(* Distributed under the terms of the MIT license. *)
(** Finite operational certificates.  These are not source-typing claims. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine TemplateClosureTests
 TemplateClosureStack TemplateClosureShortcut TemplateClosureEvaluator.
From Partial Require Import Partial Util PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateClosure.
Section Tests.
Variable universes : template_universe_comparison.
Definition decline (q:template_split_request) : partial(option(template_split_response q)) := p_ret None.
Lemma decline_sound q value : decline q ↦ Some value -> graph(TemplateSplit.step [] universes)q value.
Proof. intro observed;apply TemplateClosureShortcut.return_observe in observed;discriminate. Qed.
Lemma decline_ready q : defined(decline q).
Proof. exact I. Qed.
Definition beta_term := tApp(tLambda closure_test_name closure_test_type(tRel 0))[closure_test_type].
Example zero_budget_reference_fallback :
 TemplateClosureEvaluator.run [] universes decline (fun _=>false) 0 (fun _=>false)
 (split_local(request_whnf [] beta_term)) ↦ Some closure_test_type.
Proof.
 apply(proj2(@TemplateClosureEvaluator.run_reference [] universes decline (fun _=>false) 0
  (fun _=>false) decline_sound decline_ready _ _)).
 exact(@TemplateClosureMachine.run_sound [] universes [] (raw beta_term)
  (Some closure_test_type)(beta_identity_executes universes)).
Qed.
Example scheduler_stop_preserves_beta :
 TemplateClosureEvaluator.run [] universes decline (fun _=>true) 32 (fun _=>true)
 (split_local(request_whnf [] beta_term)) ↦ Some closure_test_type.
Proof.
 apply(proj2(@TemplateClosureEvaluator.run_reference [] universes decline (fun _=>true) 32
  (fun _=>true) decline_sound decline_ready _ _)).
 exact(@TemplateClosureMachine.run_sound [] universes [] (raw beta_term)
  (Some closure_test_type)(beta_identity_executes universes)).
Qed.
Example original_failure_is_not_success :
 TemplateClosureEvaluator.run [] universes decline (fun _=>true) 32 (fun _=>false)
 (split_local(request_whnf [] (tRel 99))) ↦ None.
Proof.
 apply(proj2(@TemplateClosureEvaluator.run_reference [] universes decline (fun _=>true) 32
  (fun _=>false) decline_sound decline_ready _ _)).
 apply(proj1(computational_pfix_graph_iff _ _ _));constructor.
Qed.
Example explicit_stack_is_ready :
 defined(TemplateClosureEvaluator.run_state [] universes decline (fun _=>false) 0
  (fun _=>false) [] (TemplateClosureStack.State(raw closure_test_type)[])).
Proof.
 apply(@TemplateClosureEvaluator.run_state_ready [] universes decline (fun _=>false) 0
  (fun _=>false) decline_sound decline_ready).
 exact(proj1(sort_reference universes)).
Qed.
End Tests.
