(* Distributed under the terms of the MIT license. *)
(** Operational certificates, including malformed syntax and budget fallback.
    These fixtures make no source-typing claim. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine TemplateClosureStack
 TemplateClosureStackTests TemplateClosureProjection TemplateClosureKernel TemplateClosureShortcut TemplateClosureTests.
From Partial Require Import Partial Util PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateClosure.
Definition evaluate := TemplateClosureKernel.evaluate [] [].
Definition lam t := raw(tLambda closure_test_name closure_test_type t).
Definition identity := lam (tRel 0).
Example beta_two_pending :
 evaluate 12 (raw_applied (lam(tLambda closure_test_name closure_test_type (tRel 1)))
   [raw closure_test_type;raw(tRel 99)])=Some closure_test_type.
Proof. reflexivity. Qed.
Example beta_under_function_position :
 evaluate 12 (raw_applied (raw_applied (lam(tRel 0)) [identity]) [raw closure_test_type])=Some closure_test_type.
Proof. reflexivity. Qed.
Example projection_avoids_diverging_sibling :
 evaluate 12 (projected first_data (raw_applied constructor
  [unforced; raw_applied identity [raw closure_test_type];unforced]))=Some closure_test_type.
Proof. reflexivity. Qed.
Example evaluate_projection_scrutinee :
 evaluate 16 (projected first_data (raw_applied (lam (tRel 0))
   [raw_applied constructor [unforced;raw closure_test_type;unforced]]))=Some closure_test_type.
Proof. reflexivity. Qed.
Example empty_flat_application : evaluate 4 (applied (raw closure_test_type) [])=Some closure_test_type.
Proof. reflexivity. Qed.
Example nested_flat_application :
 evaluate 16 (applied (applied (lam(tLambda closure_test_name closure_test_type (tRel 1)))
 [raw closure_test_type]) [raw(tRel 999)])=Some closure_test_type.
Proof. reflexivity. Qed.
Example raw_empty_application_declines : evaluate 12 (raw_applied identity [])=None.
Proof. reflexivity. Qed.
Example beta_at_zero_budget_declines : evaluate 0 (raw_applied identity [raw closure_test_type])=None.
Proof. reflexivity. Qed.
Example no_fabricated_failure : evaluate 12 (raw(tRel 999))=None.
Proof. reflexivity. Qed.
Definition omega := tLambda closure_test_name closure_test_type (tApp(tRel 0)[tRel 0]).
Example divergent_optimization_declines : evaluate 8 (raw(tApp omega [omega]))=None.
Proof. reflexivity. Qed.
Example wrong_projection_declines :
 evaluate 8 (projected first_data (raw_applied (raw(tConstruct other_family 0 [])) [unforced;captured]))=None.
Proof. reflexivity. Qed.
Example pending_raw_and_flat_frames :
 evaluate 16 (TemplateClosureStack.plug (lam(tLambda closure_test_name closure_test_type (tRel 1)))
   [TemplateClosureStack.arguments false [raw closure_test_type];TemplateClosureStack.arguments true [unforced]])
 =Some closure_test_type.
Proof. reflexivity. Qed.

Section Completion.
Variable universes : template_universe_comparison.
Example zero_budget_does_not_reject_beta :
 TemplateClosureShortcut.run 0 [] universes
 (split_local(request_whnf [] (tApp(tLambda closure_test_name closure_test_type(tRel 0))[closure_test_type])))
 ↦ Some closure_test_type.
Proof.
 apply (proj2 (TemplateClosureShortcut.run_reference _ _ _ _ _)).
 exact (@TemplateClosureMachine.run_sound [] universes []
  (raw(tApp(tLambda closure_test_name closure_test_type(tRel 0))[closure_test_type]))
  (Some closure_test_type) (beta_identity_executes universes)).
Qed.
Example original_failure_preserved :
 TemplateClosureShortcut.run 8 [] universes (split_local(request_whnf [] (tRel 99))) ↦ None.
Proof.
 apply (proj2 (TemplateClosureShortcut.run_reference _ _ _ _ _)).
 apply (proj1 (computational_pfix_graph_iff _ _ _)). constructor.
Qed.
Example stack_ready :
 defined(TemplateClosureShortcut.run_state 0 [] universes []
 (TemplateClosureStack.State (raw closure_test_type) [] )).
Proof.
 apply TemplateClosureShortcut.run_state_ready.
 exact (proj1 (sort_reference universes)).
Qed.
End Completion.
