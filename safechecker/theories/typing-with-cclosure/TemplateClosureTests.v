(* Distributed under the terms of the MIT license. *)
(** Operational reference tests, including deliberately noncanonical syntax.
    These examples do not assert typing of their synthetic terms. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateClosureSyntax
 TemplateClosureMachine.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateClosure.

Definition closure_test_name := {| binder_name:=nAnon; binder_relevance:=Relevant |}.
Definition closure_test_type := tSort Sort.type0.

Example raw_preserves_empty_spines :
 head_readback (expose (raw (tApp (tApp (tRel 0) []) []))) =
 tApp (tApp (tRel 0) []) [].
Proof. reflexivity. Qed.
Example substitution_normalizes_empty_spines :
 head_readback (expose (suspended [] 0 (raw (tApp (tApp (tRel 0) []) [])))) = tRel 0.
Proof. reflexivity. Qed.
Example lift_preserves_empty_spines :
 head_readback (expose (shifted 0 0 (raw (tApp (tRel 0) [])))) = tApp (tRel 0) [].
Proof. reflexivity. Qed.
Example substituted_application_flattens_once :
 head_readback (expose (suspended [raw (tApp (tRel 2) [tRel 3])] 0
   (raw (tApp (tRel 0) [tRel 1])))) = tApp (tRel 2) [tRel 3;tRel 0].
Proof. reflexivity. Qed.
Example binder_delays_environment :
 expose (suspended [raw (tRel 7)] 0
   (raw (tLambda closure_test_name closure_test_type (tRel 1)))) =
 hlambda closure_test_name (suspended [raw (tRel 7)] 0 (raw closure_test_type))
   (suspended [raw (tRel 7)] 1 (raw (tRel 1))).
Proof. reflexivity. Qed.
Example captured_variable_lifted_under_binder :
 head_readback (expose (suspended [raw (tRel 7)] 0
   (raw (tLambda closure_test_name closure_test_type (tRel 1))))) =
 tLambda closure_test_name closure_test_type (tRel 8).
Proof. reflexivity. Qed.
Example local_binder_not_substituted :
 expose (suspended [raw (tRel 7)] 1 (raw (tRel 0))) = hrel 0.
Proof. reflexivity. Qed.
Example captured_closure_redirected :
 expose (suspended [raw (tRel 7)] 1 (raw (tRel 1))) =
 redirect (shifted 1 0 (raw (tRel 7))).
Proof. reflexivity. Qed.
Example absent_variable_decremented :
 expose (suspended [raw closure_test_type; raw closure_test_type] 0 (raw (tRel 5))) = hrel 3.
Proof. reflexivity. Qed.
Example nested_suspensions_keep_capture :
 readback (beta (raw (tRel 3)) (beta (raw (tRel 0)) (raw (tRel 1)))) = tRel 3.
Proof. reflexivity. Qed.
Example let_keeps_unforced_value :
 TemplateClosureMachine.advance (raw
  (tLetIn closure_test_name (tApp (tRel 0) [tRel 0]) closure_test_type closure_test_type)) =
 Some (beta (raw (tApp (tRel 0) [tRel 0])) (raw closure_test_type)).
Proof. reflexivity. Qed.
Example two_beta_steps_keep_original_body :
 match TemplateClosureMachine.advance
   (applied (beta (raw (tRel 9))
      (raw (tLambda closure_test_name closure_test_type (tRel 1)))) [raw (tRel 8)]) with
 | Some(applied(flat_environment values 0(raw(tRel 1))_)[]) =>
   values=[tRel 8;tRel 9]
 | _=>False end.
Proof. vm_compute;reflexivity. Qed.

Section Executions.
Variable universes : template_universe_comparison.
Local Abbreviation run := (TemplateClosureMachine.run [] universes []).
Local Abbreviation reference_run := (TemplateClosureMachine.reference_run [] universes []).

Lemma sort_reference : reference_run (raw closure_test_type) ↦ Some closure_test_type.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)). constructor.
Qed.
Lemma sort_machine : run (raw closure_test_type) ↦ Some closure_test_type.
Proof. apply TemplateClosureMachine.run_delegate; [reflexivity|exact sort_reference]. Qed.

Example beta_identity_executes :
 run (raw (tApp (tLambda closure_test_name closure_test_type (tRel 0))
   [closure_test_type])) ↦ Some closure_test_type.
Proof.
 eapply TemplateClosureMachine.run_advance; [reflexivity|].
 apply TemplateClosureMachine.run_delegate; [reflexivity|].
 exact sort_reference.
Qed.
Example zeta_discarded_argument_executes :
 run (raw (tLetIn closure_test_name (tApp (tRel 0) [tRel 0])
    closure_test_type closure_test_type)) ↦ Some closure_test_type.
Proof.
 eapply TemplateClosureMachine.run_advance; [reflexivity|].
 apply TemplateClosureMachine.run_delegate; [reflexivity|]. exact sort_reference.
Qed.
Example cast_executes :
 run (raw (tCast closure_test_type Cast closure_test_type)) ↦ Some closure_test_type.
Proof.
 eapply TemplateClosureMachine.run_advance; [reflexivity|exact sort_machine].
Qed.
Example missing_variable_delegates_failure : run (raw (tRel 0)) ↦ None.
Proof.
 apply TemplateClosureMachine.run_delegate; [reflexivity|].
 apply (proj1 (computational_pfix_graph_iff _ _ _)). constructor.
Qed.
Example accepted_execution_replays :
 reference_run (raw (tApp (tLambda closure_test_name closure_test_type (tRel 0))
   [closure_test_type])) ↦ Some closure_test_type.
Proof. apply TemplateClosureMachine.run_sound. exact beta_identity_executes. Qed.
Example failed_execution_replays : reference_run (raw (tRel 0)) ↦ None.
Proof. apply TemplateClosureMachine.run_sound. exact missing_variable_delegates_failure. Qed.
End Executions.
