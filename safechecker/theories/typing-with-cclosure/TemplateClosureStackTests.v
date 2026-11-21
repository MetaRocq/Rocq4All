(* Distributed under the terms of the MIT license. *)
(** Synthetic operational tests, not source-typing claims. *)
From MetaRocq.Utils Require Import utils bytestring PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateClosureSyntax
 TemplateClosureMachine TemplateClosureTests TemplateClosureStack TemplateClosureProjection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateClosure TemplateClosureStack.
Local Open Scope bs_scope.

Definition record_family := {| inductive_mind := (MPfile [],"ClosureRecord"); inductive_ind:=0 |}.
Definition other_family := {| inductive_mind := (MPfile [],"OtherRecord"); inductive_ind:=0 |}.
Definition first_data := {| proj_ind:=record_family; proj_npars:=1; proj_arg:=0 |}.
Definition constructor := raw (tConstruct record_family 0 []).
Definition unforced := raw (tApp (tRel 0) [tRel 0]).
Definition captured := suspended [raw closure_test_type] 0 (raw (tRel 0)).
Definition record_value := raw_applied constructor [unforced;captured;unforced].

Example projection_selects_captured_field :
 TemplateClosureProjection.select (projected first_data record_value) = Some captured.
Proof. reflexivity. Qed.
Example projection_skips_siblings :
 TemplateClosureProjection.select (projected first_data
   (applied constructor [unforced;raw closure_test_type;unforced])) = Some (raw closure_test_type).
Proof. reflexivity. Qed.
Example wrong_inductive_declines :
 TemplateClosureProjection.select (projected first_data
   (raw_applied (raw (tConstruct other_family 0 [])) [unforced;captured])) = None.
Proof. reflexivity. Qed.
Example missing_field_declines :
 TemplateClosureProjection.select (projected first_data (applied constructor [unforced])) = None.
Proof. reflexivity. Qed.
Example empty_constructor_application_declines :
 TemplateClosureProjection.select (projected first_data (raw_applied constructor [])) = None.
Proof. reflexivity. Qed.
Example unexposed_constant_declines :
 TemplateClosureProjection.select (projected first_data
   (raw (tConst (MPfile [],"UnknownBody") []))) = None.
Proof. reflexivity. Qed.
Example zero_parameter_field :
 TemplateClosureProjection.select
   (projected {|proj_ind:=record_family;proj_npars:=0;proj_arg:=2|} record_value) = Some unforced.
Proof. reflexivity. Qed.

Definition initial := State (projected first_data record_value) [arguments false [unforced]].
Definition after_projection := State record_value [projection first_data;arguments false [unforced]].
Definition final := State constructor
 [arguments false [unforced;captured;unforced];projection first_data;arguments false [unforced]].
Example push_projection_first : unload initial = Some after_projection.
Proof. reflexivity. Qed.
Example push_inner_arguments_above_projection : unload after_projection = Some final.
Proof. reflexivity. Qed.
Example raw_empty_frame_is_preserved :
 unload (State (raw_applied (raw closure_test_type) []) []) =
 Some (State (raw closure_test_type) [arguments false []]).
Proof. reflexivity. Qed.
Example flattening_empty_frame_is_preserved :
 unload (State (applied (raw closure_test_type) []) []) =
 Some (State (raw closure_test_type) [arguments true []]).
Proof. reflexivity. Qed.
Example spine_graph_executes : spine_run initial ↦ final.
Proof.
 eapply spine_move; [exact push_projection_first|].
 eapply spine_move; [exact push_inner_arguments_above_projection|].
 apply spine_stop. reflexivity.
Qed.
Example complete_spine_readback : state_readback final = state_readback initial.
Proof. apply spine_run_exact. exact spine_graph_executes. Qed.
Example packing_retains_raw_shape :
 readback (plug (raw closure_test_type) [arguments false []]) = tApp closure_test_type [].
Proof. reflexivity. Qed.
Example packing_retains_flat_shape :
 readback (plug (raw closure_test_type) [arguments true []]) = closure_test_type.
Proof. reflexivity. Qed.

Section Reference.
Variable universes : template_universe_comparison.
Example selected_field_executes :
 TemplateClosureProjection.run [] universes []
  (projected first_data (applied constructor [unforced;raw closure_test_type;unforced]))
 ↦ Some closure_test_type.
Proof. exact (sort_machine universes). Qed.
Example lazy_projection_replays :
 TemplateClosureMachine.reference_run [] universes []
  (projected first_data (applied constructor [unforced;raw closure_test_type;unforced]))
 ↦ Some closure_test_type.
Proof. apply TemplateClosureProjection.run_sound. exact selected_field_executes. Qed.
End Reference.
