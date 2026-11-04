(* Distributed under the terms of the MIT license. *)
(** Connect conditional capture strengthening to the arity input of record
    assembly.  Equality with the complete generated index context remains an
    explicit premise; the generated indices and constructors are not typed here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureBinders
 NestedCaptureStrengtheningInterface NestedAssemblyTyping NestedMutualDeclarations NestedMutualAssembly.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section CaptureAssembly.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext).

Lemma capture_assembly_binders_wf
 (strengthening : capture_strengthening_interface Σ) Γ roots protected mask :
 wf_local Σ Γ -> capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 wf_local Σ (nested_binders_context (nested_capture_binders mask Γ)).
Proof.
 intros local computed assumptions.
 pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid => [/andP [dependencies _] _].
 assert (all_assumptions : All (fun d => d.(decl_body) = None) (capture_context mask Γ))
   by now apply capture_context_assumptions_only.
 unfold nested_capture_binders.
 rw (nested_context_binders_context _ all_assumptions).
 exact (capture_strengthening_context Σ strengthening mask Γ local dependencies).
Qed.

Lemma capture_assembly_arity_input
 (strengthening : capture_strengthening_interface Σ) Γ roots protected mask md body :
 wf_local Σ Γ -> capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 (md.(ind_params) ,,, body.(ind_indices)) =
   nested_binders_context (nested_capture_binders mask Γ) ->
 wf_sort Σ body.(ind_sort) -> isSortRel body.(ind_sort) body.(ind_relevance) ->
 assembled_arity_input Σ md body.
Proof.
 intros local computed assumptions shape sort_ok relevance.
 constructor; [rw shape; now apply (capture_assembly_binders_wf strengthening Γ roots protected mask)|exact sort_ok|exact relevance].
Qed.
Theorem capture_assembled_arity_typed
 (wfΣ : wf Σ) (strengthening : capture_strengthening_interface Σ)
 Γ roots protected mask target md i body :
 wf_local Σ Γ -> capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 (md.(ind_params) ,,, body.(ind_indices)) =
   nested_binders_context (nested_capture_binders mask Γ) ->
 wf_sort Σ body.(ind_sort) -> isSortRel body.(ind_sort) body.(ind_relevance) ->
 nested_assembly_body_metadata md.(ind_params) target (abstract_ind_instance md) i body ->
 typing Σ [] body.(ind_type) (tSort body.(ind_type_sort)).
Proof.
 intros local computed assumptions shape sort_ok relevance metadata.
 eapply assembled_arity_typed; [exact wfΣ|exact metadata|].
 eapply capture_assembly_arity_input; eassumption.
Qed.
Theorem capture_assembled_family_arity_typed
 (wfΣ : wf Σ) (strengthening : capture_strengthening_interface Σ)
 Γ roots protected mask params target u i candidate body :
 wf_local Σ Γ -> capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 nested_assemble_family params target u i candidate = Some body ->
 (params ,,, body.(ind_indices)) =
   nested_binders_context (nested_capture_binders mask Γ) ->
 wf_sort Σ body.(ind_sort) ->
 typing Σ [] body.(ind_type) (tSort body.(ind_type_sort)).
Proof.
 intros local computed assumptions built shape sort_ok.
 destruct (nested_assemble_family_spec _ _ _ _ _ _ built) as [_ [_ [_ metadata]]].
 destruct metadata as [arity [sorts _]].
 rw arity sorts.
 apply type_ind_arity; [exact wfΣ| |exact sort_ok].
 rw shape. exact (capture_assembly_binders_wf strengthening Γ roots protected mask local computed assumptions).
Qed.
End CaptureAssembly.
