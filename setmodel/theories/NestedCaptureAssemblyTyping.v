(* Distributed under the terms of the MIT license. *)
(** Connect conditional capture strengthening to the arity input of record
    assembly.  Equality with the complete generated index context remains an
    explicit premise; the generated indices and constructors are not typed here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICComparisonPositivity PCUICSigmaCalculus PCUICRenameConv.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureBinders
 NestedCaptureStrengtheningInterface NestedCaptureBinderTyping NestedFamilyArity NestedAssemblyTyping NestedMutualDeclarations NestedMutualAssembly.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Retain all residual binders while compressing their outer captures. *)
Lemma capture_down_residual n mask i :
 capture_down (repeat true n ++ mask) i = shiftn n (capture_down mask) i.
Proof.
 induction n in i |- *; cbn [repeat app].
 - unfold shiftn. cbn. now rw Nat.sub_0_r.
 - rw capture_down_binder.
   transitivity (shiftn 1 (shiftn n (capture_down mask)) i).
   + unfold shiftn. destruct (i <? 1); [reflexivity|]. now rw IHn.
   + exact (shiftn_add 1 n (capture_down mask) i).
Qed.

Lemma capture_context_residual mask Γ Ξ :
 capture_context (repeat true #|Ξ| ++ mask) (Ξ ++ Γ) =
 rename_context (capture_down mask) Ξ ++ capture_context mask Γ.
Proof.
 induction Ξ as [|d Ξ IH]; cbn [length repeat app capture_context].
 - reflexivity.
 - rw IH rename_context_snoc0. unfold snoc. cbn [app]. f_equal.
   destruct d as [na [body|] ty s].
   + change (vdef na s (rename (capture_down (repeat true #|Ξ| ++ mask)) body)
        (rename (capture_down (repeat true #|Ξ| ++ mask)) ty) =
       vdef na s (rename (shiftn #|Ξ| (capture_down mask)) body)
        (rename (shiftn #|Ξ| (capture_down mask)) ty)).
     f_equal; apply rename_ext; intro i; apply capture_down_residual.
   + change (vass na s (rename (capture_down (repeat true #|Ξ| ++ mask)) ty) =
       vass na s (rename (shiftn #|Ξ| (capture_down mask)) ty)).
     f_equal. apply rename_ext. intro i. apply capture_down_residual.
Qed.

Section CaptureAssembly.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext).

Lemma capture_residual_context_wf
 (strengthening : capture_strengthening_interface Σ) mask Γ Ξ :
 wf_local Σ (Ξ ++ Γ) ->
 capture_dependencies (repeat true #|Ξ| ++ mask) (Ξ ++ Γ) ->
 wf_local Σ (rename_context (capture_down mask) Ξ ++ capture_context mask Γ).
Proof.
 intros local dependencies.
 pose proof (capture_strengthening_context Σ strengthening _ _ local dependencies) as target.
 now rw capture_context_residual in target.
Qed.

Lemma capture_family_indices_wf
 (strengthening : capture_strengthening_interface Σ) mask Γ bindings indices :
 let residual := nested_translate_arity_context bindings indices in
 wf_local Σ (residual ++ Γ) ->
 capture_dependencies (repeat true #|residual| ++ mask) (residual ++ Γ) ->
 wf_local Σ (nested_family_capture_context mask Γ bindings indices).
Proof.
 cbn. intros local dependencies. unfold nested_family_capture_context.
 now apply capture_residual_context_wf.
Qed.

Theorem capture_residual_assembled_family_arity_typed
 (wfΣ : wf Σ) (strengthening : capture_strengthening_interface Σ)
 mask Γ bindings indices params target u i candidate body :
 let residual := nested_translate_arity_context bindings indices in
 wf_local Σ (residual ++ Γ) ->
 capture_dependencies (repeat true #|residual| ++ mask) (residual ++ Γ) ->
 nested_assemble_family params target u i candidate = Some body ->
 (params ,,, body.(ind_indices)) = nested_family_capture_context mask Γ bindings indices ->
 wf_sort Σ body.(ind_sort) ->
 typing Σ [] body.(ind_type) (tSort body.(ind_type_sort)).
Proof.
 cbn. intros local dependencies built shape sort_ok.
 destruct (nested_assemble_family_spec _ _ _ _ _ _ built) as [_ [_ [_ metadata]]].
 destruct metadata as [arity [sorts _]]. rw arity sorts.
 apply type_ind_arity; [exact wfΣ| |exact sort_ok].
 rw shape. eapply capture_family_indices_wf; eassumption.
Qed.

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
