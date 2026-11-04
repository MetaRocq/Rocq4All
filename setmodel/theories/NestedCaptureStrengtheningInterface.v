(* Distributed under the terms of the MIT license. *)
(** Conditional interface for partial-renaming strengthening.  No instance is
    provided: constructing one in annotated PCUIC is an open obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICRenameDef PCUICOnFreeVars PCUICConversionChain PCUICSigmaCalculus PCUICClosedTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureRenaming NestedCaptureTyping
 NestedPositivitySelection NestedCaptureOpening.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Interface.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext).

Record capture_strengthening_interface := {
 capture_strengthening_context : forall mask Γ,
   wf_local Σ Γ -> capture_dependencies mask Γ -> wf_local Σ (capture_context mask Γ);
 capture_strengthening_renaming : forall P Γ Δ f t A,
   wf_local Σ Δ -> urenaming P Γ Δ f -> on_ctx_free_vars P Γ ->
   on_free_vars P t -> typing Σ Γ t A ->
   ∑ T, (on_free_vars P T * typing Σ Γ t T * Chain Σ Γ T A *
     typing Σ Δ (rename f t) (rename f T))%type
}.

Theorem capture_prune_typed_principal
 (strengthening : capture_strengthening_interface) Γ roots protected mask t A :
 capture_prune Γ roots protected = Some mask -> In t roots -> typing Σ Γ t A ->
 ∑ T, (wf_local Σ (capture_context mask Γ) * on_free_vars (capture_selected mask) T *
   typing Σ Γ t T * Chain Σ Γ T A *
   typing Σ (capture_context mask Γ) (capture_term mask t) (capture_term mask T))%type.
Proof.
 intros computed member typed.
 pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid => [/andP [dependencies _] _].
 pose proof (capture_strengthening_context strengthening mask Γ (typing_wf_local typed) dependencies) as target.
 destruct (capture_strengthening_renaming strengthening (capture_selected mask) Γ
   (capture_context mask Γ) (capture_down mask) t A target
   (capture_partial_renaming _ _ dependencies)
   (capture_dependencies_context_support _ _ dependencies)
   (capture_prune_support _ _ _ _ _ computed member) typed) as [T [[[support source] chain] result]].
 exists T. repeat split; assumption.
Qed.
Theorem nested_opening_capture_typed_argument
 (strengthening : capture_strengthening_interface) owner md
 (request : nested_opening_request Σ owner md) protected mask arg A :
 nested_opening_capture Σ owner md request protected = Some mask ->
 In arg request.(nor_arguments) -> typing Σ request.(nor_context) arg A ->
 ∑ T, (wf_local Σ (capture_context mask request.(nor_context)) *
   on_free_vars (capture_selected mask) T * typing Σ request.(nor_context) arg T *
   Chain Σ request.(nor_context) T A *
   typing Σ (capture_context mask request.(nor_context))
     (capture_term mask arg) (capture_term mask T))%type.
Proof.
 unfold nested_opening_capture. exact (capture_prune_typed_principal strengthening _ _ _ _ _ _).
Qed.
Theorem nested_opening_capture_typed_arguments
 (strengthening : capture_strengthening_interface) owner md
 (request : nested_opening_request Σ owner md) protected mask :
 nested_opening_capture Σ owner md request protected = Some mask ->
 All (fun arg => ∑ A, typing Σ request.(nor_context) arg A) request.(nor_arguments) ->
 All (fun arg => ∑ T, (on_free_vars (capture_selected mask) T *
   typing Σ (capture_context mask request.(nor_context))
     (capture_term mask arg) (capture_term mask T))%type) request.(nor_arguments).
Proof.
 intros computed typed.
 assert (step : forall l, incl l request.(nor_arguments) ->
   All (fun arg => ∑ A, typing Σ request.(nor_context) arg A) l ->
   All (fun arg => ∑ T, (on_free_vars (capture_selected mask) T *
     typing Σ (capture_context mask request.(nor_context))
       (capture_term mask arg) (capture_term mask T))%type) l).
 { intros l included inputs. induction inputs as [|arg rest [A source] rest_ok IH].
   - constructor.
   - constructor.
     + destruct (nested_opening_capture_typed_argument strengthening owner md request protected mask arg A
         computed (included arg (or_introl eq_refl)) source) as [T result].
       exists T. exact (snd (fst (fst (fst result))), snd result).
     + apply IH. intros x member. apply included. now right. }
 apply step; [intros x member; exact member|exact typed].
Qed.
Theorem nested_opening_capture_typed_plan
 (gcc : GuardCheckerCorrect) (wfΣ : wf Σ)
 (strengthening : capture_strengthening_interface) owner md
 (request : nested_opening_request Σ owner md) protected :
 wf_local Σ request.(nor_context) ->
 All (fun arg => ∑ A, typing Σ request.(nor_context) arg A) request.(nor_arguments) ->
 ∑ mask, ((nested_opening_capture Σ owner md request protected = Some mask) *
   All (fun arg => ∑ T, (on_free_vars (capture_selected mask) T *
     typing Σ (capture_context mask request.(nor_context))
       (capture_term mask arg) (capture_term mask T))%type) request.(nor_arguments))%type.
Proof.
 intros local typed.
 destruct (nested_opening_capture_total Σ owner md request protected
   (closed_wf_local wfΣ local)) as [mask computed].
 exists mask. split; [exact computed|].
 exact (nested_opening_capture_typed_arguments strengthening owner md request protected mask computed typed).
Qed.
End Interface.
