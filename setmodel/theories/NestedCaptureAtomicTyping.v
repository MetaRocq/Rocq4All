(* Distributed under the terms of the MIT license. *)
(** Target principal typing for constants after capture pruning. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed
 PCUICClosedTyp PCUICSigmaCalculus PCUICRenameConv PCUICAnnotatedTypingUnique PCUICConversionChain
 PCUICNormalSound.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureTyping.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Section AtomicTyping.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma capture_variable_target_principal mask Γ i A :
 capture_dependencies mask Γ -> capture_selected mask i ->
 wf_local Σ (capture_context mask Γ) -> typing Σ Γ (tRel i) A ->
 ∑ T, (typing Σ Γ (tRel i) T *
       typing Σ (capture_context mask Γ) (capture_term mask (tRel i))
         (capture_term mask T) * Chain Σ Γ T A)%type.
Proof.
 intros dependencies selected target source.
 destruct (principal_type_complete wfΣ source) as [T [principal typed]].
 cbn [principal_type] in principal.
 destruct (nth_error Γ i) as [d|] eqn:found; cbn in principal; [|discriminate].
 injection principal as <-. exists (lift0 (S i) (decl_type d)).
 split; [split; [exact typed|]|exact (typing_unique wfΣ Γ _ _ _ typed source)].
 eapply capture_variable_typed; eassumption.
Qed.

Lemma capture_sort_valid Γ s A :
 typing Σ Γ (tSort s) A -> wf_sort Σ s.
Proof. intro source. depind source; eauto. Qed.

Lemma capture_sort_target_principal mask Γ s A :
 wf_local Σ (capture_context mask Γ) -> typing Σ Γ (tSort s) A ->
 (typing Σ Γ (tSort s) (tSort (Sort.super s)) *
  typing Σ (capture_context mask Γ) (capture_term mask (tSort s))
    (capture_term mask (tSort (Sort.super s))) *
  Chain Σ Γ (tSort (Sort.super s)) A)%type.
Proof.
 intros target source.
 pose proof (valid := capture_sort_valid _ _ _ source).
 assert (principal : typing Σ Γ (tSort s) (tSort (Sort.super s))).
 { constructor; eauto using typing_wf_local. }
 split; [split; [exact principal|]|exact (typing_unique wfΣ Γ _ _ _ principal source)].
 unfold capture_term. cbn [rename]. now constructor.
Qed.

Lemma capture_constant_target_principal mask Γ c u A :
 wf_local Σ (capture_context mask Γ) -> typing Σ Γ (tConst c u) A ->
 ∑ T, (typing Σ Γ (tConst c u) T *
       typing Σ (capture_context mask Γ) (capture_term mask (tConst c u))
         (capture_term mask T) * Chain Σ Γ T A)%type.
Proof.
 intros target source.
 destruct (inversion_Const_parts source) as [decl [declared consistent]].
 exists (subst_instance u decl.(cst_type)).
 assert (source_principal : typing Σ Γ (tConst c u) (subst_instance u decl.(cst_type))).
 { eapply type_Const; eauto using typing_wf_local. }
 split.
 - split; [exact source_principal|]. unfold capture_term. cbn [rename].
   rw rename_subst_instance (rename_closed _ _ (declared_constant_closed_type (wfΣ := wfΣ) declared)).
   now eapply type_Const.
 - exact (typing_unique wfΣ Γ _ _ _ source_principal source).
Qed.
End AtomicTyping.
