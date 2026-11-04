(* Distributed under the terms of the MIT license. *)
(** Forward typing across an actually deleted binder using a typed replacement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICPositivityDefault PCUICComparisonPositivity PCUICInstDef PCUICSigmaCalculus PCUICOnFreeVars PCUICConversionChain PCUICWfUniverses.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch.
From MetaRocq.SetModel Require Import NestedCaptureTyping NestedMutualTypingTests
 NestedMutualDeclarations NestedCapturePruning NestedCapturePrincipal NestedCaptureAtomicTyping NestedCaptureBinderTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section Test.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Let decl := nested_binder_decl nmt_capture.
Let source := [decl;decl].
Let mask := [false;true].
Let σ : nat -> term := fun _ => tRel 0.
Lemma capture_forward_target : wf_local Σ (capture_context mask source).
Proof. exact (nmt_capture_context Σ). Qed.
Lemma capture_forward_substitution : well_subst Σ source σ (capture_context mask source).
Proof.
 split.
 - intros [|[|i]] d found; cbn in found.
   + inversion found; subst; cbn; exact (nmt_capture_argument Σ).
   + inversion found; subst; cbn; exact (nmt_capture_argument Σ).
   + destruct i; discriminate.
 - intros [|[|i]] d found b definition; cbn in found.
   + inversion found; subst; discriminate.
   + inversion found; subst; discriminate.
   + destruct i; discriminate.
Qed.
Lemma capture_forward_agrees : forall i, capture_selected mask i -> σ i = tRel (capture_down mask i).
Proof. intros [|[|i]] selected; cbn in *.
 - discriminate.
 - reflexivity.
 - destruct i; discriminate. Qed.
Example capture_forward_removed_binder :
 typing Σ (capture_context mask source) (capture_term mask (tRel 1))
   (capture_term mask (tSort Sort.type0)).
Proof.
 eapply (capture_typing_forward_instantiated Σ wfΣ mask source σ); try apply capture_forward_target;
   try apply capture_forward_substitution; try apply capture_forward_agrees; try reflexivity.
 eapply type_Rel with (decl := decl); [|reflexivity].
 apply localenv_cons_abs; [apply nmt_capture_context|].
 apply nmt_capture_binder, nmt_capture_context.
Qed.
Example capture_forward_principal_after_deletion :
 on_free_vars (capture_selected mask) (tSort Sort.type0) /\
 principal_type Σ (capture_context mask source) (capture_term mask (tRel 1)) =
 Some (capture_term mask (tSort Sort.type0)).
Proof.
 eapply (capture_local_principal Σ mask source (tRel 1) (tSort Sort.type0)); reflexivity.
Qed.
Example capture_forward_principal_typing_without_replacements :
 ∑ T, (typing Σ source (tRel 1) T *
       typing Σ (capture_context mask source) (capture_term mask (tRel 1))
         (capture_term mask T) * Chain Σ source T (tSort Sort.type0))%type.
Proof.
 eapply (capture_variable_target_principal wfΣ mask source 1 (tSort Sort.type0));
   try reflexivity; try apply capture_forward_target.
 eapply type_Rel with (decl := decl); [|reflexivity].
 apply localenv_cons_abs; [apply nmt_capture_context|].
 apply nmt_capture_binder, nmt_capture_context.
Qed.
(** The retained outer variable moves from index 2 to index 1 beneath the
    lambda binder. This uses the binder composition rule with a real pruned
    context rather than a replacement substitution. *)
Example capture_forward_lambda_after_deletion :
 typing Σ (capture_context mask source)
   (capture_term mask (tLambda (nb_name nmt_capture)
     (Sort.super Sort.type0) (Sort.super Sort.type0)
     (tSort Sort.type0) (tSort Sort.type0) (tRel 2)))
   (capture_term mask (tProd (nb_name nmt_capture)
     (Sort.super Sort.type0) (Sort.super Sort.type0)
     (tSort Sort.type0) (tSort Sort.type0))).
Proof.
 apply capture_lambda_target.
 - apply nmt_capture_binder, capture_forward_target.
 - change (typing Σ [decl;decl] (tSort Sort.type0) (tSort (Sort.super Sort.type0))).
   apply type_Sort; [|apply wf_sort_type0].
   apply localenv_cons_abs; [apply nmt_capture_context|].
   apply nmt_capture_binder, nmt_capture_context.
 - change (typing Σ [decl;decl] (tRel 1) (tSort Sort.type0)).
   eapply type_Rel with (decl := decl); [|reflexivity].
   apply localenv_cons_abs; [apply nmt_capture_context|].
   apply nmt_capture_binder, nmt_capture_context.
Qed.
Example capture_forward_principal_from_source_without_target_context :
 typing Σ source (tRel 1) (tSort Sort.type0) ->
 ∑ T, (typing Σ source (tRel 1) T *
       typing Σ (capture_context mask source) (capture_term mask (tRel 1))
         (capture_term mask T) * Chain Σ source T (tSort Sort.type0))%type.
Proof.
 intro source_typed.
 exact (capture_drop_prefix_retained_variable wfΣ [decl] [decl] 0
   (tSort Sort.type0) ltac:(cbn; lia) source_typed).
Qed.
(** Pruning a binder between two retained declarations uses the same partial
    renaming; the two retained declarations are type assumptions. *)
Example capture_forward_interleaved_variables :
 let Γ := [decl; decl; decl] in
 let mask := [true; false; true] in
 (typing Σ (capture_context mask Γ) (capture_term mask (tRel 0))
    (capture_term mask (tSort Sort.type0)) *
  typing Σ (capture_context mask Γ) (capture_term mask (tRel 2))
    (capture_term mask (tSort Sort.type0)))%type.
Proof.
 cbn zeta.
 split.
 - eapply (capture_variable_typed Σ [true;false;true] [decl;decl;decl] 0 decl);
     try reflexivity.
   change (wf_local Σ [decl;decl]).
   apply localenv_cons_abs; [apply nmt_capture_context|].
   apply nmt_capture_binder, nmt_capture_context.
 - eapply (capture_variable_typed Σ [true;false;true] [decl;decl;decl] 2 decl);
     try reflexivity.
   change (wf_local Σ [decl;decl]).
   apply localenv_cons_abs; [apply nmt_capture_context|].
   apply nmt_capture_binder, nmt_capture_context.
Qed.
End Test.
