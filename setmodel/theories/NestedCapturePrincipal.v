(* Distributed under the terms of the MIT license. *)
(** Principal annotations for local nodes survive capture compression. These
    syntactic lemmas are a component of conditional renaming; they do not
    prove typing of the renamed terms or well-formedness of the context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICRenameConv PCUICOnFreeVars PCUICOnFreeVarsConv PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICClosed PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureRenaming.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma capture_principal_variable Σ mask Γ i d :
 capture_dependencies mask Γ -> capture_selected mask i ->
 nth_error Γ i = Some d ->
 on_free_vars (capture_selected mask) (lift0 (S i) d.(decl_type)) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tRel i)) =
 Some (capture_term mask (lift0 (S i) d.(decl_type))).
Proof.
 intros dependencies selected found. split.
 - apply on_free_vars_lift0.
   pose proof (capture_dependency_lookup mask Γ i d dependencies selected found) as supported.
   assert (same : forall k, addnP (S i) (capture_selected mask) k =
     capture_selected (skipn (S i) mask) k).
   { intro k. unfold addnP. apply capture_selected_above. }
   rw (on_free_vars_ext _ _ _ same).
   apply inv_on_free_vars_decl in supported. destruct d as [na body ty s]; destruct body; cbn in *; tauto.
 - unfold capture_term. cbn [rename principal_type].
   rw (capture_context_lookup _ _ _ _ (capture_dependencies_length _ _ dependencies) selected found).
   cbn. f_equal. symmetry.
   rw (lift0_rename _ _) (rename_compose _ _ _) (capture_lifted_term _ _ _ selected).
   now rw -(lift0_rename _ _).
Qed.

Lemma capture_principal_lambda Σ mask Γ na sa sb A B body :
 on_free_vars (capture_selected mask) (tLambda na sa sb A B body) ->
 on_free_vars (capture_selected mask) (tProd na sa sb A B) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tLambda na sa sb A B body)) =
 Some (capture_term mask (tProd na sa sb A B)).
Proof.
 cbn [on_free_vars]. move/and3P=> [hA hB _]. split; [now rw hA hB|reflexivity].
Qed.

Lemma capture_principal_let Σ mask Γ na s b B body T :
 on_free_vars (capture_selected mask) (tLetIn na s b B body T) ->
 on_free_vars (capture_selected mask) (subst0 [b] T) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tLetIn na s b B body T)) =
 Some (capture_term mask (subst0 [b] T)).
Proof.
 cbn [on_free_vars]. move/and4P=> [hb _ _ hT]. split.
 - apply on_free_vars_subst1; assumption.
 - unfold capture_term. cbn [rename principal_type]. now rw rename_subst10.
Qed.

Lemma capture_principal_application Σ mask Γ na sa sb A B f a :
 on_free_vars (capture_selected mask) (tApp na sa sb A B f a) ->
 on_free_vars (capture_selected mask) (subst0 [a] B) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tApp na sa sb A B f a)) =
 Some (capture_term mask (subst0 [a] B)).
Proof.
 cbn [on_free_vars]. move/and4P=> [_ hB _ ha]. split.
 - apply on_free_vars_subst1; assumption.
 - unfold capture_term. cbn [rename principal_type]. now rw rename_subst10.
Qed.

Lemma capture_principal_fix Σ mask Γ mfix idx d :
 nth_error mfix idx = Some d ->
 on_free_vars (capture_selected mask) (tFix mfix idx) ->
 on_free_vars (capture_selected mask) d.(dtype) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tFix mfix idx)) =
 Some (capture_term mask d.(dtype)).
Proof.
 intros found supported. split.
 - cbn [on_free_vars] in supported.
   apply forallb_forall with (x := d) in supported; [|eapply nth_error_In; exact found].
   unfold test_def in supported. now move/andP: supported => [h _].
 - unfold capture_term. cbn [rename principal_type]. now rw nth_error_map found.
Qed.

Lemma capture_principal_cofix Σ mask Γ mfix idx d :
 nth_error mfix idx = Some d ->
 on_free_vars (capture_selected mask) (tCoFix mfix idx) ->
 on_free_vars (capture_selected mask) d.(dtype) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tCoFix mfix idx)) =
 Some (capture_term mask d.(dtype)).
Proof.
 intros found supported. split.
 - cbn [on_free_vars] in supported.
   apply forallb_forall with (x := d) in supported; [|eapply nth_error_In; exact found].
   unfold test_def in supported. now move/andP: supported => [h _].
 - unfold capture_term. cbn [rename principal_type]. now rw nth_error_map found.
Qed.

Definition capture_local_head (t : term) : bool :=
 match t with
 | tRel _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _
 | tLetIn _ _ _ _ _ _ | tApp _ _ _ _ _ _ _ | tInd _ _ _
 | tFix _ _ | tCoFix _ _ => true
 | _ => false
 end.

Lemma capture_local_principal Σ mask Γ t T :
 capture_dependencies mask Γ -> capture_local_head t ->
 on_free_vars (capture_selected mask) t ->
 principal_type Σ Γ t = Some T ->
 on_free_vars (capture_selected mask) T /\
 principal_type Σ (capture_context mask Γ) (capture_term mask t) =
 Some (capture_term mask T).
Proof.
 intros dependencies local supported principal.
 destruct t; cbn [capture_local_head] in local; try discriminate;
 cbn [principal_type] in principal.
 - destruct (nth_error Γ n) eqn:lookup; cbn in principal; try discriminate.
   injection principal as <-. eapply capture_principal_variable; eauto.
 - injection principal as <-. split; reflexivity.
 - injection principal as <-. split; reflexivity.
 - injection principal as <-. now apply capture_principal_lambda.
 - injection principal as <-. now apply capture_principal_let.
 - injection principal as <-. now apply capture_principal_application.
 - match type of principal with context [lookup_inductive ?env ?ind] =>
     destruct (lookup_inductive env ind) eqn:found end; cbn in principal; try discriminate.
   injection principal as <-. split; [reflexivity|].
   unfold capture_term. cbn [rename principal_type]. now rw found.
 - match type of principal with context [nth_error ?ds ?i] =>
     destruct (nth_error ds i) eqn:found end; cbn in principal; try discriminate.
   injection principal as <-. eapply capture_principal_fix; eauto.
 - match type of principal with context [nth_error ?ds ?i] =>
     destruct (nth_error ds i) eqn:found end; cbn in principal; try discriminate.
   injection principal as <-. eapply capture_principal_cofix; eauto.
Qed.

Section TypedLocalPrincipal.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma capture_local_typed_principal mask Γ t A :
 capture_dependencies mask Γ -> capture_local_head t ->
 on_free_vars (capture_selected mask) t -> typing Σ Γ t A ->
 ∑ T, (typing Σ Γ t T * Chain Σ Γ T A *
       Box (on_free_vars (capture_selected mask) T) *
       Box (principal_type Σ (capture_context mask Γ) (capture_term mask t) =
            Some (capture_term mask T)))%type.
Proof.
 intros dependencies local supported typed.
 destruct (principal_type_complete wfΣ typed) as [T [principal typedT]].
 destruct (capture_local_principal Σ mask Γ t T dependencies local supported principal)
   as [supportedT transformed].
 exists T. exact (typedT, typing_unique wfΣ Γ t T A typedT typed,
                  box supportedT, box transformed).
Qed.
End TypedLocalPrincipal.


Section ConstantPrincipal.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma capture_principal_constant mask Γ c u decl :
 lookup_constant Σ c = Some decl ->
 on_free_vars (capture_selected mask) (subst_instance u decl.(cst_type)) /\
 principal_type Σ (capture_context mask Γ) (capture_term mask (tConst c u)) =
 Some (capture_term mask (subst_instance u decl.(cst_type))).
Proof.
 intros found.
 assert (declared : declared_constant Σ c decl).
 { eapply declared_constant_from_gen. eapply lookup_constant_declared_gen. exact found. }
 pose proof (declared_constant_closed_type (wfΣ := wfΣ) declared) as closedtype.
 assert (closedinst : closed (subst_instance u decl.(cst_type))).
 { now rw closedn_subst_instance. }
 split.
 - rw closedP_on_free_vars in closedinst.
   eapply on_free_vars_impl; [|exact closedinst].
   intros i h. unfold closedP in h. cbn in h. discriminate.
 - unfold capture_term. cbn [rename principal_type]. rw found.
   now rw (rename_closed _ _ closedinst).
Qed.
End ConstantPrincipal.

Definition capture_supported_head (t : term) : bool :=
 capture_local_head t || match t with tConst _ _ => true | _ => false end.

Section TypedPrincipal.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma capture_supported_typed_principal mask Γ t A :
 capture_dependencies mask Γ -> capture_supported_head t ->
 on_free_vars (capture_selected mask) t -> typing Σ Γ t A ->
 ∑ T, (typing Σ Γ t T * Chain Σ Γ T A *
       Box (on_free_vars (capture_selected mask) T) *
       Box (principal_type Σ (capture_context mask Γ) (capture_term mask t) =
            Some (capture_term mask T)))%type.
Proof.
 intros dependencies head supported typed.
 destruct (capture_local_head t) eqn:local.
 - exact (capture_local_typed_principal wfΣ mask Γ t A dependencies local supported typed).
 - unfold capture_supported_head in head. rw local in head. cbn in head.
   destruct t; cbn in head; try discriminate.
   destruct (principal_type_complete wfΣ typed) as [T [principal typedT]].
   cbn [principal_type] in principal.
   match type of principal with context [lookup_constant ?env ?name] =>
     destruct (lookup_constant env name) eqn:found end; cbn in principal; try discriminate.
   injection principal as <-.
   destruct (capture_principal_constant wfΣ mask Γ k ui c found) as [support result].
   eexists. exact (typedT, typing_unique wfΣ Γ _ _ _ typedT typed, box support, box result).
Qed.
End TypedPrincipal.
