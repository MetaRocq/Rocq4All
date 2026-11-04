(* Distributed under the terms of the MIT license. *)
(** Composition rules for capture renaming beneath a retained binder.  The
    recursive target judgments remain premises; this is not strengthening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
 PCUICRenameConv PCUICOnFreeVars PCUICClosedTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureAtomicTyping NestedCaptureTyping NestedCaptureRenaming.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".

Lemma capture_down_binder mask i :
 capture_down (true :: mask) i = shiftn 1 (capture_down mask) i.
Proof. unfold shiftn. destruct i; [reflexivity|]. cbn [capture_down].
 assert (h : (S i <? 1) = false) by (apply Nat.ltb_ge; lia).
 rw h. replace (S i - 1) with i by lia. reflexivity. Qed.
Lemma capture_selected_binder mask i :
 capture_selected (true :: mask) i = shiftnP 1 (capture_selected mask) i.
Proof. unfold shiftnP, capture_selected. destruct i; [reflexivity|].
 assert (h : (S i <? 1) = false) by (apply Nat.ltb_ge; lia).
 rw h. replace (S i - 1) with i by lia. reflexivity. Qed.
Lemma capture_term_binder mask t :
 capture_term (true :: mask) t = rename (shiftn 1 (capture_down mask)) t.
Proof. unfold capture_term. apply rename_ext. exact (capture_down_binder mask). Qed.
Lemma capture_context_binder mask Γ d :
 capture_context (true :: mask) (d :: Γ) =
 map_decl (capture_term mask) d :: capture_context mask Γ.
Proof. reflexivity. Qed.

(** Keeping a full suffix is the identity, including on references beyond the
    mask. Thus dropping a newest prefix needs no context strengthening. *)
Lemma capture_down_all n i : capture_down (repeat true n) i = i.
Proof. induction n in i |- *; destruct i; cbn; auto. now rw IHn. Qed.

Lemma capture_term_all n t : capture_term (repeat true n) t = t.
Proof.
 unfold capture_term. transitivity (rename (fun i => i) t).
 - apply rename_ext. intro i. apply capture_down_all.
 - apply rename_ren_id.
Qed.

Lemma capture_context_all Γ : capture_context (repeat true #|Γ|) Γ = Γ.
Proof.
 induction Γ as [|d Γ IH]; cbn [length repeat capture_context]; [reflexivity|].
 rw IH. f_equal. destruct d as [na body ty s]; destruct body.
 - change (vdef na s (capture_term (repeat true #|Γ|) t)
     (capture_term (repeat true #|Γ|) ty) = vdef na s t ty).
   now rw !capture_term_all.
 - change (vass na s (capture_term (repeat true #|Γ|) ty) = vass na s ty).
   now rw capture_term_all.
Qed.

Lemma capture_context_drop_prefix Δ Γ :
 capture_context (repeat false #|Δ| ++ repeat true #|Γ|) (Δ ++ Γ) = Γ.
Proof.
 induction Δ as [|d Δ IH]; cbn [length repeat app capture_context];
 [apply capture_context_all|exact IH].
Qed.

Lemma capture_drop_prefix_wf {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) Δ Γ : wf_local Σ (Δ ++ Γ) ->
 wf_local Σ (capture_context (repeat false #|Δ| ++ repeat true #|Γ|) (Δ ++ Γ)).
Proof.
 intro wf. rw capture_context_drop_prefix.
 eapply wf_local_app_l with (Γ' := Δ). exact wf.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma capture_product_target mask Γ na sa sb A B :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tProd na sa sb A B))
   (tSort (Sort.sort_of_product sa sb)).
Proof.
 intros domain codomain. unfold capture_term at 1. cbn [rename].
 eapply type_Prod; [exact domain|].
 change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
 now rewrite <- capture_term_binder.
Qed.

Lemma capture_lambda_target mask Γ na sa sb A B body :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) body) (capture_term (true :: mask) B) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tLambda na sa sb A B body))
   (capture_term mask (tProd na sa sb A B)).
Proof.
 intros domain codomain term. unfold capture_term at 1 2. cbn [rename].
 eapply type_Lambda; [exact domain| |].
 - change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
     (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
   now rewrite <- capture_term_binder.
 - change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
     (rename (shiftn 1 (capture_down mask)) body)
     (rename (shiftn 1 (capture_down mask)) B)).
   now rewrite <- !capture_term_binder.
Qed.
Lemma capture_application_target mask Γ na sa sb A B fn arg :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context mask Γ) (capture_term mask fn)
   (capture_term mask (tProd na sa sb A B)) ->
 typing Σ (capture_context mask Γ) (capture_term mask arg) (capture_term mask A) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tApp na sa sb A B fn arg))
   (capture_term mask (subst0 [arg] B)).
Proof.
 intros domain codomain function argument.
 unfold capture_term at 1 2. cbn [rename]. rw rename_subst10.
 eapply type_App; [exact domain| |exact function|exact argument].
 change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
 now rewrite <- capture_term_binder.
Qed.
Lemma capture_let_target mask Γ na s sA b B body T :
 lift_typing typing Σ (capture_context mask Γ)
   (Judge (Some (capture_term mask b)) (capture_term mask B)
     (Some s) (Some na.(binder_relevance))) ->
 typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
   (capture_term (true :: mask) T) (tSort sA) ->
 typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
   (capture_term (true :: mask) body) (capture_term (true :: mask) T) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tLetIn na s b B body T))
   (capture_term mask (subst0 [b] T)).
Proof.
 intros definition result_type body_type.
 unfold capture_term at 1 2. cbn [rename]. rw rename_subst10.
 eapply type_LetIn with (sA := sA); [exact definition| |].
 - change (typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
     (rename (shiftn 1 (capture_down mask)) T) (tSort sA)).
   now rewrite <- capture_term_binder.
 - change (typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
     (rename (shiftn 1 (capture_down mask)) body)
     (rename (shiftn 1 (capture_down mask)) T)).
   now rewrite <- !capture_term_binder.
Qed.
End Typing.

(** In the prefix-deletion case the source derivation itself supplies the
    target-context well-formedness required by atomic target typing. *)
Section AtomicPrefix.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (wfΣ : wf Σ).
Let prefix_mask (Δ Γ : context) := repeat false #|Δ| ++ repeat true #|Γ|.

Lemma capture_drop_prefix_dependencies Δ Γ :
 closedn_ctx 0 Γ -> capture_dependencies (prefix_mask Δ Γ) (Δ ++ Γ).
Proof.
 induction Δ as [|d Δ IH]; cbn [prefix_mask length repeat app capture_dependencies].
 - apply capture_initial_dependencies.
 - intro closed. now rw (IH closed).
Qed.

Lemma capture_drop_prefix_selected Δ Γ j :
 j < #|Γ| -> capture_selected (prefix_mask Δ Γ) (#|Δ| + j).
Proof.
 induction Δ as [|d Δ IH].
 - change (j < #|Γ| -> capture_selected (repeat true #|Γ|) j).
   intro bounded. rw capture_selected_initial. now apply Nat.ltb_lt.
 - change (j < #|Γ| -> capture_selected (prefix_mask Δ Γ) (#|Δ| + j)).
   apply IH.
Qed.

Lemma capture_drop_prefix_down Δ Γ j :
 capture_down (prefix_mask Δ Γ) (#|Δ| + j) = j.
Proof.
 induction Δ as [|d Δ IH]; cbn [prefix_mask length repeat app capture_down].
 - apply capture_down_all.
 - exact IH.
Qed.

Lemma capture_drop_prefix_lift_identity Δ Γ t :
 capture_term (prefix_mask Δ Γ) (lift0 #|Δ| t) = t.
Proof.
 unfold capture_term. rw (lift0_rename _ _) (rename_compose _ _ _).
 transitivity (rename id t).
 - apply rename_ext. intro j. unfold rshiftk. apply capture_drop_prefix_down.
 - apply rename_ren_id.
Qed.

Lemma capture_drop_prefix_tail Δ Γ j :
 skipn (S (#|Δ| + j)) (prefix_mask Δ Γ) = repeat true (#|Γ| - S j).
Proof.
 induction Δ as [|d Δ IH]; cbn [prefix_mask length repeat app skipn].
 - induction j in Γ |- *; destruct Γ; cbn; auto.
   now replace (S #|Γ| - 1) with #|Γ| by lia.
 - exact IH.
Qed.

Lemma capture_drop_prefix_lift Δ Γ j t :
 j < #|Γ| ->
 capture_term (prefix_mask Δ Γ) (lift0 (S (#|Δ| + j)) t) = lift0 (S j) t.
Proof.
 intro bound. unfold capture_term at 1.
 rw (lift0_rename _ _) (rename_compose _ _ _).
 rw (capture_lifted_term _ _ _ (capture_drop_prefix_selected Δ Γ j bound)).
 rw capture_drop_prefix_down capture_drop_prefix_tail capture_term_all.
 now rw -(lift0_rename _ _).
Qed.

Lemma capture_drop_prefix_variable_target Δ Γ i A :
 capture_dependencies (prefix_mask Δ Γ) (Δ ++ Γ) ->
 capture_selected (prefix_mask Δ Γ) i ->
 typing Σ (Δ ++ Γ) (tRel i) A ->
 ∑ T, (typing Σ (Δ ++ Γ) (tRel i) T *
   typing Σ (capture_context (prefix_mask Δ Γ) (Δ ++ Γ))
     (capture_term (prefix_mask Δ Γ) (tRel i)) (capture_term (prefix_mask Δ Γ) T) *
   Chain Σ (Δ ++ Γ) T A)%type.
Proof.
 intros deps selected source.
 eapply capture_variable_target_principal; [exact wfΣ|exact deps|exact selected| |exact source].
 apply capture_drop_prefix_wf. now eapply typing_wf_local.
Qed.

Lemma capture_drop_prefix_variable_exact Δ Γ j d :
 wf_local Σ (Δ ++ Γ) -> nth_error Γ j = Some d ->
 typing Σ (capture_context (prefix_mask Δ Γ) (Δ ++ Γ))
   (capture_term (prefix_mask Δ Γ) (tRel (#|Δ| + j)))
   (capture_term (prefix_mask Δ Γ) (lift0 (S (#|Δ| + j)) d.(decl_type))).
Proof.
 intros source_ctx found. eapply (capture_variable_typed Σ (prefix_mask Δ Γ) (Δ ++ Γ) (#|Δ| + j) d).
 - apply capture_drop_prefix_dependencies. eapply closed_wf_local; [exact wfΣ|].
   eapply wf_local_app_l with (Γ' := Δ). exact source_ctx.
 - apply capture_drop_prefix_selected. eapply nth_error_Some. congruence.
 - rw nth_error_app2; [lia|]. replace (#|Δ| + j - #|Δ|) with j by lia.
   exact found.
 - now apply capture_drop_prefix_wf.
Qed.

Lemma capture_drop_prefix_variable_in_suffix Δ Γ j d :
 wf_local Σ (Δ ++ Γ) -> nth_error Γ j = Some d ->
 typing Σ Γ (tRel j) (lift0 (S j) d.(decl_type)).
Proof.
 intros source found.
 pose proof (capture_drop_prefix_variable_exact Δ Γ j d source found) as typed.
 assert (bound : j < #|Γ|) by (apply nth_error_Some; congruence).
 rw capture_context_drop_prefix (capture_drop_prefix_lift Δ Γ j _ bound) in typed.
 cbn [capture_term rename] in typed.
 now rw capture_drop_prefix_down in typed.
Qed.

Lemma capture_drop_prefix_retained_variable Δ Γ j A :
 j < #|Γ| -> typing Σ (Δ ++ Γ) (tRel (#|Δ| + j)) A ->
 ∑ T, (typing Σ (Δ ++ Γ) (tRel (#|Δ| + j)) T *
   typing Σ (capture_context (prefix_mask Δ Γ) (Δ ++ Γ))
     (capture_term (prefix_mask Δ Γ) (tRel (#|Δ| + j)))
     (capture_term (prefix_mask Δ Γ) T) *
   Chain Σ (Δ ++ Γ) T A)%type.
Proof.
 intros bounded source. eapply capture_drop_prefix_variable_target; [| |exact source].
 - apply capture_drop_prefix_dependencies.
   eapply closed_wf_local; [exact wfΣ|].
   (* The retained suffix is an ordinary prefix of the local context. *)
   eapply wf_local_app_l with (Γ' := Δ). now eapply typing_wf_local.
 - now apply capture_drop_prefix_selected.
Qed.

Lemma capture_drop_prefix_sort_target Δ Γ s A :
 typing Σ (Δ ++ Γ) (tSort s) A ->
 (typing Σ (Δ ++ Γ) (tSort s) (tSort (Sort.super s)) *
  typing Σ (capture_context (prefix_mask Δ Γ) (Δ ++ Γ))
    (capture_term (prefix_mask Δ Γ) (tSort s))
    (capture_term (prefix_mask Δ Γ) (tSort (Sort.super s))) *
  Chain Σ (Δ ++ Γ) (tSort (Sort.super s)) A)%type.
Proof.
 intro source. eapply capture_sort_target_principal; [exact wfΣ| |exact source].
 apply capture_drop_prefix_wf. now eapply typing_wf_local.
Qed.

Lemma capture_drop_prefix_constant_target Δ Γ c u A :
 typing Σ (Δ ++ Γ) (tConst c u) A ->
 ∑ T, (typing Σ (Δ ++ Γ) (tConst c u) T *
   typing Σ (capture_context (prefix_mask Δ Γ) (Δ ++ Γ))
     (capture_term (prefix_mask Δ Γ) (tConst c u)) (capture_term (prefix_mask Δ Γ) T) *
   Chain Σ (Δ ++ Γ) T A)%type.
Proof.
 intro source. eapply capture_constant_target_principal; [exact wfΣ| |exact source].
 apply capture_drop_prefix_wf. now eapply typing_wf_local.
Qed.
End AtomicPrefix.
