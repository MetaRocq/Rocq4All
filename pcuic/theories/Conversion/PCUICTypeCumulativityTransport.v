(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalStructuralComplete
  PCUICTypeCumulativity PCUICNormalCumulativity PCUICNormalFormEquality
  PCUICNormalCertificateRename PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICNormalSound PCUICNormalRenaming.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Renaming preserves both answers. Injectivity is necessary: identifying
    variables can change equality of invariant product domains. *)
Lemma normal_form_leqb_rename phi n m f : injective f ->
  normal_form_leqb phi (rename_nf f n) (rename_nf f m) = normal_form_leqb phi n m.
Proof.
  intro hf. induction n in f, hf, m |- *; destruct m;
    try (match goal with
    | |- normal_form_leqb _ (rename_nf _ ?x) (rename_nf _ ?y) = _ =>
      change (normal_form_eqb phi (rename_nf f x) (rename_nf f y) = normal_form_eqb phi x y);
      exact (rename_nf_eqb_gen phi _ x (Nat.lt_succ_diag_r _) f y hf).1
    end).
  all: cbn [rename_nf normal_form_leqb]; try reflexivity.
  all: rw (rename_nf_eqb_gen phi _ _ (Nat.lt_succ_diag_r _) f _ hf).1.
  all: f_equal; eauto using shiftn_injective.
Qed.

Section Renaming.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ).

Lemma type_cumul_rename {Γ Δ f A B} : nren (Σ := Σ) Γ Δ f ->
  type_cumul Σ Γ A B -> type_cumul Σ Δ (rename f A) (rename f B).
Proof.
  intros ren [n m s t left right ordered].
  econstructor.
  - exact (certified_derivation_rename (wfΣ := wfΣ) left Δ f ren).
  - exact (certified_derivation_rename (wfΣ := wfΣ) right Δ f ren).
  - rw (normal_form_leqb_rename _ _ _ _ ren.2.1). exact ordered.
Qed.

Lemma type_cumul_lift {Γ Ξ A B} : wf_local Σ (Γ ,,, Ξ) ->
  type_cumul Σ Γ A B ->
  type_cumul Σ (Γ ,,, Ξ) (lift0 #|Ξ| A) (lift0 #|Ξ| B).
Proof.
  intros valid ordered. rw !lift_rename.
  exact (type_cumul_rename (nren_weaken valid) ordered).
Qed.

Lemma cumulative_check_rename {Γ Δ f t B} : nren (Σ := Σ) Γ Δ f ->
  cumulative_check Σ Γ t B -> cumulative_check Σ Δ (rename f t) (rename f B).
Proof.
  intros ren [A [[typed] ordered]]. exists (rename f A). split.
  - constructor. exact (nren_typing (wfΣ := wfΣ) ren typed).
  - exact (type_cumul_rename ren ordered).
Qed.

Lemma cumulative_check_lift {Γ Ξ t B} : wf_local Σ (Γ ,,, Ξ) ->
  cumulative_check Σ Γ t B ->
  cumulative_check Σ (Γ ,,, Ξ) (lift0 #|Ξ| t) (lift0 #|Ξ| B).
Proof.
  intros valid checked. rw !lift_rename.
  exact (cumulative_check_rename (nren_weaken valid) checked).
Qed.
End Renaming.

Section ContextConversion.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

(** Reflection requires sorted source types; no success or failure is
    inferred for ill-typed input from the renaming theorem. *)
Theorem type_cumul_rename_iff {Γ Δ f A B s t}
    (ren : nren (Σ := Σ) Γ Δ f)
    (typed : typing Σ Γ A (tSort s)) (typed' : typing Σ Γ B (tSort t)) :
  type_cumul Σ Γ A B <-> type_cumul Σ Δ (rename f A) (rename f B).
Proof.
  destruct (comparison_type_normalization wfΣ normalizes typed) as [n left].
  destruct (comparison_type_normalization wfΣ normalizes typed') as [m right].
  rw -(type_cumul_spec wfΣ normalizes injective left right).
  rw -(type_cumul_spec wfΣ normalizes injective
    (certified_derivation_rename (wfΣ := wfΣ) left Δ f ren)
    (certified_derivation_rename (wfΣ := wfΣ) right Δ f ren)).
  rw (normal_form_leqb_rename _ _ _ _ ren.2.1). reflexivity.
Qed.

Theorem cumulative_check_rename_iff {Γ Δ f t A B s r}
    (ren : nren (Σ := Σ) Γ Δ f) (typed : typing Σ Γ t A)
    (sorted : typing Σ Γ A (tSort s)) (sorted' : typing Σ Γ B (tSort r)) :
  cumulative_check Σ Γ t B <-> cumulative_check Σ Δ (rename f t) (rename f B).
Proof.
  destruct (comparison_type_normalization wfΣ normalizes sorted) as [n left].
  destruct (comparison_type_normalization wfΣ normalizes sorted') as [m right].
  rw -(cumulative_check_spec wfΣ normalizes injective heads typed left right).
  rw -(cumulative_check_spec wfΣ normalizes injective heads
    (nren_typing (wfΣ := wfΣ) ren typed)
    (certified_derivation_rename (wfΣ := wfΣ) left Δ f ren)
    (certified_derivation_rename (wfΣ := wfΣ) right Δ f ren)).
  rw (normal_form_leqb_rename _ _ _ _ ren.2.1). reflexivity.
Qed.

(** Recompute certificates in the destination context. No claim is made that
    context conversion preserves the size of a normalization derivation. *)
Lemma type_normal_forms_context {Γ Δ A n m s t}
    (bridge : normal_ctx_bridge Σ Γ Δ)
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Δ A m t) :
  normal_form_eqb Σ n m = true.
Proof.
  destruct (joint_comparison_induction wfΣ normalizes injective heads (S (nf_size n)))
    as [types rest].
  apply (types n (Nat.lt_succ_diag_r _) Γ Δ A A m s t s bridge left right).
  apply cumul_Refl. exact (deep_type_has_type Σ _ _ _ _ left).
Qed.

Lemma type_cumul_context_answers {Γ Δ A B n m n' m' s t s' t'}
    (bridge : normal_ctx_bridge Σ Γ Δ)
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t)
    (left' : deep_type Σ Δ A n' s') (right' : deep_type Σ Δ B m' t') :
  normal_form_leqb Σ n m = normal_form_leqb Σ n' m'.
Proof.
  apply normal_form_leqb_compat.
  - exact (type_normal_forms_context bridge left left').
  - exact (type_normal_forms_context bridge right right').
Qed.

Lemma type_cumul_context {Γ Δ A B} : normal_ctx_bridge Σ Γ Δ ->
  type_cumul Σ Δ A B -> type_cumul Σ Γ A B.
Proof.
  intros bridge [n m s t left right ordered].
  destruct (comparison_type_normalization wfΣ normalizes
    (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ left))) as [n' left'].
  destruct (comparison_type_normalization wfΣ normalizes
    (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ right))) as [m' right'].
  econstructor; [exact left'|exact right'|].
  now rw (type_cumul_context_answers bridge left' right' left right).
Qed.

Lemma type_cumul_context_reverse {Γ Δ A B} : normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ Δ -> type_cumul Σ Γ A B -> type_cumul Σ Δ A B.
Proof.
  intros bridge valid [n m s t left right ordered].
  destruct (comparison_type_normalization wfΣ normalizes
    (normal_ctx_bridge_typing_reverse wfΣ bridge valid
      (deep_type_has_type Σ _ _ _ _ left))) as [n' left'].
  destruct (comparison_type_normalization wfΣ normalizes
    (normal_ctx_bridge_typing_reverse wfΣ bridge valid
      (deep_type_has_type Σ _ _ _ _ right))) as [m' right'].
  econstructor; [exact left'|exact right'|].
  now rw -(type_cumul_context_answers bridge left right left' right').
Qed.

Theorem type_cumul_context_iff {Γ Δ A B} : normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ Δ -> (type_cumul Σ Γ A B <-> type_cumul Σ Δ A B).
Proof.
  intros bridge valid. split; [exact (type_cumul_context_reverse bridge valid)|
    exact (type_cumul_context bridge)].
Qed.

Theorem cumulative_check_context_iff {Γ Δ t B} : normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ Δ -> (cumulative_check Σ Γ t B <-> cumulative_check Σ Δ t B).
Proof.
  intros bridge valid. split; intros [A [[typed] ordered]]; exists A; split.
  - constructor. exact (normal_ctx_bridge_typing_reverse wfΣ bridge valid typed).
  - exact (type_cumul_context_reverse bridge valid ordered).
  - constructor. exact (normal_ctx_bridge_typing wfΣ bridge typed).
  - exact (type_cumul_context bridge ordered).
Qed.

(** The codomain check is expressed in the left binder context, while the
    right product remains typed in its own context. Domains and their sort
    annotations are convertible, rather than necessarily identical. *)
Theorem type_cumul_prod_congr {Γ na na' A A' B B' sa sa' sb sb'} :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  lift_typing typing Σ Γ (j_vass_s na' A' sa') ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  typing Σ (Γ ,, vass na' sa' A') B' (tSort sb') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ->
  type_cumul Σ (Γ ,, vass na sa A) B B' ->
  type_cumul Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros binder binder' body body' relevance domains ordered.
  assert (sorts : normal_sort_eqb Σ sa sa' = true).
  { apply normal_sort_eqb_spec.
    exact (sort_of_type_unique wfΣ normalizes injective
      (cumul_typing wfΣ _ _ _ _ _ domains).2 (unlift_TypUniv binder')). }
  pose proof (typing_wf_local body) as local.
  pose proof (typing_wf_local body') as local'.
  pose proof (normal_ctx_bridge_vass wfΣ
    (normal_ctx_bridge_refl (typing_wf_local (unlift_TypUniv binder)))
    local local' relevance domains sorts) as bridge.
  pose proof (type_cumul_sorts wfΣ normalizes injective body
    (normal_ctx_bridge_typing wfΣ bridge body') ordered) as codomainSorts.
  destruct (comparison_type_normalization wfΣ normalizes (unlift_TypUniv binder)) as [a ca].
  destruct (comparison_type_normalization wfΣ normalizes (unlift_TypUniv binder')) as [a' ca'].
  destruct (comparison_type_normalization wfΣ normalizes body) as [b cb].
  destruct (comparison_type_normalization wfΣ normalizes body') as [b' cb'].
  destruct (comparison_type_normalization wfΣ normalizes
    (normal_ctx_bridge_typing wfΣ bridge body')) as [b0 cb0].
  assert (domainEqual : normal_form_eqb Σ a a' = true).
  { destruct (joint_comparison_induction wfΣ normalizes injective heads (S (nf_size a)))
      as [types rest].
    exact (types a (Nat.lt_succ_diag_r _) Γ Γ A A' a' sa sa' sa
      (normal_ctx_bridge_refl (typing_wf_local (unlift_TypUniv binder))) ca ca' domains). }
  assert (codomainOrder : normal_form_leqb Σ b b' = true).
  { pose proof (proj2 (type_cumul_spec wfΣ normalizes injective cb cb0) ordered) as h.
    rw -(normal_form_leqb_compat Σ b b b0 b'
      (normal_form_eqb_refl Σ b) (type_normal_forms_context bridge cb0 cb')). exact h. }
  econstructor.
  - eapply type_whnf_certificate; [exact (type_Prod Σ Γ na A B sa sb binder body)|apply dn_whnf_prod|].
    apply dn_type_prod; [exact (type_Prod Σ Γ na A B sa sb binder body)|
      apply normal_sort_eqb_refl|exact ca|exact cb].
  - eapply type_whnf_certificate; [exact (type_Prod Σ Γ na' A' B' sa' sb' binder' body')|apply dn_whnf_prod|].
    apply dn_type_prod; [exact (type_Prod Σ Γ na' A' B' sa' sb' binder' body')|
      apply normal_sort_eqb_refl|exact ca'|exact cb'].
  - cbn [normal_form_leqb]. unfold eq_binder_annot in relevance.
    rw relevance eqb_refl sorts (proj2 (normal_sort_leqb_spec Σ sb sb') codomainSorts)
      domainEqual codomainOrder. reflexivity.
Qed.
End ContextConversion.
