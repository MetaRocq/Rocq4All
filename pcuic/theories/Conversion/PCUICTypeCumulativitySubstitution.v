(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICTypeCumulativity PCUICTypeCumulativityRules
  PCUICSubslet PCUICSubstitution PCUICLiftSubst.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Substitution.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  {wfΣ : wf Σ}.

(** Exact typed substitutions may introduce arbitrary new reductions. The
    rule presentation makes preservation independent of certificate size and
    of any syntactic substitution operation on normal forms. *)
Theorem type_cumul_rules_substitution {Γ Γ' Δ σ A B} :
  subslet Σ Γ σ Γ' -> type_cumul_rules Σ (Γ ,,, Γ' ,,, Δ) A B ->
  type_cumul_rules Σ (Γ ,,, subst_context σ 0 Δ)
    (subst σ #|Δ| A) (subst σ #|Δ| B).
Proof.
  intros sub h. remember (Γ ,,, Γ' ,,, Δ) as Ξ eqn:context in h.
  revert Γ Γ' Δ σ sub context.
  induction h as [Γ A B s converted|Γ s t local valid valid' ordered|
    Γ na na' A A' B B' sa sa' sb sb' binder binder' body body' relevance domains h IHh|
    Γ A B C h1 IHh1 h2 IHh2]; intros Γ0 Ξ Δ σ sub context; subst Γ.
  - eapply tcr_conv.
    exact (substitution_cumulSpec0 (wfΣ := wfΣ) sub
      (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1) converted).
  - apply tcr_sort; [|assumption|assumption|assumption].
    exact (substitution_wf_local (wfΣ := wfΣ) sub local).
  - cbn [subst]. eapply tcr_prod.
    + exact (lift_typing_substitution (wfΣ := wfΣ) _ sub binder).
    + exact (lift_typing_substitution (wfΣ := wfΣ) _ sub binder').
    + pose proof (substitution (wfΣ := wfΣ) (Δ := Δ ,, vass na sa A) sub body) as typed.
      rw subst_context_snoc0 in typed. exact typed.
    + pose proof (substitution (wfΣ := wfΣ) (Δ := Δ ,, vass na' sa' A') sub body') as typed.
      rw subst_context_snoc0 in typed. exact typed.
    + exact relevance.
    + exact (substitution_cumulSpec0 (wfΣ := wfΣ) sub
        (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ domains).1) domains).
    + pose proof (IHh Γ0 Ξ (Δ ,, vass na sa A) σ sub eq_refl) as bodies.
      rw subst_context_snoc0 in bodies. exact bodies.
  - eapply tcr_trans; [eapply IHh1|eapply IHh2]; eauto.
Qed.

Context (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

Theorem type_cumul_substitution {Γ Γ' Δ σ A B} :
  subslet Σ Γ σ Γ' -> type_cumul Σ (Γ ,,, Γ' ,,, Δ) A B ->
  type_cumul Σ (Γ ,,, subst_context σ 0 Δ)
    (subst σ #|Δ| A) (subst σ #|Δ| B).
Proof.
  intros sub ordered. apply (type_cumul_rules_sound wfΣ normalizes injective heads).
  apply (type_cumul_rules_substitution sub).
  exact (type_cumul_rules_complete wfΣ normalizes injective heads ordered).
Qed.

Theorem cumulative_check_substitution {Γ Γ' Δ σ t B} :
  subslet Σ Γ σ Γ' -> cumulative_check Σ (Γ ,,, Γ' ,,, Δ) t B ->
  cumulative_check Σ (Γ ,,, subst_context σ 0 Δ)
    (subst σ #|Δ| t) (subst σ #|Δ| B).
Proof.
  intros sub [A [[typed] ordered]]. exists (subst σ #|Δ| A). split.
  - constructor. exact (substitution (wfΣ := wfΣ) sub typed).
  - exact (type_cumul_substitution sub ordered).
Qed.

Corollary type_cumul_substitution0 {Γ Γ' σ A B} :
  subslet Σ Γ σ Γ' -> type_cumul Σ (Γ ,,, Γ') A B ->
  type_cumul Σ Γ (subst0 σ A) (subst0 σ B).
Proof. exact (@type_cumul_substitution Γ Γ' [] σ A B). Qed.

Corollary cumulative_check_substitution0 {Γ Γ' σ t B} :
  subslet Σ Γ σ Γ' -> cumulative_check Σ (Γ ,,, Γ') t B ->
  cumulative_check Σ Γ (subst0 σ t) (subst0 σ B).
Proof. exact (@cumulative_check_substitution Γ Γ' [] σ t B). Qed.

(** The argument is exactly typed at the substituted declaration. A merely
    cumulatively checked argument needs the enlarged typing/substitution
    theory; this corollary does not assume that still-unproved result. *)
Corollary type_cumul_substitution1 {Γ na s u U A B} :
  typing Σ Γ u U -> type_cumul Σ (Γ ,, vass na s U) A B ->
  type_cumul Σ Γ (subst10 u A) (subst10 u B).
Proof. intro typed. exact (@type_cumul_substitution0 Γ [vass na s U] [u] A B (subslet_ass_tip typed)). Qed.

Corollary cumulative_check_substitution1 {Γ na s u U t B} :
  typing Σ Γ u U -> cumulative_check Σ (Γ ,, vass na s U) t B ->
  cumulative_check Σ Γ (subst10 u t) (subst10 u B).
Proof. intro typed. exact (@cumulative_check_substitution0 Γ [vass na s U] [u] t B (subslet_ass_tip typed)). Qed.
End Substitution.
