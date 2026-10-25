(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICSubslet PCUICSubstitution PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICTypeCumulativity
  PCUICTypeCumulativitySubstitution PCUICCumulativeCore.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Substitution.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  {wfΣ : wf Σ} (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

Lemma cumulative_core_check_self {Γ t A} :
  cumulative_core_infer Σ Γ t A -> cumulative_core_check Σ Γ t A.
Proof.
  intro inferred. exists A. split; [exact inferred|].
  destruct (cumulative_core_sorted inferred) as [[s sorted]].
  exact (type_cumul_refl wfΣ normalizes sorted).
Qed.

(** Substituting an exactly typed argument preserves checking. It need not
    preserve the literal inferred type: a substituted variable's principal
    type can differ by conversion from the declaration it replaces. *)
Theorem cumulative_core_infer_substitution {Γ Γ' Δ σ t A} :
  subslet Σ Γ σ Γ' -> cumulative_core_infer Σ (Γ ,,, Γ' ,,, Δ) t A ->
  cumulative_core_check Σ (Γ ,,, subst_context σ 0 Δ)
    (subst σ #|Δ| t) (subst σ #|Δ| A).
Proof.
  intros sub inferred. remember (Γ ,,, Γ' ,,, Δ) as Ξ eqn:context in inferred.
  revert Γ Γ' Δ σ sub context.
  induction inferred as [Γ t A s typed sorted head|
    Γ na sa sb A B t T binder body inferred IH ordered|
    Γ na sa sb A B f u F U s binder body fi IHf fo ui IHu uo sorted];
    intros Γ0 Ξ Δ σ sub context; subst Γ.
  - apply (cumulative_core_import_check wfΣ normalizes injective heads).
    exists (subst σ #|Δ| A). split.
    + constructor. exact (substitution (wfΣ := wfΣ) sub typed).
    + exact (type_cumul_refl wfΣ normalizes (substitution (wfΣ := wfΣ) sub sorted)).
  - cbn [subst]. apply cumulative_core_check_self. eapply cumulative_core_lambda.
    + exact (lift_typing_substitution (wfΣ := wfΣ) _ sub binder).
    + pose proof (substitution (wfΣ := wfΣ) (Δ := Δ ,, vass na sa A) sub body) as h.
      rw subst_context_snoc0 in h. exact h.
    + pose proof (IH Γ0 Ξ (Δ ,, vass na sa A) σ sub eq_refl) as checked.
      pose proof (type_cumul_substitution (wfΣ := wfΣ) normalizes injective heads
        (Δ := Δ ,, vass na sa A) sub ordered) as promoted.
      rw subst_context_snoc0 in checked, promoted.
      exact (cumulative_core_check_widen wfΣ normalizes injective checked promoted).
  - pose proof (substitution (wfΣ := wfΣ) sub sorted) as resultSorted.
    change (typing Σ (Γ0 ,,, subst_context σ 0 Δ) (subst σ #|Δ| (subst0 [u] B)) (tSort s)) in resultSorted.
    rw distr_subst in resultSorted.
    change (cumulative_core_check Σ (Γ0 ,,, subst_context σ 0 Δ) (subst σ #|Δ| (tApp na sa sb A B f u))
      (subst σ #|Δ| (subst0 [u] B))).
    rw distr_subst. cbn [subst map length Nat.add] in *.
    apply cumulative_core_check_self. eapply cumulative_core_app.
    + exact (lift_typing_substitution (wfΣ := wfΣ) _ sub binder).
    + pose proof (substitution (wfΣ := wfΣ) (Δ := Δ ,, vass na sa A) sub body) as h.
      rw subst_context_snoc0 in h. exact h.
    + exact (cumulative_core_check_widen wfΣ normalizes injective
        (IHf Γ0 Ξ Δ σ sub eq_refl)
        (type_cumul_substitution (wfΣ := wfΣ) normalizes injective heads sub fo)).
    + exact (cumulative_core_check_widen wfΣ normalizes injective
        (IHu Γ0 Ξ Δ σ sub eq_refl)
        (type_cumul_substitution (wfΣ := wfΣ) normalizes injective heads sub uo)).
    + exact resultSorted.
Qed.

Theorem cumulative_core_check_substitution {Γ Γ' Δ σ t B} :
  subslet Σ Γ σ Γ' -> cumulative_core_check Σ (Γ ,,, Γ' ,,, Δ) t B ->
  cumulative_core_check Σ (Γ ,,, subst_context σ 0 Δ)
    (subst σ #|Δ| t) (subst σ #|Δ| B).
Proof.
  intros sub [A [inferred ordered]].
  exact (cumulative_core_check_widen wfΣ normalizes injective
    (cumulative_core_infer_substitution sub inferred)
    (type_cumul_substitution (wfΣ := wfΣ) normalizes injective heads sub ordered)).
Qed.

Corollary cumulative_core_check_substitution1 {Γ na s u U t B} :
  typing Σ Γ u U -> cumulative_core_check Σ (Γ ,, vass na s U) t B ->
  cumulative_core_check Σ Γ (subst10 u t) (subst10 u B).
Proof.
  intro typed. exact (@cumulative_core_check_substitution Γ [vass na s U] [] [u] t B
    (subslet_ass_tip typed)).
Qed.
End Substitution.
