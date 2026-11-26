(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICDeepNormal
  PCUICNormalCertificate PCUICProductLiftForms.

(** Connect product/lift canonicalization to existing normalization evidence.
    The skeleton-sorting premise is DERIVED from the computational/certified
    judgments, not required as a new caller assumption. This postprocessing
    preserves element comparison; it does not assert that its output has the
    old inward-oriented [deep_type] derivation, or enable mixed-family typing. *)
Module ProductLiftNormalization.
Module N := ProductLiftForms.
Module C := TypingCertificates.

Lemma lifted_sorted phi source target upper n :
  normal_sort_eqb phi upper target = true -> leq_sort phi source target ->
  N.well_sorted phi source n -> N.well_sorted phi upper (nf_up source target n).
Proof.
  intros root bound body. apply normal_sort_eqb_spec in root.
  destruct n; cbn [nf_up N.well_sorted]; try exact I.
  all: (split; [exact root | ]; split; [apply N.C.extends; exact bound | exact body]).
Qed.

Definition skeleton phi j : Prop :=
  match j with
  | nj_type _ _ n s | nj_type_whnf _ _ n s => N.well_sorted phi s n
  | nj_neutral _ _ n _ _ => forall s, N.well_sorted phi s n
  | _ => True
  end.

Lemma computational_skeleton {cf : checker_flags} {gc : GuardChecker} Σ j :
  normal_derivation Σ j -> skeleton (global_ext_constraints Σ) j.
Proof.
  intro derivation. induction derivation; cbn [skeleton] in *;
    try exact I; try assumption; try solve [intros; exact I]; try solve [auto].
  - split; [now apply normal_sort_eqb_spec | ]; split; assumption.
  - eapply lifted_sorted; eassumption.
Qed.

Lemma certified_skeleton {cf : checker_flags} {gc : GuardChecker} Σ j :
  C.certified_derivation Σ j -> skeleton (global_ext_constraints Σ) j.
Proof.
  intro derivation. induction derivation; cbn [skeleton] in *;
    try exact I; try assumption; try solve [intros; exact I]; try solve [auto].
  - split; [now apply normal_sort_eqb_spec | ]; split; assumption.
  - eapply lifted_sorted; eassumption.
Qed.

Definition type_form Σ s n := N.normalize (global_ext_constraints Σ) s n.
Definition elements_eqb (Σ : global_env_ext) s n t m :=
  normal_type_el_eqb Σ s (type_form Σ s n) t (type_form Σ t m).

Lemma computational_type_sorted {cf : checker_flags} {gc : GuardChecker}
    Σ Γ A n s : deep_type Σ Γ A n s ->
  N.well_sorted (global_ext_constraints Σ) s (type_form Σ s n).
Proof.
  intro normalized. apply N.normalize_sorted.
  exact (computational_skeleton Σ _ normalized).
Qed.

Lemma certified_type_sorted {cf : checker_flags} {gc : GuardChecker}
    Σ Γ A n s : C.deep_type Σ Γ A n s ->
  N.well_sorted (global_ext_constraints Σ) s (type_form Σ s n).
Proof.
  intro normalized. apply N.normalize_sorted.
  exact (certified_skeleton Σ _ normalized).
Qed.

Lemma computational_type_elements {cf : checker_flags} {gc : GuardChecker}
    Σ Γ A n s : deep_type Σ Γ A n s ->
  normal_type_el_eqb Σ s n s (type_form Σ s n) = true.
Proof.
  intro normalized. apply N.normalize_elements.
  exact (computational_skeleton Σ _ normalized).
Qed.

Lemma certified_type_elements {cf : checker_flags} {gc : GuardChecker}
    Σ Γ A n s : C.deep_type Σ Γ A n s ->
  normal_type_el_eqb Σ s n s (type_form Σ s n) = true.
Proof.
  intro normalized. apply N.normalize_elements.
  exact (certified_skeleton Σ _ normalized).
Qed.

Lemma computational_comparison {cf : checker_flags} {gc : GuardChecker}
    Σ Γ Δ A B n m s t : deep_type Σ Γ A n s -> deep_type Σ Δ B m t ->
  (normal_type_el_eqb Σ s n t m = true <->
   normal_type_el_eqb Σ s (type_form Σ s n) t (type_form Σ t m) = true).
Proof.
  intros left right. apply N.normalize_elements_comparison;
    [exact (computational_skeleton Σ _ left) | exact (computational_skeleton Σ _ right)].
Qed.

Lemma certified_comparison {cf : checker_flags} {gc : GuardChecker}
    Σ Γ Δ A B n m s t : C.deep_type Σ Γ A n s -> C.deep_type Σ Δ B m t ->
  (normal_type_el_eqb Σ s n t m = true <->
   normal_type_el_eqb Σ s (type_form Σ s n) t (type_form Σ t m) = true).
Proof.
  intros left right. apply N.normalize_elements_comparison;
    [exact (certified_skeleton Σ _ left) | exact (certified_skeleton Σ _ right)].
Qed.

(** A normalization-produced pair has EXACTLY the old element verdict,
    including false: rescheduling lifts does not add a permissive shortcut. *)
Lemma computational_verdict {cf : checker_flags} {gc : GuardChecker}
    Σ Γ Δ A B n m s t : deep_type Σ Γ A n s -> deep_type Σ Δ B m t ->
  elements_eqb Σ s n t m = normal_type_el_eqb Σ s n t m.
Proof.
  intros left right. unfold elements_eqb.
  pose proof (computational_comparison Σ Γ Δ A B n m s t left right) as same.
  destruct (normal_type_el_eqb Σ s (type_form Σ s n) t (type_form Σ t m)) eqn:new,
    (normal_type_el_eqb Σ s n t m) eqn:old; try reflexivity.
  - destruct same as [_ reverse]. specialize (reverse eq_refl). discriminate reverse.
  - destruct same as [forward _]. specialize (forward eq_refl). discriminate forward.
Qed.

Lemma certified_verdict {cf : checker_flags} {gc : GuardChecker}
    Σ Γ Δ A B n m s t : C.deep_type Σ Γ A n s -> C.deep_type Σ Δ B m t ->
  elements_eqb Σ s n t m = normal_type_el_eqb Σ s n t m.
Proof.
  intros left right. unfold elements_eqb.
  pose proof (certified_comparison Σ Γ Δ A B n m s t left right) as same.
  destruct (normal_type_el_eqb Σ s (type_form Σ s n) t (type_form Σ t m)) eqn:new,
    (normal_type_el_eqb Σ s n t m) eqn:old; try reflexivity.
  - destruct same as [_ reverse]. specialize (reverse eq_refl). discriminate reverse.
  - destruct same as [forward _]. specialize (forward eq_refl). discriminate forward.
Qed.

Lemma type_form_idempotent Σ s n : type_form Σ s (type_form Σ s n) = type_form Σ s n.
Proof. apply N.normalize_idempotent. Qed.
End ProductLiftNormalization.
