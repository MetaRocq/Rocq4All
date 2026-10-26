(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNormalForms
  PCUICUpperBoundTyping PCUICUpperBoundConversion PCUICUpperBoundSubtyping
  PCUICNormalCumulativity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** A total structural shortcut for the upper-bound fragment. True certifies
    conversion; false is inconclusive and must not reject a conversion query.
    No reduction is attempted. Sort nodes use equality; stored binder bounds
    and binder names are ignored, while binder relevance is preserved. *)
Fixpoint upper_conversion_shortcut (Σ : global_env_ext) (t u : term) : bool :=
  match t, u with
  | tRel i, tRel j => Nat.eqb i j
  | tSort s, tSort r => normal_sort_eqb Σ s r
  | tProd na _ _ A B, tProd na' _ _ A' B' =>
      eqb (binder_relevance na) (binder_relevance na') &&
      upper_conversion_shortcut Σ A A' && upper_conversion_shortcut Σ B B'
  | tLambda na _ _ A B t, tLambda na' _ _ A' B' t' =>
      eqb (binder_relevance na) (binder_relevance na') &&
      upper_conversion_shortcut Σ A A' && upper_conversion_shortcut Σ B B' &&
      upper_conversion_shortcut Σ t t'
  | tApp na _ _ A B f u, tApp na' _ _ A' B' f' u' =>
      eqb (binder_relevance na) (binder_relevance na') &&
      upper_conversion_shortcut Σ A A' && upper_conversion_shortcut Σ B B' &&
      upper_conversion_shortcut Σ f f' && upper_conversion_shortcut Σ u u'
  | _, _ => false
  end.

Theorem upper_conversion_shortcut_sound Σ t u :
  upper_conversion_shortcut Σ t u = true -> upper_conversion Σ t u.
Proof.
  induction t in u |- *; destruct u; cbn [upper_conversion_shortcut]; intro accepted;
    try discriminate.
  - apply Nat.eqb_eq in accepted. subst. apply uc_refl.
  - apply uc_sort, normal_sort_eqb_spec. assumption.
  - repeat match goal with H : (_ && _) = true |- _ =>
      apply andb_true_iff in H; destruct H end.
    apply uc_prod; [unfold eq_binder_annot; now apply eqb_eq|auto|auto].
  - repeat match goal with H : (_ && _) = true |- _ =>
      apply andb_true_iff in H; destruct H end.
    apply uc_lambda; [unfold eq_binder_annot; now apply eqb_eq|auto|auto|auto].
  - repeat match goal with H : (_ && _) = true |- _ =>
      apply andb_true_iff in H; destruct H end.
    apply uc_app; [unfold eq_binder_annot; now apply eqb_eq|auto|auto|auto|auto].
Qed.

Theorem upper_conversion_shortcut_refl {cf : checker_flags} {Σ Γ t A} :
  upper_typing Σ Γ t A -> upper_conversion_shortcut Σ t t = true.
Proof.
  intro typed. induction typed; cbn [upper_conversion_shortcut].
  - apply Nat.eqb_refl.
  - apply normal_sort_eqb_refl.
  - rw eqb_refl IHtyped1 IHtyped2. reflexivity.
  - rw eqb_refl IHtyped1 IHtyped2 IHtyped3. reflexivity.
  - rw eqb_refl IHtyped1 IHtyped2 IHtyped3 IHtyped4. reflexivity.
  - assumption.
  - assumption.
  - assumption.
Qed.

Corollary upper_conversion_shortcut_type_sound {cf : checker_flags} {Σ Γ A B s r} :
  upper_typing Σ Γ A (tSort s) -> upper_typing Σ Γ B (tSort r) ->
  upper_conversion_shortcut Σ A B = true -> upper_type_conversion (Σ := Σ) Γ A B.
Proof.
  intros left right accepted. split; [now exists s|]. split; [now exists r|].
  now apply upper_conversion_shortcut_sound.
Qed.

(** Directional structural acceptance. Product domains use conversion while
    codomains recurse cumulatively. As with the conversion shortcut, false is
    inconclusive: beta exposure and bound validation are separate operations. *)
Fixpoint upper_subtyping_shortcut (Σ : global_env_ext) (A B : term) : bool :=
  match A, B with
  | tSort s, tSort r => normal_sort_leqb Σ s r
  | tProd na _ _ D C, tProd nb _ _ D' C' =>
      eqb (binder_relevance na) (binder_relevance nb) &&
      upper_conversion_shortcut Σ D D' && upper_subtyping_shortcut Σ C C'
  | _, _ => upper_conversion_shortcut Σ A B
  end.

Theorem upper_subtyping_shortcut_sound Σ A B : upper_subtyping_shortcut Σ A B = true ->
  upper_subtype Σ A B.
Proof.
  induction A in B |- *; destruct B; cbn [upper_subtyping_shortcut]; intro accepted;
    try solve [apply upper_subtype_conversion, upper_conversion_shortcut_sound; exact accepted].
  - apply upper_subtype_sort, normal_sort_leqb_spec. exact accepted.
  - repeat match goal with H : (_ && _) = true |- _ =>
      apply andb_true_iff in H; destruct H end.
    apply upper_subtype_prod; [unfold eq_binder_annot; now apply eqb_eq|
      apply upper_conversion_shortcut_sound; assumption|auto].
Qed.

Theorem upper_conversion_shortcut_subtyping Σ A B :
  upper_conversion_shortcut Σ A B = true -> upper_subtyping_shortcut Σ A B = true.
Proof.
  induction A in B |- *; destruct B; cbn [upper_subtyping_shortcut]; intro accepted;
    try exact accepted.
  - apply normal_sort_eqb_leqb. exact accepted.
  - cbn [upper_conversion_shortcut] in accepted.
    repeat match goal with H : (_ && _) = true |- _ =>
      apply andb_true_iff in H; destruct H end.
    apply andb_true_iff. split; [apply andb_true_iff; auto|auto].
Qed.

Corollary upper_subtyping_shortcut_refl {cf : checker_flags} {Σ Γ A T} :
  upper_typing Σ Γ A T -> upper_subtyping_shortcut Σ A A = true.
Proof. intro typed. apply upper_conversion_shortcut_subtyping. exact (upper_conversion_shortcut_refl typed). Qed.

Corollary upper_subtyping_shortcut_typing {cf : checker_flags} {Σ Γ t A B s} :
  upper_typing Σ Γ t A -> upper_typing Σ Γ B (tSort s) ->
  upper_subtyping_shortcut Σ A B = true -> upper_typing Σ Γ t B.
Proof. intros typed sorted accepted. eapply ut_subsume; [exact typed|exact sorted|].
  now apply upper_subtyping_shortcut_sound.
Qed.
