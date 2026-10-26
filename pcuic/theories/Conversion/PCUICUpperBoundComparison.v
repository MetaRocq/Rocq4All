(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNormalForms
  PCUICUpperBoundTyping PCUICUpperBoundConversion.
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
Qed.

Corollary upper_conversion_shortcut_type_sound {cf : checker_flags} {Σ Γ A B s r} :
  upper_typing Σ Γ A (tSort s) -> upper_typing Σ Γ B (tSort r) ->
  upper_conversion_shortcut Σ A B = true -> upper_type_conversion (Σ := Σ) Γ A B.
Proof.
  intros left right accepted. split; [now exists s|]. split; [now exists r|].
  now apply upper_conversion_shortcut_sound.
Qed.
