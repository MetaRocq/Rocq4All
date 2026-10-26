(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Local Lemma conversion_inst_beta B u σ :
  (subst10 u B).[σ] = subst10 u.[σ] B.[⇑ σ].
Proof.
  unfold subst10. sigma. apply inst_ext. intros [|i]; [reflexivity|].
  change (σ i = (σ i).[↑].[u.[σ] ⋅ ids]). sigma. reflexivity.
Qed.

(** Beta conversion for the upper-bound fragment. Recorded universe bounds
    may differ: they are validated by typing, not compared as exact levels.
    Sort nodes themselves still use universe equality, never cumulativity.
    This is a declarative relation, not a conversion decision procedure. *)
Inductive upper_conversion (Σ : global_env_ext) : term -> term -> Prop :=
| uc_refl t : upper_conversion Σ t t
| uc_sym t u : upper_conversion Σ t u -> upper_conversion Σ u t
| uc_trans t u v : upper_conversion Σ t u -> upper_conversion Σ u v -> upper_conversion Σ t v
| uc_sort s r : eq_sort Σ s r -> upper_conversion Σ (tSort s) (tSort r)
| uc_prod na na' sa sb sa' sb' A B A' B' :
    eq_binder_annot na na' -> upper_conversion Σ A A' -> upper_conversion Σ B B' ->
    upper_conversion Σ (tProd na sa sb A B) (tProd na' sa' sb' A' B')
| uc_lambda na na' sa sb sa' sb' A B t A' B' t' :
    eq_binder_annot na na' -> upper_conversion Σ A A' -> upper_conversion Σ B B' ->
    upper_conversion Σ t t' ->
    upper_conversion Σ (tLambda na sa sb A B t) (tLambda na' sa' sb' A' B' t')
| uc_app na na' sa sb sa' sb' A B f u A' B' f' u' :
    eq_binder_annot na na' -> upper_conversion Σ A A' -> upper_conversion Σ B B' ->
    upper_conversion Σ f f' -> upper_conversion Σ u u' ->
    upper_conversion Σ (tApp na sa sb A B f u) (tApp na' sa' sb' A' B' f' u')
| uc_beta na sa sb A B na' sa' sb' A' B' t u :
    upper_conversion Σ (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) u) (subst10 u t).

Section Conversion.
Context {Σ : global_env_ext}.

Theorem upper_conversion_substitution {t u} : upper_conversion Σ t u ->
  forall σ, upper_conversion Σ t.[σ] u.[σ].
Proof.
  intro equal. induction equal; intro σ; cbn [inst]; try rw up_Up.
  - constructor.
  - apply uc_sym, IHequal.
  - eapply uc_trans; [apply IHequal1|apply IHequal2].
  - apply uc_sort. assumption.
  - apply uc_prod; [assumption|apply IHequal1|apply IHequal2].
  - apply uc_lambda; [assumption|apply IHequal1|apply IHequal2|apply IHequal3].
  - apply uc_app; [assumption|apply IHequal1|apply IHequal2|apply IHequal3|apply IHequal4].
  - rw conversion_inst_beta. apply uc_beta.
Qed.

Definition upper_pointwise_conversion (σ τ : substitutionT) := forall i, upper_conversion Σ (σ i) (τ i).

Lemma upper_pointwise_up {σ τ} : upper_pointwise_conversion σ τ ->
  upper_pointwise_conversion (⇑ σ) (⇑ τ).
Proof.
  intros equal [|i]; [constructor|].
  exact (upper_conversion_substitution (equal i) shift).
Qed.

Lemma upper_pointwise_single {u v} : upper_conversion Σ u v ->
  upper_pointwise_conversion (u ⋅ ids) (v ⋅ ids).
Proof. intros equal [|i]; [exact equal|constructor]. Qed.
End Conversion.
