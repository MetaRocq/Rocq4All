(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICUpperBoundEquality PCUICUpperBoundTyping.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Section ContextConversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** An identity substitution transports a judgment without changing its syntax.
    The lookup interface also works before context validity has been supplied. *)
Definition upper_context_mapping Γ Δ :=
  forall i A, upper_lookup Γ i A -> upper_typing Σ Δ (tRel i) A.

Lemma upper_context_mapping_typing {Γ Δ t A} : upper_context_mapping Γ Δ ->
  upper_typing Σ Γ t A -> upper_typing Σ Δ t A.
Proof.
  intros mapping typed.
  pose proof (upper_typing_substitution typed Δ ids) as transport.
  sigma in transport. apply transport.
  intros i T look. sigma. apply mapping. assumption.
Qed.

Lemma upper_context_mapping_refl Γ : upper_context_mapping Γ Γ.
Proof. intros i A look. now apply ut_rel. Qed.

Lemma upper_context_mapping_ass {Γ Δ na nb s r A B} :
  upper_context_mapping Γ Δ -> upper_typing Σ Γ A (tSort s) ->
  upper_conversion Σ A B ->
  upper_context_mapping (Γ ,, vass na s A) (Δ ,, vass nb r B).
Proof.
  intros mapping sorted equal i T look. inversion look; subst.
  - eapply ut_convert.
    + apply ut_rel. constructor.
    + exact (upper_typing_weaken nb r B (upper_context_mapping_typing mapping sorted)).
    + apply upper_conversion_substitution, uc_sym. exact equal.
  - exact (upper_typing_weaken nb r B (mapping _ _ H5)).
Qed.

(** Each endpoint is checked in its own prefix. Bounds and binder names may
    differ, while relevance and declared types agree by conversion. *)
Inductive upper_context_conversion : context -> context -> Prop :=
| ucc_nil : upper_context_conversion [] []
| ucc_ass Γ Δ na nb s r A B :
    upper_context_conversion Γ Δ ->
    isSortRelOpt s (Some (binder_relevance na)) ->
    isSortRelOpt r (Some (binder_relevance nb)) ->
    upper_typing Σ Γ A (tSort s) -> upper_typing Σ Δ B (tSort r) ->
    eq_binder_annot na nb -> upper_conversion Σ A B ->
    upper_context_conversion (Γ ,, vass na s A) (Δ ,, vass nb r B).

Lemma upper_context_conversion_valid {Γ Δ} : upper_context_conversion Γ Δ ->
  upper_wf_context Σ Γ /\ upper_wf_context Σ Δ.
Proof.
  intro equal. induction equal.
  - split; constructor.
  - destruct IHequal. split; constructor; assumption.
Qed.

Lemma upper_context_conversion_refl {Γ} : upper_wf_context Σ Γ -> upper_context_conversion Γ Γ.
Proof. intro valid. induction valid; constructor; auto using uc_refl. Qed.

Lemma upper_context_conversion_sym {Γ Δ} : upper_context_conversion Γ Δ -> upper_context_conversion Δ Γ.
Proof.
  intro equal. induction equal.
  - constructor.
  - econstructor; eauto using uc_sym. symmetry. assumption.
Qed.

Lemma upper_context_conversion_trans {Γ Δ} : upper_context_conversion Γ Δ ->
  forall Ξ, upper_context_conversion Δ Ξ -> upper_context_conversion Γ Ξ.
Proof.
  intro first. induction first; intros Ξ second; inversion second; subst.
  - constructor.
  - econstructor; try eassumption.
    + apply IHfirst. assumption.
    + unfold eq_binder_annot in *. congruence.
    + eapply uc_trans; eassumption.
Qed.

Lemma upper_context_conversion_mapping {Γ Δ} : upper_context_conversion Γ Δ -> upper_context_mapping Γ Δ.
Proof.
  intro equal. induction equal.
  - apply upper_context_mapping_refl.
  - eapply upper_context_mapping_ass; eassumption.
Qed.

Theorem upper_typing_context_conversion {Γ Δ t A} : upper_context_conversion Γ Δ ->
  upper_typing Σ Γ t A -> upper_typing Σ Δ t A.
Proof. intro equal. apply upper_context_mapping_typing, upper_context_conversion_mapping. exact equal. Qed.

Corollary upper_typing_context_iff {Γ Δ t A} : upper_context_conversion Γ Δ ->
  (upper_typing Σ Γ t A <-> upper_typing Σ Δ t A).
Proof.
  intro equal. split; apply upper_typing_context_conversion; auto using upper_context_conversion_sym.
Qed.

Corollary upper_typing_change_domain {Γ na s A B t T} :
  upper_typing Σ Γ A (tSort s) -> upper_conversion Σ A B ->
  upper_typing Σ (Γ ,, vass na s A) t T -> upper_typing Σ (Γ ,, vass na s B) t T.
Proof.
  intros sorted equal. apply upper_context_mapping_typing.
  eapply upper_context_mapping_ass; [apply upper_context_mapping_refl|exact sorted|exact equal].
Qed.
End ContextConversion.
