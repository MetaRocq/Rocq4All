(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICLiftSubst PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

(** The universe-promotion fragment with upper-bound annotations. Unlike the
    retired cumulative core, this judgment never asks the old exact typing
    relation to validate a substituted annotation. Context validity is a
    separate judgment, as usual for a raw typing relation. This module does
    not yet provide general conversion, inductives, or a raw checker. *)
Inductive upper_lookup : context -> nat -> term -> Prop :=
| ul_here Γ na s A : upper_lookup (Γ ,, vass na s A) 0 A.[↑]
| ul_there Γ na s B i A : upper_lookup Γ i A ->
    upper_lookup (Γ ,, vass na s B) (S i) A.[↑].

Inductive upper_typing {cf : checker_flags} (Σ : global_env_ext) :
    context -> term -> term -> Prop :=
| ut_rel Γ i A : upper_lookup Γ i A -> upper_typing Σ Γ (tRel i) A
| ut_sort Γ s : wf_sort Σ s -> upper_typing Σ Γ (tSort s) (tSort (Sort.super s))
| ut_prod Γ na sa sb A B :
    isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_typing Σ Γ A (tSort sa) ->
    upper_typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_typing Σ Γ (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb))
| ut_lambda Γ na sa sb A B t :
    isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_typing Σ Γ A (tSort sa) ->
    upper_typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_typing Σ (Γ ,, vass na sa A) t B ->
    upper_typing Σ Γ (tLambda na sa sb A B t) (tProd na sa sb A B)
| ut_app Γ na sa sb A B f u :
    isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_typing Σ Γ A (tSort sa) ->
    upper_typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_typing Σ Γ f (tProd na sa sb A B) ->
    upper_typing Σ Γ u A ->
    upper_typing Σ Γ (tApp na sa sb A B f u) (subst10 u B)
| ut_promote Γ t s s' : upper_typing Σ Γ t (tSort s) ->
    leq_sort Σ s s' -> wf_sort Σ s' -> upper_typing Σ Γ t (tSort s').

Inductive upper_wf_context {cf : checker_flags} (Σ : global_env_ext) : context -> Prop :=
| uw_nil : upper_wf_context Σ []
| uw_ass Γ na s A : upper_wf_context Σ Γ ->
    isSortRelOpt s (Some (binder_relevance na)) ->
    upper_typing Σ Γ A (tSort s) -> upper_wf_context Σ (Γ ,, vass na s A).

Definition upper_renaming Γ Δ f :=
  forall i A, upper_lookup Γ i A -> upper_lookup Δ (f i) A.[ren f].

Lemma upper_renaming_up {Γ Δ f} na s A : upper_renaming Γ Δ f ->
  upper_renaming (Γ ,, vass na s A) (Δ ,, vass na s A.[ren f]) (shiftn 1 f).
Proof.
  intros mapping i T look. inversion look; subst; rw -ren_shiftn; sigma.
  - rw -(inst_assoc A (ren f) shift).
    change (upper_lookup (Δ ,, vass na s A.[ren f]) 0 A.[ren f].[↑]). constructor.
  - rw -(inst_assoc A0 (ren f) shift).
    change (upper_lookup (Δ ,, vass na s A.[ren f]) (S (f i0)) A0.[ren f].[↑]).
    constructor. apply mapping. assumption.
Qed.

Lemma upper_inst_beta B u σ :
  (subst10 u B).[σ] = subst10 u.[σ] B.[⇑ σ].
Proof. sigma. reflexivity. Qed.

Section Structural.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma upper_typing_rename {Γ t A} : upper_typing Σ Γ t A ->
  forall Δ f, upper_renaming Γ Δ f -> upper_typing Σ Δ t.[ren f] A.[ren f].
Proof.
  intro typed. induction typed; intros Δ f0 mapping; cbn [inst]; try rw ren_shiftn.
  - apply ut_rel. exact (mapping _ _ H).
  - apply ut_sort. assumption.
  - eapply ut_prod; [eassumption|apply IHtyped1; assumption|].
    apply IHtyped2. apply upper_renaming_up. assumption.
  - eapply ut_lambda; [eassumption|apply IHtyped1; assumption| |].
    + apply IHtyped2. apply upper_renaming_up. assumption.
    + apply IHtyped3. apply upper_renaming_up. assumption.
  - rw upper_inst_beta -up_Up ren_shiftn.
    eapply ut_app; [eassumption|apply IHtyped1; assumption| | |apply IHtyped4; assumption].
    + apply IHtyped2. apply upper_renaming_up. assumption.
    + pose proof (IHtyped3 Δ f0 mapping) as fn. cbn [inst] in fn.
      rw ren_shiftn in fn. exact fn.
  - eapply ut_promote; [apply IHtyped; assumption|eassumption|assumption].
Qed.

Lemma upper_typing_weaken {Γ t A} na s B : upper_typing Σ Γ t A ->
  upper_typing Σ (Γ ,, vass na s B) t.[↑] A.[↑].
Proof.
  intro typed. apply (upper_typing_rename typed (Γ ,, vass na s B) S).
  intros i T look. constructor. exact look.
Qed.

Definition upper_substitution Γ Δ σ :=
  forall i A, upper_lookup Γ i A -> upper_typing Σ Δ (σ i) A.[σ].

Lemma upper_substitution_up {Γ Δ σ} na s A : upper_substitution Γ Δ σ ->
  upper_substitution (Γ ,, vass na s A) (Δ ,, vass na s A.[σ]) (⇑ σ).
Proof.
  intros mapping i T look. inversion look; subst; sigma.
  - rw -(inst_assoc A σ shift).
    change (upper_typing Σ (Δ ,, vass na s A.[σ]) (tRel 0) A.[σ].[↑]).
    apply ut_rel. constructor.
  - rw -(inst_assoc A0 σ shift).
    change (upper_typing Σ (Δ ,, vass na s A.[σ]) (σ i0).[↑] A0.[σ].[↑]).
    apply upper_typing_weaken. apply mapping. assumption.
Qed.

(** Arguments may use [ut_promote]; no old exact-typing premise occurs. *)
Theorem upper_typing_substitution {Γ t A} : upper_typing Σ Γ t A ->
  forall Δ σ, upper_substitution Γ Δ σ -> upper_typing Σ Δ t.[σ] A.[σ].
Proof.
  intro typed. induction typed; intros Δ σ mapping; cbn [inst]; try rw up_Up.
  - exact (mapping _ _ H).
  - apply ut_sort. assumption.
  - eapply ut_prod; [eassumption|apply IHtyped1; assumption|].
    apply IHtyped2. apply upper_substitution_up. assumption.
  - eapply ut_lambda; [eassumption|apply IHtyped1; assumption| |].
    + apply IHtyped2. apply upper_substitution_up. assumption.
    + apply IHtyped3. apply upper_substitution_up. assumption.
  - rw upper_inst_beta.
    eapply ut_app; [eassumption|apply IHtyped1; assumption| | |apply IHtyped4; assumption].
    + apply IHtyped2. apply upper_substitution_up. assumption.
    + pose proof (IHtyped3 Δ σ mapping) as fn. cbn [inst] in fn.
      rw up_Up in fn. exact fn.
  - eapply ut_promote; [apply IHtyped; assumption|eassumption|assumption].
Qed.

Lemma upper_substitution_single {Γ na s A u} : upper_typing Σ Γ u A ->
  upper_substitution (Γ ,, vass na s A) Γ (u ⋅ ids).
Proof.
  intros typed i T look. inversion look; subst; sigma.
  - exact typed.
  - apply ut_rel. assumption.
Qed.

Corollary upper_typing_substitution1 {Γ na s A t B u} :
  upper_typing Σ (Γ ,, vass na s A) t B -> upper_typing Σ Γ u A ->
  upper_typing Σ Γ (subst10 u t) (subst10 u B).
Proof.
  intros body arg. unfold subst10. sigma.
  apply (upper_typing_substitution body Γ (u ⋅ ids)).
  exact (upper_substitution_single arg).
Qed.

(** Promotion changes only a sort type, so a lambda at a product type still
    exposes its body at the declared codomain. *)
Lemma upper_lambda_product_inv {Γ na sa sb A B t na' sa' sb' A' B'} :
  upper_typing Σ Γ (tLambda na sa sb A B t) (tProd na' sa' sb' A' B') ->
  tProd na sa sb A B = tProd na' sa' sb' A' B' /\
  upper_typing Σ (Γ ,, vass na sa A) t B.
Proof. intro typed. inversion typed; subst. split; [reflexivity|assumption]. Qed.

(** Root beta preservation, including promoted result types. Application and
    lambda annotations are quantified independently; typing establishes their
    agreement. Substitution uses the new
    typing judgment for the argument, so universe promotion is allowed. *)
Theorem upper_typing_beta {Γ na sa sb A B na' sa' sb' A' B' t u T} :
  upper_typing Σ Γ
    (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) u) T ->
  upper_typing Σ Γ (subst10 u t) T.
Proof.
  intro typed.
  remember (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) u) as redex eqn:shape in typed.
  induction typed; inversion shape; subst.
  - destruct (upper_lambda_product_inv typed3) as [same body].
    inversion same; subst. eapply upper_typing_substitution1; eassumption.
  - eapply ut_promote; [apply IHtyped; reflexivity|eassumption|assumption].
Qed.

Corollary upper_sorting_substitution1 {Γ na s A B u bound} :
  upper_typing Σ (Γ ,, vass na s A) B (tSort bound) ->
  upper_typing Σ Γ u A -> upper_typing Σ Γ (subst10 u B) (tSort bound).
Proof. exact upper_typing_substitution1. Qed.

Corollary upper_context_extension_substitution {Γ na s A B u nb bound} :
  upper_wf_context Σ Γ -> upper_typing Σ Γ u A ->
  isSortRelOpt bound (Some (binder_relevance nb)) ->
  upper_typing Σ (Γ ,, vass na s A) B (tSort bound) ->
  upper_wf_context Σ (Γ ,, vass nb bound (subst10 u B)).
Proof.
  intros local arg relevance sorted. constructor; [exact local|exact relevance|].
  exact (upper_sorting_substitution1 sorted arg).
Qed.

Lemma upper_sort_source_wf {Γ s T} : upper_typing Σ Γ (tSort s) T -> wf_sort Σ s.
Proof.
  intro typed. remember (tSort s) as subject eqn:shape in typed.
  induction typed; inversion shape; subst; auto.
Qed.

Theorem upper_sort_bound {Γ s T} : upper_typing Σ Γ (tSort s) T ->
  exists s', T = tSort s' /\ leq_sort Σ (Sort.super s) s'.
Proof.
  intro typed. remember (tSort s) as subject eqn:shape in typed.
  induction typed; inversion shape; subst.
  - eexists. split; [reflexivity|apply leq_sort_refl].
  - destruct (IHtyped eq_refl) as [r [same bound]]. inversion same; subst.
    exists s'. split; [reflexivity|eapply leq_sort_trans; eassumption].
Qed.

Lemma upper_product_domain {Γ na sa sb A B T} :
  upper_typing Σ Γ (tProd na sa sb A B) T -> upper_typing Σ Γ A (tSort sa).
Proof.
  intro typed. remember (tProd na sa sb A B) as subject eqn:shape in typed.
  induction typed; inversion shape; subst; auto.
Qed.

Lemma upper_lookup_sorted {Γ i A} : upper_lookup Γ i A ->
  upper_wf_context Σ Γ -> exists s, upper_typing Σ Γ A (tSort s).
Proof.
  intro look. induction look; intro valid; inversion valid; subst.
  - exists s. exact (upper_typing_weaken na s A H5).
  - destruct (IHlook ltac:(assumption)) as [r sorted].
    exists r. exact (upper_typing_weaken na s B sorted).
Qed.

(** In particular the application case derives sorting of the substituted
    result. The failed exact-annotation core required it as a premise. *)
Theorem upper_typing_validity {Γ t A} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> exists s, upper_typing Σ Γ A (tSort s).
Proof.
  intro typed. induction typed; intro valid.
  - exact (upper_lookup_sorted H valid).
  - eexists. apply ut_sort, wf_sort_super. assumption.
  - destruct (IHtyped1 valid) as [r sortedA].
    assert (extended : upper_wf_context Σ (Γ ,, vass na sa A)).
    { constructor; assumption. }
    destruct (IHtyped2 extended) as [q sortedB].
    eexists. apply ut_sort, wf_sort_product;
      eapply upper_sort_source_wf; eassumption.
  - eexists. eapply ut_prod; eassumption.
  - exists sb. exact (upper_sorting_substitution1 typed2 typed4).
  - eexists. apply ut_sort. assumption.
Qed.
End Structural.
