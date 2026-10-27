(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICUpperBoundTyping PCUICUpperBoundSubtyping PCUICUpperBoundPrincipality.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Syntax-directed inference and checking for the supported fragment.
    Checking takes an already sorted expected type. All recursive term checks
    occur on immediate subterms; subtyping is still a declarative premise,
    not an executable or assumed-total conversion oracle. *)
Inductive upper_infers {cf : checker_flags} (Σ : global_env_ext) : context -> term -> term -> Prop :=
| ui_rel Γ i A : upper_lookup Γ i A -> upper_infers Σ Γ (tRel i) A
| ui_sort Γ s : wf_sort Σ s -> upper_infers Σ Γ (tSort s) (tSort (Sort.super s))
| ui_prod Γ na sa sb A B :
    wf_sort Σ sa -> wf_sort Σ sb -> isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_checks Σ Γ A (tSort sa) -> upper_checks Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_infers Σ Γ (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb))
| ui_lambda Γ na sa sb A B t :
    wf_sort Σ sa -> wf_sort Σ sb -> isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_checks Σ Γ A (tSort sa) -> upper_checks Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_checks Σ (Γ ,, vass na sa A) t B ->
    upper_infers Σ Γ (tLambda na sa sb A B t) (tProd na sa sb A B)
| ui_app Γ na sa sb A B f u :
    wf_sort Σ sa -> wf_sort Σ sb -> isSortRelOpt sa (Some (binder_relevance na)) ->
    upper_checks Σ Γ A (tSort sa) -> upper_checks Σ (Γ ,, vass na sa A) B (tSort sb) ->
    upper_checks Σ Γ f (tProd na sa sb A B) -> upper_checks Σ Γ u A ->
    upper_infers Σ Γ (tApp na sa sb A B f u) (subst10 u B)
with upper_checks {cf : checker_flags} (Σ : global_env_ext) : context -> term -> term -> Prop :=
| ui_check Γ t P A : upper_infers Σ Γ t P -> upper_subtype Σ P A -> upper_checks Σ Γ t A.
Scheme upper_infers_mut := Induction for upper_infers Sort Prop
with upper_checks_mut := Induction for upper_checks Sort Prop.
Combined Scheme upper_bidirectional_ind from upper_infers_mut, upper_checks_mut.

Section Correctness.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma upper_bidirectional_sound :
  (forall Γ t A, upper_infers Σ Γ t A -> upper_typing Σ Γ t A) /\
  (forall Γ t A, upper_checks Σ Γ t A -> forall s, upper_typing Σ Γ A (tSort s) -> upper_typing Σ Γ t A).
Proof.
  apply upper_bidirectional_ind.
  - intros. apply ut_rel. assumption.
  - intros. apply ut_sort. assumption.
  - intros Γ na sa sb A B wsa wsb rel ca IA cb IB.
    apply ut_prod; [exact rel|apply (IA (Sort.super sa)), ut_sort; exact wsa|apply (IB (Sort.super sb)), ut_sort; exact wsb].
  - intros Γ na sa sb A B t wsa wsb rel ca IA cb IB ct IT.
    pose proof (IA _ (ut_sort Σ Γ sa wsa)) as dom.
    pose proof (IB _ (ut_sort Σ (Γ ,, vass na sa A) sb wsb)) as cod.
    apply ut_lambda; [exact rel|exact dom|exact cod|exact (IT _ cod)].
  - intros Γ na sa sb A B f u wsa wsb rel ca IA cb IB cf0 IF cu IU.
    pose proof (IA _ (ut_sort Σ Γ sa wsa)) as dom.
    pose proof (IB _ (ut_sort Σ (Γ ,, vass na sa A) sb wsb)) as cod.
    eapply ut_app; [exact rel|exact dom|exact cod| |exact (IU _ dom)].
    apply (IF (Sort.sort_of_product sa sb)). apply ut_prod; assumption.
  - intros Γ t P A inferred typed sub s sorted. eapply ut_subsume; eassumption.
Qed.
Theorem upper_infers_sound {Γ t A} : upper_infers Σ Γ t A -> upper_typing Σ Γ t A.
Proof. apply upper_bidirectional_sound. Qed.
Theorem upper_checks_sound {Γ t A s} : upper_checks Σ Γ t A -> upper_typing Σ Γ A (tSort s) -> upper_typing Σ Γ t A.
Proof. intros checked sorted. exact (proj2 upper_bidirectional_sound _ _ _ checked _ sorted). Qed.

Lemma upper_sorted_bound_wf {Γ A s} : upper_wf_context Σ Γ -> upper_typing Σ Γ A (tSort s) -> wf_sort Σ s.
Proof.
  intros valid sorted. destruct (upper_typing_validity sorted valid) as [r validSort].
  exact (upper_sort_source_wf validSort).
Qed.

Theorem upper_bidirectional_complete {Γ t A} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> exists P, upper_infers Σ Γ t P /\ upper_subtype Σ P A.
Proof.
  intro typed. induction typed; intro valid.
  - exists A. split; [constructor; assumption|apply upper_subtype_refl].
  - eexists. split; [constructor; assumption|apply upper_subtype_refl].
  - assert (ext : upper_wf_context Σ (Γ ,, vass na sa A)) by (constructor; assumption).
    destruct (IHtyped1 valid) as [P [ip sp]]. destruct (IHtyped2 ext) as [Q [iq sq]].
    eexists. split; [eapply ui_prod; [exact (upper_sorted_bound_wf valid typed1)|exact (upper_sorted_bound_wf ext typed2)|exact H|econstructor; eassumption|econstructor; eassumption]|apply upper_subtype_refl].
  - assert (ext : upper_wf_context Σ (Γ ,, vass na sa A)) by (constructor; assumption).
    destruct (IHtyped1 valid) as [P [ip sp]]. destruct (IHtyped2 ext) as [Q [iq sq]].
    destruct (IHtyped3 ext) as [R [ir sr]].
    eexists. split; [eapply ui_lambda; [exact (upper_sorted_bound_wf valid typed1)|exact (upper_sorted_bound_wf ext typed2)|exact H|econstructor; eassumption|econstructor; eassumption|econstructor; eassumption]|apply upper_subtype_refl].
  - assert (ext : upper_wf_context Σ (Γ ,, vass na sa A)) by (constructor; assumption).
    destruct (IHtyped1 valid) as [P [ip sp]]. destruct (IHtyped2 ext) as [Q [iq sq]].
    destruct (IHtyped3 valid) as [R [ir sr]]. destruct (IHtyped4 valid) as [Parg [iarg sarg]].
    eexists. split; [eapply ui_app; [exact (upper_sorted_bound_wf valid typed1)|exact (upper_sorted_bound_wf ext typed2)|exact H|econstructor; eassumption|econstructor; eassumption|econstructor; eassumption|econstructor; eassumption]|apply upper_subtype_refl].
  - destruct (IHtyped valid) as [P [ip sp]]. exists P. split; [exact ip|].
    eapply upper_subtype_trans; [exact sp|apply upper_subtype_sort; assumption].
  - destruct (IHtyped1 valid) as [P [ip sp]]. exists P. split; [exact ip|].
    eapply upper_subtype_trans; [exact sp|apply upper_subtype_conversion; assumption].
  - destruct (IHtyped1 valid) as [P [ip sp]]. exists P. split; [exact ip|].
    eapply upper_subtype_trans; eassumption.
Qed.

Theorem upper_checks_complete {Γ t A} : upper_typing Σ Γ t A -> upper_wf_context Σ Γ -> upper_checks Σ Γ t A.
Proof. intros typed valid. destruct (upper_bidirectional_complete typed valid) as [P [inferred sub]]. econstructor; eassumption. Qed.
Theorem upper_checks_iff {Γ t A s} : upper_wf_context Σ Γ -> upper_typing Σ Γ A (tSort s) ->
  (upper_checks Σ Γ t A <-> upper_typing Σ Γ t A).
Proof. intros valid sorted. split; [intro checked; eapply upper_checks_sound; eassumption|intro typed; apply upper_checks_complete; assumption]. Qed.

Lemma upper_infers_read {Γ t P} : upper_infers Σ Γ t P -> upper_read_type Γ t = Some P.
Proof. intro inferred. inversion inferred; subst; try reflexivity. apply upper_lookup_read. assumption. Qed.
Theorem upper_infers_unique {Γ t P Q} : upper_infers Σ Γ t P -> upper_infers Σ Γ t Q -> P = Q.
Proof. intros left right. pose proof (upper_infers_read left). pose proof (upper_infers_read right). congruence. Qed.
Theorem upper_infers_principal {Γ t P A} : upper_infers Σ Γ t P -> upper_typing Σ Γ t A -> upper_subtype Σ P A.
Proof. intros inferred typed. exact (proj2 (upper_read_principal typed (upper_infers_read inferred))). Qed.
Theorem upper_infers_of_typing {Γ t A P} : upper_typing Σ Γ t A -> upper_wf_context Σ Γ ->
  upper_read_type Γ t = Some P -> upper_infers Σ Γ t P.
Proof.
  intros typed valid read. destruct (upper_bidirectional_complete typed valid) as [Q [inferred sub]].
  pose proof (upper_infers_read inferred). assert (Q = P) by congruence. subst. exact inferred.
Qed.
Theorem upper_infers_iff {Γ t P} : upper_wf_context Σ Γ ->
  (upper_infers Σ Γ t P <-> upper_typing Σ Γ t P /\ upper_read_type Γ t = Some P).
Proof.
  intro valid. split.
  - intro inferred. split; [apply upper_infers_sound|apply upper_infers_read]; assumption.
  - intros [typed read]. eapply upper_infers_of_typing; eassumption.
Qed.
End Correctness.
