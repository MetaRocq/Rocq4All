(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICRecordEta
  PCUICAlgoConvHybridRecord PCUICAlgoConvHybridReduction
  PCUICAlgoConvHybridCase PCUICNormal PCUICNormalSound.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** These examples check the proved fragments without [HybridHeadSound],
    [DeepTypeComparisonSound], or the record-telescope hypotheses. As in the
    operational examples, source typings and finite normalizations are inputs. *)
Section SoundnessExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

(** The source types may reduce, and the universe expressions need only be
    equal under the environment's constraints. *)
Example deep_universe_comparison_is_sound A B s u v :
  deep_type Σ Γ A (nfSort (sType u)) s ->
  deep_type Σ Γ B (nfSort (sType v)) s -> eq_sort Σ (sType u) (sType v) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB he.
  eapply deep_type_atomic_comparison_sound;
    [exact hA|exact hB|reflexivity|reflexivity|].
  cbn [normal_form_eqb]. now apply normal_sort_eqb_spec.
Qed.

(** Eta still compares applications to a fresh variable. Here those bodies
    normalize to that variable, at a potentially dependent codomain; no
    syntactic-lambda restriction or equality of chosen sorting levels is used. *)
Example eta_from_deep_variable_bodies na f g A B nB mB s s' :
  lift_typing typing Σ Γ (j_vass na A) ->
  typing Σ Γ f (tProd na A B) -> typing Σ Γ g (tProd na A B) ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) (nfRel 0) B nB s ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 g) (tRel 0)) (nfRel 0) B mB s' ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na A B).
Proof.
  intros hj hf hg hfn hgn. eapply cumul_η_fun; [exact hj|exact hf|exact hg|].
  eapply deep_normal_atomic_comparison_sound;
    [exact hfn|exact hgn|reflexivity|reflexivity|reflexivity].
Qed.

(** Erasure justifies comparison of a beta-redex proof without using the
    outstanding beta-conversion lemma or evaluating that proof. *)
Example erased_beta_proof_comparison_is_sound na A b a u P nP :
  typing Σ Γ (tApp (tLambda na A b) a) P -> typing Σ Γ u P ->
  deep_type Σ Γ P nP sProp ->
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) u P.
Proof.
  intros ht hu hP. eapply deep_normal_proof_comparison_sound.
  - exact (dn_normal_irrel Σ Γ _ P nP ht hP).
  - exact (dn_normal_irrel Σ Γ _ P nP hu hP).
Qed.

(** Both the operational step and its declarative justification on a proof
    variable, with no general deep-comparison premise. *)
Example irrelevant_case_variable_guard_is_sound ci p brs
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) ps k
    (hcase : irrelevant_case_spec_data d ps)
    (hl : deep_type Σ (ic_context d) (ic_left d) (nfRel k) d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) (nfRel k) d.(ic_sort)) :
  PCUICNormal.whred1 Σ Γ (tCase ci p (tRel 0) brs) (ic_reduct d) *
  cumulSpec0 typing Σ Γ Conv (tCase ci p (tRel 0) brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) (tRel 0)).
Proof.
  split; [exact (irrelevant_case_equal d hl hr)|].
  eapply hybrid_iota_irrel_atomic_spec with (wfΣ := wfΣ);
    [exact hcase|exact hl|exact hr|reflexivity|reflexivity|].
  apply normal_form_eqb_refl.
Qed.

(** The record proof's new congruence walk really crosses a let entry.
    The old generic [conv_spine] has no constructor for this case. *)
Example application_congruence_through_let na v V T s nb A B f g a a' :
  lift_typing typing Σ Γ (j_vdef na v V) ->
  typing Σ (Γ ,, vdef na v V) T (tSort s) ->
  T {0 := v} = tProd nb A B ->
  typing Σ Γ f (tLetIn na v V T) -> typing Σ Γ a A ->
  cumulSpec0 typing Σ Γ Conv f g (tLetIn na v V T) ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (tApp f a) (tApp g a') (B {0 := a}).
Proof.
  intros hj hT eT hf ha hfg haa'.
  change (cumulSpec0 typing Σ Γ Conv (mkApps f [a]) (mkApps g [a']) (B {0 := a})).
  eapply cumulSpec_mkApps_telescope with (typs := [A]); [|exact hf| | |exact hfg].
  - eapply pt_letin; [exact hj|exact hT|]. rewrite eT. apply pt_prod, pt_nil.
  - constructor; [intro; exact ha|constructor].
  - constructor; [exact haa'|constructor].
Qed.
End SoundnessExamples.
