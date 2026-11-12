(* Distributed under the terms of the MIT license. *)
(** * Consequences of the commutation of a lift with a cumulative inductive type

    The rule [conv_up_Ind] (TO_REVIEW note 118) is the only rule that relates
    two instances of a block with a variance.  This file derives from it the
    two conversions between nodes with no lift at the root that the comparison
    of types needs (TO_REVIEW notes 118.2 and 121):

    - two nodes whose sorts agree, one carrying the arguments of the other
      under lifts, are convertible ([conv_Ind_irr_sort]);
    - two nodes that are both images of a common lower node are convertible
      ([conv_Ind_irr_common]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.

Set Default Goal Selector "!".

Section IndCommutation.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** No lift at the root: the sorts of the two nodes agree. *)
  Lemma conv_Ind_irr_sort Γ i u u' args args' mdecl idecl v :
    wf_local Σ Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    All2 up_shape args args' ->
    wf_sort Σ (idecl.(ind_sort)@[u']) ->
    eq_sort Σ (idecl.(ind_sort)@[u]) (idecl.(ind_sort)@[u']) ->
    convSpec0 typing Σ Γ (tInd i u args) (tInd i u' args') (tSort (idecl.(ind_sort)@[u'])).
  Proof.
    intros wfΓ hd hv hu hu' hc ha ha' hsh hws he.
    assert (hty : Σ ;;; Γ |- tInd i u args : tSort (idecl.(ind_sort)@[u]))
      by (eapply type_Ind; tea).
    eapply conv_Trans; [exact (typing_closed_context hty)| |].
    - apply conv_Sym. exact (conv_up_refl _ _ _ _ _ _ hty hws he).
    - eapply conv_up_Ind; tea.
      + now apply eq_leq_sort.
      + reflexivity.
  Qed.

  (** Two images of one lower node. *)
  Lemma conv_Ind_irr_common Γ i u0 u u' args0 args args' mdecl idecl v s' :
    wf_local Σ Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u0 ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u0 u ->
    cmp_universe_instance_variance (eq_universe Σ) v u0 u' ->
    ctx_inst (typing Σ) Γ args0 (List.rev (ind_telescope mdecl idecl u0)) ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    All2 up_shape args0 args ->
    All2 up_shape args0 args' ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u0]) s' ->
    eq_sort Σ (idecl.(ind_sort)@[u]) s' ->
    eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
    convSpec0 typing Σ Γ (tInd i u args) (tInd i u' args') (tSort s').
  Proof.
    intros wfΓ hd hv hu0 hu hu' hc hc' ha0 ha ha' hsh hsh' hws hle he he'.
    assert (hty : Σ ;;; Γ |- tInd i u0 args0 : tSort (idecl.(ind_sort)@[u0]))
      by (eapply type_Ind; tea).
    eapply conv_Trans; [exact (typing_closed_context hty)| |].
    - apply conv_Sym.
      exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hu0 hu hc ha0 ha hsh hws hle he).
    - exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hu0 hu' hc' ha0 ha' hsh' hws hle he').
  Qed.
End IndCommutation.
