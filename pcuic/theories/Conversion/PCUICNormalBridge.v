(* Distributed under the terms of the MIT license. *)
(** * The active and legacy weak-head presentations

    This optional diagnostic bridge is not used by the active correctness
    proofs. The relations differ in their relevance guards and in the
    treatment of irrelevant matches and recursive arguments.

    Active case selection reads [ind_relevance] from [ci_ind]; recursive
    argument selection reads the inductive in the fixpoint's declared
    telescope. The legacy relevant iota rule instead carries semantic
    relevance. The raw active rule has no typed parameter/index spine from
    which to reconstruct that certificate, so its legacy embedding is an
    explicit additional premise below. The active soundness proof does have
    the spine, from [type_Case], and proves the bridge in
    PCUICNormalCaseRelevance without any such premise.

    Four further embeddings remain explicit: successful deep-test iota at
    an arbitrary proof scrutinee, neutral fixpoints with irrelevant recursive
    declarations, failed deep-test matches, and empty irrelevant matches.
    The legacy relation requires constructor or neutral scrutinees in cases
    where the active relation need not inspect the proof at all.

    Consequently neither an embedding of the normalization assumptions nor
    equivalence of the two notions of weak-head normal form is claimed.
    [DeepNormalizationIn] supplies active typed normalization certificates;
    the legacy accessibility assumption concerns a different relation.
    Nothing is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICNormalLegacy PCUICNormal.

Set Default Goal Selector "!".

(** The legacy reading of a judgment of the new presentation, on the weak head
    fragment, and the unit type elsewhere: the motive [normalization_boundary]
    of Conversion/PCUICNormal.v already uses. *)
Definition legacy_of {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => PCUICNormalLegacy.whred1 Σ Γ t u
  | nj_whne Γ t => PCUICNormalLegacy.whne Σ Γ t
  | nj_whnf Γ t => PCUICNormalLegacy.whnf Σ Γ t
  | _ => unit
  end.

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The five embeddings not supplied by matching constructors. *)

Definition legacy_iota_rel : Type :=
  forall Γ ci k u args p brs br indices,
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) k u) args)
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    PCUICNormalLegacy.whred1 Σ Γ
      (tCase ci p (mkApps (tConstruct ci.(ci_ind) k u) args) brs)
      (iota_red ci.(ci_npar) p args br).


Definition legacy_iota_irrel : Type :=
  forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = true ->
    PCUICNormalLegacy.whred1 Σ Γ (tCase ci p c brs) (ic_reduct d).

Definition legacy_whne_fix_irrel : Type :=
  forall Γ mfix idx args narg fn a,
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    PCUICNormalLegacy.whne Σ Γ (mkApps (tFix mfix idx) args).

Definition legacy_whne_case_irrel : Type :=
  forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = false ->
    PCUICNormalLegacy.whne Σ Γ (tCase ci p c brs).

Definition legacy_whne_case_empty : Type :=
  forall Γ ci p c mdecl idecl indices,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    PCUICNormalLegacy.whne Σ Γ (tCase ci p c []).

(** ** The remaining rules embed directly

    One induction over the whole of [normal_derivation], with the motive above
    returning [unit] outside the weak head fragment, so the sixty odd rules of
    the deep layers cost one [exact tt] each. *)
Theorem normal_derivation_legacy
  (h0 : legacy_iota_rel)
  (h1 : legacy_iota_irrel) (h2 : legacy_whne_fix_irrel)
  (h3 : legacy_whne_case_irrel) (h4 : legacy_whne_case_empty) {j} :
  normal_derivation Σ j -> legacy_of Σ j.
Proof using Type.
  induction 1; cbn in *; try exact tt.
  all: try solve [econstructor; eauto].
  - eapply h0; eassumption.
  - eapply h1; eassumption.
  - eapply h2; eassumption.
  - eapply h3; eassumption.
  - eapply h4; eassumption.
Qed.

End Bridge.
