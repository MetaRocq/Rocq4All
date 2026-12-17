(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec TypedNames NestedDirectConsistency.

Set Default Goal Selector "!".

(** * The registration check [cont_okbA] follows from typing (item E3 of R311)

    [cont_okbA alt xo decls] asks, at every declaration [kn], that the
    containers registered by the declarations after it are fresh for [kn]
    ([ce_freshb]): their name is not [kn] and the domains of their family
    parameter pass [wfm] for the names other than [kn].  In a well-formed
    environment the name is fresh, and the domains come from the typed
    parameters of a block declared before [kn], so they only mention names
    declared before [kn] ([TypedNames.typed_names_ok]).  What typing does
    not give is the syntactic class of [wfm]; a registered entry has it,
    for its own name, from [reg_okb] or from the alternative ([alt_wfm];
    [valtC] checks it). *)

Module ContFreshTyped (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import D.
Import L.

Include D.Fresh.

Section Typed.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker}.

(** The direct check reads the shape verdict, independently of freshness. *)
Corollary direct_okb_wf (Σ : global_env) :
  wf Σ -> direct_okb Σ = nested_env_okcb Σ.(universes).2 Σ.(declarations).
Proof. intros _. exact (direct_okb_spec Σ). Qed.

Corollary direct_okb_of_shape (Σ : global_env) :
  wf Σ -> nested_env_okcb Σ.(universes).2 Σ.(declarations) = true -> direct_okb Σ = true.
Proof. intros wfΣ h. rw (direct_okb_wf Σ wfΣ). exact h. Qed.

End Typed.

(** The consistency statements of [NestedDirectConsistency.v] with the shape
    half of the direct check only: the registration half follows from
    [wf_ext]. *)
Theorem direct_consistency_shape {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> nested_env_okcb Σ.1.(universes).2 Σ.1.(declarations) = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwfe haf hok.
  exact (direct_consistency_gen Σ na s t hretro hwfe haf (direct_okb_of_shape Σ.1 hwfe.1 hok)).
Qed.

Theorem direct_empty_inductive_shape {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> nested_env_okcb Σ.1.(universes).2 Σ.1.(declarations) = true ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwfe haf hok.
  exact (direct_empty_inductive Σ ind u args t mdecl idecl hretro hwfe haf (direct_okb_of_shape Σ.1 hwfe.1 hok)).
Qed.

End ContFreshTyped.
