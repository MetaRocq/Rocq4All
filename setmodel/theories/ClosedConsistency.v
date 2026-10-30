(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec CheckerConsistencySpec.
From MetaRocq.SetModel Require Consistency CheckerConsistency ZFTreeModel.

(** * Closed consistency theorems

    The theorems of [ConsistencySpec.v] and [CheckerConsistencySpec.v] at the
    model of canonical Aczel trees ([ZFTreeModel.v]), so [SetTheory.IZFU] is
    only an internal interface.  Axioms, all true in ZF with ω+n
    inaccessibles ([λ_0 < λ_1 < … < κ], then Rocq's own universes), and in
    ZFC for [_ac] (see [setmodel/README.md]):
    - [δ], [desc1] ([ZFTrees.v]), [δc], [descc1], [descc_inj]
      ([ZFTower.v]): choice-free tree description (canonical representatives);
    - [tower], [code_below], [lift], [El_lift] ([ZFTower.v]): the inaccessibles;
    - [propositional_extensionality], [functional_extensionality_dep],
      [constructive_definite_description];
    - [_em]: and [classic]; [_ac]: and [constructive_indefinite_description];
    - MetaRocq's primitive integers, floats and strings. *)

Module M := ZFTreeModel.TreeModel.
Module ME := ZFTreeModel.TreeModelEM.
Module MA := ZFTreeModel.TreeModelAC.

Module C := Consistency.Consistency M.
Module K := CheckerConsistency.CheckerConsistency M.
Module CX := Consistency.ConsistencyAxioms M.
Module KX := CheckerConsistency.CheckerConsistencyAxioms M.
Module CE := Consistency.ConsistencyEM ME.
Module KE := CheckerConsistency.CheckerConsistencyEM ME.
Module CA := Consistency.ConsistencyAC MA.
Module KA := CheckerConsistency.CheckerConsistencyAC MA.

(** ** Without axioms: no proof of [forall P : SProp, P] or [forall P : Prop, P],
    no closed inhabitant of an empty inductive type, and in a well-formed
    environment no such constant. *)

Theorem sprop_consistency : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
  @typing sprop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
  False.
Proof. exact @C.sprop_consistency. Qed.

Theorem prop_consistency : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
  @typing prop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
  False.
Proof. exact @C.prop_consistency. Qed.

Theorem empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof. exact @C.empty_inductive. Qed.

Theorem wf_env_no_forall_P_P : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> axiom_free Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof. exact @K.wf_env_no_forall_P_P. Qed.

Theorem wf_env_no_empty_constant : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> axiom_free Σ ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof. exact @K.wf_env_no_empty_constant. Qed.

(** ** With the axioms of [safe_axioms]. *)

Theorem sprop_consistency_axioms : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
  @typing sprop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
  False.
Proof. exact @CX.sprop_consistency. Qed.

Theorem prop_consistency_axioms : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
  @typing prop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
  False.
Proof. exact @CX.prop_consistency. Qed.

Theorem empty_inductive_axioms : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof. exact @CX.empty_inductive. Qed.

Theorem wf_env_no_forall_P_P_axioms : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof. exact @KX.wf_env_no_forall_P_P. Qed.

Theorem wf_env_no_empty_constant_axioms : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> safe_axioms Σ ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof. exact @KX.wf_env_no_empty_constant. Qed.

(** ** With excluded middle ([classical_safe_axioms]). *)

Theorem sprop_consistency_em : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
  @typing sprop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
  False.
Proof. exact @CE.sprop_consistency. Qed.

Theorem prop_consistency_em : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
  @typing prop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
  False.
Proof. exact @CE.prop_consistency. Qed.

Theorem empty_inductive_em : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof. exact @CE.empty_inductive. Qed.

Theorem wf_env_no_forall_P_P_em : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof. exact @KE.wf_env_no_forall_P_P. Qed.

Theorem wf_env_no_empty_constant_em : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> classical_safe_axioms Σ ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof. exact @KE.wf_env_no_empty_constant. Qed.

(** ** With excluded middle and choice ([choice_safe_axioms]). *)

Theorem sprop_consistency_ac : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
  @typing sprop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
  False.
Proof. exact @CA.sprop_consistency. Qed.

Theorem prop_consistency_ac : forall (Σ : global_env_ext) na t,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
  @typing prop_checker_flags structural_guard_checker Σ []
    t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
  False.
Proof. exact @CA.prop_consistency. Qed.

Theorem empty_inductive_ac : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof. exact @CA.empty_inductive. Qed.

Theorem wf_env_no_forall_P_P_ac : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof. exact @KA.wf_env_no_forall_P_P. Qed.

Theorem wf_env_no_empty_constant_ac : forall {cf : checker_flags} (Σ : global_env),
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ -> choice_safe_axioms Σ ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof. exact @KA.wf_env_no_empty_constant. Qed.

(** Audit: the other theorems of each variant have the same assumptions. *)
Print Assumptions sprop_consistency.
Print Assumptions wf_env_no_forall_P_P.
Print Assumptions sprop_consistency_axioms.
Print Assumptions wf_env_no_forall_P_P_axioms.
Print Assumptions sprop_consistency_em.
Print Assumptions wf_env_no_forall_P_P_em.
Print Assumptions sprop_consistency_ac.
Print Assumptions wf_env_no_forall_P_P_ac.
