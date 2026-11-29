(* Distributed under the terms of the MIT license. *)
(** Success and typing preservation for an environment-dependent translation.
    This contract does not assert that arbitrary choices of operations satisfy it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICGuard PCUICTyping PCUICCumulativitySpec PCUICEquality.
From MetaRocq.PElim Require PElimTyping PElimEliminators.
From MetaRocq.PElim.Syntax Require PElimClosed.
From MetaRocq.PElim Require PElimEnvironmentTyping PElimCumulativitySpec.
From MetaRocq.Recursion.Translation Require PElimToPCUIC.

Section Specification.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Translate each well-formed environment once, then preserve every typing
    judgment over it. Successful computations are part of the conclusion;
    preservation cannot hold merely because translation always fails. *)
Record PElimToPCUICSpecification := {
  translation_preserves_typing :
    forall (Σ : PElimAst.PElimEnvironment.global_env_ext),
    PElimTyping.wf_ext pelim_positivity scheme Σ ->
    ∑ ΣP,
      (* Environment translation succeeds and preserves global formation. *)
      (PElimToPCUIC.translate_environment translate_eliminator Σ = Some ΣP) ×
      PCUICTyping.wf_ext ΣP ×
      (* The same target environment serves all local typing judgments. *)
      (forall (Γ : PElimAst.PElimEnvironment.context) (t A : PElimAst.term),
        PElimTyping.typing scheme Σ Γ t A ->
        ∑ ΓP tP AP,
          (PElimToPCUIC.translate_context translate_eliminator ΣP Γ = Some ΓP) ×
          (PElimToPCUIC.translate_term translate_eliminator ΣP t = Some tP) ×
          (PElimToPCUIC.translate_term translate_eliminator ΣP A = Some AP) ×
          PCUICTyping.typing ΣP ΓP tP AP)
}.

(** Environments correspond declaration by declaration at the target view used
    for translating local judgments. Prefix-to-full-view transport is proved
    separately from this relation; well-formedness is supplied by its users. *)
Record translation_environment_agreement
    (Σ : PElimAst.PElimEnvironment.global_env_ext)
    (ΣP : PCUICAst.PCUICEnvironment.global_env_ext) := {
  translation_global_universes :
    Σ.1.(PElimAst.PElimEnvironment.universes) =
    ΣP.1.(PCUICAst.PCUICEnvironment.universes);
  translation_retroknowledge :
    Σ.1.(PElimAst.PElimEnvironment.retroknowledge) =
    ΣP.1.(PCUICAst.PCUICEnvironment.retroknowledge);
  translation_universe_extension : Σ.2 = ΣP.2;
  translation_declared : forall kn declaration,
    In (kn, declaration) Σ.1.(PElimAst.PElimEnvironment.declarations) ->
    ∑ declarationP,
      In (kn, declarationP) ΣP.1.(PCUICAst.PCUICEnvironment.declarations) ×
      (PElimToPCUIC.translate_global_decl translate_eliminator ΣP kn declaration =
        Some declarationP)
}.

(** Typed comparison is kept separate from typing reconstruction. A concrete
    implementation must relate its chosen eliminator computation to its PCUIC
    expansion; well-typed expansion alone does not imply this property. *)
Definition translation_preserves_conversion : Type :=
  forall Σ ΣP Γ ΓP t tP u uP A AP,
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement Σ ΣP ->
  PElimToPCUIC.translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PElimToPCUIC.translate_term translate_eliminator ΣP t = Some tP ->
  PElimToPCUIC.translate_term translate_eliminator ΣP u = Some uP ->
  PElimToPCUIC.translate_term translate_eliminator ΣP A = Some AP ->
  PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ t u A ->
  PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP AP.

(** Implementation-dependent boundaries for the structural preservation proof.
    Conversion preservation is a separate intermediate theorem. These fields
    do not assume preservation of arbitrary source typing judgments. *)
Record PElimToPCUICIntermediateSpecification := {
  (** Expansions refer only to global declarations, not ambient local binders. *)
  eliminator_translation_closed : forall ΣP ind u s body,
    PCUICTyping.wf_ext ΣP ->
    translate_eliminator ΣP ind u s = Some body ->
    PCUICAst.closedn 0 body = true;

  (** Successful expansions survive environment extension. Failed lookups
      may become successful, so equality of all raw callback results is omitted. *)
  eliminator_translation_weaken : forall ΣP ΣP' ind u s body,
    PCUICTyping.wf_ext ΣP -> PCUICTyping.wf_ext ΣP' ->
    PCUICAst.PCUICEnvironment.extends ΣP.1 ΣP'.1 ->
    translate_eliminator ΣP ind u s = Some body ->
    translate_eliminator ΣP' ind u s = Some body;

  (** Universe instantiation acts on the head instance and elimination sort.
      This is a syntax law, independent of typing or instance validity. *)
  eliminator_translation_universes : forall ΣP ind u s v,
    translate_eliminator ΣP ind (subst_instance_instance v u) (subst_instance_sort v s) =
      option_map (PCUICAst.subst_instance_constr v) (translate_eliminator ΣP ind u s);

  (** The new typing constructor is discharged at its explicit generated type.
      The translated type's sorting is an induction hypothesis, not a new
      correctness assumption about the source generator. *)
  eliminator_translation_typing : forall Σ ΣP Γ ΓP ind u s mib idecl T TP q,
    PElimTyping.wf_ext pelim_positivity scheme Σ ->
    PCUICTyping.wf_ext ΣP ->
    translation_environment_agreement Σ ΣP ->
    PElimToPCUIC.translate_context translate_eliminator ΣP Γ = Some ΓP ->
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ mib.(PElimAst.PElimEnvironment.ind_universes) u ->
    PElimEnvironmentTyping.PElimLookup.wf_sort Σ s ->
    forallb (fun body => is_allowed_ind_elimination body.(PElimAst.PElimEnvironment.ind_kelim) s)
      mib.(PElimAst.PElimEnvironment.ind_bodies) = true ->
    PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
    PElimToPCUIC.translate_term translate_eliminator ΣP T = Some TP ->
    PCUICTyping.typing ΣP ΓP TP (PCUICAst.tSort q) ->
    ∑ body, (translate_eliminator ΣP ind u s = Some body) ×
      PCUICTyping.typing ΣP ΓP body TP;

  (** Equivalent head instances and elimination sorts give equivalent expansions
      at the shared type supplied by the source head-comparison rule. *)
  eliminator_translation_congruent : forall ΣP ΓP ind u u' s s' body body' T,
    PCUICTyping.wf_ext ΣP ->
    translate_eliminator ΣP ind u s = Some body ->
    translate_eliminator ΣP ind u' s' = Some body' ->
    PCUICTyping.typing ΣP ΓP body T ->
    PCUICTyping.typing ΣP ΓP body' T ->
    PCUICEquality.cmp_universe_instance
      (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv) u u' ->
    compare_sort (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv s s' ->
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP body body' T;

  (** Universe lifting in an empty eliminator motive is respected by the
      selected expansion. The endpoint typings have already been translated
      by the joint induction. *)
  eliminator_translation_motive_up :
    forall Σ ΣP Γ ΓP ind u s s' mib idecl names return_type
      params indices scrutinee T tP uP TP,
    PElimTyping.wf_ext pelim_positivity scheme Σ ->
    PCUICTyping.wf_ext ΣP ->
    translation_environment_agreement Σ ΣP ->
    PElimToPCUIC.translate_context translate_eliminator ΣP Γ = Some ΓP ->
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    mib.(PElimAst.PElimEnvironment.ind_bodies) = [idecl] ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = [] ->
    PElimClosed.closedn_ctx 0 (idecl.(PElimAst.PElimEnvironment.ind_indices) ++
      mib.(PElimAst.PElimEnvironment.ind_params)) ->
    #|params| = PElimAst.PElimEnvironment.context_assumptions mib.(PElimAst.PElimEnvironment.ind_params) ->
    #|indices| = PElimAst.PElimEnvironment.context_assumptions idecl.(PElimAst.PElimEnvironment.ind_indices) ->
    #|names| = #|PElimEliminators.motive_arguments ind mib idecl u params| ->
    PElimEnvironmentTyping.PElimLookup.wf_sort Σ s' ->
    leq_sort (PElimEnvironmentTyping.PElimLookup.global_ext_constraints Σ) s s' ->
    PElimToPCUIC.translate_term translate_eliminator ΣP
      (PElimEliminators.empty_case_application ind mib idecl u s' names
        params indices (PElimAst.tUp s s' return_type) scrutinee) = Some tP ->
    PElimToPCUIC.translate_term translate_eliminator ΣP
      (PElimEliminators.empty_case_application ind mib idecl u s names
        params indices return_type scrutinee) = Some uP ->
    PElimToPCUIC.translate_term translate_eliminator ΣP T = Some TP ->
    PCUICTyping.typing ΣP ΓP tP TP ->
    PCUICTyping.typing ΣP ΓP uP TP ->
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP TP;

  (** The certificate belongs to the completed block. Arities-only formation
      is transported separately. *)
  translation_positive_inductive : forall Σ ΣP kn mib mibP,
    PElimTyping.wf_ext pelim_positivity scheme Σ ->
    PCUICTyping.wf_ext ΣP ->
    translation_environment_agreement Σ ΣP ->
    PElimToPCUIC.translate_mutual_inductive_body translate_eliminator ΣP kn mib = Some mibP ->
    @PElimEnvironmentTyping.PElimGlobalMaps.positive_inductive pelim_positivity Σ kn mib ->
    @PCUICAst.positive_inductive pcuic_positivity ΣP kn mibP;

  (** Variance transport is required for formed source declarations. Their
      formation already includes the source variance check and typed arities. *)
  translation_inductive_variance : forall Σ ΣP kn mib mibP,
    PElimEnvironmentTyping.PElimGlobalMaps.on_inductive
      (pc := pelim_positivity)
      (PElimEnvironmentTyping.PElimEnvTyping.lift_typing
        (PElimTyping.typing scheme)) Σ kn mib ->
    PCUICTyping.wf_ext ΣP ->
    PElimToPCUIC.translate_mutual_inductive_body translate_eliminator ΣP kn mib = Some mibP ->
    PCUICAst.pcuic_inductive_variance_ok kn mibP = true
}.

End Specification.
