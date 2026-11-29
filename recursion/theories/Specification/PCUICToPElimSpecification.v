(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config EnvironmentTranslation.
From MetaRocq.PCUIC Require PCUICGuard PCUICTyping.
From MetaRocq.PElim Require PElimTyping PElimEliminators.
From MetaRocq.PElim Require PElimEnvironmentTyping.

Module PCUICToPElimDeclarationTranslation := EnvironmentTranslation
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment
  PElimAst.PElimTerm PElimAst.PElimEnvironment.

Section Specification.
Context {cf : checker_flags}.
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_environment : PCUICAst.PCUICEnvironment.global_env_ext ->
  option PElimAst.PElimEnvironment.global_env_ext).
Context (translate_term : PCUICAst.PCUICEnvironment.global_env_ext ->
  PElimAst.PElimEnvironment.global_env_ext -> PCUICAst.term -> option PElimAst.term).

(** Translate each well-formed source environment once. In that target
    environment, translating a typing judgment succeeds and preserves typing. *)
Record PCUICToPElimSpecification := {
  pcuic_to_pelim_preserves_typing :
    forall (Σ : PCUICAst.PCUICEnvironment.global_env_ext),
    PCUICTyping.wf_ext Σ ->
    ∑ ΣE,
      (* Environment translation succeeds and preserves global formation. *)
      (translate_environment Σ = Some ΣE) ×
      PElimTyping.wf_ext pelim_positivity scheme ΣE ×
      (* The context, term, and type use the same term translation. *)
      (forall (Γ : PCUICAst.PCUICEnvironment.context) (t A : PCUICAst.term),
        PCUICTyping.typing Σ Γ t A ->
        ∑ ΓE tE AE,
          (PCUICToPElimDeclarationTranslation.translate_context
            (fun _ => translate_term Σ ΣE) 0 Γ = Some ΓE) ×
          (translate_term Σ ΣE t = Some tE) ×
          (translate_term Σ ΣE A = Some AE) ×
          PElimTyping.typing scheme ΣE ΓE tE AE)
}.

End Specification.
