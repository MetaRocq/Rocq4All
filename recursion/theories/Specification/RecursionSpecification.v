(* Distributed under the terms of the MIT license. *)
(** The guard, positivity policies, and typing-preserving translations for
    one choice of PCUIC recursion rules. *)
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuardSpecification.
From MetaRocq.PElim Require PElimEnvironmentTyping PElimEliminators.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateNestedPositivityLinks.
From MetaRocq.Recursion.Specification Require Import
  TemplatePositivityCoincideSpecification PElimToPCUICSpecification
  PCUICToPElimSpecification.

Record RecursionSpecification {cf : checker_flags}
    (pc : PositivityCriterion) (gc : GuardChecker) := {
  (* The PCUIC positivity and guard satisfy their native contracts. *)
  positivity_pcuic_stable : @PositivityStable pc;
  guard_pcuic_correct : @GuardCheckerCorrect cf gc;

  (* The Template guard agrees with PCUIC and certifies any generated obligations. *)
  template_guard_checker : TemplateGuardChecker;
  guard_template_coincides :
    @TemplateGuardCoincide cf gc pc positivity_pcuic_stable template_guard_checker;
  guard_template_obligations :
    @TemplateGuardObligations cf gc pc positivity_pcuic_stable template_guard_checker;

  (* The Template positivity check agrees with PCUIC on mutual blocks. *)
  template_positivity : nested_positivity_check;
  positivity_template_coincides : template_positivity_coincides pc template_positivity;

  (* PElim has its own stable positivity criterion and needs no recursion guard. *)
  pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion;
  positivity_pelim_stable : @PElimEnvironmentTyping.PElimGlobalMaps.PositivityStable pelim_positivity;

  pelim_induction_hypotheses : PElimEliminators.induction_hypothesis_scheme;

  (* Expand primitive eliminators in PCUIC and preserve typing. *)
  translate_pelim_eliminator : global_env_ext -> inductive -> Instance.t -> sort -> option term;
  pelim_to_pcuic_correct :
    @PElimToPCUICSpecification cf pelim_positivity pc gc
      pelim_induction_hypotheses translate_pelim_eliminator;

  (* Translate PCUIC environments and terms to PElim and preserve typing. *)
  translate_pcuic_environment : global_env_ext -> option PElimAst.PElimEnvironment.global_env_ext;
  translate_pcuic_term : global_env_ext -> PElimAst.PElimEnvironment.global_env_ext ->
    term -> option PElimAst.term;
  pcuic_to_pelim_correct :
    @PCUICToPElimSpecification cf pc gc pelim_positivity pelim_induction_hypotheses
      translate_pcuic_environment translate_pcuic_term
}.
