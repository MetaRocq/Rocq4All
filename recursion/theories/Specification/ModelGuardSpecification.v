(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelSound.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification.

Module GuardModelSpecification (Import Z : IZFU) (C : ChoiceOp Z).
Include ModelSound.ModelSound Z.
Module Positivity := PositivityModelSemantics Z C.
Import L.

(** A guard is sound relative to the chosen inductive interpretation.
    Its premises expose semantic laws, without prescribing recursive-field
    syntax or selecting any positivity implementation. *)
Section Specification.
Context {cf : checker_flags} (gc : GuardChecker) (pc : PositivityCriterion).
#[local] Existing Instances gc pc.

Class GuardModelSpecification (operations : InductiveModelOperations) : Type := {
  (** Cofixpoints are outside this model: the guard must reject them. *)
  guard_model_cofix :
    forall Σ Γ mfix,
    @cofix_guard gc Σ Γ mfix -> False;

  (** An accepted mutual fixpoint has a unique semantic solution.
      The solution satisfies the interpreted bodies at their declared types;
      this does not require an encoding through syntactic eliminators. *)
  guard_model_solution :
    forall (pst : @PositivityStable pc) Σ g Γ mfix,
    (** Hypotheses *)
    (* environment *)
    wf Σ.1 ->
    genv_ok g ->
    (* inductive restrictions and interpretation *)
    (forall kn mib, declared_minductive Σ.1 kn mib -> recursive_instances_are_abstract kn mib) ->
    Positivity.inductive_environment operations Σ.1 g ->
    (* typing, scope and guard acceptance of the mutual fixpoint *)
    @fix_prems cf gc Σ g Γ mfix ->
    (** Conclusion *)
    Box (forall v γ,
      satisfies v (global_ext_constraints Σ) ->
      sat_ctx g v γ Γ ->
      exS (list ZFSet)
        (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))))
}.
End Specification.
End GuardModelSpecification.
