(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Import TemplatePositivityCoincideSpecification.

(** Reject every candidate constructor, independently of its syntax. *)
Definition always_reject_positivity_checker : pcuic_positivity_checker :=
  fun _ _ _ _ _ => false.

Definition always_reject_positivity_criterion : PositivityCriterion :=
  positivity_criterion_of_bool always_reject_positivity_checker.

(** Template candidates are rejected in exactly the same way. *)
Definition template_always_reject_positivity_checker : template_positivity_checker :=
  fun _ _ _ _ _ => false.

(** PCUIC's preservation laws hold because no constructor is accepted. *)
#[export] Instance always_reject_positivity_stable :
    @PositivityStable always_reject_positivity_criterion.
Proof.
  constructor.
  - intros Σ Σ' φ kn mib i T agreement accepted. discriminate accepted.
  - intros Σ kn source target i T universes arities declarations accepted.
    discriminate accepted.
Qed.

(** Both checks reject, including on translated well-typed constructors. *)
Lemma always_reject_positivity_coincides {cf : checker_flags} {gc : GuardChecker} :
    template_positivity_coincides
      always_reject_positivity_checker template_always_reject_positivity_checker.
Proof.
  intros Σ template_Σ kn mib template_mib i component j ctor.
  intros checking_Σ translated_env translated_block component_decl ctor_decl
    wellformed agreement typed.
  split; discriminate.
Qed.
