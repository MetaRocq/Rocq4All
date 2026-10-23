(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Running the checker on a quoted Rocq term

    [check_template_environment_bounded] takes an [Ast.Env.global_env], which is what
    the quoting plugin of [template-rocq] returns, so the two fit together
    with nothing in between: quote a Rocq definition recursively, hand the
    environment to the checker, and reduce.

    [elaboration_resources] supplies squashed normalization and injectivity
    hypotheses, used to justify definedness and correctness. The normalizer
    searches for fuel computationally; [PartialFixpoint] supplies transparent
    accessibility for reduction inside Rocq. Extraction erases these proofs.

    These examples run the structural guard [structural_guard_checker] of
    [PCUICStructuralGuard], decided by [structural_guard_dec]; the last
    section runs [accept_all_guard], which accepts every recursive block.

    Other decisions used by the checker must also be transparent for
    [vm_compute] to evaluate them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICStructuralGuard
  PCUICStructuralGuardCorrect.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  TemplateAnnotationSearch TemplateEnvCheck TemplateIndCheck PCUICGuardAnnotationInterface
  PCUICUncheckedGuard.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".

#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

(** Metatheoretic hypotheses, for every guard. *)
Axiom assumed_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥.
Axiom assumed_normalization : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ TypingCertificates.DeepNormalizationIn Σ ∥.
Axiom assumed_comparison_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ DeclarativeComparisonInjectivity Σ ∥.
End GuardParameters.

(** The examples run the structural guard. *)
Import PCUICStructuralGuardCorrect.StructuralGuardInstances.

Definition quoted_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := assumed_injectivity;
     res_norm := assumed_normalization;
     res_comparison_injectivity := assumed_comparison_injectivity;
     res_guard := fun Σ kind Γ ds => structural_guard_dec kind Σ Γ ds;
     res_fuel := 1000 |}.

Definition accepted {A} (answer : option A) : bool :=
  match answer with Some _ => true | None => false end.

(** ** A definition with binders and a sort *)

Definition identity_on_sorts := fun (A : Type) (x : A) => x.
MetaRocq Quote Recursively Definition quoted_identity := identity_on_sorts.

Definition checked_identity :=
  check_template_environment_bounded quoted_resources quoted_identity.1.

Example identity_is_accepted : accepted checked_identity = true.
Proof. vm_compute. reflexivity. Qed.

(** ** An inductive, with its arity, constructors and eliminations *)

MetaRocq Quote Recursively Definition quoted_nat := nat.

Definition checked_nat := check_template_environment_bounded quoted_resources quoted_nat.1.

Example nat_is_accepted : accepted checked_nat = true.
Proof. vm_compute. reflexivity. Qed.

(** ** A definition that uses the inductive: a constant, a constructor and an
       application, checked in the environment the declarations before it
       built *)

Definition two : nat := S (S O).
MetaRocq Quote Recursively Definition quoted_two := two.

Definition checked_two := check_template_environment_bounded quoted_resources quoted_two.1.

Example two_is_accepted : accepted checked_two = true.
Proof. vm_compute. reflexivity. Qed.

(** Soundness is the separate theorem, and it is a proposition: nothing of it
    survives into the computations above.  That is what the squash sweep
    bought, and it is why they reduce. *)
Theorem checked_two_is_well_formed result :
  checked_two = Some result -> ∥ wf result.π1 ∥.
Proof. exact (check_template_environment_bounded_sound quoted_resources quoted_two.1 result). Qed.

(** ** Without a guard

    A recursion the structural guard rejects ([half] matches two levels
    deep) and a cofixpoint are rejected by the structural guard and accepted
    at [accept_all_guard], with no guard condition.  The soundness theorem
    holds at that guard too: the result is [wf] for the kernel without the
    guard condition.  The metatheoretic hypotheses are parameters here, not
    axioms: normalization is false without a guard condition for an
    environment with a non-terminating fixpoint.  The consistency theorem is
    about the structural guard only ([checked_consistentb]). *)

Fixpoint half (n : nat) : nat := match n with S (S m) => S (half m) | _ => O end.
MetaRocq Quote Recursively Definition quoted_half := half.

CoInductive stream := Cons { hd : nat; tl : stream }.
CoFixpoint zeros := Cons 0 zeros.
MetaRocq Quote Recursively Definition quoted_zeros := zeros.

Example half_is_rejected :
  accepted (check_template_environment_bounded quoted_resources quoted_half.1) = false.
Proof. vm_compute. reflexivity. Qed.

Example zeros_is_rejected :
  accepted (check_template_environment_bounded quoted_resources quoted_zeros.1) = false.
Proof. vm_compute. reflexivity. Qed.

Section Unguarded.
#[local] Existing Instances accept_all_guard accept_all_guard_correct | 0.
Context (inj : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥)
  (norm : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (comparison : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ DeclarativeComparisonInjectivity Σ ∥).

Definition unguarded_resources : @elaboration_resources sprop_checker_flags accept_all_guard :=
  {| res_inj := inj;
     res_norm := norm;
     res_comparison_injectivity := comparison;
     res_guard := unchecked_guard_checker (fun _ _ _ _ => I);
     res_fuel := 1000 |}.

Example half_is_accepted_unguarded :
  accepted (check_template_environment_bounded unguarded_resources quoted_half.1) = true.
Proof. vm_compute. reflexivity. Qed.

Example zeros_is_accepted_unguarded :
  accepted (check_template_environment_bounded unguarded_resources quoted_zeros.1) = true.
Proof. vm_compute. reflexivity. Qed.

End Unguarded.
