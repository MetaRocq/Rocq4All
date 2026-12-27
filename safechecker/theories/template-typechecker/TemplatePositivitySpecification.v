(* Distributed under the terms of the MIT license. *)

(** * Template positivity specification

    The Template checker runs a supplied positivity test on a checked
    inductive declaration. Soundness connects its verdict to the positivity
    criterion selected in PCUIC. Completeness is relative to a condition on
    the declaration and applies when the test returns a verdict. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness
  TemplateConversionFoundations.
From Partial Require Import Util Partial.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.

(** ** Checker interface *)

(** Universe constraints and primitive registrations from the checked prefix.
    The Template declarations of that prefix are passed separately to the test. *)
Record template_positivity_environment := {
  positivity_use_cumulativity : bool;
  positivity_global_constraints : UnivConstraintSet.t;
  positivity_retroknowledge : Retroknowledge.t
}.

(** Read the positivity test's environment from the checked PCUIC prefix. *)
Definition template_positivity_environment_of {cf : checker_flags} (Σ : PCUICEnvironment.global_env) :=
  {| positivity_use_cumulativity := use_cumulativity;
     positivity_global_constraints := global_constraints Σ;
      positivity_retroknowledge := Σ.(PCUICEnvironment.retroknowledge) |}.

(** A positivity test receives the checked prefix, the name of the block, and
    its completed Template declaration. A returned [true] accepts the block,
    and a returned [false] rejects it. The computation can also have no verdict. *)
Definition template_positivity_check :=
  Ast.Env.global_declarations ->
  template_positivity_environment ->
  kername ->
  Ast.Env.mutual_inductive_body ->
  partial bool.

(** The blocks for which the Template check must accept whenever it returns.
    An instance can use [positive_inductive] itself or specify a smaller
    class of blocks for which it proves completeness. *)
Definition template_positivity_condition {cf : checker_flags} :=
  global_env_ext -> Ast.Env.global_declarations -> kername ->
  mutual_inductive_body -> Type.

(** ** Correspondence with PCUIC

    At the point where the checker calls [positivity], it has checked every
    component of the mutual block. The [on_ind_body] premises express these
    checks. Positivity itself is a separate premise of [on_inductive]. *)

Section Correspondence.
  Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (positivity : template_positivity_check).

  (** If the Template check accepts the translated block, then the selected
      PCUIC positivity criterion holds for the original block. *)
  Definition template_positivity_sound : Prop :=
    forall (Σ : global_env_ext) kn mib declarations checked,
      (* Environment and checker assumptions *)
      wf Σ ->
      RetroknowledgeWellformed Σ ->
      direct_kernel_assumptions ->
      lookup_env Σ kn = None ->
      (* Checked mutual declaration *)
      mib.(ind_universes) = Σ.2 ->
      wf (arities_env Σ kn mib) ->
      Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies) ->
      (* Translation of the prefix and the block *)
      trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
      trans_minductive_body kn mib = Some checked ->
      (* Positivity check *)
      positivity declarations (template_positivity_environment_of Σ.1) kn checked ↦ true ->
      ∥ positive_inductive Σ kn mib ∥.

  (** If the original block satisfies the supplied completeness condition,
      then any verdict returned by the Template check is [true]. *)
  Definition template_positivity_complete
      (condition : template_positivity_condition) : Prop :=
    forall (Σ : global_env_ext) kn mib declarations checked result,
      (* Environment and checker assumptions *)
      wf Σ ->
      RetroknowledgeWellformed Σ ->
      direct_kernel_assumptions ->
      lookup_env Σ kn = None ->
      (* Checked mutual declaration *)
      mib.(ind_universes) = Σ.2 ->
      wf (arities_env Σ kn mib) ->
      Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies) ->
      (* Translation of the prefix and the block *)
      trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
      trans_minductive_body kn mib = Some checked ->
      (* Positivity check *)
      condition Σ declarations kn mib ->
      positivity declarations (template_positivity_environment_of Σ.1) kn checked ↦ result ->
      result = true.
End Correspondence.
