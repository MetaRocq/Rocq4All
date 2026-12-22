(* Distributed under the terms of the MIT license. *)
(** Combine the structural and direct descent checks. *)
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape TemplateStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateRecursiveWellformed.

From MetaRocq.SafeChecker.GuardChecker Require TemplateSkeletonGuard.
Include TemplateSkeletonGuard.

(** A nested block can also provide a direct descent certificate on
    Template syntax. This check is independent of the Rose/List annotations.
    The local context bounds references outside the recursive block. *)
Inductive checked_route := Ordinary | ConstructorPath | ListCallback
                         | Pending | Unsupported.

Definition checked_dispatch outer ds defs :=
  match route ds defs with
  | Structural => Ordinary
  | r =>
    if DirectList.guard outer ds defs then
      if DirectList.cases_only outer ds defs then ConstructorPath else ListCallback
    else match r with NeedsAnnotations => Pending | _ => Unsupported end
  end.

Definition discharged r :=
  match r with Ordinary | ConstructorPath | ListCallback => true | _ => false end.

Definition mixed_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix ctx defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        discharged (checked_dispatch #|ctx| ds defs) |}.

Lemma checked_dispatch_spec outer ds defs :
  discharged (checked_dispatch outer ds defs) =
    (template_structural_fix_guard ds defs || DirectList.guard outer ds defs).
Proof.
  unfold checked_dispatch, route.
  destruct (template_structural_fix_guard ds defs); [reflexivity|].
  destruct (template_candidate defs), (DirectList.guard outer ds defs),
    (DirectList.cases_only outer ds defs); reflexivity.
Qed.

Lemma direct_certificate outer ds defs :
  checked_dispatch outer ds defs = ConstructorPath \/
  checked_dispatch outer ds defs = ListCallback ->
  template_structural_fix_guard ds defs = false /\
  DirectList.guard outer ds defs = true /\
  (forall result, DirectListSoundness.certified result outer ds defs) /\
  well_founded (DirectListSoundness.block_call ThunkSoundness.force defs).
Proof.
  unfold checked_dispatch, route.
  destruct (template_structural_fix_guard ds defs); [intros [h|h]; discriminate|].
  destruct (DirectList.guard outer ds defs) eqn:g.
  - intros _. split; [reflexivity|]. split; [reflexivity|]. split.
    + intro result. now apply DirectListSoundness.guard_sound.
    + exact (ThunkSoundness.guard_force_wf _ _ _ g).
  - destruct (template_candidate defs); intros [h|h]; discriminate.
Qed.

Lemma strict_agreement univs udecl retro ds co ctx defs :
  @template_guard mixed_template_guard univs udecl retro ds co ctx defs =
  @template_guard list_template_guard univs udecl retro ds co ctx defs.
Proof.
  cbn [template_guard mixed_template_guard list_template_guard].
  unfold list_guard_route. destruct co; [reflexivity|].
  rw checked_dispatch_spec.
  destruct (template_fix_relevance_uniform defs),
    (template_structural_fix_guard ds defs), (DirectList.guard #|ctx| ds defs),
    (DirectList.cases_only #|ctx| ds defs); reflexivity.
Qed.

Lemma no_cofix univs udecl retro ds Γ defs :
  @template_guard skeleton_guard univs udecl retro ds true Γ defs = false /\
  @template_guard mixed_template_guard univs udecl retro ds true Γ defs = false.
Proof. split; reflexivity. Qed.

(** At the executable entry point the independent well-formedness check
    remains mandatory. Every success beyond structural recursion yields
    a certificate for every result relation and termination for unit thunks. *)
Theorem recursive_guard_descent univs udecl retro ds co ctx defs :
  @template_recursive_guard mixed_template_guard univs udecl retro ds co ctx defs = true ->
  co = false /\ template_fix_relevance_uniform defs = true /\
  TemplateRecursiveWellformed.direct_wf_fixpoint ds defs = true /\
  (@template_recursive_guard structural_template_guard univs udecl retro ds false ctx defs = true \/
   (template_structural_fix_guard ds defs = false /\
    (forall result, DirectListSoundness.certified result #|ctx| ds defs) /\
    well_founded (DirectListSoundness.block_call ThunkSoundness.force defs))).
Proof.
  unfold template_recursive_guard at 1. rw strict_agreement.
  intro ok. destruct (DirectListSoundness.recursive_guard_sound _ _ _ _ _ _ _ ok)
    as (fixpoint_only & uniform & wellformed & [structural | [failed [cert [_ accessible]]]]).
  - repeat split; try assumption. now left.
  - split; [assumption|]. split; [assumption|]. split; [assumption|].
    right. split; [exact failed|]. split; [exact cert|].
    intro major. exact (accessible _ major (ThunkSoundness.field_force_wf major)).
Qed.
