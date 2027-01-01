(* Distributed under the terms of the MIT license. *)
(** The skeleton stage of the mixed PCUIC guard. Template terms have lost
    the application sorts needed for the nested annotation check. *)
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape TemplateStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateRecursiveWellformed.

Definition nested_candidate (defs : mfixpoint) :=
  match defs with
  | [d] =>
    match FixShape.strip_lambdas 7 d.(dbody) with
    | Some (tCase _ _ (tRel 0) [_;_]) => Nat.eqb d.(rarg) 6
    | _ => false
    end
  | _ => false
  end.

(** Inspect only the outer spine. Casts and empty applications disappear
    on the skeleton. At depth one we expect a case, then its scrutinee. *)
Fixpoint template_shape (n : nat) (t : Ast.term) {struct t} : bool :=
  match t with
  | Ast.tCast x _ _ | Ast.tApp x [] => template_shape n x
  | Ast.tLambda _ _ b =>
    match n with S (S k) => template_shape (S k) b | _ => false end
  | Ast.tCase _ _ c [_;_] =>
    match n with 1 => template_shape 0 c | _ => false end
  | Ast.tRel 0 => Nat.eqb n 0
  | _ => false
  end.

Definition template_candidate (defs : TemplateBasicAst.mfixpoint Ast.term) :=
  match defs with
  | [d] => Nat.eqb d.(TemplateBasicAst.rarg) 6 && template_shape 8 d.(TemplateBasicAst.dbody)
  | _ => false
  end.

Definition shape n t :=
  match n with
  | 0 => match t with tRel 0 => true | _ => false end
  | S k => match FixShape.strip_lambdas k t with
           | Some (tCase _ _ c [_;_]) => match c with tRel 0 => true | _ => false end
           | _ => false
           end
  end.

Lemma shape_app n (f : term -> term -> term)
    (app : forall x y, exists na s u a b, f x y = tApp na s u a b x y) xs :
  forall x y, shape n (fold_left f xs (f x y)) = false.
Proof.
  induction xs as [|a xs ih]; intros x y; [|apply ih].
  destruct (app x y) as (na & s & u & a & b & ->).
  destruct n as [|[|n]]; reflexivity.
Qed.

Lemma shape_skeleton : forall t n,
  template_shape n t = shape n (template_guard_skeleton t).
Proof.
  fix ih 1. intros t n. destruct t;
    cbn [template_shape template_guard_skeleton]; try apply ih;
    try solve [destruct n as [|[|n]]; reflexivity].
  - destruct n0, n as [|[|n]]; reflexivity.
  - destruct n as [|[|n]]; [reflexivity|reflexivity|apply ih].
  - destruct args as [|a args].
    + rw (ih t n). destruct t; try reflexivity; destruct n as [|[|n]]; reflexivity.
    + destruct t; try solve [destruct n as [|[|n]]; reflexivity];
        cbn [map fold_left]; symmetry; apply shape_app; intros; do 5 eexists; reflexivity.
  - destruct branches as [|a [|b [|d rest]]], n as [|[|n]]; try reflexivity. exact (ih t 0).
Qed.

Lemma template_candidate_spec defs :
  template_candidate defs = nested_candidate (map template_guard_definition defs).
Proof.
  destruct defs as [|d [|e defs]]; try reflexivity.
  cbn [map template_candidate nested_candidate template_guard_definition rarg dbody].
  rw shape_skeleton. unfold shape.
  destruct (FixShape.strip_lambdas _ _) as [t|]; [destruct t|]; try now rw andb_false_r.
  destruct t, brs as [|a [|b [|d' brs]]]; try now rw andb_false_r.
  all: destruct n; now rw ?andb_false_r ?andb_true_r.
Qed.

Inductive mixed_route := Structural | NeedsAnnotations | Rejected.

Definition route ds defs :=
  if template_structural_fix_guard ds defs then Structural
  else if template_candidate defs
       then NeedsAnnotations else Rejected.

Definition decide (annotations : unit -> bool) r :=
  match r with
  | Structural => true
  | NeedsAnnotations => annotations tt
  | Rejected => false
  end.

(** Without annotated input a nested candidate cannot be discharged. *)
Definition template_only r := decide (fun _ => false) r.

Lemma template_only_spec ds defs :
  template_only (route ds defs) = template_structural_fix_guard ds defs.
Proof.
  unfold route. destruct (template_structural_fix_guard ds defs); [reflexivity|].
  destruct (template_candidate _); reflexivity.
Qed.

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

Definition mixed_template_guard_view : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix ctx defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        discharged (checked_dispatch #|ctx| ds defs) |}.

Definition mixed_template_guard : TemplateGuardChecker :=
  guard_on_view (mixed_template_guard_view).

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
  @template_guard mixed_template_guard_view univs udecl retro ds co ctx defs =
  @template_guard list_template_guard_view univs udecl retro ds co ctx defs.
Proof.
  cbn [template_guard mixed_template_guard_view list_template_guard_view].
  unfold list_guard_route. destruct co; [reflexivity|].
  rw checked_dispatch_spec.
  destruct (template_fix_relevance_uniform defs),
    (template_structural_fix_guard ds defs), (DirectList.guard #|ctx| ds defs),
    (DirectList.cases_only #|ctx| ds defs); reflexivity.
Qed.

(** This is the guard premise alone, for use by a typing rule which also
    checks obligations. Executing it alone as a verdict would let a failed
    annotation check pass. *)
Definition skeleton_guard_view : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else match route ds defs with Rejected => false | _ => true end |}.

Definition skeleton_guard : TemplateGuardChecker :=
  guard_on_view (skeleton_guard_view).

Lemma skeleton_guard_spec univs udecl retro ds Γ defs :
  @template_guard skeleton_guard_view univs udecl retro ds false Γ defs = true <->
  route ds defs <> Rejected.
Proof.
  cbn [template_guard skeleton_guard_view].
  destruct (route ds defs); intuition discriminate.
Qed.

Lemma no_cofix univs udecl retro ds Γ defs :
  @template_guard skeleton_guard_view univs udecl retro ds true Γ defs = false /\
  @template_guard mixed_template_guard_view univs udecl retro ds true Γ defs = false.
Proof. split; reflexivity. Qed.

(** At the executable entry point the independent well-formedness check
    remains mandatory. Every success beyond structural recursion yields
    a certificate for every result relation and termination for unit thunks. *)
Theorem recursive_guard_descent univs udecl retro ds co ctx defs :
  @template_recursive_view_guard mixed_template_guard_view univs udecl retro ds co ctx defs = true ->
  co = false /\ template_fix_relevance_uniform defs = true /\
  TemplateRecursiveWellformed.direct_wf_fixpoint ds defs = true /\
  (@template_recursive_view_guard structural_template_guard_view univs udecl retro ds false ctx defs = true \/
   (template_structural_fix_guard ds defs = false /\
    (forall result, DirectListSoundness.certified result #|ctx| ds defs) /\
    well_founded (DirectListSoundness.block_call ThunkSoundness.force defs))).
Proof.
  unfold template_recursive_view_guard at 1. rw strict_agreement.
  intro ok. destruct (DirectListSoundness.recursive_guard_sound _ _ _ _ _ _ _ ok)
    as (fixpoint_only & uniform & wellformed & [structural | [failed [cert [_ accessible]]]]).
  - repeat split; try assumption. now left.
  - split; [assumption|]. split; [assumption|]. split; [assumption|].
    right. split; [exact failed|]. split; [exact cert|].
    intro major. exact (accessible _ major (ThunkSoundness.field_force_wf major)).
Qed.
