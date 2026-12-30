(* Distributed under the terms of the MIT license. *)
(** Whole-derivation soundness for a guard on closed nested recursors.
    Registrations are local to the block, not fixed for the derivation. *)
From Stdlib Require Import ssreflect Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICGuardSpecification PCUICAnnotationSkeleton PCUICReflect PCUICInductiveRenaming PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICStructuralGuardCorrect
  PCUICGuardCorrectProofs PCUICFixShapeAlpha PCUICFixShapeInst PCUICFixShapeUnivSubst
  PCUICFixShapeRenameInd PCUICFixShapeSkeleton.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus PCUICInstDef.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SetModel Require Import RecursorFamily ModelRecursorFamily SetTheory SetLogic ModelSound ModelGlobal ModelRoseGuard NestedGenericHeadCapturesTests NestedFiniteTarget NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

From MetaRocq.SafeChecker Require TemplateStaged TemplateConversionFoundations TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require TemplateStructuralGuard TemplateMixedGuard.

Module ModelGlobalGuard (Import Z : IZFU) (Import C : ChoiceOp Z).
Module W := ModelRoseGuard.ModelRoseGuard Z C.
Import W L.
Set Default Goal Selector "!".

(** The root sort is not used in [rose_check]. Universe lifts of
    the type and body have no effect on their interpretation. *)
Definition view (d : def sort term) :=
  {| dname := d.(dname); rarg := d.(rarg); dsort := Sort.type0;
     dtype := strip_lifts d.(dtype); dbody := strip_lifts d.(dbody) |}.

Definition recognized (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) :=
  exists kn d name ih u s, @fix_guard (checker kn d name ih u s) Σ Γ (map view defs).

(** First read the computational tree. No sort or application
    annotation from the original definition reaches this check. *)
Fixpoint application_head (n : nat) (t : term) :=
  match n, t with
  | 0, _ => Some t
  | S k, tApp _ _ _ _ _ f _ => application_head k f
  | _, _ => None
  end.

Definition helper_reference (arm : term) : option kername :=
  match arm with
  | tApp _ _ _ _ _ _ applied =>
    match application_head 7 applied with
    | Some helper =>
      match FixShape.strip_lambdas 7 helper with
      | Some call =>
        match application_head 5 call with
        | Some (tConst kn []) => Some kn
        | _ => None
        end
      | _ => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition skeleton_reference (defs : mfixpoint) : option kername :=
  match defs with
  | [outer] =>
    match BoundMinors.peel 6 outer.(dtype) [],
          FixShape.strip_lambdas 7 outer.(dbody) with
    | Some Δ, Some (tCase _ _ _ [_;b]) =>
      match helper_reference b.(bbody) with
      | Some kn =>
        if case_matches 7 outer rose_tree []
          (outer_shape rose_tree npo_ind [] [] kn [] (map decl_type (List.rev Δ)))
        then Some kn else None
      | _ => None
      end
    | _,_ => None
    end
  | _ => None
  end.

Definition reference defs := skeleton_reference (map skeleton_def defs).

(** The shape test is stable under the syntactic operations of PCUIC.
    All exact registration and callback checks belong to the obligations. *)
Definition candidate (defs : mfixpoint) : Prop :=
  match defs with
  | [d] => d.(rarg) = 6 /\ exists ci p z c,
      FixShape.strip_lambdas 7 d.(dbody) = Some (tCase ci p (tRel 0) [z;c])
  | _ => False
  end.

Definition dispatch (Σ : global_env_ext) defs : Prop :=
  @fix_guard structural_guard_checker Σ [] defs \/
  candidate (map FixShape.guard_skeleton_def defs).

Local Abbreviation candidateb := TemplateMixedGuard.nested_candidate.

Lemma candidate_spec defs : candidateb defs = true <-> candidate defs.
Proof.
  destruct defs as [|d [|other rest]]; cbn [candidateb candidate]; try easy.
  split.
  - destruct (FixShape.strip_lambdas _ _) as [t|]; [|discriminate].
    destruct t; try discriminate. destruct t; try discriminate.
    match goal with n : nat |- _ => destruct n end; try discriminate.
    match goal with bs : list (branch term) |- _ => destruct bs as [|z [|c [|x l]]] end;
      try discriminate.
    intro arg. split; [now apply Nat.eqb_eq|]. do 4 eexists. reflexivity.
  - intros [arg (ci & p & z & c & body)]. now rw body arg.
Qed.

Definition dispatchb (Σ : global_env_ext) defs :=
  FixShape.skeleton_accepted Σ.1 defs || candidateb (map FixShape.guard_skeleton_def defs).

Lemma dispatch_spec Σ defs : dispatchb Σ defs = true <-> dispatch Σ defs.
Proof.
  unfold dispatchb, dispatch. rw orb_true_iff candidate_spec.
  unfold fix_guard. rw structural_guard_spec. reflexivity.
Qed.

(** The two registered blocks are monomorphic. Compare the universe
    constructor directly to avoid relying on proof irrelevance for
    equality of polymorphic constraint sets. *)
Definition mono_fields (md : mutual_inductive_body) :=
  (md.(ind_finite), md.(ind_npars), md.(ind_npars_rec), md.(ind_params),
   md.(ind_bodies), md.(ind_variance)).

Definition same_mono_block (x y : mutual_inductive_body) :=
  match x.(ind_universes), y.(ind_universes) with
  | Monomorphic_ctx, Monomorphic_ctx => mono_fields x == mono_fields y
  | _, _ => false
  end.

Lemma same_mono_block_sound x y : same_mono_block x y = true -> x = y.
Proof.
  destruct x as [f n r p b [|u] v], y as [f' n' r' p' b' [|u'] v'];
    cbn [same_mono_block ind_universes]; try discriminate.
  intro h. apply eqb_eq in h. unfold mono_fields in h. now inversion h.
Qed.

Definition check_block (Σ : global_env) kn (expected : mutual_inductive_body) :=
  match lookup_env Σ kn with
  | Some (InductiveDecl md) => same_mono_block md expected
  | _ => false
  end.

Lemma check_block_sound Σ kn md :
  check_block Σ kn md = true -> declared_minductive Σ kn md.
Proof.
  unfold check_block. destruct (lookup_env Σ kn) as [[cb|found]|] eqn:e; try discriminate.
  intros ->%same_mono_block_sound. exact (declared_minductive_from_gen e).
Qed.

(** Recover the independent annotation inputs from the original prefix.
    [accepts] checks all of them against the other occurrences. *)
Definition signature_of Δ :=
  let ds := PCUICToTemplate.trans_local (List.rev Δ) in
  {| RecFamily.params := []; RecFamily.motives := firstn 2 ds;
     RecFamily.minors := skipn 2 ds |}.

Definition check_outer kn d (defs : mfixpoint) :=
  match defs with
  | [outer] =>
    match BoundMinors.peel 6 outer.(dtype) [] with
    | Some (c :: rest) =>
      match c.(decl_type) with
      | tProd name _ u _ (tProd _ _ _ _ (tProd ih _ _ _ _)) =>
        accepts kn d name ih u (signature_of (c :: rest)) defs
      | _ => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition check_reference (Σ : global_env) kn defs :=
  match lookup_env Σ kn with
  | Some (ConstantDecl cb) =>
    match cb.(cst_universes), cb.(cst_body) with
    | Monomorphic_ctx, Some (tFix [d] 0) =>
      (cb.(cst_type) == d.(dtype)) && check_outer kn d defs
    | _,_ => false
    end
  | _ => false
  end.

(** The recognition reads a definition through [view], which removes the
    lifts at the head of its type and of its body. The matched depth of a
    definition whose body has a lift at its head is zero, so its typing
    derivation has no domain obligation, and none for the view either: such
    a body is rejected. The type is read alike when the lifts at its head
    are type lifts only. *)
Fixpoint type_lifts_only (t : term) : bool :=
  match t with
  | tUp _ _ A => type_lifts_only A
  | tUpA _ _ _ => false
  | _ => true
  end.

Definition plain (d : def sort term) : bool :=
  match d.(dbody) with
  | tUp _ _ _ | tUpA _ _ _ => false
  | _ => true
  end && type_lifts_only d.(dtype).

Lemma type_lifts_only_strip t :
  type_lifts_only t = true -> strip_lifts t = PCUICCumulativitySpec.strip_up t.
Proof. induction t; cbn; try reflexivity; [exact IHt|discriminate]. Qed.

Lemma plain_view d : plain d = true ->
  (view d).(dbody) = d.(dbody) /\ (view d).(dtype) = PCUICCumulativitySpec.strip_up d.(dtype).
Proof.
  unfold plain. intros [body type]%andb_true_iff. cbn [view dbody dtype].
  split; [|exact (type_lifts_only_strip _ type)].
  destruct d.(dbody); try discriminate; reflexivity.
Qed.

Definition annotations (Σ : global_env) defs :=
  check_block Σ nm_target (finite_target nm_target rose_families) &&
  check_block Σ npo_name npo_block &&
  forallb (fun d => def_kn d == Some nm_target) (map FixShape.guard_skeleton_def defs) &&
  match reference defs with
  | Some kn => check_reference Σ kn (map view defs)
  | None => false
  end &&
  forallb plain defs.

(** On matching erasures and lookups, the Template route is exactly the
    PCUIC dispatcher. It does not decide the separate typing premises. *)
Section TemplateBridge.
Context (ds : TemplateStaged.template_staged_declarations)
  (Σ : global_env_ext) (defs : mfixpoint).
Let erased := map TemplateConversionFoundations.TemplateConversionContexts.template_erased_definition defs.
Hypothesis skeletons :
  map TemplateStructuralGuard.template_guard_definition erased =
    map FixShape.guard_skeleton_def defs.
Hypothesis translated : TemplateStaged.staged_declarations_translation Σ.1.(declarations) ds.
Hypothesis fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
  TemplateStructuralGuard.guard_block_fields_exact md.

Lemma template_plan :
  TemplateStructuralGuard.template_structural_fix_guard ds erased =
  FixShape.skeleton_accepted Σ.1 defs.
Proof.
  have forward := TemplateStructuralGuard.template_structural_fix_guard_sound ds Σ.1 defs
    skeletons (TemplateStructuralGuard.template_guard_lookup_sound ds Σ.1 translated fields).
  have back := TemplateStructuralGuard.template_structural_fix_guard_complete ds Σ.1 defs
    skeletons (TemplateStructuralGuard.template_guard_lookup_complete ds Σ.1 translated fields).
  change (TemplateStructuralGuard.template_structural_fix_guard ds erased = true ->
    FixShape.skeleton_accepted Σ.1 defs = true) in forward.
  change (FixShape.skeleton_accepted Σ.1 defs = true ->
    TemplateStructuralGuard.template_structural_fix_guard ds erased = true) in back.
  apply Bool.eq_true_iff_eq. split; assumption.
Qed.

Lemma template_candidate :
  TemplateMixedGuard.template_candidate erased =
    candidateb (map FixShape.guard_skeleton_def defs).
Proof. rw TemplateMixedGuard.template_candidate_spec skeletons. reflexivity. Qed.

Theorem template_dispatch :
  TemplateMixedGuard.route ds erased <> TemplateMixedGuard.Rejected <-> dispatch Σ defs.
Proof.
  rw -dispatch_spec. unfold TemplateMixedGuard.route, dispatchb.
  rw template_plan template_candidate.
  destruct (FixShape.skeleton_accepted Σ.1 defs),
    (candidateb (map FixShape.guard_skeleton_def defs)); cbn; intuition discriminate.
Qed.

Theorem template_guard_dispatch Δ :
  @TemplateGuardSpecification.template_guard TemplateMixedGuard.skeleton_guard
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false Δ erased = true <->
  dispatch Σ defs.
Proof. rw TemplateMixedGuard.skeleton_guard_spec. exact template_dispatch. Qed.

Theorem template_decision :
  TemplateMixedGuard.decide (fun _ => annotations Σ.1 defs)
    (TemplateMixedGuard.route ds erased) = true <->
  dispatch Σ defs /\ (FixShape.skeleton_accepted Σ.1 defs = true \/ annotations Σ.1 defs = true).
Proof.
  rw -dispatch_spec. unfold TemplateMixedGuard.route, dispatchb.
  rw template_plan template_candidate.
  destruct (FixShape.skeleton_accepted Σ.1 defs),
    (candidateb (map FixShape.guard_skeleton_def defs)), (annotations Σ.1 defs) eqn:ok;
    cbn [TemplateMixedGuard.decide orb]; try rw ok; intuition discriminate.
Qed.
End TemplateBridge.

Definition obligations (Σ : global_env_ext) defs :=
  if FixShape.skeleton_accepted Σ.1 defs then FixShape.fix_obligation_list Σ.1 defs
  else if annotations Σ.1 defs then [] else [FixShape.annotation_mismatch].

Definition nested_guard : GuardChecker :=
  {| guard := fun kind Σ _ defs =>
      match kind with
      | Fix => dispatch Σ defs
      | CoFix => False
      end;
     guard_obligations := obligations;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

Lemma nested_rejects_cofix : forall Σ Γ defs, @cofix_guard nested_guard Σ Γ defs -> False.
Proof. exact (fun _ _ _ h => h). Qed.

Lemma structural_path (Σ : global_env_ext) Γ defs obs :
  FixShape.fix_obligations Σ.1 defs = Some obs ->
  @fix_guard structural_guard_checker Σ Γ defs ->
  @fix_guard nested_guard Σ Γ defs /\
  @guard_obligations nested_guard Σ defs = obs.
Proof.
  intros plan accepted.
  split; [left; exact (guard_local_context Fix Σ Γ [] defs accepted)|].
  apply structural_guard_spec in accepted.
  change (FixShape.skeleton_accepted Σ.1 defs = true) in accepted.
  change (obligations Σ defs = obs).
  unfold obligations, FixShape.fix_obligation_list. now rw accepted plan.
Qed.

Lemma nested_path (Σ : global_env_ext) Γ defs :
  FixShape.skeleton_accepted Σ.1 defs = false ->
  (@fix_guard nested_guard Σ Γ defs <-> candidate (map FixShape.guard_skeleton_def defs)) /\
  @guard_obligations nested_guard Σ defs =
    (if annotations Σ.1 defs then [] else [FixShape.annotation_mismatch]).
Proof.
  intro plan. cbn [fix_guard guard guard_obligations nested_guard].
  unfold dispatch, obligations. rw plan. split; [|reflexivity].
  split; [intros [h|h]; [|exact h]|now right].
  apply structural_guard_spec in h.
  change (FixShape.skeleton_accepted Σ.1 defs = true) in h. congruence.
Qed.

Lemma reannotate Σ Γ defs out :
  map skeleton_def defs = map skeleton_def out ->
  @fix_guard nested_guard Σ Γ defs -> @fix_guard nested_guard Σ Γ out.
Proof.
  intros same [h|h].
  - left. exact (structural_term_reannotation Fix Σ [] defs out same h).
  - right. unfold FixShape.guard_skeleton_def in *.
    rw -map_map -same map_map. exact h.
Qed.

Lemma raise_obligations Σ defs out :
  raised_mfix defs out ->
  @guard_obligations nested_guard Σ out = @guard_obligations nested_guard Σ defs.
Proof.
  intro raised. change (obligations Σ out = obligations Σ defs).
  have same := raised_mfix_skeleton _ _ raised.
  assert (sk : FixShape.skeleton_accepted Σ.1 defs = FixShape.skeleton_accepted Σ.1 out).
  { unfold FixShape.skeleton_accepted, FixShape.guard_skeleton_def.
    rw -!map_map same. reflexivity. }
  assert (views : map view defs = map view out).
  { clear same sk. induction raised as [|d d' l l' hd _ IH]; cbn [map]; [reflexivity|].
    f_equal; [|exact IH]. destruct hd as [->|[s ->]]; reflexivity. }
  assert (plains : forallb plain defs = forallb plain out).
  { clear same sk views. induction raised as [|d d' l l' hd _ IH]; cbn [forallb]; [reflexivity|].
    f_equal; [|exact IH]. destruct hd as [->|[s ->]]; reflexivity. }
  unfold obligations, annotations, reference.
  unfold FixShape.guard_skeleton_def. rw -!map_map.
  rw sk same views plains (fix_obligation_list_raise _ _ _ raised). reflexivity.
Qed.

Lemma raise_guard Σ Γ defs out :
  raised_mfix defs out ->
  @fix_guard nested_guard Σ Γ defs -> @fix_guard nested_guard Σ Γ out.
Proof. intro h. exact (reannotate _ _ _ _ (raised_mfix_skeleton _ _ h)). Qed.

Lemma change_context Σ Γ Δ defs :
  @fix_guard nested_guard Σ Γ defs -> @fix_guard nested_guard Σ Δ defs.
Proof. exact (fun h => h). Qed.

Lemma candidate_inst defs σ :
  candidate defs -> candidate (inst_mfix defs σ).
Proof.
  destruct defs as [|d [|other rest]]; try contradiction.
  intros [arg (ci & p & z & c & body)]. split; [exact arg|].
  pose proof (strip_lambdas_inst 7 (up 1 σ) _ _ body) as e.
  cbn [inst map] in e. do 4 eexists. exact e.
Qed.

Lemma candidate_si defs u :
  candidate defs -> candidate (subst_instance_mfix defs u).
Proof.
  destruct defs as [|d [|other rest]]; try contradiction.
  intros [arg (ci & p & z & c & body)]. split; [exact arg|].
  pose proof (strip_lambdas_si u 7 _ _ body) as e.
  do 4 eexists. exact e.
Qed.

Lemma candidate_rn defs f :
  candidate defs -> candidate (map (nested_map_def f) defs).
Proof.
  destruct defs as [|d [|other rest]]; try contradiction.
  intros [arg (ci & p & z & c & body)]. split; [exact arg|].
  pose proof (strip_lambdas_rn f 7 _ _ body) as e.
  do 4 eexists. exact e.
Qed.

Lemma dispatch_inst {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (wellformed : @wf pc cf nested_guard Σ) defs σ :
  dispatch Σ defs -> dispatch Σ (inst_mfix defs σ).
Proof.
  intros [h|h].
  - left. apply structural_guard_spec in h. apply structural_guard_spec.
    exact (skeleton_accepted_inst Σ.1 (wfΣ := wellformed) defs σ h).
  - right. rw guard_skeleton_inst_mfix. now apply candidate_inst.
Qed.

Theorem fix_correct {cf : checker_flags} :
  @GuardFixCofixCorrect cf nested_guard Fix (@guard nested_guard Fix).
Proof.
  constructor.
  - exact raise_guard.
  - intros Σ Γ defs out idx he [h|h].
    + left. apply structural_guard_spec in h. apply structural_guard_spec.
      cbn [GuardDef.structural_guard] in *.
      now rw -(skeleton_accepted_upto_names Σ.1 defs out idx he).
    + right. now rw -(guard_skeleton_upto_names defs out idx he).
  - intros Σ Σ' Γ defs agree [h|h]; [left|now right].
    exact (structural_guard_extends Fix Σ Σ' [] defs agree h).
  - intros Σ kn md Γ defs declared [h|h]; [left|now right].
    exact (structural_guard_complete Fix Σ kn md [] defs declared h).
  - intros cf' Σ Γ Δ defs _. exact (change_context Σ Γ Δ defs).
  - intros cf' Σ Γ defs u univs _ [h|h].
    + left. exact (structural_fix_guard_subst_instance Σ [] defs u univs h).
    + right. rw guard_skeleton_subst_instance_mfix. now apply candidate_si.
  - intros cf' pc Σ wfΣ Γ Δ defs σ _. exact (dispatch_inst Σ wfΣ defs σ).
  - intros cf' pc P Σ wfΣ Γ Δ defs f _. rw rename_mfix_inst.
    exact (dispatch_inst Σ wfΣ defs (ren f)).
Qed.

Theorem cofix_correct {cf : checker_flags} :
  @GuardFixCofixCorrect cf nested_guard CoFix (@guard nested_guard CoFix).
Proof. constructor; intros; assumption. Qed.

(** A successful check reads the two registered inductive blocks and
    a constant with a body. The recursive head check fixes the lookup
    made by the structural test, so an extension cannot change paths. *)
Lemma block_preserved Σ Σ' k md :
  answers_alike Σ Σ' FixShape.lookup_ind ->
  (exists i, In i md.(ind_bodies) /\ i.(ind_kelim) <> None) ->
  check_block Σ k md = true ->
  check_block Σ' k md = true /\ FixShape.lookup_ind Σ' k = FixShape.lookup_ind Σ k.
Proof.
  intros keep elim. unfold check_block.
  destruct (lookup_env Σ k) as [[cb|found]|] eqn:e; try discriminate.
  intro ok. have same := same_mono_block_sound _ _ ok. subst found.
  have agree := keep k md e elim. split; [|exact agree].
  have target : lookup_env Σ' k = Some (InductiveDecl md).
  { apply lookup_ind_Some. rw agree. now apply lookup_ind_Some. }
  now rw target.
Qed.

Lemma annotations_preserved Σ Σ' defs :
  answers_alike Σ Σ' FixShape.lookup_ind -> definition_lookup_agree Σ Σ' ->
  annotations Σ defs = true ->
  annotations Σ' defs = true /\
  FixShape.skeleton_accepted Σ' defs = FixShape.skeleton_accepted Σ defs.
Proof.
  unfold annotations.
  intros keep bodies [[[[tree source]%andb_true_iff targets]%andb_true_iff checked]%andb_true_iff
    plains]%andb_true_iff.
  have tree_elim : exists i, In i (finite_target nm_target rose_families).(ind_bodies) /\
      i.(ind_kelim) <> None.
  { eexists. split; [left; reflexivity|discriminate]. }
  have list_elim : exists i, In i npo_block.(ind_bodies) /\ i.(ind_kelim) <> None.
  { eexists. split; [left; reflexivity|discriminate]. }
  have [tree' same] := block_preserved _ _ _ _ keep tree_elim tree.
  have [source' _] := block_preserved _ _ _ _ keep list_elim source.
  split.
  - rw tree' source' targets plains andb_true_r.
    destruct (reference defs) as [kn|]; [|discriminate].
    revert checked. unfold check_reference.
    destruct (lookup_env Σ kn) as [[cb|found]|] eqn:e; try discriminate.
    destruct cb.(cst_universes) eqn:mono; try discriminate.
    destruct cb.(cst_body) as [b|] eqn:body; [|discriminate].
    now rw (bodies _ _ _ e body) mono body.
  - unfold FixShape.skeleton_accepted.
    rw (fix_obligations_lk_lookups (FixShape.skeleton_lookup_ind Σ)
      (FixShape.skeleton_lookup_ind Σ') _ nm_target) //.
    + intros d member. rw forallb_forall in targets.
      specialize (targets d member). now apply eqb_eq in targets.
    + unfold FixShape.skeleton_lookup_ind. now rw same.
Qed.

(** The typing derivation and the joint induction carry different
    evidence for each obligation. Both contain its typing judgment. *)
Lemma typed_annotations {cf : checker_flags} (Σ : global_env_ext) Γ defs
    {P : fix_obligation -> Type} :
  FixShape.skeleton_accepted Σ.1 defs = false ->
  (forall ob, P ob -> @typing cf nested_guard Σ Γ (ob_lambda ob) (ob_pi ob)) ->
  All P (@guard_obligations nested_guard Σ defs) -> annotations Σ.1 defs = true.
Proof.
  intros plan typed obs. rw (proj2 (nested_path Σ Γ defs plan)) in obs.
  destruct (annotations Σ.1 defs); [reflexivity|].
  exfalso. exact (typing_annotation_mismatch (typed _
    (All_nth_error _ _ _ 0 FixShape.annotation_mismatch obs eq_refl))).
Qed.

Lemma obligations_alike {cf : checker_flags} (Σ Σ' : global_env_ext) Γ defs :
  answers_alike Σ.1 Σ'.1 FixShape.lookup_ind -> definition_lookup_agree Σ.1 Σ'.1 ->
  All (on_obligation (@typing cf nested_guard Σ) Γ) (@guard_obligations nested_guard Σ defs) ->
  @guard_obligations nested_guard Σ' defs = @guard_obligations nested_guard Σ defs.
Proof.
  intros agree bodies typed. cbn [nested_guard guard_obligations]. unfold obligations.
  destruct (FixShape.skeleton_accepted Σ.1 defs) eqn:plan.
  - rw (skeleton_accepted_lookups _ _ _ plan (answers_alike_skeleton _ _ agree)).
    unfold FixShape.fix_obligation_list. now rw (fix_obligations_lookups _ _ _ plan agree).
  - have checked := @typed_annotations cf Σ Γ defs _ plan (fun _ h => fst h) typed.
    destruct (annotations_preserved _ _ _ agree bodies checked) as [ok same]. now rw same plan ok checked.
Qed.

Lemma obligations_preserved {cf : checker_flags} (Σ Σ' : global_env_ext) Γ defs :
  guard_lookup_agree Σ.1 Σ'.1 ->
  All (on_obligation (@typing cf nested_guard Σ) Γ) (@guard_obligations nested_guard Σ defs) ->
  @guard_obligations nested_guard Σ' defs = @guard_obligations nested_guard Σ defs.
Proof.
  intros [keep bodies]. apply obligations_alike; [now apply answers_alike_inductive|exact bodies].
Qed.

Theorem nested_obligations_lookup {cf : checker_flags} :
  @GuardObligationsLookup cf nested_guard.
Proof.
  intros Σ Σ' Γ defs agree _.
  exact (@obligations_preserved cf Σ Σ' Γ defs agree).
Qed.

(** The same argument applies when an arities declaration is removed
    or replaced. It has no eliminator and cannot be the helper constant. *)
Lemma arities_definitions Σ kn md (Σ' : global_env_ext) :
  (forall c, c <> kn -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  definition_lookup_agree (arities_env Σ kn md).1 Σ'.1.
Proof.
  intros agree c d b found _.
  have other : c <> kn.
  { intro e. subst c. move: found. rw /arities_env /lookup_env /= eqb_refl. discriminate. }
  rw (agree _ other). now rw (lookup_env_arities_env _ _ _ _ other) in found.
Qed.

Theorem typed_completion {cf : checker_flags} Σ kn md Γ defs :
  All (on_obligation (@typing cf nested_guard (arities_env Σ kn md)) Γ)
    (@guard_obligations nested_guard (arities_env Σ kn md) defs) ->
  @guard_obligations nested_guard Σ defs =
    @guard_obligations nested_guard (arities_env Σ kn md) defs.
Proof.
  apply obligations_alike.
  - apply answers_alike_arities.
  - apply arities_definitions. intros. reflexivity.
Qed.

Lemma annotations_swap Σ kn md md' defs :
  annotations (arities_env Σ kn md).1 defs = true ->
  annotations (arities_env Σ kn md').1 defs = true.
Proof.
  intro ok.
  have keep : definition_lookup_agree (arities_env Σ kn md).1 (arities_env Σ kn md').1.
  { apply arities_definitions. apply lookup_env_arities_env. }
  exact (proj1 (annotations_preserved _ _ _
    (answers_alike_arities_swap Σ kn md md') keep ok)).
Qed.

(** Replacement works in both directions, including on rejected blocks. *)
Theorem arities_swap Σ kn md md' defs :
  @guard_obligations nested_guard (arities_env Σ kn md') defs =
    @guard_obligations nested_guard (arities_env Σ kn md) defs.
Proof.
  have forward := answers_alike_arities_swap Σ kn md md'.
  have back := answers_alike_arities_swap Σ kn md' md.
  cbn [nested_guard guard_obligations]. unfold obligations.
  destruct (FixShape.skeleton_accepted (arities_env Σ kn md).1 defs) eqn:plan.
  - rw (skeleton_accepted_lookups _ _ _ plan (answers_alike_skeleton _ _ forward)).
    unfold FixShape.fix_obligation_list. now rw (fix_obligations_lookups _ _ _ plan forward).
  - destruct (FixShape.skeleton_accepted (arities_env Σ kn md').1 defs) eqn:plan'.
    + have h := skeleton_accepted_lookups _ _ _ plan' (answers_alike_skeleton _ _ back).
      congruence.
    + destruct (annotations (arities_env Σ kn md).1 defs) eqn:ok.
      * now rw (annotations_swap Σ kn md md' defs ok).
      * destruct (annotations (arities_env Σ kn md').1 defs) eqn:ok'; [|reflexivity].
        have h := annotations_swap Σ kn md' md defs ok'. congruence.
Qed.

Lemma outer_inputs kn d defs : check_outer kn d defs = true ->
  exists name ih u s, accepts kn d name ih u s defs = true.
Proof.
  unfold check_outer. destruct defs as [|outer [|other rest]]; try discriminate.
  destruct (BoundMinors.peel _ _ _) as [[|c rest]|]; try discriminate.
  destruct c.(decl_type); try discriminate.
  match goal with |- context [match ?t with tProd _ _ _ _ _ => _ | _ => _ end] =>
    destruct t end; try discriminate.
  match goal with |- context [match ?t with tProd _ _ _ _ _ => _ | _ => _ end] =>
    destruct t end; try discriminate.
  intro h. do 4 eexists. exact h.
Qed.

Lemma recover (Σ : global_env_ext) Γ defs :
  annotations Σ.1 defs = true -> recognized Σ Γ defs.
Proof.
  unfold annotations, check_reference.
  intros [[[blocks _]%andb_true_iff ok]%andb_true_iff _]%andb_true_iff.
  apply andb_true_iff in blocks as [tree source].
  apply check_block_sound in tree. apply check_block_sound in source.
  revert ok.
  destruct (reference defs) as [kn|]; [|discriminate].
  destruct (lookup_env Σ.1 kn) as [[cb|md]|] eqn:decl; try discriminate.
  destruct cb.(cst_universes) eqn:mono; try discriminate.
  destruct cb.(cst_body) as [b|] eqn:body; [|discriminate].
  destruct b; try discriminate.
  destruct mfix as [|d [|other rest]]; try discriminate.
  match goal with n : nat |- _ => destruct n end; try discriminate.
  intros [ty ok]%andb_true_iff. apply eqb_eq in ty.
  destruct (outer_inputs _ _ _ ok) as (name & ih & u & s & accepted).
  exists kn,d,name,ih,u,s. split; [|exact accepted].
  split; [exact tree|]. split; [exact source|]. exists cb.
  split; [exact (declared_constant_from_gen decl)|]. now repeat split.
Qed.

(** The two facts previously recovered from structural well-formedness
    of the entire environment. Both survive extension by a definition. *)
Record registration_facts (Σ : global_env) : SProp := {
  tree_small : declared_minductive Σ nm_target (finite_target nm_target rose_families) ->
    forall v, satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)) ->
    Ls.finite_completed Σ nm_target v 0 ∈ interp_sort v Sort.type0;
  constant_heads : forall kn cb, declared_constant Σ kn cb ->
    forall v γ, satisfies v (global_ext_constraints (Σ,cb.(cst_universes))) ->
    Ls.headok (Ls.genv_of Σ.(declarations)) v γ cb.(cst_type)
}.

Lemma initial_facts {cf : checker_flags} Σ (modeled : Ls.env_model Σ)
    (wellformed : @wf _ cf structural_guard_checker Σ) : registration_facts Σ.
Proof.
  constructor.
  - intros declared v valid. exact (small Σ modeled wellformed declared v valid).
  - intros k cb registered v γ valid.
    destruct (on_declared_constant wellformed registered) as [[_ [s [sorted _]]] _].
    destruct (fst (Ls.sound_in Σ cb.(cst_universes) Σ modeled wellformed eq_refl)
      [] _ _ sorted) as [_ [_ ok]].
    exact (ok v γ valid ttS).
Qed.

Section Sound.
Context {cf : checker_flags} (Σ : global_env) (φ : universes_decl)
  (modeled : Ls.env_model Σ) (Σ0 : global_env)
  (wellformed : @wf _ cf structural_guard_checker Σ0)
  (univs : Σ0.(universes) = Σ.(universes)) (facts : registration_facts Σ).
Let Σe := (Σ,φ).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).

(** The ambient induction and the local solution theorem include the
    interpretation through separate functors. Transport the induction
    hypotheses along their common lookups, without rechecking a subterm
    under the structural guard. *)
Lemma local_typing Γ t T : Ls.Pty Σe env Γ t T -> Pty Σe g Γ t T.
Proof.
  intros [scoped [member ok]]. split; [exact scoped|]. constructor.
  - intros v γ hv hγ.
    exact (transp2S (fun x X => x ∈ X) (repack_interp Σ v γ t) (repack_interp Σ v γ T)
      (member v γ hv (repack_context Σ v Γ γ hγ))).
  - intros v γ hv hγ.
    exact (repack_head Σ v t γ (ok v γ hv (repack_context Σ v Γ γ hγ))).
Qed.

Lemma local_context v Γ γ : Ls.sat_ctx env v γ Γ -> sat_ctx g v γ Γ.
Proof.
  induction Γ as [|a Γ rec] in γ |- *; [exact (fun _ => ttS)|].
  intros [rest [member value]]. split; [exact (rec _ rest)|].
  split; [exact (transpS (fun X => γ 0 ∈ X) (repack_interp Σ v _ _) member)|].
  destruct a.(decl_body) as [b|]; [|exact ttS].
  exact (trans value (repack_interp Σ v _ b)).
Qed.

Lemma global_solution v γ defs :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))) ->
  exS (list ZFSet) (uniqueS (Ls.fix_sol #|defs| (Ls.fix_tys env v γ defs) (Ls.fix_bods env v γ defs))).
Proof.
  assert (et : Ls.fix_tys env v γ defs ≡ fix_tys g v γ defs).
  { apply map_eqS. apply All_refl. intros d. constructor. apply repack_interp. }
  assert (eb : forall k vals, nth k (Ls.fix_bods env v γ defs) (fun _ => ∅) vals ≡
                              nth k (fix_bods g v γ defs) (fun _ => ∅) vals).
  { apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply repack_interp. }
  intros [l [hl hu]]. exists l. split.
  - exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl).
  - intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ et eb hl').
Qed.

Lemma head_lifts v γ t : headok g v γ (strip_lifts t) = headok g v γ t.
Proof. induction t; try reflexivity; [exact IHt|exact IHt2]. Qed.

(** The domain facts of a plain definition are those of its view: the
    bodies are the same, and the types differ by type lifts at the head. *)
Lemma view_dom_ok v γ outer :
  plain outer = true -> dom_ok g v γ [outer] -> dom_ok g v γ [view outer].
Proof.
  intros pl dom. destruct (plain_view _ pl) as [eb et].
  intros l hl hin k m inner hk hs hr.
  destruct k as [|k]; [|cbn in hk; lia].
  unfold fdty, fdbody in *. cbn [nth_error] in *.
  rw eb in hs. rw et in hr. rw eb et.
  assert (hr' : FixShape.relprods m outer.(dtype)).
  { destruct m; [reflexivity|]. cbn [RecursionSyntax.relprods] in hr |- *.
    now rw PCUICCumulativitySpec.strip_up_idem in hr. }
  assert (hin' : forall k, k < #|[outer]| -> nth k l ∅ ∈ interp g v γ (fdty [outer] k)).
  { intros [|j] hj; [|cbn in hj; lia]. have h := hin 0 hj.
    unfold fdty in h |- *. cbn [nth_error] in h |- *. rw et interp_strip_up in h. exact h. }
  have h := dom l hl hin' 0 m inner ltac:(cbn; lia) hs hr'.
  unfold fdty, fdbody in h. cbn [nth_error] in h.
  destruct m; [exact ttS|]. cbn [dom_sem] in h |- *.
  rw PCUICCumulativitySpec.strip_up_idem. exact h.
Qed.

(** Keep ordinary typing on the original definition. Only the semantic
    equations are transported to the view used for recognition. *)
Lemma recognized_solution Γ defs (R : context -> term -> term -> Type) :
  let P := Prop_local_conj R (Pty Σe g) in
  recognized Σe Γ defs ->
  forallb plain defs = true ->
  All (on_def_type (lift_typing1 P) Γ) defs ->
  All (on_def_body (lift_typing1 P) (fix_context defs) Γ) defs ->
  (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    dom_ok g v γ defs) ->
  forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  intros P (kn & d & name & ih & u & s & family & ok) plains types bodies dom v γ hv hγ.
  destruct family as (declared & source & cb & registered & mono & type_eq & body_eq).
  change (accepts kn d name ih u s (map view defs) = true) in ok.
  destruct defs as [|outer [|other rest]]; try discriminate.
  apply andb_true_iff in ok as [closed checked].
  assert (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
  { unfold global_ext_constraints in hv. now apply satisfies_union in hv as [_ hv]. }
  pose proof (constant_heads Σ facts kn cb registered v γ) as sorted.
  rw mono type_eq in sorted.
  pose proof (realized_with Σ modeled declared source v valid
    kn d cb registered mono type_eq body_eq closed γ (tree_small Σ facts declared v valid)
    (repack_head Σ v _ γ (sorted valid))) as env_ok.
  assert (hk : headok g v γ (view outer).(dtype)).
  { cbn [view dtype]. rw head_lifts.
    exact (ordinary_fix_headok Σe g R Γ [outer] types v γ hv hγ 0 ltac:(constructor)). }
  assert (hb : forall f, f ∈ interp g v γ (view outer).(dtype) ->
    interp g v (ctx_env 1 [f] γ) (view outer).(dbody) ∈ interp g v γ (view outer).(dtype)).
  { cbn [view dtype dbody]. intros f. rw !interp_strip_lifts. intro hf.
    refine (ordinary_fix_bodies Σe g R Γ [outer] bodies v γ hv hγ [f] eq_refl _ 0 ltac:(constructor)).
    intros [|k] below; [exact hf|cbn in below; lia]. }
  assert (hd : dom_ok g v γ [view outer]).
  { cbn [forallb] in plains. apply andb_true_iff in plains as [pl _].
    exact (view_dom_ok v γ outer pl (dom v γ hv hγ)). }
  pose proof (checked_headok rose_tree npo_ind [] [] kn [] name ih u Sort.type0
    s (view outer) d g v γ checked env_ok hk hd hb) as solved.
  change (exS (list ZFSet) (uniqueS
    (fix_sol 1 (fix_tys g v γ [view outer]) (fix_bods g v γ [view outer])))) in solved.
  assert (et : fix_tys g v γ [view outer] ≡ fix_tys g v γ [outer]).
  { cbn [fix_tys map view dtype]. rw interp_strip_lifts. reflexivity. }
  assert (eb : forall k vals, nth k (fix_bods g v γ [view outer]) (fun _ => ∅) vals ≡
                              nth k (fix_bods g v γ [outer]) (fun _ => ∅) vals).
  { intros [|k] vals; [|reflexivity]. cbn [fix_bods map nth view dbody].
    rw interp_strip_lifts. reflexivity. }
  destruct solved as [l [hl hu]]. exists l. split.
  - exact (fix_sol_ext _ _ _ _ _ _ et eb hl).
  - intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
Qed.

Lemma nested_solutions : Ls.guard_solutions Σe env nested_guard.
Proof.
  intros Γ defs prems.
  destruct prems as (ctx & admitted & types & bodies & wff & obs & doms).
  destruct (FixShape.skeleton_accepted Σe.1 defs) eqn:plan.
  - refine (Ls.structural_solution Σ φ Σ0 modeled wellformed univs
      nested_guard Γ defs (fun d => le_n _) _).
    refine (ctx, (_, (types, (bodies, (wff, (_, doms)))))).
    + exact admitted.
    + cbn [nested_guard guard_obligations] in obs.
      unfold obligations in obs. now rw plan in obs.
  - have annot := @typed_annotations cf Σe Γ defs _ plan (fun _ h => fst (fst h)) obs.
    have checked := recover Σe Γ defs annot.
    assert (plains : forallb plain defs = true).
    { unfold annotations in annot. now apply andb_true_iff in annot as [_ ?]. }
    constructor. intros v γ hv hγ. apply global_solution.
    pose (R := @typing cf nested_guard Σe).
    pose (P := Prop_local_conj R (Pty Σe g)).
    assert (ty : All (on_def_type (lift_typing1 P) Γ) defs).
    { eapply All_impl; [exact types|]. intros x h.
      eapply lift_typing_impl; [exact h|]. intros t T [ht hT]. exact (ht,local_typing _ _ _ hT). }
    assert (bd : All (on_def_body (lift_typing1 P) (fix_context defs) Γ) defs).
    { eapply All_impl; [exact bodies|]. intros x h.
      eapply lift_typing_impl; [exact h|]. intros t T [ht hT]. exact (ht,local_typing _ _ _ hT). }
    assert (dom : forall w δ, satisfies w (global_ext_constraints Σe) -> sat_ctx g w δ Γ ->
      dom_ok g w δ defs).
    { refine (typed_dom_ok (gc := nested_guard) Σe g Γ defs (fun d => le_n _) _).
      eapply All_impl; [exact doms|]. intros ob h. exact (h.1, local_typing _ _ _ h.2.1). }
    exact (recognized_solution Γ defs R checked plains ty bd dom v γ hv (local_context v Γ γ hγ)).
Qed.

Theorem nested_sound_over :
  @Ls.sound_par cf nested_guard Σe env ×
  (forall Γ t T, @typing cf nested_guard Σe Γ t T -> Ls.PtyX Σe env Γ t T).
Proof.
  exact (Ls.sound_in_guard Σ φ Σ0 modeled wellformed univs
    nested_guard (nested_rejects_cofix Σe) nested_solutions).
Qed.

End Sound.

Section Base.
Context {cf : checker_flags} (Σ : global_env) (φ : universes_decl)
  (modeled : Ls.env_model Σ) (wellformed : @wf _ cf structural_guard_checker Σ).
Let Σe := (Σ,φ).
Let env := Ls.genv_of Σ.(declarations).

Theorem nested_sound :
  @Ls.sound_par cf nested_guard Σe env ×
  (forall Γ t T, @typing cf nested_guard Σe Γ t T -> Ls.PtyX Σe env Γ t T).
Proof.
  exact (nested_sound_over Σ φ modeled Σ wellformed eq_refl (initial_facts Σ modeled wellformed)).
Qed.

Theorem typing_sound Γ t T :
  @typing cf nested_guard Σe Γ t T -> Ls.PtyX Σe env Γ t T.
Proof. exact (snd nested_sound Γ t T). Qed.

Theorem conversion_sound Γ t u A :
  @convSpec0 cf nested_guard (@typing cf nested_guard) Σe Γ t u A -> Ls.Pcm Σe env Γ t u A.
Proof. exact (snd (fst (fst nested_sound)) Γ t u A). Qed.
(** In particular no closed derivation inhabits a type interpreted
    as the empty set at a valid valuation. *)
Corollary no_empty_inhabitant t T :
  @typing cf nested_guard Σe [] t T ->
  forall v γ, satisfies v (global_ext_constraints Σe) ->
    Ls.interp env v γ T ≡ ∅ -> FalseS.
Proof.
  intro ht. destruct (typing_sound _ _ _ ht) as [[_ [mem _]] _].
  intros v γ hv empty.
  exact (ZFinempty _ (transpS (fun X => Ls.interp env v γ t ∈ X) empty
    (mem v γ hv ttS))).
Qed.
End Base.
End ModelGlobalGuard.
