(* Distributed under the terms of the MIT license. *)
(** Mutual blocks with no calls. Classify them on the common skeleton,
    then check binder removal on the full annotations of every member. *)
From Stdlib Require Import ssreflect ssrbool Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICRecursionSyntaxLemmas PCUICGuardSpecification PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus
  PCUICInduction PCUICInstConv PCUICRecursionSyntax PCUICUnivSubst
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextInsertion PCUICLiftSubst
  PCUICBodyWeakeningEnv PCUICReflect PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect PCUICNestedStructural
  PCUICListMethodCorrect TemplateStructuralGuard TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".

Module Nonrecursive.
Import FixShape ClosedBlock.
Module Old := MethodStructural.

(** A substitution for the ambient variables cannot create or remove
    references to the intervening mutual binders. *)
Lemma lifted_free t k n h :
  noccur_plain_idx (h + k) n (lift (k + n) h t).
Proof.
  induction t using term_forall_list_ind in h |- *; cbn in *;
    autorewrite with map; try reflexivity.
  1: { destruct (Nat.leb_spec h n0); cbn; apply/orP;
      [right; apply Nat.leb_le|left; apply Nat.ltb_lt]; lia. }
  all: unfold test_def, map_def, map_def_su, map_branch_k in *; cbn in *; autorewrite with map;
    rw ?Nat.add_assoc; solve_all; try easy; eauto.
Qed.

Lemma free_inst t k n σ :
  noccur_plain_idx k n (inst (up (k + n) σ) t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  1: { unfold up. destruct (Nat.leb_spec (k + n) n0); [|cbn; now rw (proj2 (Nat.leb_gt _ _) H)].
    rw -lift0_rename.
    rw (lifted_free _ k n 0) orb_true_r. reflexivity. }
  all: unfold test_def, map_def, map_def_su in *; cbn in *; autorewrite with map;
    rw ?inst_up_up ?Nat.add_assoc; solve_all; try easy;
    repeat progress (f_equal; solve_all; try solve [rw inst_up_up Nat.add_assoc; auto]).
Qed.

Lemma free_su t k n u :
  noccur_plain_idx k n (subst_instance u t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  all: unfold test_def, map_def, map_def_su in *; cbn in *; autorewrite with map;
    solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Definition free (mf : mfixpoint) :=
  forallb (fun d => noccur_plain_idx 0 #|mf| d.(dbody)) mf.
Definition independent mf := free (map guard_skeleton_def mf).

Lemma independent_inst mf σ :
  independent (inst_mfix mf σ) = independent mf.
Proof.
  unfold independent. rw guard_skeleton_inst_mfix.
  unfold free, inst_mfix. rw forallb_map length_map.
  apply forallb_ext. intro d. apply (free_inst _ 0).
Qed.

Lemma independent_su mf u :
  independent (subst_instance_mfix mf u) = independent mf.
Proof.
  unfold independent. rw guard_skeleton_subst_instance_mfix.
  unfold free, subst_instance_mfix. rw forallb_map length_map.
  apply forallb_ext. intro d. apply free_su.
Qed.

(** The type of a well-formed member has a telescope. A bare variable
    would let substitution introduce a fresh outer lift. Refuse that
    shape and any annotation that still mentions a recursive binder. *)
Definition valid n (d : def sort term) :=
  match (canonical_def d).(dtype) with
  | tRel _ => false
  | _ => avoids_binders n 0 d.(dbody)
  end.

Definition entry n (d : def sort term) :=
  if valid n d then
    mk_fix_obligation [] (remove_binders n 0 d.(dbody))
      (canonical_def d).(dtype) (canonical_def d).(dsort)
  else annotation_mismatch.

Definition steps (mf : mfixpoint) := map (entry #|mf|) mf.
Definition accepts Σ mf := independent mf || Old.accepts Σ mf.
Definition obligations Σ mf := if independent mf then steps mf else Old.obligations Σ mf.

Lemma entry_free n d : valid n d = true -> avoids_binders n 0 d.(dbody) = true.
Proof. unfold valid. destruct (dtype (canonical_def d)); auto; discriminate. Qed.

Lemma entry_inst n d σ : valid n d = true ->
  entry n (map_def (inst σ) (inst (up n σ)) d) = inst_ob σ (entry n d).
Proof.
  intro ok. have lifted := lift_remove_binders _ _ _ (entry_free _ _ ok).
  unfold entry. rw ok. unfold valid, canonical_def in *.
  cbn [map_def map_def_su dbody dtype dsort inst_ob ob_ctx ob_term ob_type ob_sort length] in *.
  have body : inst (up n σ) d.(dbody) = lift0 n (inst σ (remove_binders n 0 d.(dbody))).
  { rw (inst_ext _ _ (@up_Upn n σ) d.(dbody)) -{1}lifted inst_upn_lift. reflexivity. }
  rw body.
  unfold avoids_binders, inst_ob. cbn [ob_ctx ob_term ob_type ob_sort length].
  rw remove_binders_lift eqb_refl (inst_ext _ _ (up_0 σ)).
  rw strip_up_s_inst.
  revert ok. generalize (dtype d) (dsort d).
  intros t. induction t; intros level ok; try discriminate; try reflexivity.
  all: try solve [apply IHt; exact ok].

Qed.

Lemma entry_su n d u : valid n d = true ->
  entry n (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u) d) =
  si_ob u (entry n d).
Proof.
  intro ok. have lifted := lift_remove_binders _ _ _ (entry_free _ _ ok).
  unfold entry. rw ok. unfold valid, canonical_def in *.
  cbn [map_def_su dbody dtype dsort] in *.
  have body : subst_instance u d.(dbody) = lift n 0 (subst_instance u (remove_binders n 0 d.(dbody))).
  { rw -{1}lifted subst_instance_lift. reflexivity. }
  rw body strip_su. unfold avoids_binders. rw remove_binders_lift eqb_refl.
  destruct (RecursionSyntax.strip_up_s (dtype d) (dsort d)) as [t s].
  destruct t; try discriminate; reflexivity.
Qed.

Lemma transfer Σ Σ' mf :
  answers_alike Σ Σ' lookup_ind -> accepts Σ mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  unfold accepts, obligations. destruct (independent mf); [easy|].
  exact (Old.transfer _ _ _).
Qed.

Lemma raised Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf' = accepts Σ mf /\ obligations Σ mf' = obligations Σ mf.
Proof.
  destruct (Old.raised Σ _ _ h) as [test obs].
  have sk : independent mf' = independent mf.
  { unfold independent. now rw !map_guard_skeleton (raised_mfix_skeleton _ _ h). }
  have len : #|mf'| = #|mf| by (symmetry; exact (Forall2_length h)).
  unfold accepts, obligations, steps. rw sk test obs len.
  rw (raised_mfix_map (entry #|mf|) _ _ (fun _ _ => eq_refl) h). now split.
Qed.

Lemma valid_steps {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) Γ mf :
  All (on_obligation (@typing cf gc Σ) Γ) (steps mf) ->
  forall d, In d mf -> valid #|mf| d = true.
Proof.
  unfold steps. generalize #|mf|. intros n ty.
  induction mf as [|a l ih]; [inversion 1|].
  inversion ty as [|? ? [typed _] rest]; subst.
  intros d [<-|inside]; [|exact (ih rest d inside)].
  unfold entry in typed. destruct (valid n a); [reflexivity|].
  exact (False_rect _ (typing_annotation_mismatch typed)).
Qed.

Lemma nested_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : @wf pc cf gc Σ) mf σ :
  accepts Σ.1 mf = true -> accepts Σ.1 (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. rw independent_inst. destruct (independent mf).
  - intros _. split; [reflexivity|]. intros Γ ty.
    unfold steps, inst_mfix. rw length_map !map_map.
    apply map_ext_in. intros d member. apply entry_inst. exact (valid_steps Σ Γ mf ty d member).
  - exact (Old.nested_inst (gc:=gc) Σ well mf σ).
Qed.

Lemma nested_su {gc : GuardChecker} (Σ : global_env_ext) mf u :
  accepts Σ.1 mf = true -> accepts Σ.1 (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. rw independent_su. destruct (independent mf).
  - intros _. split; [reflexivity|]. intros cf Γ ty.
    unfold steps, subst_instance_mfix. rw length_map !map_map.
    apply map_ext_in. intros d member. apply entry_su. exact (valid_steps Σ Γ mf ty d member).
  - exact (Old.nested_su (gc:=gc) Σ mf u).
Qed.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co Γ defs =>
       if co then false else free (map template_guard_definition defs) ||
         @template_guard Old.template u decl retro ds false Γ defs |}.
End Nonrecursive.
