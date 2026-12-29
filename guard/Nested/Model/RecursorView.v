(* Distributed under the terms of the MIT license. *)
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

From MetaRocq.PCUIC Require Import PCUICInstTyp PCUICRenameConv.
From MetaRocq.SetModel Require Import Nonrecursive.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuardCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShapeNameless PCUICNestedMatchesCorrect
  PCUICNestedStructuralCorrect PCUICNestedMatches PCUICListMethod.
From MetaRocq.PCUIC Require Import PCUICEquality.
From Equations.Prop Require Import DepElim.
Module RecursorView.
Import FixShape Nonrecursive.

(** Only expose a rule at an application of an explicit method to a
    variable bound inside the recursor. Keep every recursive reference.
    Checking for a recursive occurrence before inspecting a head prevents
    substitution for an ambient variable from creating a new redex. *)
Definition local k t :=
  match t with tRel i => Nat.ltb i k | _ => false end.

Definition apply_rule k n na s r A B f x :=
  let original := tApp na s r A B f x in
  if local k x && negb (noccur_plain_idx k n f) then
    match f with
    | tLambda _ _ _ dom _ b =>
      if noccur_plain_idx k n dom then b{0 := x} else original
    | _ => original end
  else original.

Fixpoint rule k n t :=
  if noccur_plain_idx k n t then t else
  match t with
  | tApp na s r A B f x => apply_rule k n na s r A B (rule k n f) x
  | _ => t end.

Fixpoint view k n t :=
  if noccur_plain_idx k n t then t else
  match t with
  | tLambda na s r A B b => tLambda na s r A B (view (S k) n b)
  | tCase ci p a bs =>
    tCase ci p a (map (fun b =>
      {| bcontext := b.(bcontext); bbody := rule (#|b.(bcontext)| + k) n b.(bbody) |}) bs)
  | _ => t end.

Definition block (mf : mfixpoint) := map (map_def (@id term) (view 0 #|mf|)) mf.

Lemma local_inst k n x σ : local k (inst (up (k+n) σ) x) = local k x.
Proof.
  destruct x; try reflexivity. cbn [inst]. unfold up.
  destruct (Nat.leb_spec (k+n) n0); [|reflexivity].
  rw -lift0_rename. cbn [local]. rw (proj2 (Nat.ltb_ge n0 k) ltac:(lia)).
  destruct (σ (n0 - (k+n))); try reflexivity. cbn. now apply Nat.ltb_ge; lia.
Qed.

Lemma apply_inst k n na s r A B f x σ :
  let τ := up (k+n) σ in
  apply_rule k n na s r (inst τ A) (inst (up 1 τ) B) (inst τ f) (inst τ x) =
    inst τ (apply_rule k n na s r A B f x).
Proof.
  cbn zeta. unfold apply_rule. rw local_inst free_inst.
  destruct (local k x); [|reflexivity]. destruct (noccur_plain_idx k n f) eqn:free; [reflexivity|].
  destruct f; try reflexivity.
  - cbn in free. apply orb_false_iff in free as [_ bound]. cbn [andb negb inst]. unfold up. now rw bound.
  - cbn [inst]. rw free_inst. destruct (noccur_plain_idx k n f1); [|reflexivity].
    rw subst10_inst. now rw inst_up_Up.
Qed.

Lemma rule_eq k n t : rule k n t =
  if noccur_plain_idx k n t then t else
  match t with
  | tApp na s r A B f x => apply_rule k n na s r A B (rule k n f) x
  | _ => t end.
Proof. now destruct t. Qed.

Lemma view_eq k n t : view k n t =
  if noccur_plain_idx k n t then t else
  match t with
  | tLambda na s r A B b => tLambda na s r A B (view (S k) n b)
  | tCase ci p a bs =>
    tCase ci p a (map (fun b =>
      {| bcontext := b.(bcontext); bbody := rule (#|b.(bcontext)| + k) n b.(bbody) |}) bs)
  | _ => t end.
Proof. now destruct t. Qed.

Ltac bound_rel :=
  match goal with free : noccur_plain_idx _ _ (tRel _) = false |- _ =>
    cbn in free; apply orb_false_iff in free as [_ bound]; cbn [inst]; unfold up; rw bound; reflexivity end.

Lemma rule_inst k n t σ :
  rule k n (inst (up (k+n) σ) t) = inst (up (k+n) σ) (rule k n t).
Proof.
  induction t using term_forall_list_ind; try reflexivity;
    match goal with |- rule _ _ ?y = inst _ (rule _ _ ?x) =>
      rw [LHS](rule_eq k n y); rw (rule_eq k n x) free_inst end;
    match goal with |- context [if noccur_plain_idx _ _ ?t then _ else _] =>
      destruct (noccur_plain_idx k n t) eqn:free; [reflexivity|] end; try reflexivity.
  - bound_rel.
  - cbn [inst]. rw IHt3. apply apply_inst.
Qed.

Lemma view_inst k n t σ :
  view k n (inst (up (k+n) σ) t) = inst (up (k+n) σ) (view k n t).
Proof.
  induction t in k |- * using term_forall_list_ind; try reflexivity;
    match goal with |- view _ _ ?y = inst _ (view _ _ ?x) =>
      rw [LHS](view_eq k n y); rw (view_eq k n x) free_inst end;
    match goal with |- context [if noccur_plain_idx _ _ ?t then _ else _] =>
      destruct (noccur_plain_idx k n t) eqn:free; [reflexivity|] end; try reflexivity.
  - bound_rel.
  - cbn [inst]. now rw !inst_up_up IHt3.
  - cbn [inst]. f_equal. rw !map_map. apply map_ext. intro b.
    unfold inst_branch. cbn.
    f_equal. rw !inst_up_up Nat.add_assoc rule_inst. reflexivity.
Qed.

Lemma block_inst mf σ : block (inst_mfix mf σ) = inst_mfix (block mf) σ.
Proof.
  unfold block, inst_mfix. rw !length_map !map_map.
  apply map_ext. intros [na T b i s]. cbn.
  have h := view_inst 0 #|mf| b σ. cbn in h. unfold map_def. cbn. now rw h.
Qed.

Lemma apply_su k n na (s r : sort) (A B f x : term) (u : Instance.t) :
  apply_rule k n na s@[u] r@[u] A@[u] B@[u] f@[u] x@[u] =
    (apply_rule k n na s r A B f x)@[u].
Proof.
  unfold apply_rule.
  have loc : local k x@[u] = local k x by destruct x.
  rw loc free_su. destruct (local k x && _); [|reflexivity].
  destruct f; try reflexivity. cbn. rw free_su.
  destruct (noccur_plain_idx k n f1); [|reflexivity].
  unfold subst10. now rw subst_instance_subst.
Qed.

Lemma rule_su k n (t : term) (u : Instance.t) : rule k n t@[u] = (rule k n t)@[u].
Proof.
  induction t in k |- * using term_forall_list_ind;
    match goal with |- rule _ _ ?y = _ => rw [LHS](rule_eq k n y) free_su end;
    match goal with |- context [if noccur_plain_idx _ _ ?t then _ else _] =>
      rw (rule_eq k n t); destruct (noccur_plain_idx k n t); [reflexivity|] end; try reflexivity.
  cbn. rw IHt3. apply apply_su.
Qed.

Lemma view_su k n (t : term) (u : Instance.t) : view k n t@[u] = (view k n t)@[u].
Proof.
  induction t in k |- * using term_forall_list_ind;
    match goal with |- view _ _ ?y = _ => rw [LHS](view_eq k n y) free_su end;
    match goal with |- context [if noccur_plain_idx _ _ ?t then _ else _] =>
      rw (view_eq k n t); destruct (noccur_plain_idx k n t); [reflexivity|] end; try reflexivity.
  - cbn. now rw IHt3.
  - cbn. f_equal. rw !map_map. apply map_ext. intro b. cbn. unfold map_branch. cbn. now rw ?length_map rule_su.
Qed.

Lemma block_su mf u : block (subst_instance_mfix mf u) = subst_instance_mfix (block mf) u.
Proof.
  unfold block, subst_instance_mfix. rw !length_map !map_map.
  apply map_ext. intros [na T b i s]. unfold map_def_su, map_def. cbn. now rw view_su.
Qed.

Lemma free_nl t k n : noccur_plain_idx k n (nl t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  all: unfold test_def, map_def_anon, nl_branch in *; cbn in *; autorewrite with map;
    solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma apply_nl k n na s r A B f x :
  apply_rule k n (anonymize na) s r (nl A) (nl B) (nl f) (nl x) =
    nl (apply_rule k n na s r A B f x).
Proof.
  unfold apply_rule. have loc : local k (nl x) = local k x by destruct x.
  rw loc free_nl. destruct (local k x && _); [|reflexivity].
  destruct f; try reflexivity. cbn. rw free_nl.
  destruct (noccur_plain_idx k n f1); [|reflexivity]. unfold subst10. now rw nl_subst.
Qed.

Lemma rule_nl k n t : rule k n (nl t) = nl (rule k n t).
Proof.
  induction t using term_forall_list_ind;
    match goal with |- rule _ _ ?y = nl (rule _ _ ?x) =>
      rw [LHS](rule_eq k n y) free_nl (rule_eq k n x);
      destruct (noccur_plain_idx k n x); [reflexivity|] end; try reflexivity.
  cbn. rw IHt3. apply apply_nl.
Qed.

Lemma view_nl k n t : view k n (nl t) = nl (view k n t).
Proof.
  induction t in k |- * using term_forall_list_ind;
    match goal with |- view _ _ ?y = nl (view _ _ ?x) =>
      rw [LHS](view_eq k n y) free_nl (view_eq k n x);
      destruct (noccur_plain_idx k n x); [reflexivity|] end; try reflexivity.
  - cbn. now rw IHt3.
  - cbn. f_equal. rw !map_map. apply map_ext. intro b. cbn. now rw length_map rule_nl.
Qed.

Lemma block_names mf mf' idx :
  upto_names (tFix mf idx) (tFix mf' idx) ->
  map guard_skeleton_def (block mf) = map guard_skeleton_def (block mf').
Proof.
  unfold block. rw !map_map. intro same.
  have len : #|mf| = #|mf'|.
  { have h := guard_skeleton_upto_names _ _ _ same.
    apply (f_equal (@length _)) in h. now rw !length_map in h. }
  rw len. clear len. generalize #|mf'|. intro n.
  unfold upto_names in same. depelim same. unfold eq_mfixpoint in e.
  induction e as [|d d' l l' [hty [hbo [[hr] [[hn] [hs]]]]] _ IH]; cbn; [done|].
  f_equal; [|exact IH].
  unfold guard_skeleton_def, skeleton_def, map_def_anon, map_def, map_def_su. cbn.
  f_equal; try (unfold eq_binder_annot in hn; unfold anonymize, map_binder_annot; now rw hn); try congruence.
  all: rw -!TemplateFixElimGuardCorrect.TemplateFixElimGuardLayout.SyntaxReadback.annotation_skeleton_nl.
  all: try solve [now rw (nl_upto_names_gen _ _ _ hty)].
  all: now rw -!view_nl (nl_upto_names_gen _ _ _ hbo).
Qed.

Lemma block_raised mf mf' (h : raised_mfix mf mf') :
  raised_mfix (block mf) (block mf').
Proof.
  unfold block. rw (Forall2_length h). generalize #|mf'|. intro n.
  induction h as [|d d' l l' step rest ih]; cbn; constructor; [|exact ih].
  destruct step as [->|[s ->]]; [now left|right; now exists s].
Qed.

(** The view keeps the leading abstractions of a body and never turns
    what follows them into an abstraction or a variable: the depth of a
    definition is that of its view. *)
Lemma view_depth t : forall k n T,
  PCUICGuardDepth.matched_depth (view k n t) T = PCUICGuardDepth.matched_depth t T.
Proof.
  induction t using term_forall_list_ind; intros lvl bnd T; try reflexivity;
    rw (view_eq lvl bnd);
    match goal with |- context [if noccur_plain_idx _ _ ?t then _ else _] =>
      destruct (noccur_plain_idx lvl bnd t); [reflexivity|] end; try reflexivity.
  cbn. destruct (head_prod T); [|reflexivity]. f_equal. apply IHt3.
Qed.

Lemma block_depth mf :
  map PCUICGuardDepth.def_depth (block mf) = map PCUICGuardDepth.def_depth mf.
Proof.
  unfold block. rw map_map. apply map_ext. intro d.
  unfold PCUICGuardDepth.def_depth. cbn. apply view_depth.
Qed.

Lemma depth_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : @wf pc cf gc Σ) mf σ :
  Nonrecursive.accepts Σ.1 (block mf) = true ->
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (Nonrecursive.obligations Σ.1 (block mf)) ->
    map PCUICGuardDepth.def_depth (inst_mfix mf σ) = map PCUICGuardDepth.def_depth mf.
Proof.
  intros ok Γ ty. have h := Nonrecursive.depth_inst Σ well (block mf) σ ok Γ ty.
  rw -block_inst !block_depth in h. exact h.
Qed.

Definition decision (Σ : global_env_ext) (_ : context) mf :=
  Nonrecursive.accepts Σ.1 (block mf).

Definition checker : GuardChecker :=
  {| guard := fun k Σ Γ mf =>
       match k with Fix => decision Σ Γ mf = true | CoFix => False end;
     guard_obligations := fun Σ mf => Nonrecursive.obligations Σ.1 (block mf);
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Theorem correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. change (Nonrecursive.accepts Σ.1 (block mf') = true).
      now rw (proj1 (Nonrecursive.raised Σ.1 _ _ (block_raised _ _ h))).
    + intros Σ Γ mf mf' i same ok.
      change (Nonrecursive.accepts Σ.1 (block mf') = true).
      unfold Nonrecursive.accepts, independent, MethodStructural.accepts, ListMethod.extra,
        OpenStructural.accepts, OpenStructural.test, NestedStructural.accepts, skeleton_accepted.
      rw -(block_names _ _ _ same). exact ok.
    + intros Σ Σ' Γ mf agree ok. exact (proj1 (transfer _ _ _ (answers_alike_agree _ _ agree) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj1 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. cbn [checker guard]. unfold decision.
      rw block_su. exact (proj1 (nested_su (gc:=checker) Σ _ u ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. cbn [checker guard]. unfold decision.
      rw block_inst. exact (proj1 (nested_inst (gc:=checker) Σ well _ σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      cbn [checker guard]. unfold decision.
      rw block_inst. exact (proj1 (nested_inst (gc:=checker) Σ well _ (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (transfer _ _ _ (answers_alike_inductive _ _ keep) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros Σ kn md md' Γ mf ok. exact (proj2 (transfer _ _ _ (answers_alike_arities_swap Σ kn md md') ok)).
    + intros Σ Γ mf u decl ok ty. cbn [checker guard_obligations]. rw block_su.
      exact (proj2 (nested_su (gc:=checker) Σ _ u ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. cbn [checker guard_obligations]. rw block_inst.
      exact (proj2 (nested_inst (gc:=checker) Σ well _ σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst. cbn [checker guard_obligations]. rw block_inst.
      exact (proj2 (nested_inst (gc:=checker) Σ well _ (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok h. exact (proj2 (raised Σ.1 _ _ (block_raised _ _ h))).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u univs _. exact (PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ ok ty. exact (depth_inst (gc:=checker) Σ well mf σ ok Γ ty).
    + intros Σ Γ mf f _. exact (PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' _ h. exact (PCUICGuardDepth.def_depth_raise mf mf' h).
    + intros pc Σ well Γ mf _ _. exact (PCUICGuardDepth.def_depth_shape mf).
Qed.

End RecursorView.
