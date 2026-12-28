(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICNamelessDef PCUICInduction PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv
  PCUICRenameConv PCUICRecursionSyntax PCUICUnivSubst PCUICAnnotationSkeleton
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextSubst PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICNestedListGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness TemplateConversionFoundations
  TemplateCheckCompleteness TemplateRecovery TemplateStaged TemplateDirectCheckEliminations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedMatches PCUICNestedStructuralCorrect.
Module OpenStructural.
Module Base := NestedStructural.
Import FixShape ClosedBlock TemplateConversionContexts NestedMatches.

Definition test Σ mf := check (Base.read Σ) (map guard_skeleton_def mf).
Definition accepts Σ mf :=
  Base.accepts Σ mf || match test Σ mf with Some _ => true | _ => false end.
Definition obligations Σ mf :=
  if Base.accepts Σ mf then Base.obligations Σ mf else
  match check (lookup_ind Σ) (map canonical_def mf) with
  | Some obs => obs | None => [annotation_mismatch] end.
Definition checker : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => accepts Σ.1 mf = true | CoFix => False end;
     guard_obligations := fun Σ => obligations Σ.1;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.
Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co Γ defs =>
      @template_guard Base.template u decl retro ds co Γ defs ||
      if co then false else
      match check (template_guard_lookup ds) (map template_guard_definition defs) with
      | Some _ => true | None => false end |}.

Lemma disjoint Σ mf obs : test Σ mf = Some obs -> Base.accepts Σ mf = false.
Proof.
  unfold test, Base.accepts, skeleton_accepted. intro ok.
  rw -(fix_obligations_without_projections _ _) (incompatible _ _ _ ok).
  destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & ->).
  destruct (root _ _ _ ch) as (ci & p & z & b & -> & valid & tail).
  destruct (case_view _ _ _ _ _ valid) as [_ [_ [_ [_ [_ [_ [_ zero]]]]]]].
  unfold Base.nested, Base.dependencies, Base.keys.
  destruct (def_kn d); [|now rw andb_false_r].
  rw bod. unfold NestedListGuard.leaf_doms. cbn [map]. rw zero.
  destruct (bbody b) eqn:body; try discriminate; cbn [NestedListGuard.leaves concat app map]; now rw andb_false_r.
Qed.

Lemma usable_unary i m : unary i m = true -> Base.usable m = true.
Proof.
  intro h. destruct (unary_view _ _ h) as (_ & _ & b & z & s & a & hi & _ & kel & _).
  apply usable_spec. exists b. split; [eapply nth_error_In; exact hi|exact kel].
Qed.

Lemma keep_check lk lk' mf obs :
  (forall kn m, lk kn = Some m -> Base.usable m = true -> lk' kn = Some m) ->
  check lk mf = Some obs -> check lk' mf = Some obs.
Proof.
  intros keep ok. destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & ->).
  cbn [check]. rw ar typ bod. cbn [ty]. rw (keep _ _ lk0 (usable_unary _ _ un)).
  cbn [obind]. now rw rel eqb_refl un ch.
Qed.

Lemma transfer Σ Σ' mf :
  answers_alike Σ Σ' lookup_ind -> accepts Σ mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intros keep. unfold accepts, obligations.
  destruct (Base.accepts Σ mf) eqn:old.
  - intros _. destruct (PCUICNestedStructuralCorrect.transfer _ _ _ keep old) as [yes eq].
    now rw yes eq.
  - unfold test. destruct (check _ _) eqn:ok; [|discriminate].
    have next : test Σ' mf = Some l.
    { eapply keep_check; [|exact ok]. intros kn m lk usable_m.
      unfold Base.read, skeleton_lookup_ind. rw (read_kept _ _ keep _ _ lk usable_m). exact lk. }
    rw (disjoint _ _ _ next). unfold test in next. rw next. intros _. split; [reflexivity|].
    destruct (check_view _ _ _ ok) as
      (d & na & sa & sc & i & n & s & r & A & B & t & m & ls & eq & ar & typ & bod & lk0 & un & rel & ch & _).
    have same := read_kept _ _ keep _ _ lk0 (usable_unary _ _ un).
    destruct mf as [|x [|]]; try discriminate. injection eq as <-.
    cbn [guard_skeleton_def skeleton_def dtype map_def_anon map_def_su] in typ.
    rw -(skeleton_strip_up (dtype x)) in typ.
    cbn [map check canonical_def dtype rarg dbody]. rw RecursionSyntax.strip_up_s_fst.
    destruct (rarg x); [|reflexivity].
    destruct (RecursionSyntax.strip_up (dtype x)); try reflexivity.
    match type of typ with context [tProd _ _ _ ?D _] => destruct D end; try reflexivity. injection typ; intros; subst.
    now rw same.
Qed.

Lemma raised Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf' = accepts Σ mf /\ obligations Σ mf' = obligations Σ mf.
Proof.
  have sk : map guard_skeleton_def mf' = map guard_skeleton_def mf.
  { now rw !map_guard_skeleton (raised_mfix_skeleton _ _ h). }
  have same : map canonical_def mf' = map canonical_def mf.
  { apply raised_mfix_map; [intros s d; reflexivity|exact h]. }
  destruct (PCUICNestedStructuralCorrect.raised Σ _ _ h) as [a b].
  unfold accepts, test, obligations. now rw sk same a b.
Qed.

Lemma canonical_inst lk mf obs σ :
  check lk (map canonical_def mf) = Some obs ->
  check lk (map canonical_def (inst_mfix mf σ)) = Some (map (inst_ob σ) obs).
Proof.
  intros ok. rw -(check_inst _ _ _ σ ok).
  destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & eq & ar & typ & bod & lk0 & un & rel & ch & _).
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  cbn [canonical_def dtype] in typ.
  unfold inst_mfix. rw !map_map length_map. f_equal. cbn [map]. f_equal.
  unfold canonical_def, map_def. cbn [dtype dsort dname dbody rarg].
  rw strip_up_s_inst.
  destruct (RecursionSyntax.strip_up_s _ _) as [X u] eqn:xx. cbn in typ. subst X. reflexivity.
Qed.

Section Laws.
Local Existing Instance checker.
Lemma nested_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : wf Σ) mf σ :
  accepts Σ.1 mf = true ->
  accepts Σ.1 (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (typing Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations.
  destruct (Base.accepts Σ.1 mf) eqn:old.
  - intros _. destruct (PCUICNestedStructuralCorrect.nested_inst Σ well mf σ old) as [yes ho].
    rw yes. split; [reflexivity|]. intros Γ ty.
    exact (ho Γ ty).
  - unfold test. destruct (check _ _) eqn:ok; [|discriminate].
    have next : test Σ.1 (inst_mfix mf σ) = Some (map
        (inst_ob (fun i => PCUICNamelessDef.nl (annotation_skeleton (σ i)))) l).
    { unfold test. rw guard_skeleton_inst_mfix. now apply check_inst. }
    rw (disjoint _ _ _ next). unfold test in next. rw next.
    intros _. split; [reflexivity|]. intros Γ ty.
    destruct (check _ (map canonical_def mf)) as [obs|] eqn:e.
    + now rw (canonical_inst _ _ _ σ e).
    + inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)).
Qed.
Lemma depth_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : wf Σ) mf σ :
  accepts Σ.1 mf = true ->
  forall Γ, All (on_obligation (typing Σ) Γ) (obligations Σ.1 mf) ->
    map PCUICGuardDepth.def_depth (inst_mfix mf σ) = map PCUICGuardDepth.def_depth mf.
Proof.
  unfold accepts, obligations. destruct (Base.accepts Σ.1 mf) eqn:old.
  - intros _ Γ ty. exact (PCUICNestedStructuralCorrect.depth_inst Σ well mf σ old Γ ty).
  - intros _ Γ hty. destruct (check _ (map canonical_def mf)) as [obs|] eqn:e;
      [|inversion hty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    destruct (check_view _ _ _ e) as
      (d & na & sa & sc & i & n & s & r & A & B & t & m & l & eq & ar & typ & bod & _).
    destruct mf as [|x [|]]; try discriminate. injection eq as <-.
    cbn [canonical_def dtype dbody] in typ, bod. rw RecursionSyntax.strip_up_s_fst in typ.
    unfold inst_mfix. cbn [map]. f_equal.
    apply (PCUICStructuralGuardCorrect.def_depth_inst_one x σ _ _ _ _ _ _ _ (ty i) bod).
    + rw -PCUICStructuralGuardCorrect.head_prod_strip typ. reflexivity.
    + destruct t; reflexivity.
    + intros σ' τ'. destruct (inst τ' t); reflexivity.
Qed.

Lemma nested_su {gc : GuardChecker} (Σ : global_env_ext) mf u :
  accepts Σ.1 mf = true ->
  accepts Σ.1 (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations.
  destruct (Base.accepts Σ.1 mf) eqn:old.
  - intros _. destruct (PCUICNestedStructuralCorrect.nested_su (gc:=gc) Σ mf u old) as [yes ho].
    rw yes. split; [reflexivity|exact ho].
  - unfold test. destruct (check _ _) eqn:ok; [|discriminate].
    have next : test Σ.1 (subst_instance_mfix mf u) = Some (map (si_ob u) l).
    { unfold test. rw guard_skeleton_subst_instance_mfix. now apply check_su. }
    rw (disjoint _ _ _ next). unfold test in next. rw next.
    intros _. split; [reflexivity|]. intros cf Γ ty.
    destruct (check _ (map canonical_def mf)) as [obs|] eqn:e.
    + now rw canonical_universes (check_su _ _ _ u e).
    + inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)).
Qed.
Theorem open_structural_correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. change (accepts Σ.1 mf' = true). now rw (proj1 (raised Σ.1 _ _ h)).
    + intros Σ Γ mf mf' i same ok.
      change (accepts Σ.1 mf' = true). unfold accepts, test, Base.accepts, skeleton_accepted.
      rw -(guard_skeleton_upto_names _ _ _ same). exact ok.
    + intros Σ Σ' Γ mf agree ok. exact (proj1 (transfer _ _ _ (answers_alike_agree _ _ agree) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj1 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (nested_su (gc:=checker) Σ mf u ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (nested_inst Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (nested_inst Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (transfer _ _ _ (answers_alike_inductive _ _ keep) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros Σ kn md md' Γ mf ok. exact (proj2 (transfer _ _ _ (answers_alike_arities_swap Σ kn md md') ok)).
    + intros Σ Γ mf u decl ok ty. exact (proj2 (nested_su (gc:=checker) Σ mf u ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (nested_inst Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (nested_inst Σ well mf (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok h. exact (proj2 (raised Σ.1 mf mf' h)).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u univs _. exact (PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ ok ty. exact (depth_inst (gc:=checker) Σ well mf σ ok Γ ty).
    + intros Σ Γ mf f _. exact (PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' _ h. exact (PCUICGuardDepth.def_depth_raise mf mf' h).
    + intros pc Σ well Γ mf _ _. exact (PCUICGuardDepth.def_depth_shape mf).
Qed.
End Laws.

Lemma open_structural_body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (transfer _ _ _ (answers_alike_inductive _ _ (ba_inductive _ _ agree)) accepted)).
Qed.

Lemma template_iff (Σ : global_env_ext) ds Γ mf
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (defs : map template_guard_definition (map template_erased_definition mf) =
      map guard_skeleton_def mf)
    (fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
      guard_block_fields_exact md) :
  @template_guard template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false Γ
    (map template_erased_definition mf) = true <-> accepts Σ.1 mf = true.
Proof.
  split; intros accepted.
  - cbn [template template_guard] in accepted. change (accepts Σ.1 mf = true).
    apply orb_true_iff. apply orb_true_iff in accepted as [first|extra].
    2: { right. rw defs in extra. destruct (check _ _) eqn:ok; [|discriminate].
         unfold test. rw (keep_check _ (Base.read Σ.1) _ _
           (fun kn m lk _ => template_guard_lookup_sound ds Σ tr fields kn m lk) ok).
         reflexivity. }
    left. rename first into accepted. cbn [Base.template template_guard] in accepted.
    unfold Base.accepts. destruct (skeleton_accepted Σ.1 mf) eqn:old; [reflexivity|].
    destruct (template_structural_fix_guard _ _) eqn:first.
    + have h := template_structural_fix_guard_sound _ _ _ defs
        (template_guard_lookup_sound ds Σ tr fields) first.
      change (skeleton_accepted Σ.1 mf = true) in h. congruence.
    + rw defs in accepted. eapply nested_transfer; [|exact accepted].
      intros kn m lk _. exact (template_guard_lookup_sound ds Σ tr fields kn m lk).
  - cbn [template template_guard]. change (accepts Σ.1 mf = true) in accepted.
    apply orb_true_iff. apply orb_true_iff in accepted as [first|extra].
    2: { right. unfold test in extra. destruct (check _ _) eqn:ok; [|discriminate].
         rw defs. have keep : forall kn m, Base.read Σ.1 kn = Some m ->
            Base.usable m = true -> template_guard_lookup ds kn = Some m.
         { intros kn m lk usable. apply usable_spec in usable as [b [hin hb]].
           exact (template_guard_lookup_complete ds Σ tr fields kn m b lk hin hb). }
         now rw (keep_check _ _ _ _ keep ok). }
    left. rename first into accepted. cbn [Base.template template_guard].
    unfold Base.accepts in accepted.
    destruct (template_structural_fix_guard _ _) eqn:first; [reflexivity|].
    destruct (skeleton_accepted Σ.1 mf) eqn:old.
    + have h := template_structural_fix_guard_complete ds Σ mf defs
        (template_guard_lookup_complete ds Σ tr fields) old. congruence.
    + rw defs. eapply nested_transfer; [|exact accepted].
      intros kn m lk ok. apply usable_spec in ok as [b [hin hb]].
      exact (template_guard_lookup_complete ds Σ tr fields kn m b lk hin hb).
Qed.

Section Correspondence.
Local Existing Instance checker.
Local Existing Instance template.
Local Existing Instance open_structural_correct.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  (kernel : direct_kernel_assumptions).

Lemma open_structural_correspondence : TemplateGuardCorrespondence.
Proof.
  constructor; intros Σ ds co Γ mf wfΣ tr inj norm comp _ tys bodies _ accepted;
    destruct co; try discriminate; try contradiction;
    pose proof (template_guard_definitions_of_typed inj (comparison_neutral_injectivity comp)
      norm Γ mf wfΣ (All_def_type_c_of tys) (All_def_body_c_of bodies)) as defs;
    assert (fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
      guard_block_fields_exact md) by
      (intros kn md found; exact (guard_block_fields_of_wf kernel Σ kn md wfΣ found));
    [apply (proj1 (template_iff Σ ds [] mf tr defs fields)) in accepted; exact accepted
    |apply (proj2 (template_iff Σ ds [] mf tr defs fields)); exact accepted].
Qed.
End Correspondence.
End OpenStructural.
