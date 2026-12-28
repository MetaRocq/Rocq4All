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
From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICRecursionSyntaxLemmas PCUICCases.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedMatchesCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICListMethod.
Module MethodStructural.
Module Old := OpenStructural.
Module Base := NestedStructural.
Import FixShape NestedListGuard ClosedBlock ListMethod TemplateConversionContexts.

Definition accepts Σ mf := Old.accepts Σ mf || extra Σ mf.

Definition annotated small block :=
  match project block with
  | Some (r,b) =>
    if tree_type (ft r) && stable r && nested_listb small (proxy r)
    then Some (steps r b) else None
  | None => None end.

Definition local_env Σ mf :=
  obind (project (map guard_skeleton_def mf))
    (fun '(r,_) => Base.dependencies (lookup_ind Σ) (proxy r)).

(** Give the method rule priority over the closed list rule. Substituting
    a closed term for the method must preserve the generated obligations.
    [exclusive] and [no_chain] exclude the other two rules. *)
Definition obligations Σ mf :=
  if extra Σ mf then
    match obind (local_env Σ mf) (fun small => annotated small (map canonical_def mf)) with
    | Some obs => obs | None => [annotation_mismatch] end
  else Old.obligations Σ mf.

Definition checker : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => accepts Σ.1 mf = true | CoFix => False end;
     guard_obligations := fun Σ => obligations Σ.1;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.
Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co Γ defs =>
      @template_guard Old.template u decl retro ds co Γ defs ||
      if co then false else
      test (template_guard_lookup ds) (map template_guard_definition defs) |}.

Lemma keys_agree lk lk' mf :
  (forall kn m, lk kn = Some m -> Base.usable m = true -> lk' kn = Some m) ->
  Base.nested lk mf = true -> test lk' mf = true -> test lk mf = true.
Proof.
  intros keep ok. unfold test.
  destruct project as [[r f]|] eqn:p; [|discriminate].
  intro yes. destruct (eligible_view _ _ yes) as [ty [n fail]].
  destruct (deps _ _ n) as (a & b & m & l & small & k & _).
  destruct (deps _ _ ok) as (x & y & h & j & s & xy & lx & ux & ly & uy & side).
  rw (proj1 (projected _ _ _ p)) in side, xy.
  rw (same_keys _ _ _ _ _ side k) in xy. injection xy as <- <-.
  have A := eq_trans (keep _ _ lx ux) (eq_sym lx).
  have B := eq_trans (keep _ _ ly uy) (eq_sym ly).
  unfold eligible, Base.nested, Base.dependencies in yes |- *.
  rw k. rw (fix_obligations_lk_lookups _ _ _ _ (key _ _ _ k) A) k A B in yes. exact yes.
Qed.

Lemma transfer Σ Σ' mf :
  answers_alike Σ Σ' lookup_ind -> accepts Σ mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intros keep. unfold accepts, obligations.
  have preserves : forall kn m, Base.read Σ kn = Some m -> Base.usable m = true ->
      Base.read Σ' kn = Some m.
  { intros kn m lk usable. unfold Base.read, skeleton_lookup_ind.
    rw (read_kept _ _ keep _ _ lk usable). exact lk. }
  destruct (extra Σ mf) eqn:first.
  - intros _. have next : extra Σ' mf = true := keep_test _ _ _ preserves first.
    rw next orb_true_r. split; [reflexivity|].
    unfold local_env. unfold extra, test in first.
    destruct project as [[r b]|]; [|discriminate]. cbn [obind].
    destruct (eligible_view _ _ first) as [_ [n _]].
    destruct (deps _ _ n) as (a & c & m & l & small & k & la & ua & lc & uc & _).
    unfold Base.dependencies. now rw k (read_kept _ _ keep _ _ la ua) (read_kept _ _ keep _ _ lc uc).
  - rw orb_false_r. intro old. destruct (Old.transfer _ _ _ keep old) as [yes eq].
    rw yes eq. split; [reflexivity|].
    destruct (extra Σ' mf) eqn:next; [|reflexivity]. exfalso.
    unfold Old.accepts in old. apply orb_true_iff in old as [base|chain].
    + unfold Base.accepts in base. destruct (skeleton_accepted Σ mf) eqn:h.
      * have y := skeleton_accepted_lookups _ _ _ h (answers_alike_skeleton _ _ keep).
        now rw (exclusive _ _ next) in y.
      * unfold extra in first. now rw (keys_agree _ _ _ preserves base next) in first.
    + unfold Old.test in chain. destruct (NestedMatches.check _ _) eqn:h; [|discriminate].
      have y := Old.keep_check _ _ _ _ preserves h. now rw (no_chain _ _ next) in y.
Qed.

Lemma raised Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf' = accepts Σ mf /\ obligations Σ mf' = obligations Σ mf.
Proof.
  have sk : map guard_skeleton_def mf' = map guard_skeleton_def mf.
  { now rw !map_guard_skeleton (raised_mfix_skeleton _ _ h). }
  have same : map canonical_def mf' = map canonical_def mf.
  { apply raised_mfix_map; [intros s d; reflexivity|exact h]. }
  destruct (Old.raised Σ _ _ h) as [a b].
  unfold accepts, obligations, extra, local_env. now rw sk same a b.
Qed.

Lemma canonical_inst mf σ r b :
  project (map canonical_def mf) = Some (r,b) -> tree_type (ft r) = true ->
  project (map canonical_def (inst_mfix mf σ)) = Some (r, inst σ b).
Proof.
  intros p ty. destruct (projected _ _ _ p) as [eq cl].
  have comm : map canonical_def (inst_mfix mf σ) = inst_mfix (map canonical_def mf) σ.
  { destruct mf as [|x [|]]; try discriminate. injection eq as _ typ _ _ _.
    unfold inst_mfix. rw !map_map length_map. cbn [map]. f_equal.
    unfold canonical_def, map_def. cbn [dtype dsort dname dbody rarg].
    rw strip_up_s_inst.
    destruct (RecursionSyntax.strip_up_s _ _) as [X u] eqn:xx. cbn in typ.
    rw -typ in ty. destruct X; try discriminate. reflexivity. }
  rw comm eq (build_inst _ _ _ cl). now apply project_build.
Qed.

Lemma old_only Σ mf mf' :
  (skeleton_accepted Σ mf = true -> skeleton_accepted Σ mf' = true) ->
  (Base.nested (Base.read Σ) (map guard_skeleton_def mf) = true ->
    map guard_skeleton_def mf' = map guard_skeleton_def mf) ->
  (forall obs, Old.test Σ mf = Some obs -> exists os, Old.test Σ mf' = Some os) ->
  Old.accepts Σ mf = true -> extra Σ mf = false -> extra Σ mf' = false.
Proof.
  intros structural closed chain ok no. destruct (extra Σ mf') eqn:yes; [|reflexivity].
  apply orb_true_iff in ok as [base|matchok].
  - unfold Base.accepts in base. destruct (skeleton_accepted Σ mf) eqn:h.
    + have h' := structural eq_refl. now rw (exclusive _ _ yes) in h'.
    + unfold extra in yes, no. rw (closed base) in yes. congruence.
  - destruct (Old.test Σ mf) eqn:ok; [|discriminate].
    destruct (chain _ eq_refl) as [os hos]. unfold Old.test in hos. now rw (no_chain _ _ yes) in hos.
Qed.

Section Laws.
Local Existing Instance checker.
Lemma nested_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext) (well : wf Σ) mf σ :
  accepts Σ.1 mf = true ->
  accepts Σ.1 (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. destruct (extra Σ.1 mf) eqn:ok.
  - intros _. unfold extra, test, local_env in ok |- *.
    destruct project as [[r b]|] eqn:p; [|discriminate].
    destruct (projected _ _ _ p) as [eq cl].
    rw guard_skeleton_inst_mfix eq (build_inst _ _ _ cl) (project_build _ _ cl) ok orb_true_r.
    split; [reflexivity|]. intros Γ ty.
    cbn [obind] in ty |- *.
    destruct (Base.dependencies _ _) as [small|]; cbn [obind] in ty |- *.
    2: { inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)). }
    unfold annotated in ty |- *.
    destruct (project (map canonical_def mf)) as [[s f]|] eqn:a;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    destruct (_ && nested_listb small (proxy s)) eqn:h;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    have pass := h. apply andb_prop in h as [h _]. apply andb_prop in h as [tree st].
    rw (canonical_inst _ σ _ _ a tree) pass. now apply steps_inst.
  - rw orb_false_r. intros old.
    have no : extra Σ.1 (inst_mfix mf σ) = false.
    { refine (old_only _ _ _ _ _ _ old ok).
      - exact (skeleton_accepted_inst Σ.1 (wfΣ := well) mf σ).
      - intro h. rw guard_skeleton_inst_mfix.
        have same := inst_closed0 (fun i => PCUICNamelessDef.nl (annotation_skeleton (σ i))) _ (proj1 (nested_closed _ _ h)).
        change (tFix (inst_mfix (map guard_skeleton_def mf) (fun i => PCUICNamelessDef.nl (annotation_skeleton (σ i)))) 0 =
          tFix (map guard_skeleton_def mf) 0) in same. now injection same.
      - unfold Old.test. intros obs h. rw guard_skeleton_inst_mfix.
        eexists. exact (NestedMatches.check_inst _ _ _ _ h). }
    rw no orb_false_r. exact (Old.nested_inst (gc:=gc) Σ well mf σ old).
Qed.

Lemma depth_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : wf Σ) mf σ :
  accepts Σ.1 mf = true ->
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    map PCUICGuardDepth.def_depth (inst_mfix mf σ) = map PCUICGuardDepth.def_depth mf.
Proof.
  unfold accepts, obligations. destruct (extra Σ.1 mf) eqn:ok.
  - intros _ Γ ty.
    destruct (local_env Σ.1 mf) as [small|]; cbn [obind] in ty;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    unfold annotated in ty.
    destruct (project (map canonical_def mf)) as [[s f]|] eqn:a;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    destruct (_ && nested_listb small (proxy s)) eqn:h;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    apply andb_prop in h as [h _]. apply andb_prop in h as [tree _].
    destruct (projected _ _ _ a) as [eq _].
    destruct mf as [|x [|]]; try discriminate. injection eq as _ typ bod _ _.
    rw RecursionSyntax.strip_up_s_fst in typ. rw -typ in tree. unfold body in bod.
    destruct (RecursionSyntax.strip_up (dtype x)) as [| | | | | pna psA psB pA pB| | | | | | | | | | | | | native_ind native_value | ] eqn:eft; try discriminate.
    unfold inst_mfix. cbn [map]. f_equal.
    apply (PCUICStructuralGuardCorrect.def_depth_inst_one x σ _ _ _ _ _ _ _ pB bod).
    + rw -PCUICStructuralGuardCorrect.head_prod_strip eft. reflexivity.
    + reflexivity.
    + intros; reflexivity.
  - rw orb_false_r. intros old Γ ty. exact (Old.depth_inst (gc:=gc) Σ well mf σ old Γ ty).
Qed.

Lemma nested_su {gc : GuardChecker} (Σ : global_env_ext) mf u :
  accepts Σ.1 mf = true ->
  accepts Σ.1 (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. destruct (extra Σ.1 mf) eqn:ok.
  - intros _. unfold extra, test, local_env in ok |- *.
    destruct project as [[r b]|] eqn:p; [|discriminate].
    destruct (projected _ _ _ p) as [eq cl].
    rw guard_skeleton_subst_instance_mfix eq (build_su _ _ _ cl) (project_build _ _ cl) ok orb_true_r.
    split; [reflexivity|]. intros cf Γ ty.
    cbn [obind] in ty |- *.
    destruct (Base.dependencies _ _) as [small|]; cbn [obind] in ty |- *.
    2: { inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)). }
    unfold annotated in ty |- *.
    destruct (project (map canonical_def mf)) as [[s f]|] eqn:a;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    destruct (_ && nested_listb small (proxy s)) eqn:h;
      [|inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad))].
    have pass := h. apply andb_prop in h as [h _]. apply andb_prop in h as [tree st].
    destruct (projected _ _ _ a) as [real frozen_s].
    rw canonical_universes real (build_su _ _ _ frozen_s) (project_build _ _ frozen_s) pass.
    now apply steps_su.
  - rw orb_false_r. intros old.
    have no : extra Σ.1 (subst_instance_mfix mf u) = false.
    { refine (old_only _ _ _ _ _ _ old ok).
      - intro h. have gd : @fix_guard structural_guard_checker Σ [] mf.
        { apply structural_guard_spec. exact h. }
        have new := structural_fix_guard_subst_instance Σ [] mf u Σ.2 gd.
        apply structural_guard_spec in new. exact new.
      - intro h. rw guard_skeleton_subst_instance_mfix.
        have same := closedu_subst_instance u _ (proj2 (nested_closed _ _ h)).
        change (tFix (subst_instance_mfix (map guard_skeleton_def mf) u) 0 =
          tFix (map guard_skeleton_def mf) 0) in same. now injection same.
      - unfold Old.test. intros obs h. rw guard_skeleton_subst_instance_mfix.
        eexists. exact (NestedMatches.check_su _ _ _ _ h). }
    rw no orb_false_r. exact (Old.nested_su (gc:=gc) Σ mf u old).
Qed.


Theorem method_structural_correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. change (accepts Σ.1 mf' = true). now rw (proj1 (raised Σ.1 _ _ h)).
    + intros Σ Γ mf mf' i same ok.
      change (accepts Σ.1 mf' = true). unfold accepts, extra, Old.accepts, Old.test, Base.accepts, skeleton_accepted.
      rw -(guard_skeleton_upto_names _ _ _ same). exact ok.
    + intros Σ Σ' Γ mf agree ok. exact (proj1 (transfer _ _ _ (answers_alike_agree _ _ agree) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj1 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (nested_su (gc:=checker) Σ mf u ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (nested_inst (gc:=checker) Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (nested_inst (gc:=checker) Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (transfer _ _ _ (answers_alike_inductive _ _ keep) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (transfer _ _ _ (answers_alike_arities Σ kn md) ok)).
    + intros Σ kn md md' Γ mf ok. exact (proj2 (transfer _ _ _ (answers_alike_arities_swap Σ kn md md') ok)).
    + intros Σ Γ mf u decl ok ty. exact (proj2 (nested_su (gc:=checker) Σ mf u ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (nested_inst (gc:=checker) Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (nested_inst (gc:=checker) Σ well mf (ren f) ok) Γ ty).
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

Lemma method_structural_body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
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
  pose proof (Old.template_iff Σ ds Γ mf tr defs fields) as old.
  split; intros accepted.
  - cbn [template template_guard] in accepted. change (accepts Σ.1 mf = true).
    apply orb_true_iff. apply orb_true_iff in accepted as [first|more].
    + left. now apply old.
    + right. rw defs in more. eapply keep_test; [|exact more].
      intros kn m lk _. exact (template_guard_lookup_sound ds Σ tr fields kn m lk).
  - cbn [template template_guard]. change (accepts Σ.1 mf = true) in accepted.
    apply orb_true_iff. apply orb_true_iff in accepted as [first|more].
    + left. exact (proj2 old first).
    + right. rw defs. eapply keep_test; [|exact more].
      intros kn m lk ok. apply usable_spec in ok as [b [hin hb]].
      exact (template_guard_lookup_complete ds Σ tr fields kn m b lk hin hb).
Qed.

Section Correspondence.
Local Existing Instance checker.
Local Existing Instance template.
Local Existing Instance method_structural_correct.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  (kernel : direct_kernel_assumptions).

Lemma method_structural_correspondence : TemplateGuardCorrespondence.
Proof.
  constructor; intros Σ ds co Γ mf wfΣ tr inj norm comp _ tys bodies _ accepted;
    destruct co; try discriminate; try contradiction;
    pose proof (template_guard_definitions_of_typed inj (comparison_neutral_injectivity comp)
      norm Γ mf wfΣ (All_def_type_c_of tys) (All_def_body_c_of bodies)) as defs;
    assert (fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
      guard_block_fields_exact md) by
      (intros kn md found; exact (guard_block_fields_of_wf kernel Σ kn md wfΣ found));
    pose proof (template_iff Σ ds [] mf tr defs fields) as eq.
  - exact (proj1 eq accepted).
  - exact (proj2 eq accepted).
Qed.
End Correspondence.
End MethodStructural.
