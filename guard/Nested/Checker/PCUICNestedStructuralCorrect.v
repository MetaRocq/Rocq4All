(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICInduction PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv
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
Import NestedStructural FixShape ClosedBlock TemplateConversionContexts.

Lemma usable_spec m : usable m = true <->
  exists b, In b m.(ind_bodies) /\ b.(ind_kelim) <> None.
Proof.
  unfold usable. rw existsb_exists. split; intros [b [hin h]]; exists b; split; try assumption;
    destruct (ind_kelim b); congruence.
Qed.

Lemma nested_transfer lk lk' mf :
  (forall kn m, lk kn = Some m -> usable m = true -> lk' kn = Some m) ->
  nested lk mf = true -> nested lk' mf = true.
Proof.
  unfold nested, dependencies. intros keep h.
  apply andb_prop in h as [cl h]. rw cl.
  destruct (keys mf) as [[a b]|]; [|discriminate].
  destruct (lk a) as [m|] eqn:a1; [|discriminate].
  destruct (lk b) as [n|] eqn:b1; [|discriminate].
  destruct (_ && usable n) eqn:ok; [|discriminate].
  apply andb_prop in ok as [ok hn]. apply andb_prop in ok as [ab hm].
  now rw (keep _ _ a1 hm) (keep _ _ b1 hn) ab hm hn.
Qed.

Lemma read_kept Σ Σ' :
  answers_alike Σ Σ' lookup_ind ->
  forall kn m, read Σ kn = Some m -> usable m = true ->
    lookup_ind Σ' kn = lookup_ind Σ kn.
Proof.
  intros keep kn m.
  unfold read, skeleton_lookup_ind, lookup_ind.
  destruct (lookup_env Σ kn) as [[|md]|] eqn:lk; try discriminate.
  intros [= <-] ok. apply usable_spec in ok as [b [hin hb]].
  cbn [guard_block_without_projections PCUICNamelessDef.nl_mutual_inductive_body
    guard_block_skeleton ind_bodies] in hin.
  repeat apply in_map_iff in hin as [? [<- hin]].
  have same := keep kn md lk (ex_intro _ _ (conj hin hb)). now unfold lookup_ind in same; rw lk in same.
Qed.

Lemma transfer Σ Σ' mf :
  answers_alike Σ Σ' lookup_ind -> accepts Σ mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intros keep. unfold accepts, obligations.
  destruct (skeleton_accepted Σ mf) eqn:old.
  - intros _. rw (skeleton_accepted_lookups _ _ _ old (answers_alike_skeleton _ _ keep)).
    unfold fix_obligation_list. now rw (fix_obligations_lookups _ _ _ old keep).
  - intros ok.
    have next : nested (read Σ') (map guard_skeleton_def mf) = true.
    { eapply nested_transfer; [|exact ok]. intros kn m lk usable_m.
      unfold read, skeleton_lookup_ind. rw (read_kept _ _ keep _ _ lk usable_m). exact lk. }
    unfold nested, dependencies in ok. apply andb_prop in ok as [_ ok].
    destruct (keys _) as [[a b]|] eqn:ab; [|discriminate].
    destruct (read Σ a) as [m|] eqn:la; [|discriminate].
    destruct (read Σ b) as [n|] eqn:lb; [|discriminate].
    destruct (_ && usable n) eqn:both; [|discriminate].
    apply andb_prop in both as [both hn]. apply andb_prop in both as [_ hm].
    have A := read_kept _ _ keep _ _ la hm. have B := read_kept _ _ keep _ _ lb hn.
    have key : forall d, In d (map guard_skeleton_def mf) -> def_kn d = Some a.
    { move: ab. unfold keys. destruct (map guard_skeleton_def mf) as [|d [|e ds]]; try discriminate.
      destruct (def_kn d) eqn:hd; [|discriminate].
      repeat match goal with |- context [match ?x with _ => _ end = _ -> _] => destruct x; try discriminate end.
      intros [= <- _] y [<-|[]]. exact hd. }
    unfold skeleton_accepted in old |- *.
    have same : skeleton_lookup_ind Σ' a = skeleton_lookup_ind Σ a by now unfold skeleton_lookup_ind; rw A.
    rw (fix_obligations_lk_lookups _ _ _ _ key same) old next.
    unfold annotated, dependencies. now rw ab A B.
Qed.

Lemma raised Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf' = accepts Σ mf /\ obligations Σ mf' = obligations Σ mf.
Proof.
  have sk : map guard_skeleton_def mf' = map guard_skeleton_def mf.
  { now rw !map_guard_skeleton (raised_mfix_skeleton _ _ h). }
  have same : map canonical_def mf' = map canonical_def mf.
  { apply raised_mfix_map; [intros s d; reflexivity|exact h]. }
  unfold accepts, obligations, skeleton_accepted, annotated.
  now rw sk same (fix_obligation_list_raise _ _ _ h).
Qed.

Lemma nested_closed lk mf :
  nested lk mf = true -> closedn 0 (tFix mf 0) = true /\ closedu 0 (tFix mf 0) = true.
Proof. unfold nested. intros h. apply andb_prop in h as [h _]. exact (andb_prop _ _ h). Qed.

Lemma annotated_closed Σ mf obs : annotated Σ mf = Some obs ->
  closedn 0 (tFix mf 0) = true /\ closedu 0 (tFix (map canonical_def mf) 0) = true /\
  forallb closed_obligation obs = true /\ forallb fixed_ob obs = true.
Proof.
  unfold annotated. cbn zeta.
  destruct dependencies; [|discriminate].
  destruct (_ && forallb fixed_ob _) eqn:ok; [|discriminate].
  intros [= <-]. repeat rw andb_true_iff in ok.
  destruct ok as [[[[cl uni] _] obs_cl] obs_uni].
  split; [|now repeat split].
  enough (eq : closedn 0 (tFix mf 0) = closedn 0 (tFix (map canonical_def mf) 0)).
  { now rw eq. }
  cbn [closedn]. rw length_map forallb_map. apply forallb_ext. intro d.
  unfold test_def. cbn [canonical_def dtype dbody].
  rw RecursionSyntax.strip_up_s_fst. f_equal.
  generalize (dtype d). intro t. induction t; try reflexivity. exact IHt.
Qed.

Lemma map_fixed {A} (p : A -> bool) (f : A -> A) l :
  (forall x, p x = true -> f x = x) -> forallb p l = true -> map f l = l.
Proof.
  intros keep ok. induction l as [|x l ih]; [reflexivity|].
  apply andb_prop in ok as [h t]. cbn. now rw (keep _ h) (ih t).
Qed.

Lemma canonical_universes mf u :
  map canonical_def (subst_instance_mfix mf u) = subst_instance_mfix (map canonical_def mf) u.
Proof.
  unfold subst_instance_mfix. rw !map_map.
  apply List.map_ext. intros [na A s b r].
  unfold canonical_def, map_def_su. cbn [dtype dbody dname dsort rarg].
  now rw strip_su.
Qed.
Local Lemma structural_map {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ mf mf' (f : fix_obligation -> fix_obligation) :
  All (on_obligation (typing Σ) Γ) (fix_obligation_list Σ.1 mf) ->
  (forall obs, fix_obligations Σ.1 mf = Some obs ->
               fix_obligations Σ.1 mf' = Some (map f obs)) ->
  fix_obligation_list Σ.1 mf' = map f (fix_obligation_list Σ.1 mf).
Proof.
  unfold fix_obligation_list.
  destruct (fix_obligations Σ.1 mf) as [obs|] eqn:e.
  - intros _ transfer. now rw (transfer _ eq_refl).
  - intros typed _. inversion typed as [|? ? [ty _]]. exact (False_rect _ (typing_annotation_mismatch ty)).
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
  unfold accepts, obligations. destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have yes := skeleton_accepted_inst Σ.1 (wfΣ := well) mf σ old.
    rw yes. split; [reflexivity|]. intros Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn.
    exact (fix_obligations_inst (wfΣ := well) mf σ obs eqn).
  - intros ok.
    have same := inst_closed0 (fun i => PCUICNamelessDef.nl (annotation_skeleton (σ i))) _
      (proj1 (nested_closed _ _ ok)).
    change (tFix (inst_mfix (map guard_skeleton_def mf) (fun i => PCUICNamelessDef.nl (annotation_skeleton (σ i)))) 0 = tFix (map guard_skeleton_def mf) 0) in same.
    injection same as same.
    unfold skeleton_accepted in old |- *. rw guard_skeleton_inst_mfix same old.
    split; [exact ok|]. intros Γ ty.
    destruct (annotated Σ.1 mf) as [obs|] eqn:a.
    + destruct (annotated_closed _ _ _ a) as [cl [_ [ho _]]].
      have e := inst_closed0 σ _ cl.
      change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e.
      rw e a. symmetry. exact (map_fixed _ _ _ (closed_obligation_inst σ) ho).
    + inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)).
Qed.

Lemma depth_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : wf Σ) mf σ :
  accepts Σ.1 mf = true ->
  forall Γ, All (on_obligation (typing Σ) Γ) (obligations Σ.1 mf) ->
    map PCUICGuardDepth.def_depth (inst_mfix mf σ) = map PCUICGuardDepth.def_depth mf.
Proof.
  unfold accepts, obligations. destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _ Γ ty. unfold fix_obligation_list in ty.
    destruct (fix_obligations Σ.1 mf) as [obs|] eqn:e.
    + exact (structural_depth_inst _ mf obs σ e).
    + inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad)).
  - intros ok Γ ty. destruct (annotated Σ.1 mf) as [obs|] eqn:a.
    + destruct (annotated_closed _ _ _ a) as [cl _].
      have e := inst_closed0 σ _ cl.
      change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e. now rw e.
    + inversion ty as [|? ? [bad _]]; exact (False_rect _ (typing_annotation_mismatch bad)).
Qed.

Lemma nested_su {gc : GuardChecker} (Σ : global_env_ext) mf u :
  accepts Σ.1 mf = true ->
  accepts Σ.1 (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have gd : @fix_guard structural_guard_checker Σ [] mf.
    { apply structural_guard_spec. exact old. }
    have new := structural_fix_guard_subst_instance Σ [] mf u Σ.2 gd.
    apply structural_guard_spec in new.
    change (skeleton_accepted Σ.1 (subst_instance_mfix mf u) = true) in new.
    rw new. split; [reflexivity|]. intros cf Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn. exact (fix_obligations_lk_si _ _ _ _ eqn).
  - intros ok. have same := closedu_subst_instance u _ (proj2 (nested_closed _ _ ok)).
    change (tFix (subst_instance_mfix (map guard_skeleton_def mf) u) 0 = tFix (map guard_skeleton_def mf) 0) in same.
    injection same as same.
    unfold skeleton_accepted in old |- *. rw guard_skeleton_subst_instance_mfix same old.
    split; [exact ok|]. intros cf Γ ty.
    destruct (annotated Σ.1 mf) as [obs|] eqn:a.
    + destruct (annotated_closed _ _ _ a) as [_ [cl [_ ho]]].
      have e := closedu_subst_instance u _ cl.
      change (tFix (subst_instance_mfix (map canonical_def mf) u) 0 = tFix (map canonical_def mf) 0) in e.
      injection e as e.
      unfold annotated in a |- *. rw canonical_universes e guard_skeleton_subst_instance_mfix same a.
      symmetry. exact (map_fixed _ _ _ (fixed_ob_su u) ho).
    + inversion ty as [|? ? [bad _]]. exact (False_rect _ (typing_annotation_mismatch bad)).
Qed.

Theorem nested_structural_correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. change (accepts Σ.1 mf' = true). now rw (proj1 (raised Σ.1 _ _ h)).
    + intros Σ Γ mf mf' i same ok.
      change (accepts Σ.1 mf' = true). unfold accepts, skeleton_accepted.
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

Lemma nested_structural_body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (transfer _ _ _ (answers_alike_inductive _ _ (ba_inductive _ _ agree)) accepted)).
Qed.

Section Correspondence.
Local Existing Instance checker.
Local Existing Instance template.
Local Existing Instance nested_structural_correct.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  (kernel : direct_kernel_assumptions).

Lemma nested_structural_correspondence : TemplateGuardCorrespondence.
Proof.
  constructor; intros Σ ds co Γ mf wfΣ tr inj norm comp _ tys bodies _ accepted;
    destruct co; try discriminate; try contradiction;
    pose proof (template_guard_definitions_of_typed inj (comparison_neutral_injectivity comp)
      norm Γ mf wfΣ (All_def_type_c_of tys) (All_def_body_c_of bodies)) as defs;
    assert (fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
      guard_block_fields_exact md) by
      (intros kn md found; exact (guard_block_fields_of_wf kernel Σ kn md wfΣ found)).
  - cbn [template template_guard] in accepted. change (accepts Σ.1 mf = true).
    unfold accepts. destruct (skeleton_accepted Σ.1 mf) eqn:old; [reflexivity|].
    destruct (template_structural_fix_guard _ _) eqn:first.
    + have h := template_structural_fix_guard_sound _ _ _ defs
        (template_guard_lookup_sound ds Σ tr fields) first.
      change (skeleton_accepted Σ.1 mf = true) in h. congruence.
    + rw defs in accepted. eapply nested_transfer; [|exact accepted].
      intros kn m lk _. exact (template_guard_lookup_sound ds Σ tr fields kn m lk).
  - cbn [template template_guard]. change (accepts Σ.1 mf = true) in accepted.
    unfold accepts in accepted.
    destruct (template_structural_fix_guard _ _) eqn:first; [reflexivity|].
    destruct (skeleton_accepted Σ.1 mf) eqn:old.
    + have h := template_structural_fix_guard_complete ds Σ mf defs
        (template_guard_lookup_complete ds Σ tr fields) old. congruence.
    + rw defs. eapply nested_transfer; [|exact accepted].
      intros kn m lk ok. apply usable_spec in ok as [b [hin hb]].
      exact (template_guard_lookup_complete ds Σ tr fields kn m b lk hin hb).
Qed.
End Correspondence.

(** In a well-formed environment the checks on the two selected
    declarations suffice for the direct model's full-environment rule. *)
Module NestedLookup.
Import NestedListGuard.
Lemma unique_lookup Σ k md :
  NoDup (map fst Σ.(declarations)) ->
  lookup_env Σ k = Some (InductiveDecl md) -> single_declb Σ k = true.
Proof.
  unfold single_declb, lookup_env. generalize Σ.(declarations).
  induction g as [|[kn d] l ih]; [discriminate|].
  intros nd h. inversion nd as [|? ? fresh rest]; subst.
  cbn in h |- *. destruct (eqb_spec kn k) as [->|ne].
  - assert (empty : filter (fun d : kername * global_decl => d.1 == k) l = []).
    { clear -fresh. induction l as [|[n x] xs ih]; [reflexivity|].
      cbn in fresh |- *. destruct (eqb_spec n k); [tauto|apply ih; tauto]. }
    now rw empty.
  - apply ih; [exact rest|].
    destruct (eqb_spec k kn); congruence.
Qed.

Lemma selected Σ mf small :
  dependencies (lookup_ind Σ) mf = Some small ->
  inductive_lookup_agree small Σ.
Proof.
  unfold dependencies. destruct (keys mf) as [[a b]|]; [|discriminate].
  destruct (lookup_ind Σ a) as [m|] eqn:ha; [|discriminate].
  destruct (lookup_ind Σ b) as [n|] eqn:hb; [|discriminate].
  destruct (_ && usable n); [|discriminate]. intros [= <-] k md.
  apply lookup_ind_Some in ha. apply lookup_ind_Some in hb.
  change ((if k == a then Some (InductiveDecl m)
           else if k == b then Some (InductiveDecl n) else None) = Some (InductiveDecl md) -> lookup_env Σ k = Some (InductiveDecl md)).
  destruct (eqb_spec k a); [congruence|]. destruct (eqb_spec k b); congruence.
Qed.

Section Extension.
Context (s t : global_env) (keep : inductive_lookup_agree s t)
  (nd : NoDup (map fst t.(declarations))).

Lemma plain i : plain_blockb s i = true -> plain_blockb t i = true.
Proof.
  unfold plain_blockb. destruct (lookup_env s _) as [[|m]|] eqn:h;
    try now intros h0; apply andb_prop in h0 as [_ bad]; discriminate.
  intros h0. apply andb_prop in h0 as [_ ok].
  have lk := keep _ _ h. now rw lk (unique_lookup _ _ _ nd lk).
Qed.

Lemma shape i : list_shapedb s i = true -> list_shapedb t i = true.
Proof.
  unfold list_shapedb. destruct (lookup_env s _) as [[|m]|] eqn:h; try discriminate.
  rw (keep _ _ h).
  destruct (ind_bodies m) as [|b [|]]; try now rw andb_false_r.
  destruct (ind_ctors b) as [|c [|d [|]]]; try now rw andb_false_r.
  intros ok. apply andb_prop in ok as [first last]. apply andb_prop in last as [rest good].
  now rw first rest (plain _ good).
Qed.

Lemma inner T F d : inner_okb s T F d = true -> inner_okb t T F d = true.
Proof.
  unfold inner_okb. intros ok. apply andb_prop in ok as [r ok]. rw r.
  repeat match type of ok with context [match ?x with _ => _ end] =>
    destruct x; try discriminate end.
  repeat rw andb_true_iff in ok |- *. intuition auto using shape.
Qed.

Lemma branch T F k x :
  branch_okb s T F k x = true -> branch_okb t T F k x = true.
Proof.
  induction x using term_forall_list_ind; try exact (fun h => h).
  - cbn [branch_okb]. intros h. apply andb_prop in h as [ann h]. rw ann.
    have both : branch_okb s T F k x3 && branch_okb s T F k x4 = true ->
                branch_okb t T F k x3 && branch_okb t T F k x4 = true.
    { intros h0. apply andb_prop in h0 as [a b]. now rw (IHx3 a) (IHx4 b). }
    destruct x3; try exact (both h).
    destruct mfix as [|d [|d' rest]]; try exact (both h).
    destruct idx; try exact (both h). destruct x4; try exact (both h).
    apply andb_prop in h as [ok hd]. now rw ok (inner _ _ _ hd).
  - cbn [branch_okb]. rw !forallb_forall. intros h a ha.
    destruct (All_In _ _ a ha X) as [ih]. exact (ih (h _ ha)).
Qed.

Lemma fields i u Q k bs :
  brs_leaves_okb s i u Q k bs = true -> brs_leaves_okb t i u Q k bs = true.
Proof.
  induction bs as [|b bs ih] in k |- *; [auto|].
  cbn [brs_leaves_okb]. intros ok. apply andb_prop in ok as [h rest].
  rw (ih _ rest) andb_true_r. unfold leaves_okb, ctor_args_of in h |- *.
  destruct (leaves _) as [|[a j] l]; [reflexivity|].
  destruct (lookup_env s _) as [[|md]|] eqn:lk; try now rw andb_false_r in h.
  now rw (keep _ _ lk).
Qed.

Lemma lift_block mf : nested_listb s mf = true -> nested_listb t mf = true.
Proof.
  destruct mf as [|d [|]]; try discriminate. cbn [nested_listb].
  unfold outer_okb, outer_sideb. intros ok. apply andb_prop in ok as [h side].
  apply andb_prop in h as [r h]. rw r.
  repeat match type of h with context [match ?x with _ => _ end] =>
    is_var x; destruct x; try discriminate end.
  destruct (dtype d); try discriminate.
  destruct (dbody d); try discriminate.
  repeat match type of h with context [match ?x with _ => _ end] =>
    is_var x; destruct x; try discriminate end.
  apply andb_prop in h as [h leaf]. apply andb_prop in h as [h bs].
  apply andb_prop in h as [h eq]. apply andb_prop in h as [h pred].
  apply andb_prop in h as [h plain_s].
  rw h (plain _ plain_s) pred eq. cbn [andb].
  apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply forallb_forall. intros b hin. apply branch. exact (proj1 (forallb_forall _ _) bs _ hin).
    + destruct (brs_codom _) as [[u Q]|]; [apply fields; exact leaf|discriminate].
  - unfold ctors_countb in side |- *.
    destruct (lookup_env s _) as [[|md]|] eqn:lk;
      try now apply andb_prop in side as [side _]; rw andb_false_r in side.
    now rw (keep _ _ lk).
Qed.
End Extension.

Lemma annotated_sound Σ mf obs :
  NoDup (map fst Σ.(declarations)) ->
  annotated Σ mf = Some obs ->
  nested_listb Σ (map canonical_def mf) = true /\ obs = nested_obligations (map canonical_def mf).
Proof.
  unfold annotated. cbn zeta. intros nd.
  destruct dependencies eqn:found; [|discriminate].
  destruct (_ && forallb fixed_ob _) eqn:ok; [|discriminate].
  intros [= <-]. split; [|reflexivity].
  do 2 apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ h].
  exact (lift_block _ _ (selected _ _ _ found) nd _ h).
Qed.
End NestedLookup.
