(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICGuard PCUICGuardObligations PCUICBodyWeakeningEnv PCUICTyping PCUICAstUtils PCUICFixObligation.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuardCorrect.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory ModelNestedGlobal ModelLeanGuard ReplayDepth ReplayCases.
From MetaRocq.SetModel Require SetLogic ModelSets.
From MetaRocq.PCUIC Require Import PCUICNamelessDef PCUICUnivSubst PCUICCumulativitySpec PCUICRecursionSyntax.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv PCUICRenameConv PCUICGuardSpecification PCUICEquality PCUICContextSubst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICAnnotationSkeleton PCUICGuardCorrectSpec.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural.
Import ClosedBlock.

Set Default Goal Selector "!".

From MetaRocq.SetModel Require RepresentativeReplay.

Module ClosedReplayF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Include RepresentativeReplay.RepresentativeReplayF Z C G.
Import M.

(** A signature raise wraps the type, leaving the body unchanged.
    Replay strips at least one product on every successful lookup. *)
Section Raising.
Context (mf mf' : mfixpoint) (raised : raised_mfix mf mf').

Local Lemma raised_member k :
  nargs mf k = nargs mf' k /\
  G.fdbody mf k = G.fdbody mf' k /\
  FixShape.strip_prods (nargs mf k) (G.fdty mf k) =
    FixShape.strip_prods (nargs mf' k) (G.fdty mf' k) /\
  FixShape.relprods (nargs mf k) (G.fdty mf k) =
    FixShape.relprods (nargs mf' k) (G.fdty mf' k) /\
  FixShape.proprods (nargs mf k) (G.fdty mf k) =
    FixShape.proprods (nargs mf' k) (G.fdty mf' k).
Proof.
  unfold nargs, G.fdty, G.fdbody.
  destruct (nth_error mf k) as [d|] eqn:h.
  - destruct (Forall2_nth_error_Some _ _ raised h) as [d' [h' same]].
    rw h'. destruct same as [->|[s ->]]; repeat split; reflexivity.
  - have h' : nth_error mf' k = None by apply nth_error_None; rw -(Forall2_length raised); now apply nth_error_None.
    rw h'. repeat split; reflexivity.
Qed.

Local Lemma raised_major k : major_type mf k = major_type mf' k.
Proof.
  destruct (raised_member k) as [_ [_ [prods _]]]. unfold major_type. now rw prods.
Qed.

Local Lemma raised_depth : ReplayDepth.bound mf = ReplayDepth.bound mf'.
Proof.
  have same := raised_mfix_map (@dbody sort term) mf mf' (fun s d => eq_refl) raised.
  have w := f_equal (list_size ReplayDepth.weight) same.
  now rw !list_size_map in w; symmetry.
Qed.

Local Lemma raised_leaf Δ t A s :
  replay_leaf_obs mf Δ t A s = replay_leaf_obs mf' Δ t A s.
Proof.
  unfold replay_leaf_obs, drop_args. rw (Forall2_length raised).
  destruct (decompose_app t) as [head args]. destruct head; try reflexivity.
  match goal with |- context [FixShape.strip_prods (nargs mf ?k) _] =>
    destruct (raised_member k) as [_ [_ [prods _]]] end.
  now rw prods.
Qed.

Local Lemma raised_branch md n Δ t A s :
  replay_branch_obs mf md n Δ t A s = replay_branch_obs mf' md n Δ t A s.
Proof.
  have len := Forall2_length raised.
  induction n as [|n ih] in Δ, t, A, s |- *.
  - cbn [replay_branch_obs]. unfold nonrecursive_obs. now rw len raised_leaf.
  - cbn [replay_branch_obs]. unfold nonrecursive_obs. rw len.
    destruct (avoids_binders _ _ _); [reflexivity|].
    destruct t; try apply raised_leaf.
    + cbn zeta. now rw ih.
    + have step : forall h Δ t, beta_step mf h Δ t = beta_step mf' h Δ t
        by intros; unfold beta_step; now rw len.
      rw step. destruct (beta_step mf' _ _ _); [apply ih|].
      unfold method_body. rw len. destruct (method_prefix _ _ _); [|apply raised_leaf].
      now rw !ih.
    + match goal with |- context [tCase _ _ ?c _] => destruct c end; try apply raised_leaf.
      destruct (nth_error _ _); [|reflexivity].
      f_equal. apply List.map_ext. intros [cd b]. apply ih.
Qed.

Local Lemma raised_emitted md n : emitted mf md n = emitted mf' md n.
Proof.
  unfold emitted. rw (raised_mfix_map (member_obs mf' md n) mf mf' (fun s d => eq_refl) raised).
  f_equal. apply List.map_ext. intro d. unfold member_obs. cbn zeta.
  destruct (FixShape.strip_prods_s _ _ _) as [[[? ?] ?]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _); [apply raised_branch|reflexivity].
Qed.

Lemma lookup_raise Σ Γ :
  lookup_replayb ReplayDepth.bound Σ Γ mf = true ->
  lookup_replayb ReplayDepth.bound Σ Γ mf' = true /\
  replay_obligations (major_hint ReplayDepth.bound) Σ mf' =
  replay_obligations (major_hint ReplayDepth.bound) Σ mf.
Proof.
  have hd : replay_data Σ mf' = replay_data Σ mf by unfold replay_data; now rw raised_major.
  have hh : major_hint ReplayDepth.bound Σ mf' = major_hint ReplayDepth.bound Σ mf.
  { unfold major_hint, erased_hint. now rw hd raised_depth
      (raised_mfix_map template_erased_definition mf mf' (fun s d => eq_refl) raised). }
  unfold lookup_replayb, replay_guardb. rw hh hd.
  destruct (major_hint ReplayDepth.bound Σ mf) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:data.
  2: { unfold major_hint in hint. now rw data in hint. }
  have obs : replay_obligations (major_hint ReplayDepth.bound) Σ mf' =
             replay_obligations (major_hint ReplayDepth.bound) Σ mf.
  { unfold replay_obligations. now rw hh hd hint data raised_emitted. }
  intro accepted. split; [|exact obs].
  unfold replay_check, alignmentb in accepted |- *. cbn zeta in accepted |- *.
  refine (eq_trans (eq_sym _) accepted). f_equal. f_equal.
  rw (proj1 (proj2 (proj2 (proj2 (raised_member 0))))).
  apply block_congruent.
  - exact (Forall2_length raised).
  - exact (eq_sym obs).
  - intro k. exact (proj1 (raised_member k)).
  - intro k. unfold replay_member. now rw raised_major.
  - intro k. unfold replay_indices. now rw raised_major.
  - intro k. exact (proj1 (proj2 (proj2 (raised_member k)))).
  - intro k. exact (proj1 (proj2 (raised_member k))).
  - intro k. exact (proj1 (proj2 (proj2 (proj2 (raised_member k))))).
  - intro k. exact (proj2 (proj2 (proj2 (proj2 (raised_member k))))).
Qed.

End Raising.

(** Replaying a nameless representative must justify the original block.
    Transport both components of its equations pointwise, without assuming
    equality of the functions interpreting recursive bodies. *)
Section Canonical.
Import SetLogic ModelSets Z G L.
Definition canonical mf := map canonical_def (nl_mfix mf).

Lemma interp_nl g v E t : interp g v E (nl t) ≡ interp g v E t.
Proof. destruct (interp_nl_box g v t) as [h]. apply h. Qed.

Lemma head_nl g v t : forall γ, headok g v γ t -> headok g v γ (nl t).
Proof.
  induction t; intros γ h; cbn [nl headok] in h |- *; try exact h.
  - exact (IHt _ h).
  - destruct h as [hA hB]. split; [exact (IHt1 _ hA)|].
    intros a ha. have ha' := transpS (fun X => a ∈ X) (interp_nl g v γ t1) ha.
    destruct (hB a ha') as [h1 h2].
    split; [exact (transpS (fun X => X ∈ _) (sym (interp_nl _ _ _ _)) h1)|exact (IHt2 _ h2)].
  - apply IHt3. eapply headok_ext; [|exact h].
    apply scons_ext; [exact (sym (interp_nl _ _ _ _))|intro; reflexivity].
  - exact (IHt3 _ h).
  - rw length_map.
    assert (et : fix_tys g v γ (nl_mfix mfix) ≡ fix_tys g v γ mfix).
    { unfold fix_tys, nl_mfix. rw map_map. apply map_eqS. apply All_refl.
      intros d. constructor. apply interp_nl. }
    assert (eb : forall k vals, nth k (fix_bods g v γ (nl_mfix mfix)) (fun _ => ∅) vals ≡
                                nth k (fix_bods g v γ mfix) (fun _ => ∅) vals).
    { unfold fix_bods, nl_mfix. rw length_map map_map.
      apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply interp_nl. }
    destruct h as [l [hl hu]]. exists l. split.
    + exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl).
    + intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ et eb hl').
  - exact (IHt2 _ h).
Qed.

Lemma interp_strip g v γ t : interp g v γ (strip_up t) ≡ interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma head_strip g v γ t : headok g v γ t -> headok g v γ (strip_up t).
Proof. induction t; try (intros h; exact h). exact IHt. Qed.

Lemma canon_type mf k :
  fdty (canonical mf) k = strip_up (nl (fdty mf k)).
Proof.
  unfold fdty, canonical, nl_mfix. rw !nth_error_map.
  destruct (nth_error mf k); [apply RecursionSyntax.strip_up_s_fst|reflexivity].
Qed.

Lemma canon_body mf k : fdbody (canonical mf) k = nl (fdbody mf k).
Proof.
  unfold fdbody, canonical, nl_mfix. rw !nth_error_map.
  now destruct (nth_error mf k).
Qed.

Lemma canon_len mf : #|canonical mf| = #|mf|.
Proof. unfold canonical, nl_mfix. now rw !length_map. Qed.

Lemma strip_nl_inv m b inner :
  FixShape.strip_lambdas m (nl b) = Some inner -> exists i0, FixShape.strip_lambdas m b = Some i0.
Proof.
  induction m in b, inner |- *; [intros _; now eexists|].
  destruct b; cbn; try discriminate. apply IHm.
Qed.

Lemma relprods_strip_up m t : FixShape.relprods m (strip_up t) = FixShape.relprods m t.
Proof. destruct m; [reflexivity|]. cbn [FixShape.relprods RecursionSyntax.relprods]. now rw strip_up_idem. Qed.

Lemma dom_sem_strip_up g v m t γ E b : dom_sem g v m (strip_up t) γ E b = dom_sem g v m t γ E b.
Proof. destruct m; [reflexivity|]. cbn [dom_sem]. now rw strip_up_idem. Qed.

Lemma dom_sem_nl g v m : forall T γ E b, dom_sem g v m T γ E b -> dom_sem g v m (nl T) γ E (nl b).
Proof.
  induction m; intros T γ E b h; [exact ttS|]. cbn [dom_sem] in h |- *.
  rw PCUICFixShapeNameless.strip_up_nl.
  destruct b; try (destruct h). destruct (strip_up T); try (destruct h). cbn [nl].
  intros a ha. destruct (h a (transpS (fun X => a ∈ X) (interp_nl _ _ _ _) ha)) as [h1 [h2 h3]].
  split; [exact (transpS (fun X => a ∈ X) (sym (interp_nl _ _ _ _)) h1)|]. split.
  - intros hs. destruct (h2 hs) as [h4 h5]. split.
    + exact (transp2S (fun x y => x ∈ y) (sym (interp_nl _ _ _ _)) (sym (interp_nl _ _ _ _)) h4).
    + exact (transpS (fun X => X ⊂ oneS) (sym (interp_nl _ _ _ _)) h5).
  - exact (IHm _ _ _ _ h3).
Qed.

Lemma canonical_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g Γ mf (hp : fix_prems Σ g Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d)
    (checked : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      nested_block g v γ (canonical mf)) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  constructor. intros v γ hv hγ.
  have hdom0 := typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2 v γ hv hγ.
  destruct hp as (_ & _ & hty & hbod & _ & _).
  have orig := typed_fix_bodies Σ g Γ mf hbod v γ hv hγ.
  assert (ty : forall k, interp g v γ (fdty (canonical mf) k) ≡ interp g v γ (fdty mf k)).
  { intros k. rw canon_type. exact (trans (interp_strip _ _ _ _) (interp_nl _ _ _ _)). }
  assert (head : forall k, k < #|canonical mf| -> headok g v γ (fdty (canonical mf) k)).
  { rw canon_len. intros k hk. rw canon_type. apply head_strip. apply head_nl.
    exact (typed_fix_headok Σ g Γ mf hty v γ hv hγ k hk). }
  assert (body : forall l, #|l| = #|canonical mf| ->
      (forall k, k < #|canonical mf| -> nth k l ∅ ∈ interp g v γ (fdty (canonical mf) k)) ->
      forall k, k < #|canonical mf| ->
        interp g v (ctx_env #|canonical mf| (List.rev l) γ) (fdbody (canonical mf) k) ∈
          interp g v γ (fdty (canonical mf) k)).
  { rw canon_len. intros l hl mem k hk. rw canon_body.
    refine (transp2S (fun x y => x ∈ y) (sym (interp_nl _ _ _ _)) (sym (ty k)) (orig l hl _ k hk)).
    intros j hj. exact (transpS (fun X => _ ∈ X) (ty j) (mem j hj)). }
  assert (hdomc : dom_ok g v γ (canonical mf)).
  { intros l hl mem k m inner hk hstrip hrel. rw canon_len in hl. rw canon_len in hk.
    rw canon_body in hstrip. rw canon_type relprods_strip_up PCUICFixShapeNameless.relprods_nl in hrel.
    destruct (strip_nl_inv _ _ _ hstrip) as [i0 hi0].
    rw canon_len canon_body canon_type dom_sem_strip_up. apply dom_sem_nl.
    refine (hdom0 l hl _ k m i0 hk hi0 hrel).
    intros j hj. rw canon_len in mem. exact (transpS (fun X => _ ∈ X) (ty j) (mem j hj)). }
  assert (sol : exS (list ZFSet) (uniqueS (fix_sol #|canonical mf| (fix_tys g v γ (canonical mf))
      (fix_bods g v γ (canonical mf))))).
  { destruct (checked v γ hv hγ) as [kn md u n nest m family params major ind cert].
    destruct cert as [inner hm hr hs branches|hm hp' branches].
    - exact (nested_fix_solution g kn md u v n nest γ _ m family params major inner
        ind hm hr branches hs head body hdomc).
    - exact (nested_proof_solution g kn md u v n nest γ _ m family params major
        ind hm hp' branches body). }
  assert (et : fix_tys g v γ (canonical mf) ≡ fix_tys g v γ mf).
  { unfold fix_tys, canonical, nl_mfix. rw !map_map. apply map_eqS. apply All_refl.
    intros d. constructor. cbn [canonical_def dtype map_def_anon].
    rw RecursionSyntax.strip_up_s_fst. exact (trans (interp_strip _ _ _ _) (interp_nl _ _ _ _)). }
  assert (eb : forall k vals, nth k (fix_bods g v γ (canonical mf)) (fun _ => ∅) vals ≡
                              nth k (fix_bods g v γ mf) (fun _ => ∅) vals).
  { unfold fix_bods. rw canon_len. unfold canonical, nl_mfix. rw !map_map.
    apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply interp_nl. }
  rw canon_len in sol. destruct sol as [l [hl hu]]. exists l. split.
  - exact (fix_sol_ext _ _ _ _ _ _ et eb hl).
  - intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
Qed.
End Canonical.
(** Strip only the outer type lifts introduced by signature raising.
    Universe closure is checked after this step, since a raise may use
    a fresh universe even when the underlying block is monomorphic. *)
Lemma canonical_raise mf mf' : raised_mfix mf mf' -> canonical mf' = canonical mf.
Proof.
  unfold canonical, nl_mfix. rw !map_map.
  apply raised_mfix_map. intros s d. reflexivity.
Qed.

Lemma canonical_su mf u :
  canonical (subst_instance_mfix mf u) = subst_instance_mfix (canonical mf) u.
Proof.
  unfold canonical, nl_mfix, subst_instance_mfix. rw !map_map.
  apply List.map_ext. intros [na A s b r].
  unfold canonical_def, map_def_su, map_def_anon. cbn [dtype dbody dname dsort rarg].
  now rw !nl_subst_instance strip_su.
Qed.

Lemma strip_nl t : strip_up (nl t) = nl (strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma prods_nl n t :
  FixShape.strip_prods n (nl t) =
  option_map (fun p => (nlctx p.1, nl p.2)) (FixShape.strip_prods n t).
Proof.
  induction n as [|n ih] in t |- *; [reflexivity|].
  cbn [FixShape.strip_prods RecursionSyntax.strip_prods]. rw strip_nl.
  destruct (strip_up t); try reflexivity.
  cbn [nl]. rw ih. destruct (FixShape.strip_prods n _) as [[Δ T]|]; [|reflexivity].
  cbn [RecursionSyntax.obind option_map fst snd]. unfold nlctx. now rw map_app.
Qed.

Lemma canonical_data Σ mf : replay_data Σ (canonical mf) = replay_data Σ mf.
Proof.
  assert (ar : nargs (canonical mf) 0 = nargs mf 0).
  { unfold nargs, canonical, nl_mfix. rw !nth_error_map. now destruct (nth_error mf 0). }
  unfold replay_data, major_type. rw ar canon_type.
  destruct (nargs mf 0) as [|n]; [reflexivity|].
  have strip : forall t, FixShape.strip_prods (S n) (strip_up t) =
                         FixShape.strip_prods (S n) t.
  { intros t. cbn [FixShape.strip_prods RecursionSyntax.strip_prods]. now rw strip_up_idem. }
  rw strip prods_nl.
  destruct (FixShape.strip_prods (S n) _) as [[[|[na b A s] Δ] T]|]; try reflexivity.
  now destruct A.
Qed.

(** The guard and its obligation projection always use the same
    representative. The original block is retained by PCUIC typing. *)
Definition closed_replayb Σ mf :=
  let block := canonical mf in
  Representative.closed_replayb Σ block &&
  closedu 0 (tFix block 0) &&
  forallb fixed_ob (@guard_obligations Representative.closed_replay Σ block).

Definition closed_replay : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => closed_replayb Σ mf = true | CoFix => False end;
     guard_obligations := fun Σ mf => @guard_obligations Representative.closed_replay Σ (canonical mf);
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Lemma closed_solution {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : G.guard_environment (cf:=cf) (gc:=gc0) Σ g) Γ mf
    (hp : G.fix_prems Σ g Γ mf) (ok : closed_replayb Σ mf = true)
    (hdepth : forall d, MetaRocq.PCUIC.PCUICGuardDepth.def_depth d <= guard_depth Σ d)
    (same : @guard_obligations closed_replay Σ mf = @guard_obligations gc Σ mf) :
    ModelSets.Box (forall v γ, satisfies v (global_ext_constraints Σ) -> G.sat_ctx g v γ Γ ->
      SetLogic.exS (list Z.ZFSet) (SetLogic.uniqueS (G.fix_sol #|mf| (G.fix_tys g v γ mf) (G.fix_bods g v γ mf)))).
Proof.
  refine (canonical_solution _ _ _ _ hp hdepth _).
  unfold closed_replayb, Representative.closed_replayb in ok. cbn zeta in ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ ok].
  unfold lookup_replayb, replay_guardb in ok.
  destruct (major_hint _ _ _) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:hd.
  2: { unfold major_hint in hint. now rw hd in hint. }
  refine (@checked_replay_nested cf _ Representative.closed_replay Σ g env Γ (canonical mf)
    (gc; (mf; (hp,same))) [] h kn md u hd ok _).
  rw canonical_data in hd. exact (replay_finite _ _ _ _ _ hp.2.2.2.2.1 hd).
Qed.

Definition closed_replay_semantic_sound {cf : checker_flags} {pc : PositivityCriterion} :
    G.semantic_guard_sound cf closed_replay pc.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp. exact (closed_solution Σ g env Γ mf hp hp.2.1 (fun d => le_n _) eq_refl).
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.

Lemma closed_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  closed_replayb Σ mf = true ->
  closed_replayb Σ' mf = true /\
  @guard_obligations closed_replay Σ' mf = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. intros keep ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [ok cl].
  destruct (Representative.closed_lookup Σ Σ' _ keep ok) as [gd same].
  split; [now rw gd cl same obs|exact same].
Qed.

Lemma closed_complete Σ kn md mf :
  closed_replayb (arities_env Σ kn md) mf = true ->
  closed_replayb Σ mf = true /\
  @guard_obligations closed_replay Σ mf =
  @guard_obligations closed_replay (arities_env Σ kn md) mf.
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [ok cl].
  destruct (Representative.closed_complete Σ kn md _ ok) as [gd same].
  split; [now rw gd cl same obs|exact same].
Qed.

Lemma closed_body_stable (cf : checker_flags) : @GuardBodyStable cf closed_replay.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (closed_lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.

Lemma closed_names Σ mf mf' i : upto_names (tFix mf i) (tFix mf' i) ->
  closed_replayb Σ mf = closed_replayb Σ mf'.
Proof.
  intro same. have eqn := nl_upto_names_gen _ _ _ same.
  change (tFix (nl_mfix mf) i = tFix (nl_mfix mf') i) in eqn.
  injection eqn as eqn. unfold closed_replayb, canonical. now rw eqn.
Qed.

Lemma closed_raise mf mf' (raised : raised_mfix mf mf') Σ :
  closed_replayb Σ mf = true ->
  closed_replayb Σ mf' = true /\
  @guard_obligations closed_replay Σ mf' = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. cbn [guard_obligations closed_replay].
  rw (canonical_raise _ _ raised). now split.
Qed.

Lemma canonical_closed mf :
  closedn 0 (tFix (canonical mf) 0) = closedn 0 (tFix mf 0).
Proof.
  transitivity (closedn 0 (nl (tFix mf 0))); [|apply closedn_nl].
  change (closedn 0 (tFix (canonical mf) 0) = closedn 0 (tFix (nl_mfix mf) 0)).
  cbn [closedn]. unfold canonical. rw length_map forallb_map.
  apply forallb_ext. intros d. unfold test_def. cbn [canonical_def dbody dtype].
  rw RecursionSyntax.strip_up_s_fst. f_equal.
  generalize (dtype d). intro t. induction t; try reflexivity. exact IHt.
Qed.

Lemma closed_inst (Σ : global_env_ext) mf σ :
  closed_replayb Σ mf = true ->
  inst_mfix mf σ = mf /\
  @guard_obligations closed_replay Σ (inst_mfix mf σ) =
    map (inst_ob σ) (@guard_obligations closed_replay Σ mf).
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
  destruct (Representative.closed_inst Σ _ σ ok) as [same obs]. rw same in obs.
  unfold Representative.closed_replayb in ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [cl _].
  rw canonical_closed in cl. have e := inst_closed0 σ _ cl.
  change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e.
  split; [exact e|]. rw e. exact obs.
Qed.

Lemma closed_universes (Σ : global_env_ext) mf u univs :
  closed_replayb Σ mf = true ->
  closed_replayb (Σ.1, univs) (subst_instance_mfix mf u) = true /\
  @guard_obligations closed_replay (Σ.1, univs) (subst_instance_mfix mf u) =
    map (si_ob u) (@guard_obligations closed_replay Σ mf).
Proof.
  intro ok.
  destruct (closed_lookup Σ (Σ.1, univs) mf (fun _ _ h => h) ok) as [ok' same].
  unfold closed_replayb in ok. apply andb_prop in ok as [ok obs].
  apply andb_prop in ok as [_ cl]. have e := closedu_subst_instance u _ cl.
  change (tFix (subst_instance_mfix (canonical mf) u) 0 = tFix (canonical mf) 0) in e.
  injection e as e. split.
  - unfold closed_replayb. now rw canonical_su e.
  - cbn [guard_obligations closed_replay] in same |- *. rw canonical_su e same.
    clear same. induction (@guard_obligations Representative.closed_replay Σ (canonical mf)) as [|o l ih]; [reflexivity|].
    cbn [forallb] in obs. apply andb_prop in obs as [ho hl].
    cbn [map]. rw (fixed_ob_su u _ ho). f_equal. apply ih. exact hl.
Qed.

Lemma closed_rename (Σ : global_env_ext) mf f :
  closed_replayb Σ mf = true ->
  rename_mfix mf f = mf /\
  @guard_obligations closed_replay Σ (rename_mfix mf f) =
    map (inst_ob (ren f)) (@guard_obligations closed_replay Σ mf).
Proof.
  have same : rename_mfix mf f = inst_mfix mf (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro fi.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intro i. symmetry. apply ren_shiftn. }
  rw same. apply closed_inst.
Qed.

Section ClosedLaws.
Local Existing Instance closed_replay.
Theorem closed_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf closed_replay.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' raised ok. exact (proj1 (closed_raise mf mf' raised Σ ok)).
    + intros Σ Γ mf mf' i same ok.
      change (closed_replayb Σ mf' = true). rw -(closed_names Σ mf mf' i same). exact ok.
    + intros Σ Σ' Γ mf [_ keep _ _] ok.
      exact (proj1 (closed_lookup Σ Σ' mf (fun k md => keep k _) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj1 (closed_complete Σ kn md mf ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl valid ok. exact (proj1 (closed_universes Σ mf u decl ok)).
    + intros flags pc Σ wfΣ Γ Δ mf σ _ ok. now rw (proj1 (closed_inst Σ mf σ ok)).
    + intros flags pc P Σ wfΣ Γ Δ mf f _ ok. now rw (proj1 (closed_rename Σ mf f ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (closed_lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (closed_complete Σ kn md mf ok)).
    + intros Σ kn md md' Γ mf ok.
      change (closed_replayb (arities_env Σ kn md) mf = true) in ok.
      unfold closed_replayb, Representative.closed_replayb in ok. cbn zeta in ok.
      apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
      apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ accepted].
      exact (lookup_arities_swap _ Σ kn md md' [] (canonical mf) accepted).
    + intros Σ Γ mf u decl ok _. exact (proj2 (closed_universes Σ mf u decl ok)).
    + intros pc Σ wfΣ Γ mf σ ok _. exact (proj2 (closed_inst Σ mf σ ok)).
    + intros pc Σ wfΣ Γ mf f ok _. exact (proj2 (closed_rename Σ mf f ok)).
    + intros Σ Γ mf mf' ok raised. exact (proj2 (closed_raise mf mf' raised Σ ok)).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u decl ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ wfΣ Γ mf σ ok _. cbn. now rw (proj1 (closed_inst Σ mf σ ok)).
    + intros Σ Γ mf f ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' ok raised. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_raise mf mf' raised).
    + intros pc Σ wfΣ Γ mf ok _. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_shape mf).
Qed.
End ClosedLaws.
End ClosedReplayF.
