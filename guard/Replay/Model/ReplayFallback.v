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

From MetaRocq.SetModel Require ClosedReplay.

Module ReplayFallbackF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Include ClosedReplay.ClosedReplayF Z C G.
Import M.

(** The two guards read the same major declaration. In particular,
    extending the environment cannot turn a previous structural refusal
    into a success at a block accepted by replay. *)
Section Fallback.
Import FixShape.

Local Lemma read_prod n t :
  strip_prods (S n) t =
    match strip_up t with
    | tProd na s _ A B =>
        obind (strip_prods n B) (fun '(Γ,T) => Some (Γ ++ [vass na s A],T))
    | _ => None end.
Proof. reflexivity. Qed.

Local Lemma last_product n t d Δ T :
  strip_prods (S n) t = Some (d :: Δ,T) ->
  exists Γ U na s r, strip_prods n t = Some (Γ,U) /\
    strip_up U = tProd na s r d.(decl_type) T.
Proof.
  induction n in t, Δ |- *.
  - cbn [strip_prods RecursionSyntax.strip_prods].
    destruct (strip_up t) eqn:prod; try discriminate.
    intros h. inversion h; subst. exists [], t, na, sA, sB. split; [reflexivity|exact prod].
  - rw (read_prod (S n)) (read_prod n t).
    destruct (strip_up t) eqn:prod; try discriminate.
    match goal with |- context [strip_prods (S n) ?B] => let body := fresh "tail" in rename B into body end.
    destruct (strip_prods (S n) tail) as [[[|arg ctx] X]|] eqn:inner; try discriminate.
    + intro h. have len := strip_prods_length _ _ _ _ inner. discriminate.
    + intro h. inversion h; subst. destruct (IHn tail ctx inner) as (Γ & U & a & j & k & pr & endp).
      eexists. exists U, a, j, k. split; [|exact endp].
      now rw pr.
Qed.

Local Lemma rejection_kept Σ Σ' d rest kn :
  def_kn d = Some kn ->
  lookup_env Σ' kn = lookup_env Σ kn ->
  skeleton_accepted Σ (d :: rest) = false ->
  skeleton_accepted Σ' (d :: rest) = false.
Proof.
  intros key same no. destruct (skeleton_accepted Σ' _) eqn:ok; [|reflexivity].
  destruct (skeleton_accepted_block _ _ ok) as (k & m & i & _ & _ & _ & all).
  have first := all d (or_introl eq_refl).
  rw (def_kn_guard_skeleton _ _ key) in first. injection first as <-.
  unfold skeleton_accepted in ok.
  rw (fix_obligations_lk_lookups (skeleton_lookup_ind Σ) (skeleton_lookup_ind Σ') _ kn) in ok.
  - intros e he. apply in_map_iff in he as [x [<- hx]]. exact (all x hx).
  - unfold skeleton_lookup_ind, lookup_ind. now rw same.
  - unfold skeleton_accepted in no. congruence.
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
Local Lemma rejection_data (Σ Σ' : global_env_ext) mf kn md u :
  replay_data Σ mf = Some (kn, md, u) ->
  replay_data Σ' mf = Some (kn, md, u) ->
  skeleton_accepted Σ.1 mf = false -> skeleton_accepted Σ'.1 mf = false.
Proof.
  destruct mf as [|d rest]; [discriminate|].
  unfold replay_data, major_type. cbn [nargs G.fdty nth_error].
  destruct (strip_prods (S (rarg d)) (dtype d)) as [[[|arg ctx] T]|] eqn:prod; try discriminate.
  destruct (last_product _ _ _ _ _ prod) as (Γ & U & a & j & k & pr & endp).
  destruct (decl_type arg) eqn:ty; try discriminate.
  match goal with |- context [lookup_env Σ.1 ?c] =>
    destruct (lookup_env Σ.1 c) as [[|m]|] eqn:x; try discriminate;
    destruct (lookup_env Σ'.1 c) as [[|m']|] eqn:y; try discriminate end.
  intros p q. inversion p; inversion q; subst.
  eapply rejection_kept.
  - unfold def_kn. rw pr endp. reflexivity.
  - congruence.
Qed.

(** Normalization already removes the names and root lifts ignored by
    the structural guard. Thus a substitution that fixes the replay
    representative cannot switch the source of the obligations. *)
Lemma canonical_skeleton mf :
  map guard_skeleton_def mf = map skeleton_def (canonical mf).
Proof.
  unfold canonical, nl_mfix. rw !map_map.
  apply List.map_ext. intros d.
  unfold guard_skeleton_def, canonical_def, skeleton_def, map_def_su, map_def_anon.
  cbn [dtype dbody dname dsort rarg].
  rw RecursionSyntax.strip_up_s_fst skeleton_strip_up.
  now rw !TemplateFixElimGuardCorrect.TemplateFixElimGuardLayout.SyntaxReadback.annotation_skeleton_nl.
Qed.

(** Structural acceptance has priority. Otherwise use closed replay. *)
Definition fallbackb (Σ : global_env_ext) mf :=
  if skeleton_accepted Σ.1 mf then true else closed_replayb Σ mf.

Lemma fallback_accepts Σ mf :
  fallbackb Σ mf = true <->
  skeleton_accepted Σ.1 mf = true \/ closed_replayb Σ mf = true.
Proof.
  unfold fallbackb. destruct (skeleton_accepted Σ.1 mf); intuition discriminate.
Qed.

Lemma closed_replay_skeleton Σ mf :
  closed_replayb Σ mf = true ->
  closedn 0 (tFix (map guard_skeleton_def mf) 0) = true.
Proof.
  unfold closed_replayb, Representative.closed_replayb. cbn zeta.
  intro ok. do 4 apply andb_prop in ok as [ok _].
  rw canonical_skeleton. exact (PCUICFixShapeSkeleton.closedn_annotation_skeleton _ _ ok).
Qed.

Definition fallback_obs (Σ : global_env_ext) mf :=
  if skeleton_accepted Σ.1 mf then fix_obligation_list Σ.1 mf else
    @guard_obligations closed_replay Σ mf.

Definition fallback : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => fallbackb Σ mf = true | CoFix => False end;
     guard_obligations := fallback_obs;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Local Lemma fallback_transfer (Σ Σ' : global_env_ext) mf :
  answers_alike Σ.1 Σ'.1 lookup_ind ->
  (forall h, major_hint ReplayDepth.bound Σ (canonical mf) = Some h ->
    replay_data Σ' (canonical mf) = replay_data Σ (canonical mf)) ->
  fallbackb Σ mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs Σ mf.
Proof.
  intros alike keep. unfold fallbackb, fallback_obs.
  destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have yes := skeleton_accepted_lookups _ _ _ old (answers_alike_skeleton _ _ alike).
    rw yes. split; [reflexivity|].
    unfold fix_obligation_list. now rw (fix_obligations_lookups _ _ _ old alike).
  - unfold closed_replayb, Representative.closed_replayb. cbn zeta.
    intros ok. assert (accepted := ok).
    do 3 apply andb_prop in accepted as [accepted _].
    apply andb_prop in accepted as [_ accepted].
    destruct (lookup_replay_transfer _ _ _ [] _ keep accepted) as [yes obs].
    unfold lookup_replayb in accepted.
    destruct (major_hint _ _ _) as [h|] eqn:hint; [|discriminate].
    have same := keep _ eq_refl.
    destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:hd.
    2: { unfold major_hint in hint. now rw hd in hint. }
    rw canonical_data in same. rw canonical_data in hd.
    rw (rejection_data Σ Σ' mf kn md u hd same old).
    cbn [guard_obligations closed_replay Representative.closed_replay] in ok |- *.
    rw obs. split; [|reflexivity].
    rw yes. unfold lookup_replayb in ok. rw hint in ok.
    now rw accepted in ok.
Qed.

Lemma fallback_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  fallbackb Σ mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs Σ mf.
Proof.
  intros keep. apply fallback_transfer; [exact (answers_alike_inductive _ _ keep)|].
  intros h hint. unfold major_hint in hint.
  destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:data; [|discriminate].
  exact (replay_data_kept _ _ _ _ _ _ keep data).
Qed.

Lemma fallback_pending Σ kn md mf (Σ' : global_env_ext) :
  answers_alike (arities_env Σ kn md).1 Σ'.1 lookup_ind ->
  (forall c, (c == kn) = false -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  fallbackb (arities_env Σ kn md) mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs (arities_env Σ kn md) mf.
Proof.
  intros alike other. apply fallback_transfer; [exact alike|].
  intros h. unfold major_hint, replay_data.
  destruct (major_type (canonical mf) 0); try discriminate.
  match goal with |- context [lookup_env (arities_env _ _ _).1 ?c] =>
    change (lookup_env (arities_env Σ kn md).1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ.1 c);
    destruct (c == kn) eqn:cmp; [|now rw (other _ cmp)] end.
  destruct md as [fin n r pars bodies univs variance]. destruct bodies; discriminate.
Qed.

Lemma fallback_raise Σ mf mf' (raised : raised_mfix mf mf') :
  fallbackb Σ mf = true ->
  fallbackb Σ mf' = true /\ fallback_obs Σ mf' = fallback_obs Σ mf.
Proof.
  have e : map guard_skeleton_def mf' = map guard_skeleton_def mf.
  { now rw !map_guard_skeleton (raised_mfix_skeleton _ _ raised). }
  unfold fallbackb, fallback_obs, skeleton_accepted. rw e (fix_obligation_list_raise _ _ _ raised).
  unfold closed_replayb. cbn [guard_obligations closed_replay].
  rw (canonical_raise _ _ raised). now split.
Qed.

Section Laws.
Local Existing Instance fallback.
Lemma fallback_su {gc : GuardChecker} Σ mf u decl :
  fallbackb Σ mf = true ->
  fallbackb (Σ.1,decl) (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ,
    All (on_obligation (@typing cf gc Σ) Γ) (fallback_obs Σ mf) ->
    fallback_obs (Σ.1,decl) (subst_instance_mfix mf u) = map (si_ob u) (fallback_obs Σ mf).
Proof.
  unfold fallbackb, fallback_obs. cbn [fst].
  destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have gd : @fix_guard structural_guard_checker Σ [] mf.
    { apply structural_guard_spec. exact old. }
    have new := structural_fix_guard_subst_instance Σ [] mf u decl gd.
    apply structural_guard_spec in new.
    change (skeleton_accepted Σ.1 (subst_instance_mfix mf u) = true) in new.
    rw new. split; [reflexivity|]. intros cf Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn. exact (fix_obligations_lk_si _ _ _ _ eqn).
  - intros ok. destruct (closed_universes Σ mf u decl ok) as [new obs].
    unfold closed_replayb in ok.
    apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ fixed].
    have same := closedu_subst_instance u _ fixed.
    change (tFix (subst_instance_mfix (canonical mf) u) 0 = tFix (canonical mf) 0) in same.
    injection same as same.
    unfold skeleton_accepted in old |- *.
    rw canonical_skeleton in old. rw canonical_skeleton canonical_su same old new obs. now split.
Qed.

Lemma fallback_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : @wf pc cf gc Σ) mf σ :
  fallbackb Σ mf = true ->
  fallbackb Σ (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (fallback_obs Σ mf) ->
    fallback_obs Σ (inst_mfix mf σ) = map (inst_ob σ) (fallback_obs Σ mf).
Proof.
  unfold fallbackb, fallback_obs. destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have yes := skeleton_accepted_inst Σ.1 (wfΣ := well) mf σ old.
    rw yes. split; [reflexivity|]. intros Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn.
    exact (fix_obligations_inst (wfΣ := well) mf σ obs eqn).
  - intros ok. destruct (closed_inst Σ mf σ ok) as [same obs].
    rw same old. rw same in obs. split; [exact ok|intros; exact obs].
Qed.

Lemma fallback_depth_inst {gc : GuardChecker} {cf : checker_flags}
    (Σ : global_env_ext) mf σ :
  fallbackb Σ mf = true ->
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (fallback_obs Σ mf) ->
    map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (inst_mfix mf σ) =
    map MetaRocq.PCUIC.PCUICGuardDepth.def_depth mf.
Proof.
  intros ok Γ ty. unfold fallbackb in ok. unfold fallback_obs in ty.
  destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - destruct (fix_obligations Σ.1 mf) as [obs|] eqn:e.
    + exact (structural_depth_inst _ mf obs σ e).
    + exfalso. unfold fix_obligation_list in ty. rw e in ty.
      inversion ty as [|? ? p]. exact (typing_annotation_mismatch (fst p)).
  - now rw (proj1 (closed_inst Σ mf σ ok)).
Qed.

Theorem fallback_correct (cf : checker_flags) : @GuardCheckerCorrect cf fallback.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' raised ok. exact (proj1 (fallback_raise Σ mf mf' raised ok)).
    + intros Σ Γ mf mf' i same ok.
      change (fallbackb Σ mf' = true).
      unfold fallbackb, skeleton_accepted.
      rw -(guard_skeleton_upto_names _ _ _ same) -(closed_names Σ _ _ _ same). exact ok.
    + intros Σ Σ' Γ mf [_ keep _ _] ok.
      exact (proj1 (fallback_lookup Σ Σ' mf (fun k md => keep k _) ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj1 (fallback_pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (fallback_su (gc:=fallback) Σ mf u decl ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (fallback_inst Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (fallback_inst Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (fallback_lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj2 (fallback_pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros Σ kn md md' Γ mf ok.
      refine (proj2 (fallback_pending Σ kn md mf (arities_env Σ kn md')
        (answers_alike_arities_swap _ _ _ _) _ ok)).
      intros c other. change ((if c == kn then Some (InductiveDecl (arities_decl md'))
                               else lookup_env Σ.1 c) = lookup_env Σ.1 c). now rw other.
    + intros Σ Γ mf u decl ok ty. exact (proj2 (fallback_su (gc:=fallback) Σ mf u decl ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (fallback_inst Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (fallback_inst Σ well mf (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok raised. exact (proj2 (fallback_raise Σ mf mf' raised ok)).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u decl ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ ok ty. exact (fallback_depth_inst Σ mf σ ok Γ ty).
    + intros Σ Γ mf f ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' ok raised. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_raise mf mf' raised).
    + intros pc Σ well Γ mf ok _. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_shape mf).
Qed.
End Laws.

Lemma fallback_body_stable (cf : checker_flags) : @GuardBodyStable cf fallback.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (fallback_lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.

Definition fallback_semantic_sound {cf : checker_flags} {pc : PositivityCriterion} :
    G.semantic_guard_sound cf fallback pc.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp.
    have ok : fallbackb Σ mf = true := hp.2.1.
    unfold fallbackb in ok. destruct (skeleton_accepted Σ.1 mf) eqn:route.
    + have premises : G.structural_prems (gc:=fallback) Σ g Γ mf.
      { destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
        refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))).
        cbn [guard_obligations fallback] in obs. unfold fallback_obs in obs. now rw route in obs. }
      apply (G.structural_solution_of_environment (gc:=fallback) Σ g env Γ mf (fun d => le_n _) premises).
      intros obs bf. destruct (G.fix_prems_obligations_real _ _ _ _ premises) as [obs' ho].
      exact (G.kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (G.bf_map _ _ _ bf)
        (G.bf_lookup _ _ _ bf) (G.bf_kn_eq _ _ _ bf)).
    + refine (closed_solution Σ g env Γ mf hp ok (fun d => le_n _) _).
      change (@guard_obligations closed_replay Σ mf = fallback_obs Σ mf).
      unfold fallback_obs. now rw route.
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.
End Fallback.

End ReplayFallbackF.
