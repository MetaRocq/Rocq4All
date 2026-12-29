(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping PCUICGuard
  PCUICGuardSpecification PCUICRecursionSyntax PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICGuardCorrectProofs PCUICFixShapeInst.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets RecursorView ScopedFold.
Set Default Goal Selector "!".

(** The checker inspects only the heads of case branches beneath the
    lambdas. Recover the case in the original definition, retaining
    the exact binder depth at which the branch rule was applied. *)
Module OriginalCases.

Definition branches m n (bs : list (branch term)) :=
  map (fun b => {| bcontext := b.(bcontext);
    bbody := RecursorView.rule (#|b.(bcontext)| + m) n b.(bbody) |}) bs.

Lemma recover m k n t ci p a bs :
    FixShape.strip_lambdas m (RecursorView.view k n t) = Some (tCase ci p a bs) ->
    ∑ old, (FixShape.strip_lambdas m t = Some (tCase ci p a old)) ×
      ((bs = old) + (bs = branches (m+k) n old))%type.
Proof.
  induction m as [|m ih] in k,t |- *; rw RecursorView.view_eq;
    destruct (noccur_plain_idx _ _ _) eqn:free.
  - intros e. exists bs. split; [exact e|now left].
  - destruct t; cbn [FixShape.strip_lambdas]; try discriminate.
    intros e. injection e as -> -> -> <-. eexists. split; [reflexivity|now right].
  - intros e. exists bs. split; [exact e|now left].
  - destruct t; cbn [FixShape.strip_lambdas]; try discriminate.
    replace (S m + k) with (m + S k) by lia. apply ih.
Qed.

Lemma wf_view Σ mf :
    wf_fixpoint Σ mf -> wf_fixpoint Σ (RecursorView.block mf).
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen, RecursorView.block. rw map_map forallb_map.
  have h : map (check_one_fix ∘ map_def (@id term) (RecursorView.view 0 #|mf|)) mf =
      map check_one_fix mf by (apply map_ext; intros []; reflexivity).
  rw h. move/andP => [all same]. apply/andP. split; [|exact same].
  move/forallb_forall: all => all. apply forallb_forall. intros d hd. specialize (all d hd).
  destruct d as [na T b r s]. change (isLambda_up (RecursorView.view 0 #|mf| b) = true).
  change (isLambda_up b = true) in all.
  rw RecursorView.view_eq. destruct (noccur_plain_idx _ _ _); [exact all|].
  destruct b; exact all.
Qed.

End OriginalCases.

Module RecursorStructural (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Import D D.L.

Section Agreement.
Context (agreement : forall g v k n ρ σ t,
    (forall j, j < k \/ k+n <= j -> ρ j ≡ σ j) ->
    interp g v ρ (RecursorView.rule k n t) ≡ interp g v σ (RecursorView.rule k n t) ->
    interp g v ρ t ≡ interp g v σ t).

Section Viewed.
Context {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext) (g : genv)
  (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
  (Γ : context) (mf : mfixpoint) (hp : @fix_prems cf gc Σ g Γ mf).
Let viewed := RecursorView.block mf.

Lemma same_count : #|mf| = #|viewed|.
Proof. unfold viewed, RecursorView.block. now rw length_map. Qed.

Lemma same_type k : fdty mf k = fdty viewed k.
Proof.
  unfold fdty, viewed, RecursorView.block. rw nth_error_map. now destruct (nth_error mf k).
Qed.

Lemma original_case k d sh : nth_error viewed k = Some d -> shape_facts Σ d sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    ∑ old, (FixShape.strip_lambdas m (fdbody mf k) =
        Some (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) old)) ×
      ((sh.(FixShape.fs_brs) = old) + (sh.(FixShape.fs_brs) = OriginalCases.branches m #|viewed| old))%type.
Proof.
  intros slot sf m. have e := sf_body _ _ _ sf.
  unfold fdbody. unfold viewed, RecursorView.block in slot. rw nth_error_map in slot.
  destruct (nth_error mf k) as [d'|] eqn:a; [|discriminate].
  injection slot as <-. cbn [map_def dbody] in e.
  have h := OriginalCases.recover m 0 #|mf| d'.(BasicAst.dbody) _ _ _ _ e.
  rw Nat.add_0_r in h. rw -same_count. exact h.
Qed.

Lemma original_elimination k d sh : nth_error viewed k = Some d -> shape_facts Σ d sh ->
    ∑ mdecl idecl, declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort).
Proof.
  intros slot sf. destruct (original_case k d sh slot sf) as [bs [h _]].
  unfold fdbody in h. destruct (nth_error mf k) as [d'|] eqn:a.
  2:{ unfold viewed, RecursorView.block in slot. rw nth_error_map a in slot. discriminate. }
  destruct (All_nth_error _ _ _ _ _ hp.2.2.2.1 a) as [[ht _] _].
  destruct (typing_strip_lambdas _ _ _ _ _ _ ht h) as [Γ' [T' hc]].
  destruct (typing_case_inv _ _ _ _ hc _ _ _ _ eq_refl) as [md [id [hd rest]]].
  rw (sf_ci _ _ _ sf) in hd. exact (md; (id; (hd, rest))).
Qed.

Definition original_inner shapes k :=
  match FixShape.strip_lambdas (tm viewed shapes k) (fdbody mf k) with
  | Some t => t | None => tRel 0 end.

(** The viewed branch obligations supply the structural induction.
    The original body typing supplies the case side conditions and
    the result type on total assignments. No typing derivation for
    the transformed block is required. *)
Theorem structural_view (em : forall x A, x ∈ A ∨ ¬ (x ∈ A))
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) :
    @guard_obligations gc Σ mf = FixShape.fix_obligation_list Σ viewed ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  intro checks. have all := hp.2.2.2.2.2.1.
  rw checks in all. unfold FixShape.fix_obligation_list in all.
  destruct (FixShape.fix_obligations Σ viewed) as [obs|] eqn:ho.
  2:{ inversion all as [|? ? p]. exact (False_rect _
        (PCUICGuardCorrectProofs.typing_annotation_mismatch (tpx_tp Σ g p.1).1)). }
  have bf := fix_obligations_facts _ _ _ ho.
  have hg := ge_ok _ _ env. have hclosed := ge_closed _ _ env.
  have hctor := ge_ctor _ _ env. have hbranch := ge_branch _ _ env.
  have huniq := ge_uniq _ _ env. have hrec := ge_rec _ _ env.
  have hsingle_ctors := ge_single_ctors _ _ env. have hsingle_args := ge_single_args _ _ env.
  have sub := ge_ind_sub _ _ env.
  have hind_sub' := fun ind md id u v args x hd hinf hv hx =>
    fstS (sndS (sub ind md id u v args x hd hinf hv hx)).
  have hpfit := fun ind md id u v args x hd hinf hv hx =>
    fstS (sub ind md id u v args x hd hinf hv hx).
  assert (hcasety : forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh ->
    consistent_instance_ext Σ (bf_mdecl _ _ _ bf).(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    (forall idecl, nth_error (bf_mdecl _ _ _ bf).(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
       is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort))).
  { intros k sh hsh. destruct (bf_shape_facts Σ viewed obs bf k sh hsh) as [d [hk sf]].
    destruct (original_elimination k d sh hk sf) as [md [id [hd [cons elim]]]].
    have hmd : md = bf_mdecl _ _ _ bf.
    { apply (huniq (bf_kn _ _ _ bf)); [|exact (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf))].
      rw -(bf_kn_eq _ _ _ bf _ _ hsh). exact (proj1 hd). }
    subst md. split; [exact cons|]. intros id' hi. rw (proj2 hd) in hi. injection hi as <-. exact elim. }
  destruct (PCUICFixShapeInst.fix_obligations_kernel_checks Σ viewed obs _ _ _
    ho (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)) as [_ [idx pars]].
  destruct (block_hyps_from_cases Σ g hg hclosed (ge_recinst _ _ env)
    (ge_idxsem _ _ env) hpfit (ge_idxcl _ _ env) Γ viewed obs bf
    (obs; ho) (fun k sh hk => (hcasety k sh hk).1) {| fc_idx := idx; fc_recpars := pars |}) as [bh hmot].
  have finite : check_recursivity_kind (lookup_env Σ) (bf_kn _ _ _ bf) Finite.
  { have hs := bf_map _ _ _ bf. have hkn := bf_kn_eq _ _ _ bf.
    destruct (bf_shapes _ _ _ bf) as [|sh0 shs] eqn:e.
    - unfold FixShape.fix_obligations, FixShape.fix_obligations_lk in ho. rw hs in ho. discriminate.
    - have h := wf_fixpoint_shapes _ _ _ 0 sh0 (OriginalCases.wf_view _ _ hp.2.2.2.2.1) hs eq_refl.
      now rw (hkn 0 sh0 eq_refl) in h. }
  set (Δf := match bf_shapes _ _ _ bf with sh :: _ => sh.(FixShape.fs_fixed) | [] => [] end).
  assert (hfixed : forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh -> sh.(FixShape.fs_fixed) = Δf).
  { intros k sh hk. unfold Δf. destruct (bf_shapes _ _ _ bf) as [|sh0 shs] eqn:e; [destruct k; discriminate|].
    have h := bf_fixed _ _ _ bf k 0 sh sh0. rw e in h. exact (h hk eq_refl). }
  constructor. intros v γ hv hγ.
  have hrec' := fun P hs => hrec _ _ _ v P (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf))
    finite hv (bh_u0len _ _ _ _ _ _ _ bh) hs.
  have body := ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
     Γ mf hp.2.2.2.1 v γ hv hγ.
  have known := ordinary_fix_headok Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
     Γ mf hp.2.2.1 v γ hv hγ.
  assert (heads : forall k, k < #|viewed| -> headok g v γ (fdty viewed k)).
  { intros k hk. rw -same_type. apply known. now rw same_count. }
  have hobm : All (fun ob => Box (interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob))) obs.
  { eapply All_impl; [exact all|]. intros ob [h _]. destruct (tpx_tp Σ g h) as [_ [_ hm]].
    destruct (box2_fst hm) as [ok]. constructor. exact (ok v γ hv hγ). }
  have habs : All (fun ob => PabsT Σ g Γ (ob_lambda ob)) obs.
  { eapply All_impl; [exact all|]. intros ob [[_ [_ [h _]]] _]. exact h. }
  have hhd : All (fun ob => Box (headok g v γ (ob_pi ob))) obs.
  { eapply All_impl; [exact all|]. intros ob [_ h]. destruct (tpx_tp Σ g h) as [_ [_ [_ hm]]].
    constructor. exact (hm v γ hv hγ). }
  destruct hmot as [hprop|hrelm].
  - have member := inh_prop Σ g hg hctor hclosed viewed (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) obs
             (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf) (bf_defs _ _ _ bf) Δf hfixed
             (bh_Pf _ _ _ _ _ _ _ bh) (bh_u0 _ _ _ _ _ _ _ bh) (bh_pars _ _ _ _ _ _ _ bh) (bh_u0len _ _ _ _ _ _ _ bh)
             (bh_recarg _ _ _ _ _ _ _ bh) hprop v γ hobm
             hrec' (bh_idx _ _ _ _ _ _ _ bh Δf hfixed v γ hv hγ).
    apply fix_sol_prop; [| |exact body].
    all: intros k hk; rw same_type; rw same_count in hk;
      unfold fdty; destruct (nth_error viewed k) as [d|] eqn:a; [|apply nth_error_None in a; lia].
    + destruct (ty_shape_of_def _ _ _ (bf_map _ _ _ bf) _ _ a) as [sh slot].
      apply (proprods_sub _ _ (S d.(rarg) + #|sh.(FixShape.fs_rest)|)); [lia|exact (hprop _ _ _ a slot)].
    + exact (member _ _ a).
  - refine (fix_ok_original Σ g hg hctor hclosed hbranch hind_sub' viewed (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf)
             (bf_mdecl _ _ _ bf) obs (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf) (bf_defs _ _ _ bf)
             hrelm hpfit hsingle_ctors hsingle_args hcasety v γ hobm hv Γ hγ
             habs Δf hfixed
             (bh_Pf _ _ _ _ _ _ _ bh) (bh_u0 _ _ _ _ _ _ _ bh) (bh_pars _ _ _ _ _ _ _ bh) (bh_u0len _ _ _ _ _ _ _ bh)
             (bh_recarg _ _ _ _ _ _ _ bh) hrec' heads
             hhd
             (bh_idx _ _ _ _ _ _ _ bh Δf hfixed v γ hv hγ)
             mf (original_inner (bf_shapes _ _ _ bf)) same_count same_type _ em _ body
             (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2 v γ hv hγ)).
    + intros k d sh hk hsh m.
      have sf := ty_shape_facts _ _ _ (bf_map _ _ _ bf) _ _ _ hk hsh.
      destruct (original_case k d sh hk sf) as [bs [h which]].
      exists bs. split.
      * unfold original_inner, tm. now rw hk hsh h.
      * intros c br slot. destruct which as [eq|eq]; rw eq in slot.
        -- exists br. split; [exact slot|]. split; [reflexivity|]. constructor. intros E F _ e. exact e.
        -- unfold OriginalCases.branches in slot. rw nth_error_map in slot.
           destruct (nth_error bs c) as [b|] eqn:e; [|discriminate].
           injection slot as <-. exists b. split; [reflexivity|]. split; [reflexivity|].
           constructor. intros E F same. exact (agreement g v (#|b.(bcontext)| + m) #|viewed| E F b.(bbody) same).
    + intros k hk. rw same_count in hk.
      destruct (nth_error viewed k) as [d|] eqn:a; [|apply nth_error_None in a; lia].
      destruct (ty_shape_of_def _ _ _ (bf_map _ _ _ bf) _ _ a) as [sh slot].
      have sf := ty_shape_facts _ _ _ (bf_map _ _ _ bf) _ _ _ a slot.
      destruct (original_case k d sh a sf) as [bs [h _]].
      unfold original_inner, tm. now rw a slot h.
Qed.
End Viewed.
End Agreement.
End RecursorStructural.
