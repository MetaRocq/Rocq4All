(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelRecursive ModelW
  ModelRel ModelGlobal ModelRelBlock ConsistencySpec.

(** * The interpretation of a well-formed environment is a model

    Each supported block, checked against its arities, provides what
    [env_model_cons] asks of it, so by induction on a well-formed
    environment with supported blocks and no axioms, its interpretation is a
    model. *)

Module ModelBlocks (Import Z : IZFU).
Include ModelRelBlock.ModelRelBlock Z.
Import L.

Set Default Goal Selector "!".

(** ** Fields that are proofs *)

Lemma sorts_ctx_sorts {cf : checker_flags} (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> map decl_sort (filter is_ass Δ) = us.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - destruct us; [reflexivity|intros []].
  - intros [h _]. exact (IH _ h).
  - destruct us as [|u us]; [intros []|]. intros [h [_ e]]. rw (IH _ h). now rw e.
Qed.

Section Props.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

(** The values of the arguments whose sort is a proposition are the one
    proof. *)
Lemma sorts_ctx_props Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v γ bs, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  tsat g v (List.rev Δ) γ bs -> #|bs| = context_assumptions Δ ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts Δ) Sort.type0) -> nth j bs ∅ ≡ ∅.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v γ bs _ _ _ hl j hj. cbn in hl. lia.
  - intros [hΔ _] v γ bs hv hγ hs hl j hj hp.
    apply tsat_app in hs. destruct hs as [hs _].
    exact (IH _ hΔ v γ bs hv hγ hs hl j hj hp).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hjd e]] v γ bs hv hγ hs hl j hj hp.
    cbn in hl. apply tsat_app in hs. destruct hs as [hs1 hs2].
    have hca : context_assumptions (List.rev Δ) = context_assumptions Δ by apply context_assumptions_rev.
    have has : asorts ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Δ) =
               asorts Δ ++ [s] by reflexivity.
    rw has in hp.
    destruct (Nat.ltb_spec j (context_assumptions Δ)) as [hjl|hjl].
    + rw app_nth1 in hp; [rw asorts_length; lia|].
      assert (hs1' : tsat g v (List.rev Δ) γ (firstn (context_assumptions Δ) bs)).
      { apply (tsat_args_app _ _ _ _ _ (skipn (context_assumptions Δ) bs)); [rw length_firstn; lia|].
        now rw firstn_skipn. }
      have h := IH _ hΔ v γ _ hv hγ hs1' ltac:(rw length_firstn; lia) j ltac:(rw length_firstn; lia) hp.
      rw nth_firstn in h. destruct (Nat.ltb_spec j (context_assumptions Δ)); [exact h|lia].
    + replace j with (context_assumptions Δ) in * by lia.
      rw app_nth2 in hp; [rw asorts_length; lia|]. rw asorts_length Nat.sub_diag in hp. cbn in hp.
      rw hca in hs2. cbn in hs2. destruct hs2 as [hb _].
      set (E := tenv g v (List.rev Δ) γ bs) in *.
      assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
      { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
        have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
      have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hs1).
      destruct (lift_sort hjd) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
      pose proof (hm v E hv hsat) as hX. rw interp_tSort interp_sort_prop in hX; [exact hp|].
      have hnth : forall (l : list ZFSet) n, nth n l ∅ = hd ∅ (skipn n l).
      { clear. intros l. induction l as [|b l IH]; intros [|n]; cbn; try reflexivity.
        all: rw ?skipn_nil ?skipn_S; try reflexivity. apply IH. }
      rw hnth. exact (in_prop_empty _ _ hX hb).
Qed.

End Props.

(** A block whose constructors are checked against its arities. *)
Lemma block_ok_of {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsup.
  destruct (sound_in _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  have hma := env_model_cons univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities' kn mdecl (supported_finite _ _ hsup)),
                 block_ok_arities univs retro kn mdecl rest wfr IH hud hoi).
  destruct (sound_in _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  pose proof (genv_agree_sym _ _ _ (genv_agree_fresh univs retro kn
                (InductiveDecl (arities_decl mdecl)) rest hfresh)) as hra.
  pose proof (genv_agree_other kn (InductiveDecl (arities_decl mdecl)) rest) as har.
  assert (hctor : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    ∑ (hb : on_ind_body (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
                kn mdecl i idecl) cunivs,
      (nth_error (ind_cunivs hb) k = Some cunivs) ×
      on_constructor (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
        kn mdecl i idecl (ind_indices idecl) cdecl cunivs).
  { intros i idecl k cdecl hn hk.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
    exact (hb; (cunivs; (hc, oc))). }
  assert (hpos : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl)).
  { intros i idecl k cdecl hn hk. destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    exact (postel_of_ctor _ _ _ _ _ _ _ _ oc). }
  assert (hpsat : forall v pv,
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    tsat (genv_of rest) v (ptel mdecl) junk pv ->
    sat_ctx (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v
      (penv (genv_of rest) v mdecl pv) (ind_params mdecl)).
  { intros v pv hv hf. apply (sat_ctx_genv _ _ _ _ _ _ hra hp).
    exact (params_sat _ _ sndr _ v pv (onParams hoi) hv hf). }
  assert (hvc : forall i idecl k cdecl, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
      (ctel cdecl)).
  { intros i idecl k cdecl hno hn hk. have hv := block_noocc_ctors _ _ _ _ hno hn.
    eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
    unfold ctel. apply Forall_rev. exact (proj1 hv). }
  assert (hctel : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v (genv_of rest) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) (genv_of rest) _ kn _
             (fun c u v => eqS_refl _) har (hvc i idecl k cdecl hno hn hk)). }
  assert (hpg : forall v, tagree (genv_of rest) v (gself (mk_global_env univs rest retro) kn mdecl) v
                            (ptel mdecl)).
  { intros v. exact (tagree_tclosed _ _ _ v 0 _
      (genv_agree_sym _ _ _ (genv_agree_fresh univs retro kn (InductiveDecl mdecl) rest hfresh)) hp). }
  assert (hcself : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (genv_of rest) v (gself (mk_global_env univs rest retro) kn mdecl) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (genv_of rest) (genv_of ((kn, InductiveDecl mdecl) :: rest)) _ kn _
             (fun c u v => eqS_refl _)
             (genv_agree_sym _ _ _ (genv_agree_other kn (InductiveDecl mdecl) rest))
             (hvc i idecl k cdecl hno hn hk)). }
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    apply Forall_forall. intros cdecl hin. destruct (In_nth_error _ _ hin) as [k hk].
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    split; [|split].
    + exact (tclosed_impl _ _ _ _ (fun c h => h) (sorts_tclosed _ _ snda _ _ _ (on_cargs oc))).
    + eapply (ctx_inst_forallb _ _ _ _ (on_cindices oc)). intros t U hj.
      destruct (snda _ _ _ hj.1) as [hw _]. rw app_context_length in hw.
      exact (wfm_impl _ _ _ _ (fun c h => h) hw).
    + have hl := ctx_inst_length (on_cindices oc).
      rw context_assumptions_rev context_assumptions_lift_context in hl. exact hl.
  - intros i idecl k cdecl v pv hn hk hv hps hpv hf. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        - exfalso. destruct (prop_block_body _ _ _ _ hpb hn) as [hpr _]. now rw hpr in hps.
        - unfold gself in hf |- *. cbn [declarations] in hf |- *.
          rw (genv_of_rec kn mdecl rest hno) in hf |- *.
          exact (rel_small univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma i idecl k cdecl v pv
                   hn hk hv hps hpv hf). }
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s ->
                 X ∈ 𝕍 (lvl v (ind_sort idecl))).
    { pose proof (ind_sorts hb) as [_ hsm]. revert hsm hps.
      destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
      intros hsm _ s hs X hX.
      have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
      have hle := proj1 (Forall_forall _ _) hall s hs.
      destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
      exact (univ_le_incl (hle v hv) X hX). }
    pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
    have hr0 := tsmall_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk) (fun i => eqS_refl _)
                  (tall_tsmall _ _ _ _ _ ht).
    exact (tsmall_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
             (penv_agree _ _ _ _ _ _ (hpg v)) hr0).
  - intros i idecl s k cdecl hn hip hs hel hk.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hl := All2_length (onConstructors hb). apply nth_error_Some_length in hk.
    destruct (singleton_elim _ _ _ _ _ _ (ind_sorts hb) hip hs hel) as [e|[ss [e _]]];
      rw e in hl; cbn in hl; lia.
  - intros i idecl s cdecl v pv bs hn hip hs hel hk hv hpv hf hbl hbs. constructor.
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    destruct (singleton_elim _ _ _ _ _ _ (ind_sorts hb) hip hs hel) as [e|[ss [e hss]]];
      rw e in hcu; cbn in hcu; [discriminate|]. injection hcu as ->.
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s -> X ∈ 𝒫 oneS).
    { intros s' hs' X hX. rw interp_sort_prop in hX; [|exact hX].
      exact (proj1 (forallb_forall _ _) hss s' hs'). }
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    have hbl' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; now rw context_assumptions_rev).
    destruct (block_noocc kn mdecl) eqn:hno.
    + pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                    (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                    (fun i => eqS_refl _) hbr) as hba.
      exact (tall_empty _ _ _ _ _ ht hba hbl').
    + destruct (supported_rec _ _ hsup hno) as [hpb|hrb];
        [|exfalso; now rw (rel_block_relevant _ _ _ _ hrb hn) in hip].
      have hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)
        by (intros j id hj; exact (proj1 (prop_block_body _ _ _ _ hpb hj))).
      set (gA := gV (block_base (genv_of rest) kn (arities_decl mdecl)) kn mdecl
                   (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl)).
      have snd' := fst (arities_rec_sound univs retro kn mdecl rest (ind_universes mdecl)
                          (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl) wfr hfresh IH hma
                          (block_lfp_inv _ kn mdecl)
                          (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end)).
      assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of rest) gA)
        by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
      have hpsatA := sat_ctx_genv _ _ _ _ _ _ hgA hp (params_sat _ _ sndr _ v pv (onParams hoi) hv hfr).
      pose proof (sorts_ctx_tall _ _ snd' _ _ _ _ (on_cargs oc) v hv hq _ hpsatA) as ht.
      (* the constructor's arguments, read in the arities at the fixed point *)
      have hca : context_assumptions (ptel mdecl) = #|pv| by (unfold ptel; rw context_assumptions_rev; lia).
      have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
        by (rw hca; apply skipn_all_app).
      unfold gself in hf, hbs. cbn [declarations] in hf, hbs.
      rw (genv_of_rec kn mdecl rest hno) in hf hbs.
      set (gS := gV (block_base (genv_of rest) kn mdecl) kn mdecl
                   (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl)) in hf, hbs.
      assert (htot : tsat gS v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
      { apply tsat_app. split.
        - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hf).
        - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hbs). intros n.
          unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
      assert (hagS : genv_agree (fun c => negb (kn == c)) gS gA).
      { have fr : forall c, negb (kn == c) -> (c == kn) = false.
        { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
        split; [|split; [|split]]; cbn; try (intros; reflexivity).
        - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
        - intros ind k u w pv' cv h. unfold branch_of. now rw (fr _ h). }
      destruct (postel_sub2 kn mdecl gS gA v (fun _ _ _ => eqS_refl _) hagS
                  (fun ind args hk' x hx => hx) i _ _ (hpos i idecl 0 cdecl hn hk) _ _ _ eq_refl junk (pv ++ bs))
        as [hm _].
      pose proof (hm htot) as htotA. apply tsat_app in htotA. destruct htotA as [_ hsA].
      rw hskip in hsA.
      assert (hpA : tagree gA v (genv_of rest) v (ptel mdecl))
        by exact (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hgA) hp).
      assert (henv : forall n, tenv gA v (ptel mdecl) junk (pv ++ bs) n ≡ penv (genv_of rest) v mdecl pv n).
      { intros n. refine (trans (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n) _).
        exact (penv_agree _ _ _ _ _ _ hpA n). }
      exact (tall_empty _ _ _ _ _ ht (tsat_ext _ _ _ _ _ _ henv hsA) hbl').
  - intros i idecl hn hirr.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    pose proof (ind_relevance_compat hb) as h. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - exact hpos.
  - intros i idecl hn hne.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ exfalso. exact (hne (rec_noproj _ _ _ _ (supported_rec _ _ hsup hno) hn)). }
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    have hop := onProjections hb. cbn in hop.
    have hcs := onConstructors hb.
    destruct (ind_projs idecl) as [|p0 ps] eqn:hps; [now exfalso|].
    destruct (ind_ctors idecl) as [|o [|o' os]] eqn:hcs'; [destruct hop| |destruct hop].
    exists o. split; [reflexivity|]. split; [exact hop|].
    intros hip.
    destruct (singleton_elim _ _ _ _ _ Sort.type0 (ind_sorts hb) hip eq_refl
                ltac:(rw (on_projs_elim _ _ _ _ _ _ hop); reflexivity)) as [e|[ss [e hss]]].
    + exfalso. have hl := All2_length hcs. rw e in hl. cbn in hl. discriminate.
    + revert hcs. rw e. intros hcs. inversion hcs as [|? ? ? ? oc _]; subst.
      rw /asorts (sorts_ctx_sorts _ _ _ _ (on_cargs oc)) forallb_rev. exact hss.
  - intros i idecl cdecl v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ exfalso. exact (hne (rec_noproj _ _ _ _ (supported_rec _ _ hsup hno) hn)). }
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (sorts_ctx_props _ _ snda _ _ _ (on_cargs oc) v _ bs hv (hpsat v pv hv hfr) hba hbl j hj hjs).
Qed.

Lemma only_supported_tail univs retro kn d rest :
  only_supported (mk_global_env univs ((kn, d) :: rest) retro) ->
  only_supported (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

(** By induction on a well-formed environment with supported blocks and no
    axioms, its interpretation is a model. *)
Theorem env_model_wf {cf : checker_flags} univs retro decls :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  only_supported (mk_global_env univs decls retro) ->
  no_axioms (mk_global_env univs decls retro) ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hov hna.
  { constructor; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact hu|exact hrest]).
  specialize (IH (only_supported_tail _ _ _ _ _ hov) (no_axioms_tail _ _ _ _ _ hna)).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  apply (env_model_cons univs retro kn d rest _ wfr eq_refl hfresh IH).
  destruct d as [cb|mdecl]; cbn.
  - have hbody : cb.(cst_body) <> None by (unfold no_axioms in hna; now inversion hna).
    destruct (cst_body cb) as [b|] eqn:hb; [|contradiction].
    unfold on_constant_decl in hon. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty. rw hb in hbody'. cbn in hbody'.
    destruct (sound_in _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty _].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. exists b. split; [reflexivity|]. split; [exact hwty|]. split; [exact hwb|].
    constructor. intros v hv. exact (hsem v (fun _ => ∅) hv ttS).
  - have hvar : supported_decl kn mdecl by (inversion hov; assumption).
    exact (hvar, block_ok_of univs retro kn mdecl rest wfr hfresh IH hud hon hvar).
Qed.

End ModelBlocks.
