From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.

(** * Run 142: the expression oracles of the born kbx_tau field, discharged

    [born_kbx_tau] ([ModelNestedBornKbxTau.v]) takes the soundness of its
    two expression oracles ([hk_xok], [hk_nok]) as hypotheses.  For the
    typed oracles of the tau route ([mvp_beta_xokw ue rest] and
    [mvp_nokdb rest tg md], the latter without the untyped hit of the
    probes) they hold for the born block [mt := bsh_mt]: the TauSource
    facts [tau_xokw_mem_mt] / [tau_nok_sound_mt] are stated for any target
    block since run 142, and the hole / parameter premises of
    [tau_nok_sound_mt] come from the born layout ([born_bix_mt_orig],
    [bix_mt_npars], [bix_mt_params]) and [tau_direct_small].

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
Set Default Goal Selector "!".
Module ModelNestedBornOrc (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKbxTau.ModelNestedBornKbxTau Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.TauSource FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.

Section BornOrc.
Context {orc : NestedMvpInfer.mvp_orc} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags}.
Context (sb : bool)
  (ftf : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab)
  (ft2f : global_declarations -> kername -> kername -> mutual_inductive_body -> mvp_ftab2).
Context (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (X : mutual_inductive_body) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Let tg := mvp_target_name rest kn.
Let md := mvp_np_md X.
Let B := mvp_kkbx_bshare (orc := orc) sb ftf ft2f rest kn md.
Let mt := B.(bsh_mt).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
Context (wfr : wf Σr) (sht : iblock_shape mt xpredT)
  (mono : X.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true).

(** The typed membership oracle ([hk_xok] of [born_kbx_tau]). *)
Lemma born_hk_xok ue (hue : mvp_ue_ok ue (global_levels univs)) :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let g' := tau_target_genv_at (block_step g0 tg mt) tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall (k : mvp_key) D Y γ x A,
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  mvp_beta_xokw ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros g0 m0 m g' φ v valid k D Y γ x A hD h.
  exact (TauSource.tau_xokw_mem_mt (ft := ftf rest kn tg md) (hxf := hxf) univs retro rest kn tg md g0 _ caps (hup := hup)
    mt m wfr m0 ftg φ v valid ue hue [] D Y γ x A hD h).
Qed.

(** The typed conversion oracle ([hk_nok] of [born_kbx_tau]). *)
Lemma born_hk_nok :
  forall g0, realized_env_model Σr g0 -> realized_env_model Σt (block_step g0 tg mt) ->
  let gt := block_step g0 tg mt in let g' := tau_target_genv_at gt tg mt caps in
  forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall (k : mvp_key) D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt (subst_instance_valuation [] v) mt Bs i) ->
  mvp_nokdb (ft := ftf rest kn tg md) rest tg md D t t' = true ->
  interp g' (subst_instance_valuation [] v) γ t ≡ interp g' (subst_instance_valuation [] v) γ t'.
Proof.
  intros g0 m0 m gt g' φ v valid Bs Bsl0 fit k D γ t t' mem hP h.
  have hg0 : genv_ok g0 := rm_ok _ _ m0.
  have hgt : genv_ok gt := rm_ok _ _ m.
  have tgof : genv_target_of tg g0 gt := block_step_target_of g0 tg mt.
  have dt : declared_minductive Σt tg mt.
  { rewrite /declared_minductive /lookup_env /=; now left. }
  have monod : md.(ind_universes) = Monomorphic_ctx := eq_trans (mvp_np_md_universes X) mono.
  have eu : ind_universes mt = Monomorphic_ctx.
  { rewrite /mt /B (bix_mt_univ (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md). exact monod. }
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rewrite eu; reflexivity).
  have hnpt : ind_npars mt = #|md.(ind_params)| :=
    bix_mt_npars (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md.
  have Bsl : #|Bs| = ind_npars mt by rewrite hnpt.
  set w := subst_instance_valuation [] v in fit hP mem *.
  have hbt : forall j b, nth_error md.(ind_bodies) j = Some b ->
    nth_error mt.(ind_bodies) j = Some (born_bv (hxf := hxf) tg rest kn md B.(bsh_sh).(msh_ik) B.(bsh_sh).(msh_keys) B.(bsh_sh).(msh_tbl) j b).
  { intros j b hb. exact (born_bix_mt_orig (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn md j b hb). }
  have hhole : forall n j, tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args (ind_npars mt) n) =
    mvp_hole_ref tg md n j.
  { intros n j. rw /mvp_hole_ref hnpt. reflexivity. }
  refine (TauSource.tau_nok_sound_mt (ft := ftf rest kn tg md) univs retro rest tg md g0 hg0 gt caps mt tgof m wfr m0 ftg
    φ v valid _ (penv gt w mt Bs) _ _ D γ t t' mem hP h).
  - intros j b γ' hp hb.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht m dt φ [] instt v valid Bs Bsl fit
      (penv gt w mt Bs) 0 j _ (fun i => ltac:(reflexivity)) (hbt j b hb).
    move: hs. rewrite (hhole 0 j). cbn [ind_sort born_bv nested_declaration_body mvp_original_body_sh_ix].
    rewrite /mvp_hole_ref hp /mvp_instance monod. cbn. exact (fun x => x).
  - intros n j b γ' hE hb.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht m dt φ [] instt v valid Bs Bsl fit
      γ' n j _ hE (hbt j b hb).
    move: hs. rewrite (hhole n j). cbn [ind_sort born_bv nested_declaration_body mvp_original_body_sh_ix]. exact (fun x => x).
  - intros γ' ha hcu hγp.
    have emt : mt.(ind_params) = md.(ind_params).
    { rewrite /mt /B (bix_mt_params (ft := ftf rest kn tg md) (ft2 := ft2f rest kn tg md) sb rest kn tg md).
      exact (tau_params_context md ha). }
    assert (hts : tsat gt w (List.rev md.(ind_params)) junk Bs).
    { pose proof fit as fit0. destruct fit0 as [_ fit1]. rewrite firstn_all2 in fit1; [lia|]. unfold ptel in fit1. rewrite emt in fit1. exact fit1. }
    have hall : Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) md.(ind_params).
    { apply Forall_forall. intros d hd. split; [|exact (proj1 (forallb_forall _ _) hcu d hd)].
      have := proj1 (forallb_forall _ _) ha d hd. rewrite /is_assumption. by destruct (decl_body d). }
    refine (tau_tsat_sat_ctx_g gt hgt [] v _ γ' Bs hall hts _).
    intros i. refine (trans (hγp i) _). unfold penv, ptel. rewrite emt. reflexivity.
Qed.

End BornOrc.
End ModelNestedBornOrc.
