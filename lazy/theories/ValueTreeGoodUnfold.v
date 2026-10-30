(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodUnfold.v — WP-U7x (LAZY_URP_NOFUEL §2.9 (2)–(4), WP-U7f3ip items 1, 5, 6):
    [H_bare] and [H_unfold1] for [gwit], and the load facts of the root assembly.
    Gate [lazy/gates/WP-urp-u7x.md].

    §1 [H_bare]: a [gwit] of an assumption variable forces to the
       variable's atom; [whnf], the view and [unfold1] on it are call-free. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv GIdx ILLazyOrd.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyReflect.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGReduct ValueTreeDomain.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall ValueTreeEngine ValueTreeOps ValueTreeVerdict
  ValueTreeOpsDomain ValueDepth ValueTreeGood ValueTreeGoodOps LazyReadbackTrans ValueDriverTree VGUnfold1
  ValueTreeLazy ValueTree ValueInstance.
From MetaRocq.Lazy Require Import VGTree.

Set Default Goal Selector "!".

Section Bare.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Variable Q : vprog.

Local Abbreviation P0 := (vp_P Q).
Local Abbreviation F0 := (vF Q).
Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation G := (PartialLazy.graph ValueTreeEngine.ebody).
Local Abbreviation Dom := (PartialLazy.domain ValueTreeEngine.ebody).
Local Abbreviation CD := (PartialLazy.comp_domain ValueTreeEngine.ebody).

(** (a), (b), (e): the atom of an assumption variable, not δ, viewed as its level. *)
Lemma bare_atom Γ v i d : gw Γ v (tRel i) -> nth_error Γ i = Some d -> decl_body d = None ->
  canonQ Γ (tRel i) = Iatom (LazyFront.tb_atom (vtbd Q #|Γ|) (LazyFront.AHyp i)) /\
  f_delta Ft (LazyFront.tb_atom (vtbd Q #|Γ|) (LazyFront.AHyp i)) = false /\
  ValueTreeEngine.patom_view_t PQ (LazyFront.tb_atom (vtbd Q #|Γ|) (LazyFront.AHyp i)) [] [] =
    PartialLazy.o_ret (HLevel (#|Γ| - 1 - i), []).
Proof.
  intros [(Hc & _ & _ & HL & _) _] Ei Eb. pose proof (vctx_len Hc) as Hle.
  pose proof (nth_error_Some_length Ei) as Hi.
  pose proof Hc as (Ed & Er & Γ0 & Δ & EΓ & Et & _).
  pose proof (LazyFrontFacts.lazy_front_facts _ _ _ _ _ Er) as FF.
  assert (Ek : #|Γ| - #|vp_ctx Q| = #|Δ|).
  { rewrite EΓ, <- Et, app_context_length. unfold trans_local. rewrite length_map. lia. }
  split.
  { cbn [trans]. unfold ValueOrigin.canon. rewrite LazyReflect.tr_rel. cbn [Nat.ltb]. rewrite Nat.sub_0_r. reflexivity. }
  unfold vtbd. rewrite Ek.
  destruct (Nat.ltb_spec i #|Δ|) as [HiΔ|HiΔ].
  - rewrite ValueDepth.tb_at_binder by exact HiΔ.
    assert (Eg : gidx_to_nat (gidx_add_nat (LazyFront.lp_ngi (vp_P Q)) (#|Δ| - 1 - i)) = ng + (#|Δ| - 1 - i))
      by (rewrite gidx_to_nat_add, vngi_nat; reflexivity).
    split; [apply (LazyFrontFacts.fo_delta_out _ _ _ _ FF); lia|].
    unfold ValueTreeEngine.patom_view_t. cbn [ValueCall.strip_lazy ValueCall.pp_P ValueCall.pp_ctx].
    rewrite gidx_leb_spec, Eg, vngi_nat. destruct (Nat.leb_spec ng (ng + (#|Δ| - 1 - i))) as [_|]; [|lia].
    rewrite gidx_diff_spec, Eg, vngi_nat. f_equal. f_equal. f_equal. lia.
  - rewrite ValueDepth.tb_at_hyp by exact HiΔ.
    cbn [trans] in HL. rewrite LazyReflect.lv_rel in HL. cbn [Nat.ltb] in HL. rewrite Nat.sub_0_r in HL.
    pose proof (Forall_inv HL) as Hl. unfold vL in Hl. rewrite Ek in Hl. cbn [ValueDepth.L_at] in Hl.
    destruct Hl as [|[_ Hm]]; [lia|].

    assert (Hb : LazyFront.atom_body (vp_decls Q) (vp_ctx Q) (LazyFront.AHyp (i - #|Δ|)) = None).
    { cbn [LazyFront.atom_body]. rewrite <- Et. unfold trans_local. rewrite nth_error_map.
      rewrite EΓ in Ei. unfold app_context in Ei. rewrite nth_error_app2 in Ei by lia. rewrite Ei. cbn.
      rewrite Eb. reflexivity. }
    split; [rewrite (LazyFrontFacts.fo_delta _ _ _ _ FF _ Hm), Hb; reflexivity|].
    pose proof (LazyFrontFacts.fo_atom_lt _ _ _ _ FF _ Hm) as Hlt.
    pose proof (LazyFrontFacts.fo_inv _ _ _ _ FF _ Hm) as Hinv. cbn [LazyReadbackTrans.leaf_inv] in Hinv.
    unfold ValueTreeEngine.patom_view_t. cbn [ValueCall.strip_lazy ValueCall.pp_P ValueCall.pp_ctx].
    rewrite gidx_leb_spec, vngi_nat. destruct (Nat.leb_spec ng (gidx_to_nat (LazyFront.tb_atom (LazyFront.lp_tb (vp_P Q))
      (LazyFront.AHyp (i - #|Δ|))))) as [|_]; [lia|].
    rewrite Hinv. f_equal. f_equal. f_equal. rewrite <- Ek. lia.
Qed.

(** (c), (d), (f): [H_bare] for [gwit]. *)
Theorem H_bare_ok_g Γ v i d : gw Γ v (tRel i) -> nth_error Γ i = Some d -> decl_body d = None ->
  Dom (ValueCall.Cwhnf PQ v) /\
  forall o, G (ValueCall.Cwhnf PQ v) o -> exists w, o = Some w /\ gw Γ w (tRel i) /\
    CD (ValueTreeEngine.pview_t PQ w) /\
    (forall hK, ValueTreeDomain.tres (ValueTreeEngine.pview_t PQ w) hK -> hK = (HLevel (#|Γ| - 1 - i), [])) /\
    Dom (ValueCall.Cunfold1 PQ w) /\ (forall o', G (ValueCall.Cunfold1 PQ w) o' -> o' = Some None).
Proof.
  intros Hv Ei Eb. destruct (bare_atom Γ v i d Hv Ei Eb) as (Ec & Hd & Ev).
  set (g0 := LazyFront.tb_atom (vtbd Q #|Γ|) (LazyFront.AHyp i)) in *.
  destruct Hv as [(Hc & Htw & Hdec & HL & Hty) Hg]. rewrite Ec in Hdec.
  pose proof (ValueTreeGood.atom_dec Q _ v g0 ltac:(apply ValueTreeGood.nb_twf0; exact Htw) Hg Hd Hdec) as Ef.
  assert (Ew : whnf_body PQ v = PartialLazy.o_ret (Some (Taccu (TAid g0) []))) by (unfold whnf_body; rewrite Ef; reflexivity).
  assert (Eu : unfold1_body ILLazyTree.ev_body PQ (Taccu (TAid g0) []) = PartialLazy.o_ret (Some None)).
  { unfold unfold1_body, unf_p. cbn [ValueCall.strip_lazy ValueCall.pp_delta ValueCall.pp_P unf_t].
    destruct (vp_delta Q); [reflexivity|]. rewrite Hd. reflexivity. }
  assert (Evw : ValueTreeEngine.pview_t PQ (Taccu (TAid g0) []) = PartialLazy.o_ret (HLevel (#|Γ| - 1 - i), [])).
  { unfold ValueTreeEngine.pview_t. cbn [ValueTreeEngine.pspine_t]. exact Ev. }
  split.
  - apply (ValueTreeOpsDomain.domain_comp ValueTreeEngine.ebody). change (CD (whnf_body PQ v)). rewrite Ew. exact I.
  - intros o Ho. unfold PartialLazy.graph in Ho.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (whnf_body PQ v) o) in Ho.
    rewrite Ew in Ho. apply (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cwhnf PQ v)) in Ho. subst o.
    exists (Taccu (TAid g0) []). split; [reflexivity|]. split; [|split; [|split; [|split]]].
    + split; [|apply ValueTreeGood.good_fresh]. split; [exact Hc|]. split; [|split; [|split; [exact HL|]]].
      3:{ destruct Hty as [((B & hB) & _)]. constructor. split; [exists B; exact hB|].
          (* the bare atom's [vty] ([VGClosHolds.vfresh_vty_all]'s slot) *)
          exists (tRel i), B. change (tRel i) with (mkApps (tRel i) []).
          apply ValueTyped.vty_accu; [|constructor|exact hB].
          apply (ValueTyped.va_id _ _ _ _ _ _ _ B); [reflexivity| |exact hB].
          split; [|split]; [exact (eq_sym Ec)|exact HL|reflexivity]. }
      * constructor; [|constructor]. constructor. apply vF_dA. exact Hd.
      * rewrite Ec. change (Iatom g0) with (mkIApps (Iatom g0) []). constructor; constructor.
    + rewrite Evw. exact I.
    + intros hK Ht. rewrite Evw in Ht. inversion Ht. reflexivity.
    + apply (ValueTreeOpsDomain.domain_comp ValueTreeEngine.ebody).
      change (CD (unfold1_body ILLazyTree.ev_body PQ (Taccu (TAid g0) []))). rewrite Eu. exact I.
    + intros o' Ho'. unfold PartialLazy.graph in Ho'.
      change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cunfold1 PQ (Taccu (TAid g0) []))
        (unfold1_body ILLazyTree.ev_body PQ (Taccu (TAid g0) [])) o') in Ho'.
      rewrite Eu in Ho'. apply (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cunfold1 PQ (Taccu (TAid g0) []))) in Ho'. symmetry. exact Ho'.
Qed.

End Bare.

(** ** 3. The δ loop terminates: [unf] is strict, or it forces a suspension on its path

    [unf] on a value whose path ([upath_ok]) meets no suspension is a strict
    step ([VGReduct.unf_strict]).  Otherwise it forces the first suspension of
    the path; either some reduction happens on the way (strict again), or the
    decoding is unchanged and the frames above the forced value are re-built
    stuck: the first suspension of the new path is strictly deeper, below the
    decoding's size ([unf_prog], [tdepth_lt]). *)

Section Stuck.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Variables (F : flags) (mr : mreadings) (G : gtab).

Lemma apply_accu n a args : apply F mr gr_none hk_none n G (Taccu a []) args <> Tbot -> apply F mr gr_none hk_none n G (Taccu a []) args = Taccu a args.
Proof. intros H. destruct args as [|x args]; [apply ILLazySound.apply_nil|]. destruct n as [|n]; [rewrite apply_0 in H; contradiction|rewrite apply_S; destruct a; reflexivity]. Qed.

Lemma force_nt v : ILLazyInv.is_thunk v = false -> force_val v = v.
Proof. destruct v; try reflexivity. discriminate. Qed.

Lemma nb_bot v : v <> Tbot -> is_bot v = false.
Proof. destruct v; try reflexivity. contradiction. Qed.

Lemma case_stuck n ci pars pr m brs env args sc :
  eval F mr gr_none hk_none n G (Icase ci pars pr (Irel m) brs) env args <> Tbot -> inth m env = Some sc ->
  ILLazyInv.is_thunk sc = false -> sc <> Tbot -> iota_br F mr ci brs sc = None ->
  eval F mr gr_none hk_none n G (Icase ci pars pr (Irel m) brs) env args = Taccu (TAswitch ci pars pr sc brs env) args.
Proof.
  intros H Hi Hnt Hnb Hio. destruct n as [|[|n]]; [rewrite eval_0 in H; contradiction|rewrite eval_case_S, eval_0 in H; cbn in H; contradiction|].
  assert (Ec : force_val (eval F mr gr_none hk_none (S n) G (Irel m) env []) = sc)
    by (rewrite eval_rel_S, Hi, ILLazySound.apply_nil; exact (force_nt sc Hnt)).
  rewrite eval_case_S, Ec, (nb_bot _ Hnb), Hio, sing_fires_none in H |- *. exact (apply_accu _ _ _ H).
Qed.

Lemma proj_stuck n p args sc :
  eval F mr gr_none hk_none n G (Iproj p (Irel 0)) [sc] args <> Tbot ->
  ILLazyInv.is_thunk sc = false -> sc <> Tbot -> proj_fires F mr p sc = false ->
  eval F mr gr_none hk_none n G (Iproj p (Irel 0)) [sc] args = Taccu (TAproj p sc) args.
Proof.
  intros H Hnt Hnb Hpf. destruct n as [|[|n]]; [rewrite eval_0 in H; contradiction|rewrite eval_proj_S, eval_0 in H; cbn in H; contradiction|].
  assert (Ec : force_val (eval F mr gr_none hk_none (S n) G (Irel 0) [sc] []) = sc)
    by (rewrite eval_rel_S; cbn [inth]; rewrite ILLazySound.apply_nil; exact (force_nt sc Hnt)).
  rewrite eval_proj_S, Ec, (nb_bot _ Hnb), Hpf in H |- *. exact (apply_accu _ _ _ H).
Qed.

Lemma fix_stuck n mfix rho i d pre r args :
  apply F mr gr_none hk_none n G (Tfix mfix rho i) (pre ++ r :: args) <> Tbot -> nth_error mfix i = Some d -> #|pre| = fd_rarg d ->
  ILLazyInv.is_thunk r = false -> (f_fix F && fd_rel_ok d = true -> tis_ctor r = false) ->
  apply F mr gr_none hk_none n G (Tfix mfix rho i) (pre ++ r :: args) =
    Taccu (TAfix r (Tpap (Tfix mfix rho i) pre true)) args.
Proof.
  intros H Ed Hl Hnt Hc. assert (Er : nth_error (pre ++ r :: args) (fd_rarg d) = Some r)
    by (rewrite <- Hl, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (pre ++ r :: args) as [|a0 l] eqn:Eall; [destruct pre; discriminate|].
  destruct n as [|[|[|n]]]; [rewrite apply_0 in H; contradiction|rewrite apply_S in H; cbv beta iota in H; rewrite enter_fix_0 in H; contradiction| |].
  { rewrite apply_S, enter_fix_S, Ed in H. exfalso. apply H.
    rewrite !grabrec_0. destruct (_ && _ && _); [destruct (nth_error (a0 :: l) (fd_rarg d)) as [[]|]; rewrite ?grabrec_0; try reflexivity; case is_bot; reflexivity|reflexivity]. }
  rewrite apply_S, enter_fix_S, Ed. rewrite <- Eall.
  assert (Eg : grabrec F mr gr_none hk_none (S n) G (Tfix mfix rho i) d (tfix_env_from mfix rho #|mfix|) (pre ++ r :: args) =
               Taccu (TAfix r (Tpap (Tfix mfix rho i) pre true)) args).
  { rewrite <- Eall in Er. rewrite grabrec_S, Er.
    replace (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) #|pre ++ r :: args| && tis_ctor r) with false.
    2:{ destruct (f_fix F && fd_rel_ok d) eqn:E1; [rewrite (Hc eq_refl), andb_false_r; reflexivity|reflexivity]. }
    rewrite length_app. cbn [length]. destruct (Nat.leb_spec (#|pre| + S #|args|) (fd_rarg d)); [lia|].
    rewrite <- Hl, firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r.
    replace (S #|pre|) with (#|pre| + 1) by lia. rewrite <- skipn_skipn, skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
  rewrite <- Eall in Er.
  destruct (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) #|pre ++ r :: args|); [|exact Eg].
  rewrite Er. destruct r; try exact Eg. discriminate.
Qed.

End Stuck.

(** The path measures (shared by [unf_prog_nb]). *)
Section PathMeasure.
Import ILLazyMachine.
(** The kind of a path node, and the depth of the first suspension of the path. *)
Definition ptop (v : tvalue) : nat :=
  match v with
  | Taccu (TAswitch _ _ _ _ _ _) _ => 1
  | Taccu (TAproj _ _) _ => 2
  | Taccu (TAfix _ (Tpap _ _ true)) _ => 3
  | _ => 0
  end.

Fixpoint tdepth (v : tvalue) : nat :=
  match v with
  | Taccu (TAswitch _ _ _ sc _ _) _ => S (tdepth sc)
  | Taccu (TAproj _ sc) _ => S (tdepth sc)
  | Taccu (TAfix r (Tpap _ _ true)) _ => S (tdepth r)
  | _ => 0
  end.

End PathMeasure.

(** GF-2: [unf_prog] at [cred_nb] (its steps are head δ steps and application-argument,
    projection and scrutinee congruences, all non-block). *)
Section ProgNb.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Variables (mr : mreadings) (glob : gidx -> il) (Ft : flags) (dA : gidx -> bool) (Gb : gtab).
Hypothesis HG : ILLazyInv.gtab_ok_nb Ft dA Ft mr glob Gb.
Local Abbreviation twft := (ILLazyInv.twf_nb Ft dA Ft mr glob).
Local Abbreviation CT := (clos_trans il (cred_nb (mr_rd mr) glob Ft)).

(** NF-PERF D: the deep step on a frame's subject is sound, and its answers
    are exits of the δ loop: no suspension, a suspension-free path. *)
Variable (dp : tvalue -> tvalue).
Hypothesis Hdp : forall y Y, twft y -> ILLazyDecode.tdec y Y -> dp y <> Tbot ->
  twft (dp y) /\ exists U, ILLazyDecode.tdec (dp y) U /\ ired_nb (mr_rd mr) glob Ft Y U.
Hypothesis Hdpx : forall y, dp y <> Tbot -> ILLazyInv.is_thunk (dp y) = false /\ UnfStrict.upath_ok (dp y) = true.
Local Abbreviation unf := (ValueUnfold.unf Ft Ft mr Gb dp).

(** Heads of decodings: a constructor value's is a constructor, a stuck
    frame's is not. *)
Fixpoint ihd (t : il) : il := match t with Iapp f _ => ihd f | _ => t end.

Lemma ihd_mkIApps f ts : ihd (mkIApps f ts) = ihd f.
Proof. revert f. induction ts as [|t ts IH]; intros f; [reflexivity|]. cbn [mkIApps]. rewrite IH. reflexivity. Qed.

Lemma ctor_ihd w X : ILLazyDecode.tdec w X -> tis_ctor w = true -> exists r, ihd X = Ictor r.
Proof.
  intros Hd Hc. destruct w as [| | | | | |a args|]; cbn in Hc; try discriminate.
  - inversion Hd; subst. rewrite ihd_mkIApps. eexists; reflexivity.
  - destruct a; try discriminate. inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
    inversion Hda; subst. rewrite ihd_mkIApps. eexists; reflexivity.
Qed.

Lemma stuck_not_ctor v X w : twft v -> ILLazyDecode.tdec v X -> ptop v <> 0 -> ILLazyDecode.tdec w X -> tis_ctor w = false.
Proof.
  intros Hw Hd Hp Hd'. destruct (tis_ctor w) eqn:Ec; [|reflexivity]. exfalso.
  destruct (ctor_ihd w X Hd' Ec) as [r0 Er0]. clear Hd' Ec.
  destruct v as [| | | | | |a args|]; cbn in Hp; try contradiction.
  inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst. rewrite ihd_mkIApps in Er0.
  destruct a as [| | | |r fp|p sc|ci pars pr sc brs env|]; cbn in Hp; try contradiction.
  - destruct fp as [| fn pre [|] | | | | | |]; cbn in Hp; try contradiction.
    inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    inversion Ha as [| | | |r1 mfix rho i pre0 d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
    inversion Hda as [| | | |r1 fp0 tr tfp Hdr Hdfp| | | ]; subst.
    inversion Hdfp as [|f0 pre1 skip0 tf tpre Hdf Hdpre| | | | | | ]; subst.
    inversion Hdf; subst. cbn [ihd] in Er0. rewrite ihd_mkIApps in Er0. unfold ILDecode.dsubst in Er0. cbn in Er0. discriminate.
  - inversion Hda; subst. discriminate.
  - inversion Hda; subst. unfold ILDecode.switch_term in Er0. discriminate.
Qed.

(** A declined [unf]: no suspension, a suspension-free path. *)
Lemma unf_none_path n : forall v, unf n Gb v = None -> ILLazyInv.is_thunk v = false /\ UnfStrict.upath_ok v = true.
Proof.
  fix IH 1. intros v E.
  destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt0 prho fs|na vA vB|a args|];
    cbn [ValueUnfold.unf] in E; try discriminate; try (split; reflexivity).
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; cbn [UnfStrict.upath_ok ILLazyInv.is_thunk];
    try (split; reflexivity).
  - destruct fp as [| fn pre [|] | | | | | |]; try (split; reflexivity).
    destruct (unf n Gb r) as [r'|] eqn:Er; [|split; [reflexivity|exact (proj2 (IH r Er))]].
    destruct (is_bot r'); [discriminate|]. cbv zeta in E. destruct (is_bot (dp r')); discriminate.
  - destruct (unf n Gb sc) as [sc'|] eqn:Er; [|split; [reflexivity|exact (proj2 (IH sc Er))]].
    destruct (is_bot sc'); [discriminate|]. cbv zeta in E. destruct (is_bot (dp sc')); discriminate.
  - destruct (unf n Gb sc) as [sc'|] eqn:Er; [|split; [reflexivity|exact (proj2 (IH sc Er))]].
    destruct (is_bot sc'); [discriminate|]. cbv zeta in E. destruct (is_bot (dp sc')); discriminate.
Qed.

Lemma ptop_np_nb v : ILLazyInv.is_thunk v = false -> UnfStrict.upath_ok v = false -> ptop v <> 0.
Proof.
  intros H1 H2. destruct v as [| | | | | |a args|]; cbn in *; try discriminate.
  destruct a as [| | | |r fp| | |]; cbn in *; try discriminate.
  destruct fp as [| ? ? [|] | | | | | |]; cbn in *; discriminate.
Qed.

Lemma ptop_nctor_nb v : ptop v <> 0 -> tis_ctor v = false.
Proof. intros H. destruct v as [| | | | | |a args|]; cbn in *; try reflexivity; try contradiction. destruct a; cbn in *; try reflexivity; contradiction. Qed.

Lemma tdepth_pos_nb v : ptop v <> 0 -> 0 < tdepth v.
Proof.
  intros H. destruct v as [| | | | | |a args|]; cbn in *; try contradiction.
  destruct a as [| | | |r fp| | |]; cbn in *; try contradiction; try lia.
  destruct fp as [| ? ? [|] | | | | | |]; cbn in *; try contradiction; lia.
Qed.

Lemma ired_split_nb a b : ired_nb (mr_rd mr) glob Ft a b -> a = b \/ CT a b.
Proof.
  intros H. apply clos_rt_rt1n in H. destruct H as [|x c s rest]; [left; reflexivity|right].
  apply (UnfStrict.ct_ired_nb (mr_rd mr) glob Ft a x c); [apply t_step; exact s|apply clos_rt1n_rt; exact rest].
Qed.

Lemma switch_term_snoc_nb es u ci pars pr tv brs : iclosed 0 u = true -> ILDecode.switch_closed #|es| ci pars pr brs = true ->
  ILDecode.switch_term (es ++ [u]) ci pars pr tv brs = ILDecode.switch_term es ci pars pr tv brs.
Proof.
  intros Hu Hc. rewrite !ILLazyDecode.switch_term_dsubst. rewrite ValueUnfold.dsubst_app_closed; [reflexivity| |].
  - cbn. rewrite Hu. reflexivity.
  - rewrite Nat.add_0_r. exact Hc.
Qed.

(** One step of [unf] off a suspension-free path: strict, or the decoding
    unchanged, the result a non-suspension of the same kind, its first
    suspension strictly deeper. *)
Theorem unf_prog_nb n : forall v X w, twft v -> ILLazyDecode.tdec v X -> UnfStrict.upath_ok v = false ->
  unf n Gb v = Some w -> w <> Tbot ->
  exists U, ILLazyDecode.tdec w U /\
    (CT X U \/ (U = X /\ ILLazyInv.is_thunk w = false /\ (ILLazyInv.is_thunk v = false -> ptop w = ptop v) /\
                (UnfStrict.upath_ok w = true \/ tdepth v < tdepth w))).
Proof.
  fix IH 1. intros v X w Hw Hd Hp E Hne.
  destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt0 prho fs|na vA vB|a args|];
    cbn [ValueUnfold.unf] in E; try discriminate.
  - (* a thunk: forced *)
    apply ILLazySound.Some_inj in E. subst w. inversion Hw as [| | |og' p' e' th' He Hog Hth| | |]; subst.
    destruct Hth as [Hb|(Hw' & Hnt & Hd')]; [contradiction|].
    destruct (Hd' X Hd) as (U & HU & HR). exists U. split; [exact HU|].
    destruct (ired_split_nb _ _ HR) as [<-|Hct]; [right|left; exact Hct].
    split; [reflexivity|]. split; [exact Hnt|]. split; [discriminate|].
    destruct (UnfStrict.upath_ok (Thunk.Thunk.force th)) eqn:Eu; [left; reflexivity|right].
    cbn [tdepth]. exact (tdepth_pos_nb _ (ptop_np_nb _ Hnt Eu)).
  - inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; cbn [UnfStrict.upath_ok] in Hp; try discriminate.
    + (* a fixpoint blocked on its recursive argument *)
      destruct fp as [| fn pre [|] | | | | | |]; try discriminate.
      destruct (unf n Gb r) as [r'|] eqn:Er; [|discriminate].
      destruct (is_bot r') eqn:Eb; [injection E as <-; contradiction|]. cbv zeta in E.
      destruct (is_bot (dp r')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | |r0 mfix rho i pre0 d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
      inversion Hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | | ]; subst.
      inversion Hdfp as [|f0 pre1 skip0 tf tpre Hdf Hdpre| | | | | | ]; subst.
      pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
      destruct (ValueUnfold.unf_sound_nb (mr_rd mr) glob Ft Ft dA Ft mr Gb eq_refl (fun t u h => h) dp
                  (ValueUnfold.gtab_bt_ok_nb _ _ _ _ _ _ _ HG) Hdp n Gb r tr r' HG Hr Hdr Er Hnb) as (Hr0 & _).
      destruct (IH r tr r' Hr Hdr Hp Er Hnb) as (U0 & HU0 & HU0r).
      pose proof (ILLazySound.is_bot_false _ Eb2) as Hnb2. destruct (Hdpx r' Hnb2) as [Hnt' Hup].
      destruct (Hdp r' U0 Hr0 HU0 Hnb2) as (Hx2 & U2 & HU2 & HR2).
      assert (Hs : CT tr U2 \/ U2 = tr).
      { destruct HU0r as [Hct0|(-> & _)]; [left; exact (UnfStrict.ct_ired_nb _ _ _ _ _ _ Hct0 HR2)|].
        destruct (ired_split_nb _ _ HR2) as [<-|H2]; [right; reflexivity|left; exact H2]. }
      clear HU0r HR2 HU0 Hr0. set (xx := dp r') in *. clearbody xx. clear dependent r'. rename xx into r'.
      rename U2 into U'. rename HU2 into HU'. rename Hx2 into Hr'. rename Eb2 into Eb. rename Hnb2 into Hnb.
      destruct Hs as [Hct| ->].
      * pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        assert (Hall : Forall twft (pre ++ r' :: args)) by (apply List.Forall_app; split; [exact Hpre|constructor; assumption]).
        destruct (ILLazySound.apply_sound_nb Ft dA Ft mr glob (fun t u h => h) n Gb _ _ HG Hfn Hall Hne1) as [Hw1 Hd1].
        destruct (ILLazySound.force_val_sound_nb Ft dA Ft mr glob _ Hw1 Hne) as (_ & _ & Hfd).
        destruct (Hd1 tf (tpre ++ U' :: ts) Hdf (ILLazyDecode.tdecs_app _ _ _ _ Hdpre (ILLazyDecode.tds_cons _ _ _ _ HU' Hts)))
          as (u1 & Hu1 & Hr1).
        destruct (Hfd u1 Hu1) as (U & HU & HR). exists U. split; [exact HU|left].
        rewrite mkIApps_app in Hr1. cbn [mkIApps] in Hr1.
        eapply UnfStrict.ct_ired_nb; [|exact HR]. eapply UnfStrict.ct_ired_nb; [|exact Hr1].
        apply UnfStrict.ct_mkIApps_head_nb. apply (UnfStrict.ct_cong_nb _ _ _ (Iapp (mkIApps tf tpre))); [|exact Hct].
        intros a0 b0 H0. apply crn_app_r. exact H0.
      * assert (Hc : f_fix Ft && fd_rel_ok d = true -> tis_ctor r' = false).
        { intros Hfr. apply andb_prop in Hfr as [H1 H2]. destruct (Hst H1 H2) as [_ Hnt].
          exact (stuck_not_ctor r tr r' Hr Hdr (ptop_np_nb _ Hnt Hp) HU'). }
        pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        rewrite (fix_stuck Ft mr Gb n mfix rho i d pre r' args Hne1 Ed Hlen Hnt' Hc) in Hne |- *.
        cbn [force_val]. exists (mkIApps (Iapp (mkIApps tf tpre) tr) ts). split.
        { constructor; [constructor; [exact HU'|exact Hdfp]|exact Hts]. }
        right. split; [reflexivity|]. split; [reflexivity|]. split; [intros _; reflexivity|].
        cbn [UnfStrict.upath_ok tdepth]. left; exact Hup.
    + (* a projection *)
      destruct (unf n Gb sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|]. cbv zeta in E.
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | |p0 sc0 Hsc Hnt Hpf| | ]; subst.
      inversion Hda as [| | | | |p0 sc0 tsc Hdsc| | ]; subst.
      pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
      destruct (ValueUnfold.unf_sound_nb (mr_rd mr) glob Ft Ft dA Ft mr Gb eq_refl (fun t u h => h) dp
                  (ValueUnfold.gtab_bt_ok_nb _ _ _ _ _ _ _ HG) Hdp n Gb sc tsc sc' HG Hsc Hdsc Esc Hnb) as (Hsc0 & _).
      destruct (IH sc tsc sc' Hsc Hdsc Hp Esc Hnb) as (U0 & HU0 & HU0r).
      pose proof (ILLazySound.is_bot_false _ Eb2) as Hnb2. destruct (Hdpx sc' Hnb2) as [Hnt' Hup].
      destruct (Hdp sc' U0 Hsc0 HU0 Hnb2) as (Hx2 & U2 & HU2 & HR2).
      assert (Hs : CT tsc U2 \/ U2 = tsc).
      { destruct HU0r as [Hct0|(-> & _)]; [left; exact (UnfStrict.ct_ired_nb _ _ _ _ _ _ Hct0 HR2)|].
        destruct (ired_split_nb _ _ HR2) as [<-|H2]; [right; reflexivity|left; exact H2]. }
      clear HU0r HR2 HU0 Hsc0. set (xx := dp sc') in *. clearbody xx. clear dependent sc'. rename xx into sc'.
      rename U2 into U'. rename HU2 into HU'. rename Hx2 into Hsc'. rename Eb2 into Eb. rename Hnb2 into Hnb.
      destruct Hs as [Hct| ->].
      * pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        destruct (ILLazySound.eval_sound_nb Ft dA Ft mr glob (fun t u h => h) n Gb (Iproj p (Irel 0)) [sc'] args HG
          (Forall_cons _ Hsc' (Forall_nil _)) Hargs eq_refl eq_refl Hne1) as [Hw1 Hd1].
        destruct (ILLazySound.force_val_sound_nb Ft dA Ft mr glob _ Hw1 Hne) as (_ & _ & Hfd).
        destruct (Hd1 [U'] ts (ILLazyDecode.tds_cons _ _ _ _ HU' ILLazyDecode.tds_nil) Hts) as (u1 & Hu1 & Hr1).
        destruct (Hfd u1 Hu1) as (U & HU & HR). exists U. split; [exact HU|left].
        unfold ILDecode.dsubst in Hr1. cbn [strip isubst Nat.leb Nat.sub nth_error] in Hr1.
        eapply UnfStrict.ct_ired_nb; [|exact HR]. eapply UnfStrict.ct_ired_nb; [|exact Hr1].
        apply UnfStrict.ct_mkIApps_head_nb. apply (UnfStrict.ct_cong_nb _ _ _ (Iproj p)); [|exact Hct].
        intros a0 b0 H0. apply crn_proj. exact H0.
      * assert (Hpf' : proj_fires Ft mr p sc' = false).
        { unfold proj_fires. rewrite (stuck_not_ctor sc tsc sc' Hsc Hdsc (ptop_np_nb _ Hnt Hp) HU'), andb_false_r. reflexivity. }
        pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        rewrite (proj_stuck Ft mr Gb n p args sc' Hne1 Hnt' (ILLazySound.is_bot_false _ Eb) Hpf') in Hne |- *.
        cbn [force_val]. exists (mkIApps (Iproj p tsc) ts). split.
        { constructor; [constructor; exact HU'|exact Hts]. }
        right. split; [reflexivity|]. split; [reflexivity|]. split; [intros _; reflexivity|].
        cbn [UnfStrict.upath_ok tdepth]. left; exact Hup.
    + (* a match *)
      destruct (unf n Gb sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|]. cbv zeta in E.
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
      inversion Hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
      pose proof (ILLazySound.is_bot_false _ Eb) as Hnb.
      pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Elen.
      destruct (ValueUnfold.unf_sound_nb (mr_rd mr) glob Ft Ft dA Ft mr Gb eq_refl (fun t u h => h) dp
                  (ValueUnfold.gtab_bt_ok_nb _ _ _ _ _ _ _ HG) Hdp n Gb sc tsc sc' HG Hsc Hdsc Esc Hnb) as (Hsc0 & _).
      destruct (IH sc tsc sc' Hsc Hdsc Hp Esc Hnb) as (U0 & HU0 & HU0r).
      pose proof (ILLazySound.is_bot_false _ Eb2) as Hnb2. destruct (Hdpx sc' Hnb2) as [Hnt' Hup].
      destruct (Hdp sc' U0 Hsc0 HU0 Hnb2) as (Hx2 & U2 & HU2 & HR2).
      assert (Hs : CT tsc U2 \/ U2 = tsc).
      { destruct HU0r as [Hct0|(-> & _)]; [left; exact (UnfStrict.ct_ired_nb _ _ _ _ _ _ Hct0 HR2)|].
        destruct (ired_split_nb _ _ HR2) as [<-|H2]; [right; reflexivity|left; exact H2]. }
      clear HU0r HR2 HU0 Hsc0. set (xx := dp sc') in *. clearbody xx. clear dependent sc'. rename xx into sc'.
      rename U2 into U'. rename HU2 into HU'. rename Hx2 into Hsc'. rename Eb2 into Eb. rename Hnb2 into Hnb.
      destruct Hs as [Hct| ->].
      * pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        assert (Henv' : Forall twft (env ++ [sc'])) by (apply List.Forall_app; split; [exact Henv|constructor; [exact Hsc'|constructor]]).
        assert (Hc1 : iclosed (length (env ++ [sc'])) (Icase ci pars pr (Irel (length env)) brs) = true).
        { rewrite length_app, Nat.add_comm. apply ValueUnfold.iclosed_switch_snoc. exact Hcl. }
        assert (Hf1 : ifix_ok (Icase ci pars pr (Irel (length env)) brs) = true).
        { rewrite ILLazySound.ifix_ok_case_scr, Hfx. reflexivity. }
        destruct (ILLazySound.eval_sound_nb Ft dA Ft mr glob (fun t u h => h) n Gb _ _ args HG Henv' Hargs Hc1 Hf1 Hne1) as [Hw1 Hd1].
        destruct (ILLazySound.force_val_sound_nb Ft dA Ft mr glob _ Hw1 Hne) as (_ & _ & Hfd).
        destruct (Hd1 (es ++ [U']) ts (ILLazyDecode.tdecs_app _ _ _ _ Hes (ILLazyDecode.tds_cons _ _ _ _ HU' ILLazyDecode.tds_nil)) Hts)
          as (u1 & Hu1 & Hr1).
        destruct (Hfd u1 Hu1) as (U & HU & HR). exists U. split; [exact HU|left].
        rewrite Elen, ValueUnfold.dsubst_switch_snoc in Hr1.
        2:{ exact (ILLazyDecode.tdecs_closed _ _ Hes). }
        2:{ exact (ILLazyDecode.tdec_closed _ _ HU'). }
        2:{ rewrite <- Elen. exact Hcl. }
        eapply UnfStrict.ct_ired_nb; [|exact HR]. eapply UnfStrict.ct_ired_nb; [|exact Hr1].
        apply UnfStrict.ct_mkIApps_head_nb. unfold ILDecode.switch_term.
        apply (UnfStrict.ct_cong_nb _ _ _ (fun x => Icase ci (map (ILDecode.dsubst es 0) pars) (ILDecode.dsubst es #|ci_pnames ci| pr) x
                 (ILDecode.dbrs es brs))); [|exact Hct].
        intros a0 b0 H0. apply crn_case_scr. exact H0.
      * assert (Hio' : iota_br Ft mr ci brs sc' = None).
        { unfold iota_br. rewrite (stuck_not_ctor sc tsc sc' Hsc Hdsc (ptop_np_nb _ Hnt Hp) HU'), andb_false_r. reflexivity. }
        assert (Hi : inth #|env| (env ++ [sc']) = Some sc').
        { clear. induction env as [|x env IH]; [reflexivity|exact IH]. }
        pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
        rewrite (case_stuck Ft mr Gb n ci pars pr #|env| brs (env ++ [sc']) args sc' Hne1 Hi Hnt' (ILLazySound.is_bot_false _ Eb) Hio')
          in Hne |- *.
        cbn [force_val]. exists (mkIApps (ILDecode.switch_term es ci pars pr tsc brs) ts). split.
        { rewrite <- (switch_term_snoc_nb es tsc ci pars pr tsc brs (ILLazyDecode.tdec_closed _ _ HU')) by (rewrite <- Elen; exact Hcl).
          constructor; [|exact Hts]. constructor; [exact HU'| |].
          - exact (ILLazyDecode.tdecs_app _ _ _ _ Hes (ILLazyDecode.tds_cons _ _ _ _ HU' ILLazyDecode.tds_nil)).
          - unfold ILDecode.switch_closed in *. rewrite length_app. apply (iclosed_up _ #|env|); [lia|exact Hcl]. }
        right. split; [reflexivity|]. split; [reflexivity|]. split; [intros _; reflexivity|].
        cbn [UnfStrict.upath_ok tdepth]. left; exact Hup.
Qed.

End ProgNb.

Section Bound.
Import IL ILRed ILMachine ILLazyMachine GIdx.

Lemma osize_pos t : 0 < ILLazyOrd.osize t.
Proof. destruct t; cbn; lia. Qed.

Lemma osize_mkIApps f ts : ILLazyOrd.osize f <= ILLazyOrd.osize (mkIApps f ts).
Proof. revert f. induction ts as [|t ts IH]; intros f; [apply le_n|]. cbn [mkIApps]. transitivity (ILLazyOrd.osize (Iapp f t)); [cbn [ILLazyOrd.osize]; lia|apply IH]. Qed.

(** The first suspension of a path is above the decoding's size. *)
Lemma tdepth_lt : forall v X, ILLazyDecode.tdec v X -> UnfStrict.upath_ok v = false -> tdepth v < ILLazyOrd.osize X.
Proof.
  fix IH 1. intros v X Hd Hp.
  destruct v as [| | | | | | a args|]; cbn [UnfStrict.upath_ok tdepth] in *; try discriminate; try exact (osize_pos X).
  inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
  pose proof (osize_mkIApps ta ts) as Hs.
  destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; cbn [UnfStrict.upath_ok tdepth] in *; try discriminate.
  - destruct fp as [| fn pre [|] | | | | | |]; try discriminate.
    inversion Hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | | ]; subst. pose proof (IH r tr Hdr Hp). cbn [ILLazyOrd.osize] in Hs. lia.
  - inversion Hda as [| | | | |p0 sc0 tsc Hdsc| | ]; subst. pose proof (IH sc tsc Hdsc Hp). cbn [ILLazyOrd.osize] in Hs. lia.
  - inversion Hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
    pose proof (IH sc tsc Hdsc Hp). unfold ILDecode.switch_term in Hs |- *. cbn [ILLazyOrd.osize] in Hs. lia.
Qed.

Definition mval (v : tvalue) (X : il) : nat := if UnfStrict.upath_ok v then 0 else ILLazyOrd.osize X - tdepth v.

End Bound.

(** ** 2. The δ-on runs of [unfold1] ([unf_p]: the machine at [lp_F] on [vp_Gon Q])

    The G-mix theorems at [F := Ft := lp_F], [dA := f_delta (vF Q)] (all
    false), the thunk table the constant [vp_Gon Q] ([Gon_slots] at [F := Ft]).
    A value good at the machine table of [vF Q] (no thunk slot) is good at
    [tlink lp_F … k M]; back: a thunk slot of [tlink lp_F … k M] is below
    [lp_ng], hence the thunk table's slot at a refuelled [M]. *)

Section On.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Hypothesis Hdl : vp_delta Q = false.

Local Abbreviation P0 := (vp_P Q).
Local Abbreviation F0 := (vF Q).
Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation gcode := (LazyFront.lp_gcode (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation Gon := (vp_Gon Q).
Local Abbreviation dA0 := (f_delta (vF Q)).
Local Abbreviation twf0 := (ILLazyInv.twf F0 dA0 Ft mr glob).
Local Abbreviation twft := (ILLazyInv.twf Ft dA0 Ft mr glob).
Local Abbreviation CRacc T := (Acc (fun u v => cred (mr_rd mr) glob Ft v u) T).
Local Abbreviation G := (PartialLazy.graph ValueTreeEngine.ebody).
Local Abbreviation Dom := (PartialLazy.domain ValueTreeEngine.ebody).
Local Abbreviation CD := (PartialLazy.comp_domain ValueTreeEngine.ebody).

Lemma F0_nd' g : dA0 g = false.
Proof. rewrite (vF_off Q Hdl). reflexivity. Qed.

Lemma twf_on v : twf0 v -> twft v.
Proof. exact (ValueOrigin.twf_flags _ _ _ _ _ _ _ _ (vF_nd Q) (fun g h => h) (fun g h => h) (fun t u h => h) v). Qed.

Lemma twf_off v : twft v -> twf0 v.
Proof. exact (ValueOrigin.twf_flags _ _ _ _ _ _ _ _ (eq_sym (vF_nd Q)) (fun g h => h) (fun g h => h) (fun t u h => h) v). Qed.

Lemma good_on k v : ValueTreeGood.good Q k v -> forall M, ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) Gon k v.
Proof.
  intros Hg M. apply (ValueTreeGood.hh2_swap (tlink F0 mr gr_none hk_none gcode k M) _ Gon k k); [lia| |].
  - intros g p e th E. exfalso. rewrite ILLazyTermBase.gget_tlink in E. destruct (Nat.ltb _ _); [|discriminate].
    unfold tlink_slot in E. rewrite F0_nd' in E. discriminate.
  - destruct Hg as [M0 HM0]. rewrite (ValueTreeGood.tlink_nd_eq F0 mr gcode k M (Nat.max M M0) F0_nd'). apply HM0. lia.
Qed.

Lemma FF0 Γ : vctx_ok declarations Q Γ -> LazyFrontFacts.front_facts (vp_decls Q) (vp_ctx Q) (vp_goal Q) P0.
Proof. intros (_ & Er & _). exact (LazyFrontFacts.lazy_front_facts _ _ _ _ _ Er). Qed.

Lemma on_good Γ k M w : vctx_ok declarations Q Γ -> Gon = tlink Ft mr gr_none hk_none gcode ng M -> ng <= k ->
  ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) Gon k w -> ValueTreeGood.good Q k w.
Proof.
  intros Hc EG Hk H. apply (ValueTreeGood.good_nd Q k w Hdl).
  apply (ValueTreeGood.hh2_swap (tlink Ft mr gr_none hk_none gcode k M) _ Gon k k); [lia| |exact H].
  intros g p e th E. right. pose proof (ILLazyTermBase.gget_tlink_some _ _ gr_none hk_none _ _ _ _ _ E) as Hl. split; [exact Hl|].
  assert (Hd : f_delta Ft g = true).
  { rewrite ILLazyTermBase.gget_tlink in E. destruct (Nat.ltb _ _); [|discriminate].
    unfold tlink_slot in E. destruct (f_delta Ft g); [reflexivity|discriminate]. }
  assert (Hg : gidx_to_nat g < ng).
  { destruct (Nat.ltb_spec (gidx_to_nat g) ng) as [|Hge]; [assumption|].
    rewrite (LazyFrontFacts.fo_delta_out _ _ _ _ (FF0 Γ Hc) g Hge) in Hd. discriminate. }
  rewrite EG, (ILLazyTermBase.gget_tlink_prefix Ft mr gr_none hk_none gcode ng k M g Hg Hk). exact E.
Qed.

Lemma on_out Γ k : vctx_ok declarations Q Γ -> forall g, ng <= gidx_to_nat g < k -> f_delta Ft g = false.
Proof. intros Hc g Hg. apply (LazyFrontFacts.fo_delta_out _ _ _ _ (FF0 Γ Hc)). lia. Qed.

Lemma on_dA : forall g, f_delta Ft g = false -> dA0 g = false.
Proof. intros g _. apply F0_nd'. Qed.

(** An evaluator run with arguments on [vp_Gon Q] at [lp_F], on held values. *)
Theorem evon_good Γ k t E es A as_ : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  Forall twft E -> ILLazyTerm.envh (ValueTreeGood.good Q k) (fvs 0 t) E ->
  Forall twft A -> Forall (ValueTreeGood.good Q k) A ->
  ILLazyDecode.tdecs E es -> ILLazyDecode.tdecs A as_ -> CRacc (mkIApps (ILDecode.dsubst es 0 t) as_) ->
  iclosed #|es| t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  Dom (ValueCall.Cev Ft mr (ValueCall.Eeval Gon t E A)) /\
  forall w, G (ValueCall.Cev Ft mr (ValueCall.Eeval Gon t E A)) w ->
    w <> Tbot /\ ValueTreeGood.good Q k w /\ force_val w <> Tbot /\ ValueTreeGood.good Q k (force_val w).
Proof.
  intros Hc wf Hk HwE HgE HwA HgA HdE HdA HA Hcl Hfx Hat.
  pose proof (ValueTreeGood.Gon_slots HS hInjA snA Q Hrf Γ Ft Hc wf) as Hsl. pose proof (FF0 Γ Hc) as FF.
  assert (Hm : forall M M', 0 <= M -> M <= M' -> ILLazyMono.tles ((fun _ : nat => E) M) ((fun _ : nat => E) M') /\
                 ILLazyMono.tles ((fun _ : nat => A) M) ((fun _ : nat => A) M'))
    by (intros; split; apply VGOps.tles_refl).
  assert (Ho : forall M, 0 <= M -> Forall twft ((fun _ : nat => E) M) /\
             ILLazyTerm.envh (ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k) (fvs 0 t) ((fun _ : nat => E) M) /\
             Forall twft ((fun _ : nat => A) M) /\
             Forall (ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k) ((fun _ : nat => A) M)).
  { intros M _. split; [exact HwE|]. split; [intros i v Hi Hv; exact (good_on k v (HgE i v Hi Hv) M)|].
    split; [exact HwA|]. apply Forall_forall. intros x Hx. exact (good_on k x (proj1 (Forall_forall _ _) HgA x Hx) M). }
  destruct (ILLazyTermInst.halts_eval_args_ok_mix Ft dA0 Ft mr gcode glob ng (fun _ => Gon)
              (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF) (LazyFrontFacts.fo_glob_below _ _ _ _ FF) on_dA
              (fun g h => h) (fun t u h => h) Hsl _ HA k t (fun _ => E) (fun _ => A) 0 es as_ Hm Ho HdE HdA eq_refl Hcl Hfx Hat)
    as [h Hh].
  split.
  - destruct (ILLazyGext.eval_args_domain_mix_gext ValueTreeEngine.ebody ValueTreeOps.ebody_ev Ft dA0 Ft mr gcode glob ng
                (fun _ => Gon) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF) (LazyFrontFacts.fo_glob_below _ _ _ _ FF) on_dA
                (fun g h => h) (fun t u h => h) Hsl _ HA ng k t (fun _ => E) (fun _ => A) 0 es as_ Hk (on_out Γ k Hc)
                Hm Ho HdE HdA eq_refl Hcl Hfx Hat) as [h' Hh'].
    destruct (ValueTreeGood.Gon_eq Q Hrf h') as (M & HM & EG). rewrite EG. exact (Hh' M HM).
  - intros w Hgr. destruct (ValueTreeGood.ev_graph_fuel _ _ _ w Hgr) as [n0 Hn0].
    destruct (ValueTreeGood.Gon_eq Q Hrf h) as (M & HM & EG).
    specialize (Hn0 (Nat.max n0 h) ltac:(lia)). ILLazyTree.run_fold_in Hn0.
    rewrite EG, (ILLazyGext.eval_gext Ft mr gcode ng k M _ t E A Hk (on_out Γ k Hc)) in Hn0.
    destruct (Hh M (Nat.max n0 h) HM ltac:(lia)) as (H1 & H2 & H3 & H4 & _). rewrite Hn0 in H1, H2, H3, H4.
    split; [exact H1|]. split; [exact (on_good Γ k M w Hc EG Hk H2)|].
    split; [exact H3|exact (on_good Γ k M _ Hc EG Hk H4)].
Qed.

(** An application on [vp_Gon Q] at [lp_F], of held values. *)
Theorem apon_good Γ k v vs u us : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  twft v -> ValueTreeGood.good Q k v -> Forall twft vs -> Forall (ValueTreeGood.good Q k) vs ->
  ILLazyDecode.tdec v u -> ILLazyDecode.tdecs vs us -> CRacc (mkIApps u us) ->
  Dom (ValueCall.Cev Ft mr (ValueCall.Eapply Gon v vs)) /\
  forall w, G (ValueCall.Cev Ft mr (ValueCall.Eapply Gon v vs)) w -> w <> Tbot /\ ValueTreeGood.good Q k w.
Proof.
  intros Hc wf Hk Hw Hg Hws Hgs Hd Hds HA.
  pose proof (ValueTreeGood.Gon_slots HS hInjA snA Q Hrf Γ Ft Hc wf) as Hsl. pose proof (FF0 Γ Hc) as FF.
  assert (Hm : forall M M', 0 <= M -> M <= M' ->
             ILLazyMono.tle ((fun _ : nat => v) M) ((fun _ : nat => v) M') /\ ILLazyMono.tles ((fun _ : nat => vs) M) ((fun _ : nat => vs) M'))
    by (intros; split; [apply VGOps.tle_refl|apply VGOps.tles_refl]).
  assert (Ho : forall M, 0 <= M -> twft ((fun _ : nat => v) M) /\
             ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k ((fun _ : nat => v) M) /\
             Forall twft ((fun _ : nat => vs) M) /\
             Forall (ILLazyTerm.hh2 (tlink Ft mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k) ((fun _ : nat => vs) M)).
  { intros M _. split; [exact Hw|]. split; [exact (good_on k v Hg M)|]. split; [exact Hws|].
    apply Forall_forall. intros x Hx. exact (good_on k x (proj1 (Forall_forall _ _) Hgs x Hx) M). }
  destruct (ILLazyTermInst.halts_apply_ok_mix Ft dA0 Ft mr gcode glob ng (fun _ => Gon)
              (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF) (LazyFrontFacts.fo_glob_below _ _ _ _ FF) on_dA
              (fun g h => h) (fun t u h => h) Hsl _ HA k (fun _ => v) (fun _ => vs) 0 u us Hm Ho Hd Hds eq_refl) as [h Hh].
  split.
  - destruct (ILLazyGext.apply_domain_mix_gext ValueTreeEngine.ebody ValueTreeOps.ebody_ev Ft dA0 Ft mr gcode glob ng
                (fun _ => Gon) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF) (LazyFrontFacts.fo_glob_below _ _ _ _ FF) on_dA
                (fun g h => h) (fun t u h => h) Hsl _ HA ng k (fun _ => v) (fun _ => vs) 0 u us Hk (on_out Γ k Hc)
                Hm Ho Hd Hds eq_refl) as [h' Hh'].
    destruct (ValueTreeGood.Gon_eq Q Hrf h') as (M & HM & EG). rewrite EG. exact (Hh' M HM).
  - intros w Hgr. destruct (ValueTreeGood.ev_graph_fuel _ _ _ w Hgr) as [n0 Hn0].
    destruct (ValueTreeGood.Gon_eq Q Hrf h) as (M & HM & EG).
    specialize (Hn0 (Nat.max n0 h) ltac:(lia)). ILLazyTree.run_fold_in Hn0.
    rewrite EG, (ILLazyGext.apply_gext Ft mr gcode ng k M _ v vs Hk (on_out Γ k Hc)) in Hn0.
    destruct (Hh M (Nat.max n0 h) HM ltac:(lia)) as (H1 & H2 & _). rewrite Hn0 in H1, H2.
    split; [exact H1|exact (on_good Γ k M w Hc EG Hk H2)].
Qed.

(** Accessibility of decodings: along reductions, and to a congruence position. *)
Lemma acc_ired X Y : CRacc X -> ired (mr_rd mr) glob Ft X Y -> CRacc Y.
Proof.
  intros HA H. apply clos_rt_rt1n in H. induction H as [|x y z s _ IH]; [exact HA|].
  apply IH. destruct HA as [HA]. exact (HA y s).
Qed.

Lemma acc_ctx (C : il -> il) x : (forall a b, cred (mr_rd mr) glob Ft a b -> cred (mr_rd mr) glob Ft (C a) (C b)) ->
  CRacc (C x) -> CRacc x.
Proof.
  intros HC HA. remember (C x) as y eqn:Ey. revert x Ey. induction HA as [y _ IH]. intros x ->.
  constructor. intros z Hz. exact (IH (C z) (HC _ _ Hz) z eq_refl).
Qed.

Lemma cred_mkIApps_head f f' ts : cred (mr_rd mr) glob Ft f f' -> cred (mr_rd mr) glob Ft (mkIApps f ts) (mkIApps f' ts).
Proof. revert f f'. induction ts as [|t ts IH]; intros f f' H; [exact H|]. cbn. apply IH. apply cr_app_l. exact H. Qed.

Lemma ret_tres {C} (t : PartialLazy.lorec ValueCall.ecall ValueCall.eresult C) x :
  PartialLazy.orec_returns ValueTreeEngine.ebody t x -> ValueTreeDomain.tres t x.
Proof. induction 1; econstructor; eassumption. Qed.

(** NF-PERF D: the values carry the no-β invariant at the program's flags. *)
Local Abbreviation twn := (ILLazyInv.twf_nb F0 dA0 Ft mr glob).
Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation OLT := (ILLazyOrd.olt (mr_rd mr) glob Ft).

Lemma twn_twft v : twn v -> twft v.
Proof. intros H. exact (twf_on v (ValueTreeGood.nb_twf0 Q _ H)). Qed.

Lemma twns_twft l : Forall twn l -> Forall twft l.
Proof. induction 1; constructor; [apply twn_twft|]; assumption. Qed.

Lemma twn_ft v : twn v -> ILLazyInv.twf_nb Ft dA0 Ft mr glob v.
Proof. exact (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (vF_nd Q) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) v). Qed.

Lemma ft_twn v : ILLazyInv.twf_nb Ft dA0 Ft mr glob v -> twn v.
Proof. exact (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd Q)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) v). Qed.

(** The fuel route: a result of the δ-on step is the fuelled step's, with
    the fuelled loop as its deep step. *)
Lemma unf_ret_fuel v w : PartialLazy.orec_returns ValueTreeEngine.ebody (unf_p ILLazyTree.ev_body PQ v) w ->
  exists n, VGUnfold1.vunf (VGTree.vdeep_d n Q) (S n) Q v = w.
Proof.
  intros Hr. destruct (ValueTreeGoodOps.tres_fuel _ _ (ret_tres _ _ Hr)) as [K HK].
  exists K. rewrite <- (HK K K K (le_n _) (le_n _) (le_n _)).
  rewrite (VGTree.interp_unf_p ILLazyTree.ev_body ValueTreeEngine.ebody (fun _ _ _ => eq_refl)
             ValueTreeOps.ebody_eval ValueTreeOps.ebody_apply).
  unfold VGUnfold1.vunf. apply ValueUnfold.unf_ext. intros x. unfold VGTree.vdeep_d, VGUnfold1.vskip. cbv beta.
  rewrite (VGTree.ul_eq ILLazyTree.ev_body ValueTreeEngine.ebody (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
             (fun _ _ => eq_refl) ValueTreeOps.ebody_eval ValueTreeOps.ebody_apply). reflexivity.
Qed.

(** A graph value of the δ loop is the fuelled loop's. *)
Lemma cul_fuel x w : G (ValueCall.Cul PQ x) w -> exists k, VGTree.vul_d k Q x = w.
Proof.
  intros Hg. destruct (PartialLazyFuel.graph_fuel_exact ValueTreeEngine.ebody ValueCall.ebot _ _ Hg) as [N0 HN0].
  exists N0. rewrite <- (HN0 N0 N0 (le_n _) (le_n _)). unfold PartialLazyFuel.f_fuel. symmetry.
  exact (VGTree.ul_eq ILLazyTree.ev_body ValueTreeEngine.ebody (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
           (fun _ _ => eq_refl) ValueTreeOps.ebody_eval ValueTreeOps.ebody_apply Q _ N0 x).
Qed.

Lemma unf_ret_sound Γ v X w : vctx_ok declarations Q Γ -> twn v -> ILLazyDecode.tdec v X ->
  PartialLazy.orec_returns ValueTreeEngine.ebody (unf_p ILLazyTree.ev_body PQ v) (Some w) -> w <> Tbot ->
  twn w /\ exists U, ILLazyDecode.tdec w U /\ ired (mr_rd mr) glob Ft X U.
Proof.
  intros Hc Hw Hd Hr Hne. destruct (unf_ret_fuel v _ Hr) as [n En]. pose proof Hc as (_ & Er & _).
  destruct (VGUnfold1.vunf_sound_nb _ Q (S n) v X w Er (VGUnfold1D.vdeep_d_sound_nb Q n Er) Hw Hd En Hne)
    as (Hw' & U & HU & HR).
  split; [exact Hw'|]. exists U. split; [exact HU|]. rewrite (VGInstance.f_mr Q Er). exact (ILRed.ired_nb_ired _ _ _ _ _ HR).
Qed.

Lemma cul_ret_sound Γ x X w : vctx_ok declarations Q Γ -> twn x -> ILLazyDecode.tdec x X ->
  G (ValueCall.Cul PQ x) (Some w) ->
  twn w /\ exists U, ILLazyDecode.tdec w U /\ ired (mr_rd mr) glob Ft X U.
Proof.
  intros Hc Hw Hd Hg. destruct (cul_fuel x _ Hg) as [k Ek]. pose proof Hc as (_ & Er & _).
  destruct (VGUnfold1D.vul_d_sound_nb Q Er k x X w Hw Hd Ek) as (Hw' & U & HU & HR).
  split; [exact Hw'|]. exists U. split; [exact HU|]. rewrite (VGInstance.f_mr Q Er). exact (ILRed.ired_nb_ired _ _ _ _ _ HR).
Qed.

(** The fuelled deep step, at the flags of [unf_prog_nb]. *)
Lemma vdeep_ft Γ n : vctx_ok declarations Q Γ -> forall y Y, ILLazyInv.twf_nb Ft dA0 Ft mr glob y -> ILLazyDecode.tdec y Y ->
  VGTree.vdeep_d n Q y <> Tbot ->
  ILLazyInv.twf_nb Ft dA0 Ft mr glob (VGTree.vdeep_d n Q y) /\
  exists U, ILLazyDecode.tdec (VGTree.vdeep_d n Q y) U /\ ired_nb (mr_rd mr) glob Ft Y U.
Proof.
  intros Hc y Y Hy HY Hne. pose proof Hc as (_ & Er & _).
  destruct (VGUnfold1D.vdeep_d_sound_nb Q n Er y Y (ft_twn _ Hy) HY Hne) as (H1 & U & HU & HR).
  split; [exact (twn_ft _ H1)|]. exists U. split; [exact HU|]. rewrite (VGInstance.f_mr Q Er). exact HR.
Qed.

Lemma vdeep_exit n y : VGTree.vdeep_d n Q y <> Tbot ->
  ILLazyInv.is_thunk (VGTree.vdeep_d n Q y) = false /\ UnfStrict.upath_ok (VGTree.vdeep_d n Q y) = true.
Proof.
  intros Hne. unfold VGTree.vdeep_d, VGUnfold1.vskip, ValueUnfold.vdp in *.
  destruct (VGUnfold1.vdnorm _ y) eqn:Ed.
  { destruct (VGUnfold1.vspine_ok y); [|contradiction Hne; reflexivity].
    assert (Eu : VGUnfold1.vunf (VGTree.vdeep_d 0 Q) 0 Q y = None)
      by (unfold VGUnfold1.vunf; exact (proj2 (VGUnfold1.unf_none_dnorm _ _ _ _ _ _ _ y) Ed)).
    eapply unf_none_path. exact Eu. }
  destruct (VGTree.vul_d n Q y) as [y'|] eqn:E; [|contradiction].
  eapply unf_none_path. exact (VGReduct.vul_d_exit n Q y y' E (VGTree.vdeep_d 0 Q) 0).
Qed.

(** The order: strict reducts and strict subterms. *)
Lemma acc_olt_cr X : Acc OLT X -> CRacc X.
Proof.
  induction 1 as [X _ IH]. constructor. intros Y HY. apply IH. apply ILLazyOrd.olt_red. exact HY.
Qed.

Lemma ct_olt a b : clos_trans il (cred_nb (mr_rd mr) glob Ft) a b -> OLT b a.
Proof.
  induction 1 as [a b H|a b c _ IH1 _ IH2].
  - apply ILLazyOrd.olt_nb_olt, ILLazyOrd.olt_nb_red. exact H.
  - exact (ILLazyOrd.olt_trans _ _ _ _ _ _ IH2 IH1).
Qed.

Lemma olt_mkIApps_head f ts u : OLT u f -> OLT u (mkIApps f ts).
Proof.
  revert f. induction ts as [|t ts IH]; intros f H; [exact H|]. cbn [mkIApps]. apply IH.
  eapply ILLazyOrd.olt_trans; [exact H|]. apply ILLazyOrd.olt_sub. apply ILLazyOrd.is_app_l.
Qed.

Lemma olt_ired_step a b c : ired (mr_rd mr) glob Ft a b -> OLT a c -> OLT b c.
Proof.
  intros H1 H2. destruct (ILLazyOrd.ired_olt _ _ _ _ _ H1) as [<-|H]; [exact H2|exact (ILLazyOrd.olt_trans _ _ _ _ _ _ H H2)].
Qed.

Lemma dom_ev F mr' c : Dom (ValueCall.Cev F mr' c) -> CD (ILLazyTree.ev_body F mr' c).
Proof. intros H. pose proof (proj1 (ValueTreeOpsDomain.domain_comp ValueTreeEngine.ebody _) H) as H'. rewrite ValueTreeOps.ebody_ev in H'. exact H'. Qed.

Lemma ret_ev F mr' c w : PartialLazy.orec_returns ValueTreeEngine.ebody (ILLazyTree.ev_body F mr' c) w -> G (ValueCall.Cev F mr' c) w.
Proof. intros H. apply PartialLazy.orec_returns_graph. rewrite ValueTreeOps.ebody_ev. exact H. Qed.

Lemma good_inv k v : ValueTreeGood.good Q k v -> ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k 0) Gon k v.
Proof. exact (proj1 (ValueTreeGood.good_nd Q k v Hdl)). Qed.
Lemma good_mk k v : ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k 0) Gon k v -> ValueTreeGood.good Q k v.
Proof. exact (proj2 (ValueTreeGood.good_nd Q k v Hdl)). Qed.

Lemma bget_on Γ k g : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k -> f_delta Ft g = true ->
  ValueUnfold.bget Gon g <> Tbot /\ ValueTreeGood.good Q k (ValueUnfold.bget Gon g) /\ twft (ValueUnfold.bget Gon g) /\
  exists u, ILLazyDecode.tdec (ValueUnfold.bget Gon g) u /\ ired (mr_rd mr) glob Ft (Iatom g) u.
Proof.
  intros Hc wf Hk Hd. pose proof Hc as (_ & Er & _). pose proof (@VGInstance.f_gon (vp_decls Q) Q Er) as HG. apply (ILLazyInv.kgtab_ok_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _)) in HG.
  assert (Hg : gidx_to_nat g < ng).
  { destruct (Nat.ltb_spec (gidx_to_nat g) ng) as [|Hge]; [assumption|].
    rewrite (LazyFrontFacts.fo_delta_out _ _ _ _ (FF0 Γ Hc) g Hge) in Hd. discriminate. }
  destruct (ValueTreeGood.Gon_slots HS hInjA snA Q Hrf Γ Ft Hc wf) as [h0 Hh0].
  destruct (ValueTreeGood.Gon_eq Q Hrf h0) as (M & HM & EG).
  assert (Es : gget Gon g = Some (Tthunk (Some g, Iatom g, []) (Thunk.Thunk.delay (fun _ => whnf Ft mr gr_none hk_none (pred M)
                 (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) M) (gcode g) [])))).
  { rewrite EG, ILLazyTermBase.gget_tlink. destruct (Nat.ltb_spec (gidx_to_nat g) ng); [|lia].
    unfold tlink_slot. rewrite Hd. reflexivity. }
  destruct (Hh0 M HM g _ _ _ _ Es) as [Hne Hgd].
  assert (Eb : ValueUnfold.bget Gon g = Thunk.Thunk.force (Thunk.Thunk.delay (fun _ => whnf Ft mr gr_none hk_none (pred M)
                 (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) M) (gcode g) [])))
    by (unfold ValueUnfold.bget; rewrite Es; reflexivity).
  split; [rewrite Eb; exact Hne|]. split; [rewrite Eb; exact (on_good Γ k M _ Hc EG Hk (Hgd k ltac:(lia)))|].
  apply (ValueUnfold.gtab_bt_ok _ _ _ _ _ _ _ HG g Hd). rewrite Eb. exact Hne.
Qed.

Local Abbreviation U v := (unf_t ILLazyTree.ev_body Ft Ft mr Gon (VGTree.dp_p PQ) Gon v).
Local Abbreviation R t x := (PartialLazy.orec_returns ValueTreeEngine.ebody t x).

Lemma ret_bind_ev {X} F mr' c (k : ValueCall.evresult c -> PartialLazy.lorec ValueCall.ecall ValueCall.eresult X) x :
  R (PartialLazy.orec_bind (ILLazyTree.ev_body F mr' c) k) x -> exists w, G (ValueCall.Cev F mr' c) w /\ R (k w) x.
Proof.
  intros H. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ H) as (w & H1 & H2). exists w. split; [exact (ret_ev _ _ _ _ H1)|exact H2].
Qed.

Lemma not_bot_false x : x <> Tbot -> is_bot x = false.
Proof. destruct x; try reflexivity. intros H. contradiction H. reflexivity. Qed.

(** The δ loop on the values of a decoding: defined, its answers good. *)
Definition ulgood k Y := forall x, twn x -> ValueTreeGood.good Q k x -> ILLazyDecode.tdec x Y ->
  ValueTreeOpsDomain.ul_dom PQ x /\
  forall w, G (ValueCall.Cul PQ x) (Some w) -> is_bot w = false -> ValueTreeGood.good Q k w.

(** The deep step on a scrutinee: the δ loop, read back as a value. *)
Lemma dp_step Γ k sc Y : vctx_ok declarations Q Γ -> twn sc -> ValueTreeGood.good Q k sc ->
  ILLazyDecode.tdec sc Y -> ulgood k Y ->
  CD (VGTree.dp_p PQ sc) /\ forall sc2, R (VGTree.dp_p PQ sc) sc2 -> is_bot sc2 = false ->
    twn sc2 /\ ValueTreeGood.good Q k sc2 /\ exists U2, ILLazyDecode.tdec sc2 U2 /\ ired (mr_rd mr) glob Ft Y U2.
Proof.
  intros Hc Hw Hg Hd HB. unfold VGTree.dp_p.
  destruct (VGUnfold1.vdnorm _ sc) eqn:Ed.
  { split; [exact I|]. intros sc2 Hr Eb. apply PartialLazy.orec_returns_ret_inv in Hr. subst sc2.
    destruct (VGUnfold1.vspine_ok sc); [|discriminate].
    split; [exact Hw|]. split; [exact Hg|]. exists Y. split; [exact Hd|].
    apply ILRed.ired_nb_ired. apply ILRed.ired_nb_refl. }
  destruct (HB sc Hw Hg Hd) as [HD HR]. split.
  - split; [exact (ValueTreeOpsDomain.ul_domain PQ sc HD)|intros; exact I].
  - intros sc2 Hr Eb. destruct (PartialLazy.orec_returns_call_inv _ _ _ _ Hr) as (o & Ho & Hk).
    apply PartialLazy.orec_returns_ret_inv in Hk. subst sc2. destruct o as [w|]; cbn in Eb |- *; [|discriminate].
    destruct (cul_ret_sound Γ sc Y w Hc Hw Hd Ho) as (Hw' & U2 & HU2 & HR2).
    split; [exact Hw'|]. split; [exact (HR w Ho Eb)|]. exists U2. split; assumption.
Qed.

(** The δ-on step on a held value: its calls are defined, its answers good,
    given the δ loop below its decoding (strict reducts of strict subterms). *)
Theorem unf_good Γ k : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  forall v X, twn v -> ValueTreeGood.good Q k v -> ILLazyDecode.tdec v X -> Acc OLT X ->
  (forall Y, OLT Y X -> ulgood k Y) ->
  CD (U v) /\ forall w, R (U v) (Some w) -> is_bot w = false -> ValueTreeGood.good Q k w.
Proof.
  intros Hc wf Hk. fix IH 1. intros v X Hw Hg Hd HA HB.
  pose proof (acc_olt_cr X HA) as HC.
  destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt0 prho fs|na vA vB|a args|];
    cbn [unf_t]; try (split; [exact I|intros w Hr; apply PartialLazy.orec_returns_ret_inv in Hr; discriminate]).
  - (* a thunk *)
    split; [exact I|]. intros w Hr _. apply PartialLazy.orec_returns_ret_inv in Hr. apply ILLazySound.Some_inj in Hr. subst w.
    exact (proj1 (ValueTreeGood.good_force HS hInjA snA Q Hrf Γ k _ Hc wf Hg)).
  - pose proof (good_inv k _ Hg) as Hh.
    inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
    inversion Hh as [| | | | | | |a' args' Hha Hhargs|]; subst.
    assert (Hgargs : Forall (ValueTreeGood.good Q k) args)
      by (apply Forall_forall; intros x Hx; exact (good_mk k x (Hhargs x Hx))).
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0];
      try (split; [exact I|intros w Hr; apply PartialLazy.orec_returns_ret_inv in Hr; discriminate]).
    + (* δ *)
      destruct (f_delta Ft g) eqn:Edg;
        [|split; [exact I|intros w Hr; apply PartialLazy.orec_returns_ret_inv in Hr; discriminate]].
      destruct (bget_on Γ k g Hc wf Hk Edg) as (Hne0 & Hg0 & Hw0 & u0 & Hu0 & Hr0).
      inversion Hda; subst.
      assert (HA' : CRacc (mkIApps u0 ts)) by exact (acc_ired _ _ HC (ired_mkIApps_head _ _ _ _ _ _ Hr0)).
      destruct (apon_good Γ k _ args u0 ts Hc wf Hk Hw0 Hg0 (twns_twft _ Hargs) Hgargs Hu0 Hts HA') as [HD HR].
      split.
      * apply ValueTreeOpsDomain.comp_domain_bind; [exact (dom_ev _ _ _ HD)|intros; exact I].
      * intros w Hr _. destruct (ret_bind_ev _ _ _ _ _ Hr) as (w0 & Hw0g & Hk0).
        apply PartialLazy.orec_returns_ret_inv in Hk0. injection Hk0 as <-.
        exact (proj1 (ValueTreeGood.good_force HS hInjA snA Q Hrf Γ k _ Hc wf (proj2 (HR w0 Hw0g)))).
    + (* a fixpoint blocked on its recursive argument *)
      destruct fp as [| fn pre [|] | | | | | |];
        try (split; [exact I|intros w Hr; apply PartialLazy.orec_returns_ret_inv in Hr; discriminate]).
      inversion Ha as [| | | |r0 mfix rho i pre0 d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
      inversion Hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | | ]; subst.
      inversion Hdfp as [|f0 pre1 skip0 tf tpre Hdf Hdpre| | | | | | ]; subst.
      inversion Hha as [| | | |r0 fp0 Hhr Hhfp| | | ]; subst.
      inversion Hhfp as [|f0 pre1 s0 Hhf Hhpre| | | | | | |]; subst.
      assert (Hlt : OLT tr (mkIApps (Iapp (mkIApps tf tpre) tr) ts)).
      { apply olt_mkIApps_head, ILLazyOrd.olt_sub. constructor. }
      destruct (IH r tr Hr (good_mk k _ Hhr) Hdr (Acc_inv HA Hlt)
                  (fun Y HY => HB Y (ILLazyOrd.olt_trans _ _ _ _ _ _ HY Hlt))) as [IHd IHr].
      (* the call after the scrutinee and its deep step *)
      assert (Hcall : forall r', R (U r) (Some r') -> is_bot r' = false ->
                CD (VGTree.dp_p PQ r') /\ forall r2, R (VGTree.dp_p PQ r') r2 -> is_bot r2 = false ->
                Dom (ValueCall.Cev Ft mr (ValueCall.Eapply Gon (Tfix mfix rho i) (pre ++ r2 :: args))) /\
                forall w, G (ValueCall.Cev Ft mr (ValueCall.Eapply Gon (Tfix mfix rho i) (pre ++ r2 :: args))) w ->
                  w <> Tbot /\ ValueTreeGood.good Q k w).
      { intros r' Hrr Eb.
        destruct (unf_ret_sound Γ r tr r' Hc Hr Hdr Hrr (ILLazySound.is_bot_false _ Eb)) as (Hr' & U' & HU' & HrU').
        destruct (dp_step Γ k r' U' Hc Hr' (IHr r' Hrr Eb) HU' (HB U' (olt_ired_step _ _ _ HrU' Hlt))) as [HD2 HR2].
        split; [exact HD2|]. intros r2 Hr2 Eb2. destruct (HR2 r2 Hr2 Eb2) as (Hr2' & Hg2 & U2 & HU2 & HrU2).
        assert (Hall : Forall twft (pre ++ r2 :: args))
          by (apply List.Forall_app; split; [exact (twns_twft _ Hpre)|constructor; [exact (twn_twft _ Hr2')|exact (twns_twft _ Hargs)]]).
        assert (Hgall : Forall (ValueTreeGood.good Q k) (pre ++ r2 :: args)).
        { apply List.Forall_app. split; [apply Forall_forall; intros x Hx; exact (good_mk k x (Hhpre x Hx))|].
          constructor; [exact Hg2|exact Hgargs]. }
        assert (HA' : CRacc (mkIApps tf (tpre ++ U2 :: ts))).
        { rewrite mkIApps_app. cbn [mkIApps]. apply (acc_ired _ _ HC). apply ired_mkIApps_head, ired_app_r.
          exact (ILRed.ired_trans _ _ _ _ _ _ HrU' HrU2). }
        exact (apon_good Γ k _ _ tf _ Hc wf Hk (twn_twft _ Hfn) (good_mk k _ Hhf) Hall Hgall Hdf
                    (ILLazyDecode.tdecs_app _ _ _ _ Hdpre (ILLazyDecode.tds_cons _ _ _ _ HU2 Hts)) HA'). }
      split.
      * apply ValueTreeOpsDomain.comp_domain_bind; [exact IHd|]. intros [r'|] Hrr; [|exact I].
        destruct (is_bot r') eqn:Eb; [exact I|]. destruct (Hcall r' Hrr Eb) as [HD2 HR2].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact HD2|]. intros r2 Hr2.
        destruct (is_bot r2) eqn:Eb2; [exact I|].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact (dom_ev _ _ _ (proj1 (HR2 r2 Hr2 Eb2)))|intros; exact I].
      * intros w Hrw Hbw. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hrw) as ([r'|] & Hrr & Hk0);
          [|apply PartialLazy.orec_returns_ret_inv in Hk0; discriminate].
        destruct (is_bot r') eqn:Eb; [apply PartialLazy.orec_returns_ret_inv in Hk0; injection Hk0 as <-; discriminate|].
        destruct (Hcall r' Hrr Eb) as [_ HR2].
        destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hk0) as (r2 & Hr2 & Hk1).
        destruct (is_bot r2) eqn:Eb2; [apply PartialLazy.orec_returns_ret_inv in Hk1; injection Hk1 as <-; discriminate|].
        destruct (ret_bind_ev _ _ _ _ _ Hk1) as (w0 & Hw0g & Hk2).
        apply PartialLazy.orec_returns_ret_inv in Hk2. injection Hk2 as <-.
        exact (proj1 (ValueTreeGood.good_force HS hInjA snA Q Hrf Γ k _ Hc wf (proj2 (proj2 (HR2 r2 Hr2 Eb2) w0 Hw0g)))).
    + (* a projection *)
      inversion Ha as [| | | | |p0 sc0 Hsc Hnt Hpf| |]; subst.
      inversion Hda as [| | | | |p0 sc0 tsc Hdsc| | ]; subst.
      inversion Hha as [| | | | |p0 sc0 Hhsc| | ]; subst.
      assert (Hlt : OLT tsc (mkIApps (Iproj p tsc) ts)).
      { apply olt_mkIApps_head, ILLazyOrd.olt_sub. constructor. }
      destruct (IH sc tsc Hsc (good_mk k _ Hhsc) Hdsc (Acc_inv HA Hlt)
                  (fun Y HY => HB Y (ILLazyOrd.olt_trans _ _ _ _ _ _ HY Hlt))) as [IHd IHr].
      assert (Hcall : forall sc', R (U sc) (Some sc') -> is_bot sc' = false ->
                CD (VGTree.dp_p PQ sc') /\ forall sc2, R (VGTree.dp_p PQ sc') sc2 -> is_bot sc2 = false ->
                Dom (ValueCall.Cev Ft mr (ValueCall.Eeval Gon (Iproj p (Irel 0)) [sc2] args)) /\
                forall w, G (ValueCall.Cev Ft mr (ValueCall.Eeval Gon (Iproj p (Irel 0)) [sc2] args)) w ->
                  w <> Tbot /\ ValueTreeGood.good Q k w /\ force_val w <> Tbot /\ ValueTreeGood.good Q k (force_val w)).
      { intros sc' Hrs Eb.
        destruct (unf_ret_sound Γ sc tsc sc' Hc Hsc Hdsc Hrs (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
        destruct (dp_step Γ k sc' U' Hc Hsc' (IHr sc' Hrs Eb) HU' (HB U' (olt_ired_step _ _ _ HrU' Hlt))) as [HD2 HR2].
        split; [exact HD2|]. intros sc2 Hr2 Eb2. destruct (HR2 sc2 Hr2 Eb2) as (Hs2 & Hg2 & U2 & HU2 & HrU2).
        apply (evon_good Γ k _ [sc2] [U2] args ts Hc wf Hk (Forall_cons _ (twn_twft _ Hs2) (Forall_nil _))).
        - intros i0 v0 Hi Hv. cbn in Hi. destruct Hi as [<-|[]]. cbn in Hv. injection Hv as <-. exact Hg2.
        - exact (twns_twft _ Hargs).
        - exact Hgargs.
        - exact (ILLazyDecode.tds_cons _ _ _ _ HU2 ILLazyDecode.tds_nil).
        - exact Hts.
        - unfold ILDecode.dsubst. cbn [strip isubst Nat.leb Nat.sub nth_error]. apply (acc_ired _ _ HC).
          apply ired_mkIApps_head, ired_proj. exact (ILRed.ired_trans _ _ _ _ _ _ HrU' HrU2).
        - reflexivity.
        - reflexivity.
        - constructor. }
      split.
      * apply ValueTreeOpsDomain.comp_domain_bind; [exact IHd|]. intros [sc'|] Hrs; [|exact I].
        destruct (is_bot sc') eqn:Eb; [exact I|]. destruct (Hcall sc' Hrs Eb) as [HD2 HR2].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact HD2|]. intros sc2 Hr2.
        destruct (is_bot sc2) eqn:Eb2; [exact I|].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact (dom_ev _ _ _ (proj1 (HR2 sc2 Hr2 Eb2)))|intros; exact I].
      * intros w Hrw Hbw. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hrw) as ([sc'|] & Hrs & Hk0);
          [|apply PartialLazy.orec_returns_ret_inv in Hk0; discriminate].
        destruct (is_bot sc') eqn:Eb; [apply PartialLazy.orec_returns_ret_inv in Hk0; injection Hk0 as <-; discriminate|].
        destruct (Hcall sc' Hrs Eb) as [_ HR2].
        destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hk0) as (sc2 & Hr2 & Hk1).
        destruct (is_bot sc2) eqn:Eb2; [apply PartialLazy.orec_returns_ret_inv in Hk1; injection Hk1 as <-; discriminate|].
        destruct (ret_bind_ev _ _ _ _ _ Hk1) as (w0 & Hw0g & Hk2).
        apply PartialLazy.orec_returns_ret_inv in Hk2. injection Hk2 as <-.
        exact (proj2 (proj2 (proj2 (proj2 (HR2 sc2 Hr2 Eb2) w0 Hw0g)))).
    + (* a match *)
      inversion Ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
      inversion Hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
      inversion Hha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hhsc Hac Hhenv|]; subst.
      assert (Hlt : OLT tsc (mkIApps (ILDecode.switch_term es ci pars pr tsc brs) ts)).
      { apply olt_mkIApps_head, ILLazyOrd.olt_sub. unfold ILDecode.switch_term. constructor. }
      destruct (IH sc tsc Hsc (good_mk k _ Hhsc) Hdsc (Acc_inv HA Hlt)
                  (fun Y HY => HB Y (ILLazyOrd.olt_trans _ _ _ _ _ _ HY Hlt))) as [IHd IHr].
      assert (Hcall : forall sc', R (U sc) (Some sc') -> is_bot sc' = false ->
                CD (VGTree.dp_p PQ sc') /\ forall sc2, R (VGTree.dp_p PQ sc') sc2 -> is_bot sc2 = false ->
                Dom (ValueCall.Cev Ft mr (ValueCall.Eeval Gon (Icase ci pars pr (Irel #|env|) brs) (env ++ [sc2]) args)) /\
                forall w, G (ValueCall.Cev Ft mr (ValueCall.Eeval Gon (Icase ci pars pr (Irel #|env|) brs) (env ++ [sc2]) args)) w ->
                  w <> Tbot /\ ValueTreeGood.good Q k w /\ force_val w <> Tbot /\ ValueTreeGood.good Q k (force_val w)).
      { intros sc' Hrs Eb.
        destruct (unf_ret_sound Γ sc tsc sc' Hc Hsc Hdsc Hrs (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
        destruct (dp_step Γ k sc' U' Hc Hsc' (IHr sc' Hrs Eb) HU' (HB U' (olt_ired_step _ _ _ HrU' Hlt))) as [HD2 HR2].
        split; [exact HD2|]. intros sc2 Hr2 Eb2. destruct (HR2 sc2 Hr2 Eb2) as (Hs2 & Hg2 & U2 & HU2 & HrU2).
        pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Elen.
        apply (evon_good Γ k _ (env ++ [sc2]) (es ++ [U2]) args ts Hc wf Hk).
        - apply List.Forall_app. split; [exact (twns_twft _ Henv)|constructor; [exact (twn_twft _ Hs2)|constructor]].
        - intros i0 v0 Hi Hv. cbn [fvs] in Hi. rewrite !in_app_iff in Hi.
          destruct (Nat.ltb_spec i0 #|env|) as [Hlt0|Hge].
          + rewrite nth_error_app1 in Hv by exact Hlt0. apply (good_mk k v0). apply (Hhenv i0 v0); [|exact Hv].
            cbn [fvs]. rewrite !in_app_iff. destruct Hi as [Hi|[Hi|[Hi|Hi]]]; auto.
            cbn in Hi. destruct Hi as [<-|[]]. lia.
          + rewrite nth_error_app2 in Hv by exact Hge. destruct (i0 - #|env|) as [|j] eqn:Ej; [|destruct j; discriminate].
            cbn in Hv. injection Hv as <-. exact Hg2.
        - exact (twns_twft _ Hargs).
        - exact Hgargs.
        - exact (ILLazyDecode.tdecs_app _ _ _ _ Hes (ILLazyDecode.tds_cons _ _ _ _ HU2 ILLazyDecode.tds_nil)).
        - exact Hts.
        - rewrite Elen, ValueUnfold.dsubst_switch_snoc.
          + apply (acc_ired _ _ HC). apply ired_mkIApps_head. unfold ILDecode.switch_term. apply ired_case_scr.
            exact (ILRed.ired_trans _ _ _ _ _ _ HrU' HrU2).
          + exact (ILLazyDecode.tdecs_closed _ _ Hes).
          + exact (ILLazyDecode.tdec_closed _ _ HU2).
          + rewrite <- Elen. exact Hcl.
        - rewrite length_app, <- Elen, Nat.add_comm. apply ValueUnfold.iclosed_switch_snoc. exact Hcl.
        - rewrite ILLazySound.ifix_ok_case_scr, Hfx. reflexivity.
        - exact Hac. }
      split.
      * apply ValueTreeOpsDomain.comp_domain_bind; [exact IHd|]. intros [sc'|] Hrs; [|exact I].
        destruct (is_bot sc') eqn:Eb; [exact I|]. destruct (Hcall sc' Hrs Eb) as [HD2 HR2].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact HD2|]. intros sc2 Hr2.
        destruct (is_bot sc2) eqn:Eb2; [exact I|].
        apply ValueTreeOpsDomain.comp_domain_bind; [exact (dom_ev _ _ _ (proj1 (HR2 sc2 Hr2 Eb2)))|intros; exact I].
      * intros w Hrw Hbw. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hrw) as ([sc'|] & Hrs & Hk0);
          [|apply PartialLazy.orec_returns_ret_inv in Hk0; discriminate].
        destruct (is_bot sc') eqn:Eb; [apply PartialLazy.orec_returns_ret_inv in Hk0; injection Hk0 as <-; discriminate|].
        destruct (Hcall sc' Hrs Eb) as [_ HR2].
        destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hk0) as (sc2 & Hr2 & Hk1).
        destruct (is_bot sc2) eqn:Eb2; [apply PartialLazy.orec_returns_ret_inv in Hk1; injection Hk1 as <-; discriminate|].
        destruct (ret_bind_ev _ _ _ _ _ Hk1) as (w0 & Hw0g & Hk2).
        apply PartialLazy.orec_returns_ret_inv in Hk2. injection Hk2 as <-.
        exact (proj2 (proj2 (proj2 (proj2 (HR2 sc2 Hr2 Eb2) w0 Hw0g)))).
Qed.

Lemma unf_thunk_some v : R (U v) None -> ILLazyInv.is_thunk v = false.
Proof.
  intros H. destruct v as [| | |[[og p] e] th| | | |]; try reflexivity.
  cbn [unf_p unf_t] in H. apply PartialLazy.orec_returns_ret_inv in H. discriminate.
Qed.

Lemma whnf_self v w' : twn v -> ILLazyInv.is_thunk v = false -> G (ValueCall.Cwhnf PQ v) w' -> w' = Some v.
Proof.
  intros Htw Hnt Hgr. unfold PartialLazy.graph in Hgr.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (whnf_body PQ v) w') in Hgr.
  apply PartialLazy.orec_graph_returns in Hgr. unfold whnf_body in Hgr.
  rewrite (ValueTreeGood.not_thunk_force v Hnt), (ValueTreeGood.twf0_not_bot Q v (ValueTreeGood.nb_twf0 Q _ Htw)) in Hgr.
  apply PartialLazy.orec_returns_ret_inv in Hgr. congruence.
Qed.

(** The δ loop terminates (NF-PERF D): well-founded on the decoding along
    [olt] (strict reducts and strict subterms: the deep step runs the loop on
    a scrutinee, a strict subterm of a reduct), then on [mval]. *)
Theorem ul_good Γ k : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k -> forall X, Acc OLT X -> ulgood k X.
Proof.
  intros Hc wf Hk X HA. pose proof Hc as (_ & Er & _).
  induction HA as [X HAX IHX].
  assert (HA : Acc OLT X) by (constructor; exact HAX).
  assert (Hm : forall m v, mval v X = m -> twn v -> ValueTreeGood.good Q k v -> ILLazyDecode.tdec v X ->
             ValueTreeOpsDomain.ul_dom PQ v /\
             forall w, G (ValueCall.Cul PQ v) (Some w) -> is_bot w = false -> ValueTreeGood.good Q k w).
  2:{ intros v Hw Hg Hd. exact (Hm _ v eq_refl Hw Hg Hd). }
  intros m. induction m as [m IHm] using (well_founded_induction lt_wf). intros v Em Hw Hg Hd.
  destruct (unf_good Γ k Hc wf Hk v X Hw Hg Hd HA IHX) as [HD HR].
  (* the loop's next value after an unfolding step *)
  assert (Hc1 : forall w, R (U v) (Some w) -> is_bot w = false ->
            ValueTreeOpsDomain.ul_dom PQ w /\
            forall w', G (ValueCall.Cul PQ w) (Some w') -> is_bot w' = false -> ValueTreeGood.good Q k w').
  { intros w Hr Eb. pose proof (HR w Hr Eb) as Hgw. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
    destruct (unf_ret_fuel v _ Hr) as [n En].
    destruct (UnfStrict.upath_ok v) eqn:Hp.
    - destruct (VGReduct.vunf_strict_nb _ Q (S n) v X w Er (VGUnfold1D.vdeep_d_sound_nb Q n Er) Hw Hp Hd En Hne)
        as (Hw' & W & HW & Hct).
      rewrite <- (VGInstance.f_mr Q Er) in Hct.
      exact (IHX W (ct_olt _ _ Hct) w Hw' Hgw HW).
    - destruct (unf_ret_sound Γ v X w Hc Hw Hd Hr Hne) as (Hw' & _).
      destruct (unf_prog_nb mr glob Ft dA0 Gon (@VGInstance.f_gon (vp_decls Q) Q Er) (VGTree.vdeep_d n Q)
                  (vdeep_ft Γ n Hc) (vdeep_exit n) (S n) v _ w (twn_ft v Hw) Hd Hp En Hne)
        as (W & HW & [Hct|(-> & _ & _ & Hdeep)]).
      + exact (IHX W (ct_olt _ _ Hct) w Hw' Hgw HW).
      + refine (IHm (mval w X) _ w eq_refl Hw' Hgw HW).
        rewrite <- Em. pose proof (tdepth_lt v _ Hd Hp). unfold mval. rewrite Hp.
        destruct (UnfStrict.upath_ok w) eqn:Hpw; [lia|].
        pose proof (tdepth_lt w _ HW Hpw). destruct Hdeep as [|Hlt]; [discriminate|lia]. }
  (* after a decline: [whnf] is the value itself *)
  assert (Hwh : R (U v) None -> forall w', G (ValueCall.Cwhnf PQ v) w' -> w' = Some v).
  { intros Hn w' Hg'. exact (whnf_self v w' Hw (unf_thunk_some v Hn) Hg'). }
  split.
  - constructor.
    + exact HD.
    + intros w Hr Eb. exact (proj1 (Hc1 w Hr Eb)).
    + intros _. apply ValueTreeOpsDomain.whnf_domain.
    + intros Hn w' Hg'. injection (Hwh Hn _ Hg') as ->. exact HD.
    + intros Hn w' Hg' w2 Hr2 Eb2. injection (Hwh Hn _ Hg') as ->.
      discriminate (ValueTreeGood.returns_functional _ _ _ Hn Hr2).
  - intros w' Hg' Eb'. unfold PartialLazy.graph in Hg'.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cul PQ v)
      (ul_body ILLazyTree.ev_body PQ v) (Some w')) in Hg'.
    apply PartialLazy.orec_graph_returns in Hg'. unfold ul_body in Hg'.
    destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hg') as ([w|] & Hr & Hq).
    + destruct (is_bot w) eqn:Eb; [apply PartialLazy.orec_returns_ret_inv in Hq; discriminate|].
      destruct (PartialLazy.orec_returns_tail_inv _ _ _ _ Hq) as (o & Ho & Hq').
      apply PartialLazy.orec_returns_ret_inv in Hq'. cbn in Hq'. subst o. exact (proj2 (Hc1 w Hr Eb) w' Ho Eb').
    + destruct (PartialLazy.orec_returns_call_inv _ _ _ _ Hq) as ([w1|] & Ho & Hq');
        [|apply PartialLazy.orec_returns_ret_inv in Hq'; discriminate].
      injection (Hwh Hr _ Ho) as ->.
      destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hq') as ([w2|] & Hr2 & Hq2).
      * discriminate (ValueTreeGood.returns_functional _ _ _ Hr Hr2).
      * apply PartialLazy.orec_returns_ret_inv in Hq2. destruct (pexit_ok PQ v); [|discriminate].
        injection Hq2 as <-. exact Hg.
Qed.

End On.

Section Loop.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Hypothesis Hdl : vp_delta Q = false.
Hypothesis sn : EngineSpec.SN Σ.

Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation Gon := (vp_Gon Q).
Local Abbreviation dA0 := (f_delta (vF Q)).
Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation G := (PartialLazy.graph ValueTreeEngine.ebody).
Local Abbreviation Dom := (PartialLazy.domain ValueTreeEngine.ebody).
Local Abbreviation CD := (PartialLazy.comp_domain ValueTreeEngine.ebody).
Local Abbreviation R t x := (PartialLazy.orec_returns ValueTreeEngine.ebody t x).
Local Abbreviation U v := (unf_p ILLazyTree.ev_body PQ v).
Local Abbreviation rred := (VGReduct.rred (Σ := Σ)).
Local Abbreviation rred1 := (VGReduct.rred1 (Σ := Σ)).

(** The δ-on step on a [gwit]: its calls defined; an answer is a [gwit] of a
    strict reduct, or of the same term with a smaller [mval]. *)
Lemma unf_facts Γ v r : gw Γ v r ->
  CD (U v) /\
  forall w, R (U v) (Some w) -> is_bot w = false ->
    (exists r1, gw Γ w r1 /\ rred1 Γ r r1) \/
    (gw Γ w r /\ UnfStrict.upath_ok v = false /\ mval w (canonQ Γ r) < mval v (canonQ Γ r)).
Proof.
  intros [Hw Hg]. pose proof Hw as (Hc & Htw & Hd & HL & [((B & hr) & (rv & Bv & hv))]). pose proof (typing_wf_local hr) as wf.
  pose proof Hc as (_ & Er & _).
  pose proof (ILLazyOrd.sn_olt _ _ _ _ (ValueTreeGood.canon_acc HS Q sn Γ r B Hc hr HL)) as HA.
  destruct (unf_good HS hInjA snA Q Hrf Hdl Γ (ng + #|Γ|) Hc wf ltac:(lia) v _ Htw Hg Hd HA
              (fun Y HY => ul_good HS hInjA snA Q Hrf Hdl Γ (ng + #|Γ|) Hc wf ltac:(lia) Y (Acc_inv HA HY))) as [HD HR].
  split; [exact HD|]. intros w Hr Eb.
  pose proof (HR w Hr Eb) as Hgw. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  destruct (unf_ret_fuel Q v _ Hr) as [n En].
  pose proof (VGUnfold1D.vdeep_d_vty HS n Q Γ Hc wf) as Hdpv.
  pose proof (VGUnfold1D.vdeep_d_sound_nb Q n Er) as Hdps.
  destruct (UnfStrict.upath_ok v) eqn:Hp.
  - left. destruct (VGReduct.vunf_red1 HS _ (S n) Q Γ v r w Hdpv Hdps Hw Hp En Eb) as (r1 & Hr1 & R1).
    exists r1. split; [split; [exact Hr1|exact Hgw]|exact R1].
  - destruct (VGUnfold1.vunf_vty HS _ (S n) Q Γ v rv Bv w Hc wf Hdpv Hdps Htw hv En Hne) as (Hw1 & [(rw & hw & _)]).
    destruct (unf_prog_nb mr glob Ft dA0 Gon (@VGInstance.f_gon (vp_decls Q) Q Er) (VGTree.vdeep_d n Q)
                (vdeep_ft Q Γ n Hc) (vdeep_exit Q n) (S n) v _ w
      (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (vF_nd Q) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) v Htw) Hd Hp En Hne)
      as (X & HdX & [Hct|(-> & _ & _ & Hdeep)]).
    + left. rewrite (VGInstance.f_mr Q Er) in Hct.
      destruct (VGReduct.rwit_cred1_nb HS Hc hr HL Hw1 (sq (rw; (Bv; hw))) HdX Hct) as (r1 & Hr1 & R1).
      exists r1. split; [split; [exact Hr1|exact Hgw]|exact R1].
    + right. split; [split; [split; [exact Hc|split; [exact Hw1|split; [exact HdX|split; [exact HL|constructor; split; [exists B; exact hr|exists rw, Bv; exact hw]]]]]|exact Hgw]|].
      split; [reflexivity|].
      pose proof (tdepth_lt v _ Hd Hp). unfold mval. rewrite Hp.
      destruct (UnfStrict.upath_ok w) eqn:Hpw; [lia|].
      pose proof (tdepth_lt w _ HdX Hpw). destruct Hdeep as [|Hlt]; [discriminate|lia].
Qed.

(** [whnf] of a non-suspension: the value itself, or a [gwit] of a strict reduct. *)
Lemma whnf_step Γ v r w' : gw Γ v r -> ILLazyInv.is_thunk v = false -> G (ValueCall.Cwhnf PQ v) (Some w') ->
  w' = v \/ exists r1, gw Γ w' r1 /\ rred1 Γ r r1.
Proof.
  intros [Hw Hg] Hnt Hgr. pose proof (VGReduct.rwit_ctx Hw) as Hc. pose proof (VGReduct.rwit_twf Hw) as Htw.
  unfold PartialLazy.graph in Hgr.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (whnf_body PQ v) (Some w')) in Hgr.
  apply PartialLazy.orec_graph_returns in Hgr. unfold whnf_body in Hgr.
  rewrite (ValueTreeGood.not_thunk_force v Hnt), (ValueTreeGood.twf0_not_bot Q v (ValueTreeGood.nb_twf0 Q _ Htw)) in Hgr.
  left. apply PartialLazy.orec_returns_ret_inv in Hgr. congruence.
Qed.


(** The δ loop: accessible along its own calls (by [ul_good]: [Acc OLT] on the
    decoding from [sn], then [mval]), its answers [gwit]s of reducts. *)
Theorem ul_ok Γ : forall r v, gw Γ v r ->
  ValueTreeOpsDomain.ul_dom PQ v /\ (forall w', G (ValueCall.Cul PQ v) (Some w') -> exists r', gw Γ w' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ r r').
Proof.
  pose proof HS as (wfΣ0 & hInj0 & _).
  intros r v [Hw Hg]. pose proof Hw as (Hc & Htw & Hd & HL & [((B & hr) & _)]). pose proof (typing_wf_local hr) as wf.
  pose proof (ILLazyOrd.sn_olt _ _ _ _ (ValueTreeGood.canon_acc HS Q sn Γ r B Hc hr HL)) as HA.
  destruct (ul_good HS hInjA snA Q Hrf Hdl Γ (ng + #|Γ|) Hc wf ltac:(lia) _ HA v Htw Hg Hd) as [HD HG].
  split; [exact HD|]. intros w' Hg'.
  destruct (cul_fuel Q v _ Hg') as [k Ek].
  destruct (VGReduct.vul_d_red HS Q Γ k v r w' Hw Ek) as (r' & Hr' & R').
  exists r'. split; [split; [exact Hr'|]|exact (VGReduct.rred_rredc wfΣ0 hInj0 R')].
  apply (HG w' Hg'). exact (ValueTreeGood.twf0_not_bot Q w' (ValueTreeGood.nb_twf0 Q _ (VGReduct.rwit_twf Hr'))).
Qed.

Lemma vflex_flex h : ValueDriverTree.vflex h <> None -> VGReduct.flex_vhead h = true.
Proof. destruct h; cbn; try reflexivity; intros H; exfalso; apply H; reflexivity. Qed.

(** **H_unfold1** for [gwit]. *)
Theorem H_unfold1_ok_g Γ w r : gw Γ w r ->
  Dom (ValueCall.Cunfold1 PQ w) /\
  forall w', G (ValueCall.Cunfold1 PQ w) (Some (Some w')) ->
    exists r', gw Γ w' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ r r' /\
      (forall hK, ValueTreeDomain.tres (ValueTreeEngine.pview_t PQ w) hK -> ValueDriverTree.vflex (fst hK) <> None ->
         VGReduct.rred1a (Σ := Σ) Γ r r').
Proof.
  intros Hw. destruct (unf_facts Γ w r Hw) as [HD Hstep].
  assert (Hc1 : forall w0, R (U w) (Some w0) -> is_bot w0 = false ->
            exists r0, gw Γ w0 r0 /\ rred Γ r r0 /\ (UnfStrict.upath_ok w = true -> rred1 Γ r r0)).
  { intros w0 Hr Eb. destruct (Hstep w0 Hr Eb) as [(r1 & Hw1 & R1)|(Hw1 & Hp & _)].
    - exists r1. split; [exact Hw1|]. split; [exact (VGReduct.rred1_rred _ _ _ R1)|intros _; exact R1].
    - exists r. split; [exact Hw1|]. split; [apply VGReduct.rred_refl|]. intros Hp'. rewrite Hp in Hp'. discriminate. }
  assert (Hul : forall w0 r0, gw Γ w0 r0 ->
            ValueTreeOpsDomain.ul_dom PQ w0 /\ (forall w', G (ValueCall.Cul PQ w0) (Some w') -> exists r', gw Γ w' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ r0 r')).
  { intros w0 r0 Hw0. exact (ul_ok Γ r0 w0 Hw0). }
  split.
  - apply ValueTreeOpsDomain.unfold1_domain. intros _. split; [exact HD|].
    intros w0 Hr Eb. destruct (Hc1 w0 Hr Eb) as (r0 & Hw0 & _). exact (ValueTreeOpsDomain.ul_domain PQ w0 (proj1 (Hul w0 r0 Hw0))).
  - intros w' Hg. unfold PartialLazy.graph in Hg.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cunfold1 PQ w)
      (unfold1_body ILLazyTree.ev_body PQ w) (Some (Some w'))) in Hg.
    apply PartialLazy.orec_graph_returns in Hg. unfold unfold1_body in Hg. cbn [ValueCall.strip_lazy ValueCall.pp_delta] in Hg.
    rewrite Hdl in Hg.
    destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hg) as ([w0|] & Hr & Hk);
      [|apply PartialLazy.orec_returns_ret_inv in Hk; discriminate].
    destruct (is_bot w0) eqn:Eb; [apply PartialLazy.orec_returns_ret_inv in Hk; discriminate|].
    destruct (PartialLazy.orec_returns_call_inv _ _ _ _ Hk) as ([w1|] & Ho & Hk');
      apply PartialLazy.orec_returns_ret_inv in Hk'; [|discriminate]. injection Hk' as <-.
    destruct (Hc1 w0 Hr Eb) as (r0 & Hw0 & R0 & Hst).
    destruct (proj2 (Hul w0 r0 Hw0) w1 Ho) as (r' & Hr' & R1).
    pose proof HS as (wfΣ0 & hInj0 & _).
    exists r'. split; [exact Hr'|]. split; [exact (ValueTypedChain.rredc_trans wfΣ0 (VGReduct.rred_rredc wfΣ0 hInj0 R0) R1)|].
    intros hK Ht Hf. destruct (ValueTreeGoodOps.view_fuel Q Hrf w hK Ht) as (Q' & EQ & _ & Ev).
    assert (Hp : UnfStrict.upath_ok w = true).
    { apply (VGReduct.upath_vview Q'). rewrite Ev. exact (vflex_flex _ Hf). }
    exact (VGReduct.rred1_rred1a_l _ _ _ _ (Hst Hp) (ValueTypedChain.rredc_reds_a R1)).
Qed.

End Loop.

(** **H_unfold1** at the eager instance (WP-urp-u7f4): [unfold1] answers [Some None] (the eager
    machine is δ on: its weak heads are δ-normal), so the specification holds vacuously. *)
Theorem H_unfold1_ok_e {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (Q : vprog) (wit : context -> ILLazyMachine.tvalue -> term -> Prop) :
  vp_delta Q = true -> ValueTreeDomain.H_unfold1_spec (Σ := Σ) Q wit.
Proof.
  intros Hdt Γ w r _.
  assert (Eu : unfold1_body ILLazyTree.ev_body (ValueCall.strip_lazy Q) w = PartialLazy.o_ret (Some None)).
  { unfold unfold1_body. cbn [ValueCall.strip_lazy ValueCall.pp_delta]. rewrite Hdt. reflexivity. }
  split.
  - apply (ValueTreeOpsDomain.domain_comp ValueTreeEngine.ebody).
    change (PartialLazy.comp_domain ValueTreeEngine.ebody (unfold1_body ILLazyTree.ev_body (ValueCall.strip_lazy Q) w)).
    rewrite Eu. exact I.
  - intros w' Hg. unfold PartialLazy.graph in Hg.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cunfold1 (ValueCall.strip_lazy Q) w)
      (unfold1_body ILLazyTree.ev_body (ValueCall.strip_lazy Q) w) (Some (Some w'))) in Hg.
    rewrite Eu in Hg.
    discriminate (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cunfold1 (ValueCall.strip_lazy Q) w) _ _ Hg).
Qed.

(** ** 4. The load facts of the root assembly

    The loaded goal suspensions of [Cload false] are [gwit]s, at the program
    [Q] of a large enough load fuel ([refuel Q] from the family of the fuelled
    loads, as [ValueTreeVerdict.refuel_of_load]): the witness from the fuelled
    [VGInstance.load_holds] ([rwit_of_holds]), goodness from the OLD halting
    theorem at the machine flags (a goal code is closed, [hh] ⊆ [hh2]) — the
    suspension forces, at every large load fuel, to the machine's weak head of
    its code. *)

Section Load.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis sn : EngineSpec.SN Σ.

Lemma map_eq_in {A B} (f g : A -> B) l : map f l = map g l -> forall x, In x l -> f x = g x.
Proof.
  induction l as [|a l IH]; intros E x Hx; [destruct Hx|]. cbn in E. injection E as E1 E2.
  destruct Hx as [<-|Hx]; [exact E1|exact (IH E2 x Hx)].
Qed.

Lemma tdec_thunk_inv c th X : ILLazyDecode.tdec (Tthunk (None, c, []) th) X -> X = ILDecode.dsubst [] 0 c.
Proof. intros H. inversion H as [| | |p e th' es Hes Hcl| | | |]; subst. inversion Hes; subst. reflexivity. Qed.

Lemma f2_imp {A B} (P1 P2 : A -> B -> Prop) l1 l2 : (forall a b, P1 a b -> P2 a b) -> Forall2 P1 l1 l2 -> Forall2 P2 l1 l2.
Proof. intros H. induction 1; constructor; auto. Qed.

Lemma Forall2_good {A} (P1 : tvalue -> A -> Prop) (P2 : tvalue -> Prop) vs ts :
  Forall2 P1 vs ts -> (forall v t, In v vs -> P1 v t -> P2 v) -> Forall2 (fun v t => P1 v t /\ P2 v) vs ts.
Proof. induction 1 as [|v t vs ts H1 _ IH]; intros H; constructor; [split; [exact H1|exact (H v t (or_introl eq_refl) H1)]|]. apply IH. intros v' t' Hi. apply H. right. exact Hi. Qed.

Theorem load_gwit delta Γ ts As P vs : wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cload delta declarations (trans_local Γ) (map trans ts)) (Some (P, vs)) ->
  exists Q, ValueCall.strip_lazy Q = P /\ vp_delta Q = delta /\ (delta = true -> exists Pe, Q = ValueTree.to_vg Pe) /\
    ValueTreeVerdict.refuel Q /\ vctx_ok declarations Q Γ /\
    Forall2 (fun v t => exists r, ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q Γ v r /\
                                  ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥) vs ts.
Proof.
  intros wfΓ HT h. destruct (PartialLazyFuel.graph_fuel_exact ValueTreeEngine.ebody ValueCall.ebot _ _ h) as [N0 HN0].
  set (g := goal_of (map trans ts)).
  assert (L : forall N, N0 <= N -> 3 <= N -> exists P0, LazyEngine.reduce_front N declarations (trans_local Γ) g = Some P0 /\
      ValueCall.strip_lazy (mkvprog P0 declarations (trans_local Γ) N g delta) = P /\
      vload delta N declarations (trans_local Γ) (map trans ts) = Some (mkvprog P0 declarations (trans_local Γ) N g delta, vs)).
  { intros N h1 h3. pose proof (ValueTreeLazy.load_some_any N delta declarations (trans_local Γ) (map trans ts) _ h3 (HN0 N N h1 h1)) as e.
    destruct (vload delta N declarations (trans_local Γ) (map trans ts)) as [[Q vs']|] eqn:el;
      [|discriminate].
    injection e as eP ev. subst vs'.
    destruct (vload_inv _ _ _ _ _ _ _ el) as (P0 & R & -> & _).
    exists P0. split; [exact R|]. split; [exact eP|first [exact el|reflexivity]]. }
  set (N1 := Nat.max N0 3). destruct (L N1 ltac:(lia) ltac:(lia)) as (P0 & R1 & E1 & el1).
  set (Q := mkvprog P0 declarations (trans_local Γ) N1 g delta).
  assert (Hc : vctx_ok declarations Q Γ).
  { split; [reflexivity|]. split; [exact R1|]. exists Γ, []. split; [reflexivity|]. split; [reflexivity|constructor]. }
  assert (Hrf : ValueTreeVerdict.refuel Q).
  { intros N2. destruct (L (Nat.max N1 N2) ltac:(lia) ltac:(lia)) as (P2 & R2 & E2 & _).
    exists (mkvprog P2 declarations (trans_local Γ) (Nat.max N1 N2) g delta). split; [cbn; lia|].
    split; [rewrite E2; symmetry; exact E1|exact R2]. }
  exists Q. split; [exact E1|]. split; [reflexivity|].
  split; [intros ->; exists (ValueInstance.mkvprog P0 declarations (trans_local Γ) N1 g); reflexivity|].
  split; [exact Hrf|]. split; [exact Hc|].
  pose proof (VGInstance.load_holds HS delta N1 Γ ts As Q vs HT el1) as Hh.
  assert (Hw : Forall2 (fun v t => exists r, rwit (Σ := Σ) (declarations := declarations) Q Γ v r /\
                                   ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥) vs ts).
  { refine (f2_imp _ _ _ _ _ Hh). intros v t H1. exact (rwit_of_holds HS H1). }
  (* the suspensions force to the machine's weak head of their code at every large fuel *)
  assert (Hf : forall N, N1 <= N -> forall x, In x (map trans ts) ->
             force_val (vthunk (vF Q) N1 P0 (vcode P0 declarations x)) =
             whnf (vF Q) (LazyFront.lp_mr P0) gr_none hk_none N (vlink (vF Q) N P0) (vcode P0 declarations x) []).
  { intros N HN x Hx. destruct (L N ltac:(lia) ltac:(lia)) as (PN & RN & EN & elN).
    assert (EP : PN = P0) by (pose proof (f_equal ValueCall.pp_P (eq_trans EN (eq_sym E1))) as E; exact E).
    subst PN. destruct (vload_inv _ _ _ _ _ _ _ elN) as (P' & _ & EQ & Evs).
    destruct (vload_inv _ _ _ _ _ _ _ el1) as (P'' & _ & EQ' & Evs').
    injection EQ as <-. injection EQ' as <-.
    pose proof (map_eq_in _ _ _ (eq_trans (eq_sym Evs') Evs) x Hx) as Ex. cbn beta in Ex.
    pose proof (f_equal force_val Ex) as Ex'. unfold vthunk in Ex' |- *. cbn [force_val] in Ex' |- *.
    rewrite !Thunk.Thunk.force_delay in Ex' |- *. exact Ex'. }
  assert (Hg : forall v t, In v vs -> (exists r, rwit (Σ := Σ) (declarations := declarations) Q Γ v r /\
                   ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥) -> ValueTreeGood.good Q (LazyFront.lp_ng P0 + #|Γ|) v).
  { intros v t Hin (r & Hr & _). destruct (vload_inv _ _ _ _ _ _ _ el1) as (P'' & _ & EQ' & Evs').
    injection EQ' as <-. rewrite Evs' in Hin. apply in_map_iff in Hin as (x & <- & Hx).
    set (c := vcode P0 declarations x) in *.
    destruct Hr as (_ & Htw & Hd & HL & [((B & hr) & _)]).
    unfold vthunk in Htw, Hd. pose proof (tdec_thunk_inv _ _ _ Hd) as Ec.
    set (th0 := Thunk.Thunk.delay _) in Htw.
    inversion Htw as [| | |og' p' e' th' He Hog Hth| | |]; subst. destruct Hog as [Hcl Hfx].
    pose proof (ValueTreeGood.canon_acc HS Q sn Γ r B Hc hr HL) as HA. rewrite Ec in HA.
    assert (HA0 : Acc (fun u v => cred (mr_rd (LazyFront.lp_mr P0)) (LazyFront.lp_glob P0) (vF Q) v u) (ILDecode.dsubst [] 0 c)).
    { clear -HA. induction HA as [y _ IH]. constructor. intros z Hz. apply IH.
      exact (ValueOrigin.cred_mono_flags _ _ _ _ (vF_le Q) _ _ Hz). }
    pose proof (ValueTreeGood.canon_atoms HS Q Γ r B Hc hr HL) as Hat. rewrite Ec in Hat.
    unfold ILDecode.dsubst in Hat. rewrite isubst_nil, atoms_of_strip in Hat.
    destruct (ILLazyTermInst.eval_halts_ok_c (vF Q) (f_delta (vF Q)) (LazyFront.lp_mr P0) (LazyFront.lp_gcode P0)
                (LazyFront.lp_glob P0) (LazyFront.lp_ng P0)
                (ValueTreeGood.F0_gcode_ok Q Hrf) (ValueTreeGood.F0_gbelow Q Hrf) (fun g0 h0 => h0)
                _ HA0 (LazyFront.lp_ng P0 + #|Γ|) c eq_refl Hcl Hfx Hat) as [hh0 Hhalt].
    destruct (ValueTreeGood.tables_eq Q Hrf (Nat.max N1 hh0)) as (N & HN & _ & EGt).
    assert (Ef : Thunk.Thunk.force th0 = whnf (vF Q) (LazyFront.lp_mr P0) gr_none hk_none N
                   (tlink (vF Q) (LazyFront.lp_mr P0) gr_none hk_none (LazyFront.lp_gcode P0) (LazyFront.lp_ng P0 + #|Γ|) N) c []).
    { pose proof (Hf N ltac:(lia) x Hx) as E. unfold vthunk in E. cbn [force_val] in E. fold c in E. unfold th0.
      refine (eq_trans E _). unfold vlink. apply ILLazyGext.whnf_gext; [lia|exact (ValueTreeGood.F0_out Q Hrf _)]. }
    destruct (Hhalt N N ltac:(lia) ltac:(lia)) as (Hne & Hhh & _).
    apply (ValueTreeGood.good_of Q Hrf _ _ N EGt).
    apply ILLazyTerm.hh2_thunk; [intros E0; exact (Hne (eq_trans (eq_sym Ef) E0))|].
    change (ILLazyTerm.hh2 (tlink (vF Q) (LazyFront.lp_mr P0) gr_none hk_none (LazyFront.lp_gcode P0) (LazyFront.lp_ng P0 + #|Γ|) N)
      (vp_Gon Q) (LazyFront.lp_ng P0 + #|Γ|) (Thunk.Thunk.force th0)). rewrite Ef.
    apply ILLazyTerm.hh_hh2. exact Hhh. }
  pose proof (Forall2_good _ _ vs ts Hw Hg) as H2.
  refine (f2_imp _ _ _ _ _ H2). intros v t ((r & Hr & Hcv) & Hgd).
  exists r. split; [split; [exact Hr|exact Hgd]|exact Hcv].
Qed.

End Load.
