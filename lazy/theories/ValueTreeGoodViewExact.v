(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodViewExact.v — urp-u7v5 (LAZY_URP_NOFUEL §2.10.5 packet V2): [H_view] at [wit := gwit].
    Gate [lazy/gates/WP-urp-u7v5.md].

    §1 Suspensions of the view at an exact subterm ([susp_g]).
    §2 Closures: one core lemma at an arbitrary context [Γ'] ([ap_nest_g]: a λ-nest applied to exactly
       its arity is a chain of tail calls to its body's evaluation), and the Iface's [clos_wit] (at [gwit]) of view closures.
    §3 The exact-witness spine recursion and [H_view_ok_g]. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyTerm ILLazyTermBase ILLazyTree Thunk.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec ValueOrigin
  VGInstance VGReduct VGReductPlug.
From MetaRocq.Lazy Require PartialLazyFuel ValueTreeOps ValueTreeVerdict ValueTreeDomain ValueTreeGood ValueTreeGoodOps
  ValueTreeOpsDomain VGView VGInject VGViewHolds EngineSpec LazyFront VGOps ValueTypedViewInv ValueTreeGoodPlugX.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueRep.
From MetaRocq.Lazy Require ValueTreeGoodView ValueTreeGoodInject VGClosHolds VGWhnf LazyReflect LazyReadbackFacts Red1aSpine.
From MetaRocq.PCUIC Require PCUICSubstCongr PCUICAlphaCase PCUICContextConversionTyp PCUICRenameTyp PCUICGlobalEnv PCUICWeakeningEnvTyp.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 0. Substitutivity of [cred] (head steps fire on closed terms only) *)

Section CredSubst.
Variables (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags).
Hypothesis Hgc : forall g, ILRed.f_delta F g = true -> IL.iclosed 0 (glob g) = true.

Lemma cred_isubst : forall t u, ILRed.cred rd glob F t u -> forall s k, ILRed.cred rd glob F (IL.isubst s k t) (IL.isubst s k u).
Proof.
  intros t u H. induction H; intros s k; cbn [IL.isubst].
  - rewrite (IL.isubst_closed_k _ _ _ H0).
    rewrite (IL.isubst_closed_k u s k (ILRed.ihead_iclosed rd glob F t u Hgc H H0)). constructor; assumption.
  - apply ILRed.cr_prod_l. apply IHcred.
  - apply ILRed.cr_prod_r. apply IHcred.
  - apply ILRed.cr_lam_l. apply IHcred.
  - apply ILRed.cr_lam_r. apply IHcred.
  - apply ILRed.cr_let_d. apply IHcred.
  - apply ILRed.cr_let_ty. apply IHcred.
  - apply ILRed.cr_let_b. apply IHcred.
  - apply ILRed.cr_app_l. apply IHcred.
  - apply ILRed.cr_app_r. apply IHcred.
  - rewrite !map_app. cbn [map]. apply ILRed.cr_case_par. apply IHcred.
  - apply ILRed.cr_case_ret. apply IHcred.
  - apply ILRed.cr_case_scr. apply IHcred.
  - rewrite !map_app. cbn [map fst snd]. apply ILRed.cr_case_br. apply IHcred.
  - apply ILRed.cr_proj. apply IHcred.
  - rewrite !map_app, !length_app. cbn [map length]. apply ILRed.cr_fix_ty. apply IHcred.
  - rewrite !map_app, !length_app. cbn [map length]. apply ILRed.cr_fix_body. apply IHcred.
Qed.

Lemma ired_isubst_t : forall t u, ILRed.ired rd glob F t u -> forall s k, ILRed.ired rd glob F (IL.isubst s k t) (IL.isubst s k u).
Proof.
  intros t u H s k. induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step, cred_isubst, H.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(** The same for non-block steps. *)
Lemma cred_nb_isubst : forall t u, ILRed.cred_nb rd glob F t u -> forall s k, ILRed.cred_nb rd glob F (IL.isubst s k t) (IL.isubst s k u).
Proof.
  intros t u H. induction H; intros s k; cbn [IL.isubst].
  - rewrite (IL.isubst_closed_k _ _ _ H0).
    rewrite (IL.isubst_closed_k u s k (ILRed.ihead_iclosed rd glob F t u Hgc H H0)). constructor; assumption.
  - apply ILRed.crn_prod_l. apply IHcred_nb.
  - apply ILRed.crn_prod_r. apply IHcred_nb.
  - apply ILRed.crn_lam_l. apply IHcred_nb.
  - apply ILRed.crn_lam_r. apply IHcred_nb.
  - apply ILRed.crn_let_d. apply IHcred_nb.
  - apply ILRed.crn_let_ty. apply IHcred_nb.
  - apply ILRed.crn_let_b. apply IHcred_nb.
  - apply ILRed.crn_app_l. apply IHcred_nb.
  - apply ILRed.crn_app_r. apply IHcred_nb.
  - rewrite !map_app. cbn [map]. apply ILRed.crn_case_par. apply IHcred_nb.
  - apply ILRed.crn_case_ret. apply IHcred_nb.
  - apply ILRed.crn_case_scr. apply IHcred_nb.
  - rewrite !map_app. cbn [map fst snd]. apply ILRed.crn_case_br. apply IHcred_nb.
  - apply ILRed.crn_proj. apply IHcred_nb.
Qed.

Lemma ired_nb_isubst_t : forall t u, ILRed.ired_nb rd glob F t u -> forall s k, ILRed.ired_nb rd glob F (IL.isubst s k t) (IL.isubst s k u).
Proof.
  intros t u H s k. induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step, cred_nb_isubst, H.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(** A λ reduces only under its binder. *)
Lemma cred_lam_inv na A b u : ILRed.cred rd glob F (IL.Ilam na A b) u ->
  (exists A', u = IL.Ilam na A' b /\ ILRed.cred rd glob F A A') \/ (exists b', u = IL.Ilam na A b' /\ ILRed.cred rd glob F b b').
Proof.
  intros H. inversion H as [? ? Hh _| | |? ? A' ? HA| ? ? ? b' Hb| | | | | | | | | | | |]; subst.
  - inversion Hh. destruct args using rev_ind; [discriminate|]. rewrite IL.mkIApps_app in *. discriminate.
  - left. eauto.
  - right. eauto.
Qed.

Lemma ired_drop_lams_nest : forall n t u, n <= ILLazyMachine.tnest_arity t -> ILRed.ired rd glob F t u ->
  ILRed.ired rd glob F (LazyReadback.drop_lams n t) (LazyReadback.drop_lams n u) /\ n <= ILLazyMachine.tnest_arity u.
Proof.
  intros n t u Hn H. revert Hn. induction H as [x y H|x|x y z _ IH1 _ IH2]; intros Hn.
  - revert x y H Hn. induction n as [|n IHn]; intros x y H Hn; [split; [apply rt_step, H|lia]|].
    destruct x as [| | |na A b| | | | | | | |]; cbn in Hn; try lia.
    destruct (cred_lam_inv na A b y H) as [(A' & -> & _)|(b' & -> & Hb)].
    + cbn [LazyReadback.drop_lams ILLazyMachine.tnest_arity]. split; [apply rt_refl|exact Hn].
    + cbn [LazyReadback.drop_lams ILLazyMachine.tnest_arity]. destruct (IHn b b' Hb ltac:(lia)) as [H1 H2]. split; [exact H1|lia].
  - split; [apply rt_refl|exact Hn].
  - destruct (IH1 Hn) as [H1 H2]. destruct (IH2 H2) as [H3 H4]. split; [exact (rt_trans _ _ _ _ _ H1 H3)|exact H4].
Qed.

Lemma cred_mkIApps_l : forall l x y, ILRed.cred rd glob F x y -> ILRed.cred rd glob F (IL.mkIApps x l) (IL.mkIApps y l).
Proof. induction l as [|a l IH]; intros x y H; [exact H|]. cbn. apply IH. apply ILRed.cr_app_l. exact H. Qed.

Lemma ired_mkIApps_mid f l1 a b l2 : ILRed.ired rd glob F a b ->
  ILRed.ired rd glob F (IL.mkIApps f (l1 ++ a :: l2)) (IL.mkIApps f (l1 ++ b :: l2)).
Proof.
  intros H. rewrite !IL.mkIApps_app. cbn [IL.mkIApps].
  induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step. apply cred_mkIApps_l. apply ILRed.cr_app_r. exact H.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

End CredSubst.

Lemma drop_lams_props : forall k t n, k <= ILLazyMachine.tnest_arity t ->
  (IL.iclosed n t = true -> IL.iclosed (k + n) (LazyReadback.drop_lams k t) = true) /\
  (IL.ifix_ok t = true -> IL.ifix_ok (LazyReadback.drop_lams k t) = true) /\
  (IL.strip t = t -> IL.strip (LazyReadback.drop_lams k t) = LazyReadback.drop_lams k t) /\
  (forall g, In g (IL.atoms_of (LazyReadback.drop_lams k t)) -> In g (IL.atoms_of t)).
Proof.
  induction k as [|k IH]; intros t n Hk.
  - cbn. auto.
  - destruct t as [| | |na A b| | | | | | | |]; cbn in Hk; try lia.
    destruct (IH b (S n) ltac:(lia)) as (H1 & H2 & H3 & H4). cbn [LazyReadback.drop_lams].
    split; [|split; [|split]].
    + intros Hc. cbn in Hc. apply andb_prop in Hc as [_ Hc]. replace (S k + n) with (k + S n) by lia. exact (H1 Hc).
    + intros Hf. cbn in Hf. apply andb_prop in Hf as [_ Hf]. exact (H2 Hf).
    + intros Hs. cbn in Hs. injection Hs as _ Hs. exact (H3 Hs).
    + intros g Hg. cbn. apply in_or_app. right. exact (H4 g Hg).
Qed.

Section Exact.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ PCUICNormalInjectivity.Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Hypothesis sn : EngineSpec.SN Σ.
(** The coupling of a witness's decoupled [vty] to its target ([ValueTreeGoodPlugX.rwit_retype_tc]): internal, as
    [ValueTreeGoodInject]'s. *)
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Import ILLazyMachine.

Local Abbreviation P := (strip_lazy Q).
Local Abbreviation F0 := (vF Q).
Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation twf0 := (ILLazyInv.twf F0 (ILRed.f_delta F0) Ft mr glob).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation tsQ Γ k t := (LazyFront.trans_at declarations (vtbd Q #|Γ|) lvl LazyFront.strict_policy k t).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation good := (ValueTreeGood.good Q).
Local Abbreviation kΓ Γ := (ng + #|Γ|).
Local Abbreviation G := (graph ebody).
Local Abbreviation Dom := (domain ebody).
Local Abbreviation LV Γ t := (Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans t))).
Local Abbreviation vtyQ := (ValueTyped.vty Σ (vp_decls Q) (vtbd Q) (vL Q)).
Local Abbreviation vtysQ := (ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q)).
Local Abbreviation code_atQ := (ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q)).
(** The typed environment of a view child: [rho] typed at some [Δ], the child's code typed under it. *)
Local Abbreviation ttri Γ rho c := (∥ ∑ s Δ t0 A0, vtysQ Γ rho s Δ × code_atQ Γ #|Δ| c t0 × typing Σ (Γ ,,, Δ) t0 A0 ∥).

(** ** 1. Suspensions at an exact subterm *)

Lemma susp_g Γ c rho es a A :
  vctx_ok declarations Q Γ -> Forall twf0 rho -> ILLazyTerm.envh (good (kΓ Γ)) (IL.fvs 0 c) rho ->
  ILLazyDecode.tdecs rho es -> IL.iclosed #|rho| c = true -> IL.ifix_ok c = true ->
  ILDecode.dsubst es 0 c = canonQ Γ a -> typing Σ Γ a A -> LV Γ a ->
  Forall (vtwf Q) rho -> ∥ ∑ s Δ t0 A0, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ rho s Δ ×
    ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| c t0 × typing Σ (Γ ,,, Δ) t0 A0 ∥ ->
  Dom (Cev F0 mr (ValueCall.Eeval (vp_G Q) c rho [])) /\
  forall w0 th, G (Cev F0 mr (ValueCall.Eeval (vp_G Q) c rho [])) w0 -> Thunk.Thunk.force th = force_val w0 ->
    gw Γ (Tthunk (None, c, rho) th) a.
Proof.
  intros Hc Hw He Hd Hcl Hfx Ec ha HL Hwn [(s & Δ & t0 & A0 & hs & hc & ht0)].
  pose proof (typing_wf_local ha) as wΓ.
  pose proof (ILLazyDecode.tdecs_length _ _ Hd) as El.
  assert (HA : Acc (fun x y => ILRed.cred (ILMachine.mr_rd mr) glob Ft y x) (ILDecode.dsubst es 0 c)).
  { rewrite Ec. exact (ValueTreeGood.canon_acc HS Q sn Γ a A Hc ha HL). }
  assert (Hat : Forall (fun g => GIdx.gidx_to_nat g < kΓ Γ) (IL.atoms_of c)).
  { pose proof (ValueTreeGood.canon_atoms HS Q Γ a A Hc ha HL) as H. rewrite <- Ec in H.
    apply Forall_forall. intros g Hg. apply (proj1 (Forall_forall _ _) H).
    unfold ILDecode.dsubst. apply ValueTreeGoodInject.atoms_of_isubst_r. rewrite IL.atoms_of_strip. exact Hg. }
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ (kΓ Γ) c rho es Hc wΓ ltac:(lia) Hw He Hd HA
    ltac:(rewrite <- El; exact Hcl) Hfx Hat) as [Hdom Hres].
  split; [exact Hdom|]. intros w0 th Hg Eth. destruct (Hres w0 Hg) as (_ & _ & Hne & Hgood).
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hg) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Eth0 : Thunk.Thunk.force th = whnf F0 mr gr_none hk_none n0 (vp_G Q) c rho)
    by (unfold whnf; rewrite Hn0; exact Eth).
  split.
  - split; [exact Hc|]. split.
    + exact (ValueTreeGoodInject.susp_twf HS Q Γ n0 c rho th Hc Hwn Hcl Hfx Eth0).
    + split; [rewrite <- Ec; constructor; assumption|]. split; [exact HL|].
      destruct (VGInject.vthunk_vty_at HS Q Γ n0 c rho th Δ s t0 A0 Hc wΓ Hwn Hcl Hfx Eth0 hs hc ht0) as [hv].
      constructor. split; [exists A; exact ha|exists (subst0 s t0), (subst0 s A0); exact hv].
  - destruct Hgood as [M0 HM]. exists M0. intros M HM'. apply ILLazyTerm.hh2_thunk; rewrite Eth; [exact Hne|exact (HM M HM')].
Qed.

(** The tree reading: every answer of [psusp_t] is such a thunk. *)
Lemma psusp_g_typed Γ c rho es a A :
  vctx_ok declarations Q Γ -> Forall twf0 rho -> ILLazyTerm.envh (good (kΓ Γ)) (IL.fvs 0 c) rho ->
  ILLazyDecode.tdecs rho es -> IL.iclosed #|rho| c = true -> IL.ifix_ok c = true ->
  ILDecode.dsubst es 0 c = canonQ Γ a -> typing Σ Γ a A -> LV Γ a ->
  Forall (vtwf Q) rho -> ∥ ∑ s Δ t0 A0, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ rho s Δ ×
    ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| c t0 × typing Σ (Γ ,,, Δ) t0 A0 ∥ ->
  forall x, ValueTreeDomain.tres (psusp_t P c rho) x -> gw Γ x a.
Proof.
  intros Hc Hw He Hd Hcl Hfx Ec ha HL Hwn Ht x Hx.
  destruct (ValueTreeGoodView.tres_psusp Q c rho x Hx) as (v & th & Hg & -> & Eth).
  exact (proj2 (susp_g Γ c rho es a A Hc Hw He Hd Hcl Hfx Ec ha HL Hwn Ht) v th Hg Eth).
Qed.

(** ** 2. Closures *)

Lemma twf_not_bot_g Γ x b : gw Γ x b -> is_bot x = false.
Proof. intros [(_ & Hw & _) _]. destruct x; try reflexivity. inversion Hw. Qed.


(** A tail call: the caller's graph is the callee's. *)
Lemma returns_tail x w : orec_returns ebody (o_tail x (@eq_refl _ (eresult x))) w <-> G x w.
Proof.
  split; intros H.
  - destruct (orec_returns_tail_inv _ _ _ _ H) as (v & Hg & Hr). apply orec_returns_ret_inv in Hr. cbn in Hr. subst. exact Hg.
  - eapply PartialLazy.returns_tail; [exact H|constructor].
Qed.

Lemma graph_returns x w : G x w <-> orec_returns ebody (ebody x) w.
Proof. split; [apply orec_graph_returns|apply orec_returns_graph]. Qed.

Section Nest.
Variables (F : ILRed.flags) (mr0 : ILMachine.mreadings) (G0 : gtab).

Lemma nest_graph fn skip all : forall rest t env w, tnest_arity t = #|rest| ->
  G (Cev F mr0 (ValueCall.Ebind_nest G0 fn t env rest all skip)) w <->
  G (Cev F mr0 (ValueCall.Eeval G0 (tnest_body t) (List.rev rest ++ env) [])) w.
Proof.
  induction rest as [|a rest IH]; intros t env w Ha.
  - destruct t; cbn in Ha; try discriminate;
      rewrite graph_returns; rewrite ValueTreeOps.ebody_ev; cbn [ILLazyTree.kev_body tnest_body List.rev app];
      match goal with |- _ <-> G ?x _ => exact (returns_tail x w) end.
  - destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try discriminate. injection Ha as Ha.
    rewrite graph_returns, ValueTreeOps.ebody_ev. cbn [ILLazyTree.kev_body].
    etransitivity; [exact (returns_tail (Cev F mr0 (ValueCall.Ebind_nest G0 fn b (a :: env) rest all skip)) w)|].
    rewrite (IH b (a :: env) w Ha). cbn [tnest_body List.rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma apply_nest_graph t rho vs w : ILRed.f_beta F = true -> tnest_arity t = #|vs| -> vs <> [] ->
  G (Cev F mr0 (ValueCall.Eapply G0 (Tclos t rho) vs)) w <->
  G (Cev F mr0 (ValueCall.Eeval G0 (tnest_body t) (List.rev vs ++ rho) [])) w.
Proof.
  intros Hb Ha Hne. destruct vs as [|a vs]; [congruence|].
  destruct t as [| | |na A b| | | | | | | |]; cbn in Ha; try discriminate.
  rewrite graph_returns, ValueTreeOps.ebody_ev. cbn [ILLazyTree.kev_body].
  etransitivity; [exact (returns_tail (Cev F mr0 (ValueCall.Egrab G0 (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (a :: vs) false)) w)|].
  rewrite graph_returns, ValueTreeOps.ebody_ev. cbn [ILLazyTree.kev_body]. rewrite Hb.
  etransitivity; [exact (returns_tail (Cev F mr0 (ValueCall.Ebind_nest G0 (Tclos (IL.Ilam na A b) rho) (IL.Ilam na A b) rho (a :: vs) (a :: vs) false)) w)|].
  apply nest_graph. cbn. exact Ha.
Qed.

End Nest.

Lemma fvs_nest : forall t i, In i (IL.fvs 0 (tnest_body t)) -> tnest_arity t <= i -> In (i - tnest_arity t) (IL.fvs 0 t).
Proof.
  intros t. induction t as [| | |na A IHA b IHb| | | | | | | |]; intros i Hi Hle; cbn [tnest_body tnest_arity] in *;
    try (rewrite Nat.sub_0_r; exact Hi).
  cbn [IL.fvs]. apply in_or_app. right. apply ILLazyTermBase.fvs_under1.
  replace (S (i - S (tnest_arity b))) with (i - tnest_arity b) by lia. apply IHb; [exact Hi|lia].
Qed.

(** **The core**: a well-formed [good] λ-nest applied to exactly its arity, at any context [Γ'] whose
    codes make the body's code the canonical code of a typed term [u] with loaded leaves. *)
Local Abbreviation IRq := (ILRed.ired_nb (LazyFront.lp_rd (vp_P Q)) glob Ft).

Lemma ir_eq x y : y = x -> IRq x y.
Proof. intros ->. apply rt_refl. Qed.

Lemma glob_closed Γ : vctx_ok declarations Q Γ -> forall g, ILRed.f_delta Ft g = true -> IL.iclosed 0 (glob g) = true.
Proof.
  intros Hc g Hg. pose proof (ValueTreeGood.ctx_FF Q Γ Hc) as FF.
  destruct (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g Hg) as [Es Hsc]. rewrite <- Es, IL.iclosed_strip.
  unfold IL.iscoped in Hsc. apply andb_prop in Hsc as [Hsc _]. apply andb_prop in Hsc as [Hsc _]. exact Hsc.
Qed.

(** The reducts of a witness's code: strongly normalising, atoms below the bound ([RD_canon]). *)
Lemma RD_IR Γ' u U V : vctx_ok declarations Q Γ' -> typing Σ Γ' u U -> LV Γ' u -> IRq (canonQ Γ' u) V ->
  Acc (fun x y => ILRed.cred (ILMachine.mr_rd mr) glob Ft y x) V /\ ILLazyTermBase.acode (kΓ Γ') V /\ IL.ifix_ok V = true /\
  IL.strip V = V.
Proof.
  intros Hc hu HL HV. pose proof (typing_wf_local hu) as wΓ.
  destruct (VGOps.inst_at HS Q Γ' Hc wΓ) as [_ Emr].
  apply (ValueTreeGoodView.RD_canon_nb HS Q sn Γ' u U Hc hu HL). rewrite Emr. exact HV.
Qed.

(** **The core**: a well-formed [good] λ-nest applied to exactly its arity, at any context [Γ'] whose
    codes make the body's code a reduct of the canonical code of a typed term [u] with loaded leaves. *)
Lemma ap_nest_g Γ' t rho vs as_ es u U :
  vctx_ok declarations Q Γ' -> vtwf Q (Tclos t rho) -> good (kΓ Γ') (Tclos t rho) ->
  Forall (vtwf Q) vs -> Forall (good (kΓ Γ')) vs -> ILLazyDecode.tdecs (List.rev vs) as_ -> ILLazyDecode.tdecs rho es ->
  tnest_arity t = #|vs| -> vs <> [] ->
  ∥ ∑ σ Θ t0 A0, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ' (List.rev vs ++ rho) σ Θ ×
    ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ' #|Θ| (tnest_body t) t0 × typing Σ (Γ' ,,, Θ) t0 A0 ∥ ->
  IRq (canonQ Γ' u) (ILDecode.dsubst (as_ ++ es) 0 (tnest_body t)) -> typing Σ Γ' u U -> LV Γ' u ->
  Dom (Capply P (Tclos t rho) vs) /\
  forall w, G (Capply P (Tclos t rho) vs) (Some w) -> exists r, gw Γ' w r /\ ValueTypedChain.rredc (Σ := Σ) Γ' u r.
Proof.
  intros Hc Hw Hg Hws Hgs Has Hes Ha Hne Htri Ec hu HL. pose proof Hc as (Ed & Er & _).
  pose proof (typing_wf_local hu) as wΓ. pose proof (f_vbeta Q Er) as Hb.
  assert (Hrho : Forall (vtwf Q) rho /\ IL.iclosed #|rho| t = true /\ IL.ifix_ok t = true) by (inversion Hw; subst; auto).
  destruct Hrho as (Hrhon & Hcl & Hfx). pose proof (ValueTreeGood.nbs_twf0 Q _ Hrhon) as Hrho.
  pose proof (ValueTreeGood.nbs_twf0 Q _ Hws) as Hws0.
  destruct (VGClosHolds.nest_body_closed t _ Hcl Hfx) as [Hcl' Hfx'].
  pose proof (ILLazyDecode.tdecs_length _ _ Has) as Ela. pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Ele.
  rewrite List.length_rev in Ela.
  set (body := tnest_body t) in *.
  destruct (RD_IR Γ' u U _ Hc hu HL Ec) as (HA & HatV & _ & _).
  assert (Hat : Forall (fun g => GIdx.gidx_to_nat g < kΓ Γ') (IL.atoms_of body)).
  { apply Forall_forall. intros g Hgg. apply (proj1 (Forall_forall _ _) HatV).
    unfold ILDecode.dsubst. apply ValueTreeGoodInject.atoms_of_isubst_r. rewrite IL.atoms_of_strip. exact Hgg. }
  assert (He : ILLazyTerm.envh (good (kΓ Γ')) (IL.fvs 0 body) (List.rev vs ++ rho)).
  { intros i v Hi Hv. destruct (Nat.lt_ge_cases i #|vs|) as [Hlt|Hge].
    - rewrite nth_error_app1 in Hv by (rewrite List.length_rev; exact Hlt).
      apply (proj1 (Forall_forall _ _) Hgs). apply (in_rev vs). exact (nth_error_In _ _ Hv).
    - rewrite nth_error_app2 in Hv by (rewrite List.length_rev; exact Hge). rewrite List.length_rev in Hv.
      destruct (ValueTreeGoodView.good_clos_inv Q _ t rho Hg) as [_ Henv].
      apply (Henv (i - #|vs|) v); [|exact Hv]. rewrite <- Ha. apply fvs_nest; [exact Hi|lia]. }
  assert (HwE : Forall twf0 (List.rev vs ++ rho)) by exact (proj2 (List.Forall_app _ _ _) (conj (Forall_rev Hws0) Hrho)).
  assert (HdE : ILLazyDecode.tdecs (List.rev vs ++ rho) (as_ ++ es)) by exact (ILLazyDecode.tdecs_app _ _ _ _ Has Hes).
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ' (kΓ Γ') body (List.rev vs ++ rho) (as_ ++ es) Hc wΓ ltac:(lia)
    HwE He HdE HA ltac:(rewrite length_app; rewrite <- Ela, <- Ele, <- Ha; exact Hcl') Hfx' Hat) as [Hdom Hres].
  pose proof (apply_nest_graph F0 mr (vp_G Q) t rho vs) as Eq.
  split.
  - apply ValueTreeOpsDomain.apply_domain. destruct Hdom as [v Hv]. exists v. apply (Eq v Hb Ha Hne). exact Hv.
  - intros w Hgr. unfold PartialLazy.graph in Hgr.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Capply P (Tclos t rho) vs)
      (PartialLazy.orec_bind (ILLazyTree.ev_body F0 mr (ValueCall.Eapply (vp_G Q) (Tclos t rho) vs))
        (fun w => PartialLazy.o_ret (ValueCall.pdef w))) (Some w)) in Hgr.
    apply PartialLazy.orec_graph_returns in Hgr. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hgr) as (w0 & Hw1 & Hk).
    apply PartialLazy.orec_returns_ret_inv in Hk. unfold ValueCall.pdef in Hk.
    destruct (is_bot w0) eqn:Eb; [discriminate|]. injection Hk as <-.
    apply ValueTreeGood.returns_ev in Hw1.
    destruct (Hres w0 (proj1 (Eq w0 Hb Ha Hne) Hw1)) as (_ & Hgw & _).
    destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hw1) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
    ILLazyTree.run_fold_in Hn0.
    assert (Ev : VGOps.vapply n0 Q (Tclos t rho) vs = Some w0) by (unfold VGOps.vapply; rewrite Hn0, Eb; reflexivity).
    destruct (VGClosHolds.apply_clos_sound_nb n0 Q t rho vs w0 as_ es Er Hw Hws Ha Hne Has Hes Ev) as [Hw' (U' & HU & HR)].
    fold body in HR.
    (* the output's [vty]: the body run in the typed environment ([VGClosHolds.CL_body]) *)
    destruct Htri as [(σ & Θ & t0 & A0 & hs & hcode & ht0)].
    destruct (VGClosHolds.CL_body HS n0 Q Γ' Θ t rho vs σ t0 A0 w0 Hc wΓ Hw Hws Ha Hne hs hcode ht0 Ev)
      as [(u0 & (_ & _ & [(r0 & B0 & hv0 & _)] & _) & _)].
    destruct (rwit_ired_nb HS Hc hu HL Hw' (sq (r0; (B0; hv0))) HU (rt_trans _ _ _ _ _ Ec HR)) as (r & Hr & rr).
    pose proof HS as (wfΣ0 & hInj0 & _).
    exists r. split; [split; [exact Hr|exact Hgw]|exact (VGReduct.rred_rredc wfΣ0 hInj0 rr)].
Qed.

(** The Kripke [clos_wit] of LAZY_URP_NOFUEL §2.11.1 at [wit := gwit Q]: the Iface's own. *)
Local Abbreviation gcw := (ValueTreeDomain.clos_wit (Σ := Σ) Q gw).

Lemma gw_split Γ : forall vs ts, Forall2 (gw Γ) vs ts ->
  Forall (vtwf Q) vs /\ Forall (good (kΓ Γ)) vs /\ ILLazyDecode.tdecs vs (map (fun x => canonQ Γ x) ts) /\
  Forall (fun x => LV Γ x) ts /\ forallb (fun x => IL.iclosed 0 (canonQ Γ x)) ts = true.
Proof.
  intros vs ts H. induction H as [|v t vs ts [(Hc & Hw & Hd & HL & [((B & ht) & _)]) Hg] _ (IH1 & IH2 & IH3 & IH4 & IH5)].
  - repeat split; constructor.
  - split; [constructor; assumption|]. split; [constructor; assumption|]. split; [constructor; assumption|].
    split; [constructor; assumption|]. cbn [forallb]. rewrite (proj1 (VGWhnf.canon_scoped HS Q Γ t B Hc ht HL)). exact IH5.
Qed.

(** A list of witnesses, retyped at their targets' types ([ValueTreeGoodPlugX.rwit_retype_tc]; the twin of
    [VGClosHolds.holds_wits]). *)
Lemma gw_wits Γ vs ts : Forall2 (gw Γ) vs ts ->
  ∥ ∑ rs, All2 (fun v r => ∑ A, vtyQ Γ v r A) vs rs × All2 (fun r t => ∑ B, cumulSpec0 typing Σ Γ Conv r t B) rs ts ∥.
Proof.
  induction 1 as [|v t vs ts [Hv _] _ IH]; [constructor; exists []; split; constructor|].
  pose proof Hv as (_ & _ & _ & _ & [((B & ht) & _)]).
  destruct (ValueTreeGoodPlugX.rwit_retype_tc HS Q hNorm Hv ht) as [(r & hv & cv)].
  destruct IH as [(rs & h1 & h2)]. constructor. exists (r :: rs).
  split; constructor; try assumption; eexists; [exact hv|exact (cumul_Sym typing Σ Γ Conv _ _ _ (cv _ ht))].
Qed.

(** A witness and any typed term of its value are convertible (the coherence of
    [ValueTreeGoodPlugX.rwit_retype_tc], at a given [vty]): [tdec_det], [canon_back] on both
    sides, [template_erasure_reducts_coherent]. *)
Lemma gw_vty_conv {Γ v r B r' B'} : gw Γ v r -> vtyQ Γ v r' B' -> typing Σ Γ r B ->
  ∥ cumulSpec0 typing Σ Γ Conv r r' B ∥.
Proof.
  intros [(Hc0 & Hw & Hd & HL & [((B0 & hr) & _)]) _] h hB.
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc0 as (Ed & _).
  pose proof (typing_wf_local hr) as wfΓ.
  destruct (VGOps.inst_at HS Q Γ Hc0 wfΓ) as [FO Emr].
  pose proof (hr' := ValueTyped.vty_typing wfΣ hInj h).
  pose proof (HL' := ValueTyped.vty_leaves h). rewrite Ed in HL'.
  pose proof (Ec := TdecDet.tdec_det _ _ _ Hd (ValueTyped.vty_tdec wfΣ h)).
  unfold ValueTyped.tsd in Ec. rewrite Ed in Ec.
  assert (Et : trans r = trans r').
  { rewrite <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL),
      <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr' HL').
    f_equal. exact Ec. }
  destruct (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ r r' r r' B0 B' (ValueTypedSubst.conv_refl hr) (ValueTypedSubst.conv_refl hr') Et) as [c].
  constructor. exact (PCUICNormalSound.conversion_retype wfΣ c hB).
Qed.

(** A target whose code is a typed code instance ([code_inst], [tdecs_det]) is convertible to that
    instance: [canon_back] on both sides, [template_erasure_reducts_coherent]. *)
Lemma code_conv {Γ rho es s Ξ c t0 T a A} : vctx_ok declarations Q Γ -> vtysQ Γ rho s Ξ ->
  code_atQ Γ #|Ξ| c t0 -> typing Σ (Γ ,,, Ξ) t0 T -> ILLazyDecode.tdecs rho es ->
  ILDecode.dsubst es 0 c = canonQ Γ a -> typing Σ Γ a A -> LV Γ a ->
  ∥ cumulSpec0 typing Σ Γ Conv a (subst0 s t0) A ∥.
Proof.
  intros Hc0 hs hc ht Hes Ec ha HL.
  pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ha) as wfΓ.
  destruct (VGOps.inst_at HS Q Γ Hc0 wfΓ) as [FO Emr].
  pose proof (ValueTyped.vtys_length hs) as [_ l2].
  pose proof (hcs := ValueTyped.vtys_csub wfΣ hInj hs).
  pose proof (hr' := ValueTypedSubst.conv_l wfΣ (ValueTypedSubst.csub_conv wfΣ hInj hcs t0 T ht)).
  pose proof (HL' := ValueTyped.lv_trans_subst Γ s 0 t0 (ValueTyped.vtys_leaves hs)
    ltac:(rewrite Nat.add_0_l, l2; exact (proj1 (proj2 hc)))).
  pose proof Hc0 as (Ed & _). rewrite Ed in HL'.
  assert (Ees : es = map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) s)
    by exact (TdecDet.tdecs_det _ _ _ Hes (ValueTyped.vtys_tdecs wfΣ hs)).
  pose proof (ValueTyped.code_inst (s := s) hc l2) as Ei. rewrite <- Ees, Ec in Ei.
  unfold ValueTyped.tsd in Ei. rewrite Ed in Ei.
  assert (Et : trans a = trans (subst0 s t0)).
  { rewrite <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO ha HL),
      <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr' HL').
    f_equal. exact Ei. }
  destruct (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ a (subst0 s t0) a (subst0 s t0) A _ (ValueTypedSubst.conv_refl ha)
    (ValueTypedSubst.conv_refl hr') Et) as [cv].
  constructor. exact (PCUICNormalSound.conversion_retype wfΣ cv ha).
Qed.

(** Pointwise conversion of the binders of two contexts over [Γ] (each type, and each let body,
    in the first context's prefix): assumptions against assumptions, lets against lets. *)
Inductive cvb (Γ : context) : context -> context -> Type :=
| cvb_nil : cvb Γ [] []
| cvb_ass Δ Δ' na na' sT sT' T T' s : cvb Γ Δ Δ' -> cumulSpec0 typing Σ (Γ ,,, Δ) Conv T T' (tSort s) ->
    cvb Γ (Δ ,, vass na sT T) (Δ' ,, vass na' sT' T')
| cvb_def Δ Δ' na na' sT sT' b b' T T' s : cvb Γ Δ Δ' -> cumulSpec0 typing Σ (Γ ,,, Δ) Conv T T' (tSort s) ->
    cumulSpec0 typing Σ (Γ ,,, Δ) Conv b b' T ->
    cvb Γ (Δ ,, vdef na sT b T) (Δ' ,, vdef na' sT' b' T').

Lemma cvb_length {Γ Δ Δ'} : cvb Γ Δ Δ' -> #|Δ| = #|Δ'|.
Proof. induction 1; cbn; [reflexivity| |]; f_equal; assumption. Qed.

Lemma cvb_assumptions {Γ Δ Δ'} : cvb Γ Δ Δ' -> assumptions Δ -> assumptions Δ'.
Proof.
  induction 1 as [|? ? ? ? ? ? ? ? ? h IH _|? ? ? ? ? ? ? ? ? ? ? h IH _ _]; intros HΔ.
  - constructor.
  - constructor; [reflexivity|exact (IH (Forall_inv_tail HΔ))].
  - exfalso. inversion HΔ as [|? ? e _]; discriminate e.
Qed.

Lemma cvb_lift {Γ R Δ Δ'} : wf_local Σ (Γ ,,, R) -> cvb Γ Δ Δ' ->
  cvb (Γ ,,, R) (lift_context #|R| 0 Δ) (lift_context #|R| 0 Δ').
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros wR h. induction h as [|Δ Δ' na na' sT sT' T T' s h IH c|Δ Δ' na na' sT sT' b b' T T' s h IH c cb];
    [constructor| |].
  - rewrite !lift_context_snoc, <- (cvb_length h), Nat.add_0_r.
    pose proof (c1 := PCUICWeakeningTyp.weakening_cumulSpec0 (wfΣ := wfΣ) wR
      (PCUICClosedTyp.wf_local_closed_context (wfΣ := wfΣ) (PCUICWeakeningTyp.cumulSpec0_wf_local c)) c). cbn [lift] in c1.
    exact (cvb_ass _ _ _ _ _ _ _ _ _ s IH c1).
  - rewrite !lift_context_snoc, <- (cvb_length h), Nat.add_0_r.
    pose proof (wc := PCUICClosedTyp.wf_local_closed_context (wfΣ := wfΣ) (PCUICWeakeningTyp.cumulSpec0_wf_local c)).
    pose proof (c1 := PCUICWeakeningTyp.weakening_cumulSpec0 (wfΣ := wfΣ) wR wc c). cbn [lift] in c1.
    pose proof (c2 := PCUICWeakeningTyp.weakening_cumulSpec0 (wfΣ := wfΣ) wR wc cb).
    exact (cvb_def _ _ _ _ _ _ _ _ _ _ _ s IH c1 c2).
Qed.

(** The core transport (generalizing [VGClosHolds.subslet_csub] and [vtys_app_ass] to let slots):
    witnesses [rs] of arguments [ts] typed against [Δ], [Δ] pointwise convertible to the instance at
    [s'] of [Δ0], extend the environment's typing at [s] over [Ξ] to [rs ++ s] over [Ξ ,,, Δ0]. *)
Lemma cvb_vtys {Γ env s s' Ξ Δ0 Δ rfs rs ts} :
  vtysQ Γ env s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ -> wf_local Σ (Γ ,,, Ξ ,,, Δ0) ->
  cvb Γ Δ (subst_context s' 0 Δ0) ->
  All2 (fun v r => ∑ A, vtyQ Γ v r A) rfs rs -> All2 (fun r t => ∑ B, cumulSpec0 typing Σ Γ Conv r t B) rs ts ->
  subslet Σ Γ ts Δ ->
  vtysQ Γ (rfs ++ env) (rs ++ s) (Ξ ,,, Δ0) × ValueTypedSubst.csub (Σ := Σ) Γ (rs ++ s) (ts ++ s') (Ξ ,,, Δ0).
Proof.
  pose proof HS as (wfΣ & hInj & _).
  intros hs hcs. induction Δ0 as [|[na [bd|] A sA] Δ0 IH] in Δ, rfs, rs, ts |- *; intros wf hcv hvr hrt hsl.
  - cbn in hcv. inversion hcv; subst. inversion hsl; subst. inversion hrt; subst. inversion hvr; subst.
    split; [exact hs|exact hcs].
  - rewrite subst_context_snoc in hcv. cbn [subst_decl map_decl decl_body decl_type option_map] in hcv.
    inversion hcv as [| |Δ1 ? ? ? ? ? b ? T ? s0 hcv' cT cb]; subst.
    inversion hsl as [| |? ts' ? ? ? ? hsl' ht]; subst.
    inversion hrt as [|r ? rs' ? (B & c) hrt']; subst.
    inversion hvr as [|v ? rfs' ? (Av & hv) hvr']; subst.
    pose proof (wf' := fst (All_local_env_tip wf)).
    destruct (IH _ _ _ _ wf' hcv' hvr' hrt' hsl') as [hsr hcs'].
    pose proof (l1 := subslet_length hsl'). rewrite (cvb_length hcv'), subst_context_length in l1.
    pose proof (l2 := fst (ValueTypedSubst.csub_length hcs')). rewrite app_context_length in l2.
    pose proof (l3 := snd (ValueTypedSubst.csub_length hcs)).
    assert (Ers : #|rs'| = #|Δ0|) by (rewrite length_app in l2; pose proof (fst (ValueTypedSubst.csub_length hcs)); lia).
    pose proof (hj := ValueTypedSubst.wf_local_vdef_inv (Γ := Γ ,,, Ξ ,,, Δ0) wf).
    pose proof (hA := unlift_TypUniv hj). pose proof (hb := unlift_TermTyp hj). cbn in hA, hb.
    rewrite <- app_context_assoc in hA, hb.
    pose proof (cA := ValueTypedSubst.csub_conv wfΣ hInj hcs' A (tSort sA) hA). cbn [subst] in cA.
    pose proof (cbd := ValueTypedSubst.csub_conv wfΣ hInj hcs' bd A hb).
    assert (Et : forall x, subst0 ts' (subst s' (#|Δ0| + 0) x) = subst0 (ts' ++ s') x)
      by (intros x; rewrite subst_app_simpl, l1, Nat.add_0_r; reflexivity).
    pose proof (wc := PCUICWeakeningTyp.cumulSpec0_wf_local cT).
    pose proof (cT1 := PCUICSubstitution.substitution_cumulSpec0_0 (wfΣ := wfΣ) hsl' wc cT). cbn [subst] in cT1.
    pose proof (cb1 := PCUICSubstitution.substitution_cumulSpec0_0 (wfΣ := wfΣ) hsl' wc cb).
    rewrite Et in cT1, cb1.
    (* the argument [t = subst0 ts' b] typed at the code instance *)
    pose proof (ht1 := type_Cumul Σ Γ _ _ _ s0 ht (ValueTypedSubst.conv_r wfΣ cT1) cT1).
    pose proof (cb2 := ValueTypedSubst.conv_at wfΣ cb1 ht1).
    pose proof (c' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c) ht1).
    pose proof (hr := type_Cumul Σ Γ r _ _ sA (ValueTypedSubst.conv_r wfΣ c') (ValueTypedSubst.conv_l wfΣ cA)
      (ValueTypedSubst.conv_sym cA)).
    pose proof (c'' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c') hr).
    pose proof (cb3 := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym cb2) (ValueTypedSubst.conv_r wfΣ cbd)).
    pose proof (cbody := ValueTypedSubst.conv_trans wfΣ cbd (ValueTypedSubst.conv_trans wfΣ cb3 (ValueTypedSubst.conv_sym c''))).
    cbn [app app_context] in *. split.
    + eapply ValueTyped.vtys_def; [exact hsr| |exact cbody].
      exact (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv hr).
    + exact (ValueTypedSubst.csub_def _ _ _ _ _ _ _ _ _ _ hcs' cbody c'').
  - rewrite subst_context_snoc in hcv. cbn [subst_decl map_decl decl_body decl_type option_map] in hcv.
    inversion hcv as [|Δ1 ? ? ? ? ? T ? s0 hcv' cT|]; subst.
    inversion hsl as [|? ts' ? ? t ? hsl' ht|]; subst.
    inversion hrt as [|r ? rs' ? (B & c) hrt']; subst.
    inversion hvr as [|v ? rfs' ? (Av & hv) hvr']; subst.
    pose proof (wf' := fst (All_local_env_tip wf)).
    destruct (IH _ _ _ _ wf' hcv' hvr' hrt' hsl') as [hsr hcs'].
    pose proof (l1 := subslet_length hsl'). rewrite (cvb_length hcv'), subst_context_length in l1.
    pose proof (hA := unlift_TypUniv (ValueTypedSubst.wf_local_vass_inv (Γ := Γ ,,, Ξ ,,, Δ0) wf)).
    rewrite <- app_context_assoc in hA.
    pose proof (cA := ValueTypedSubst.csub_conv wfΣ hInj hcs' A (tSort sA) hA). cbn [subst] in cA.
    assert (Et : forall x, subst0 ts' (subst s' (#|Δ0| + 0) x) = subst0 (ts' ++ s') x)
      by (intros x; rewrite subst_app_simpl, l1, Nat.add_0_r; reflexivity).
    pose proof (wc := PCUICWeakeningTyp.cumulSpec0_wf_local cT).
    pose proof (cT1 := PCUICSubstitution.substitution_cumulSpec0_0 (wfΣ := wfΣ) hsl' wc cT). cbn [subst] in cT1.
    rewrite Et in cT1.
    pose proof (ht1 := type_Cumul Σ Γ _ _ _ s0 ht (ValueTypedSubst.conv_r wfΣ cT1) cT1).
    pose proof (c' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c) ht1).
    pose proof (hr := type_Cumul Σ Γ r _ _ sA (ValueTypedSubst.conv_r wfΣ c') (ValueTypedSubst.conv_l wfΣ cA)
      (ValueTypedSubst.conv_sym cA)).
    pose proof (c'' := ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym c') hr).
    cbn [app app_context] in *. split.
    + eapply ValueTyped.vtys_ass; [exact hsr|].
      exact (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv hr).
    + exact (ValueTypedSubst.csub_ass _ _ _ _ _ _ _ _ _ hcs' c'').
Qed.

Lemma fix_context_snoc (l : mfixpoint) d :
  fix_context (l ++ [d]) = fix_context l ,, vass (dname d) (dsort d) (lift0 #|l| (dtype d)).
Proof. unfold fix_context. rewrite mapi_app, List.rev_app_distr. cbn. rewrite Nat.add_0_r. reflexivity. Qed.

Lemma subst_fix_context0 s g (l : mfixpoint) :
  fix_context (map (map_def (subst0 s) g) l) = subst_context s 0 (fix_context l).
Proof.
  induction l as [|d l IH] using rev_ind; [reflexivity|].
  rewrite map_app. cbn [map]. rewrite !fix_context_snoc, IH, subst_context_snoc0, fix_context_length, length_map. cbn.
  unfold subst_decl, map_decl, vass. cbn. f_equal. f_equal.
  exact (commut_lift_subst_rec _ _ _ _ _ (le_n 0)).
Qed.

Lemma app_fix_context_gen_cons (Γ0 : context) k d ds : Γ0 ,,, fix_context_gen k (d :: ds) =
  (Γ0 ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype))) ,,, fix_context_gen (S k) ds.
Proof. unfold app_context, fix_context_gen. cbn. rewrite <- app_assoc. reflexivity. Qed.

(** The binders of two fixpoint blocks with pointwise convertible types (as
    [PCUICAlphaAdmissible.alpha_fix_context_cc_gen], one definition at a time from the outermost). *)
Lemma cvb_fix_gen Γ : forall (mfix mfix' : mfixpoint) Θ Θ', cvb Γ Θ Θ' ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  All2 (fun d d' => ∑ s0, cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort s0)) mfix mfix' ->
  cvb Γ (Θ ,,, fix_context_gen #|Θ| mfix) (Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  pose proof HS as (wfΣ & _ & _).
  induction mfix as [|d ds IH]; intros mfix' Θ Θ' hc hwL hall; inversion hall as [|? d' ? l' [s0 cty] hall']; subst.
  - exact hc.
  - rewrite app_fix_context_gen_cons in hwL. rewrite !app_fix_context_gen_cons.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hclΓ := PCUICClosedTyp.wf_local_closed_context (wfΣ := wfΣ) (wf_local_app_l _ _ _ hwΓΘ)).
    pose proof (cty' := PCUICWeakeningTyp.weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Θ) hwΓΘ hclΓ cty).
    cbn [lift] in cty'.
    exact (IH l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass d'.(dname) d'.(dsort) (lift0 #|Θ| d'.(dtype))) (cvb_ass _ _ _ _ _ _ _ _ _ s0 hc cty') hwL hall').
Qed.

Lemma cvb_fix Γ (m m' : mfixpoint) : wf_local Σ (Γ ,,, fix_context m) ->
  All2 (fun d d' => ∑ s0, cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort s0)) m m' ->
  cvb Γ (fix_context m) (fix_context m').
Proof.
  intros hw hall. pose proof (h := cvb_fix_gen Γ m m' [] [] (cvb_nil _) hw hall).
  rewrite !app_context_nil_l in h. exact h.
Qed.

(** Context conversion over a common prefix gives pointwise binder conversion. *)
Lemma cvb_of_conv_ctx {Γ Δ Δ'} :
  PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ ,,, Δ) (Γ ,,, Δ') -> cvb Γ Δ Δ'.
Proof.
  intros h.
  pose proof (hl := All2_fold_length h). unfold app_context in hl. rewrite !length_app in hl.
  apply All2_fold_app_inv in h; [|lia]. destruct h as [_ h]. clear hl.
  induction h as [|Δ Δ' d d' h ih hd]; [constructor|].
  inversion hd; subst; cbn in *.
  - econstructor; [exact ih|exact (fst eqt)].
  - econstructor; [exact ih|exact (fst eqt)|exact (fst eqb)].
Qed.

(** The case data shared by the two congruences below: the parameter substitutions of two
    cases on the same inductive at the same instance, with pointwise convertible arguments. *)
Lemma case_pars_subslet {Γ ci p c brs B p' c' brs' B' md id} :
  typing Σ Γ (tCase ci p c brs) B -> typing Σ Γ (tCase ci p' c' brs') B' -> puinst p = puinst p' ->
  All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A)
    (pparams p ++ pindices p) (pparams p' ++ pindices p') ->
  declared_inductive Σ ci md id ->
  ∑ sp sp', (context_assumptions (ind_params md) = #|pparams p|) ×
    (context_assumptions (ind_params md) = #|pparams p'|) ×
    consistent_instance_ext Σ (ind_universes md) (puinst p) ×
    consistent_instance_ext Σ (ind_universes md) (puinst p') ×
    PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) (puinst p) (puinst p') ×
    PCUICContextSubst.context_subst (ind_params md)@[puinst p] (pparams p) sp ×
    PCUICContextSubst.context_subst (ind_params md)@[puinst p'] (pparams p') sp' ×
    PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ sp sp' (ind_params md)@[puinst p] (ind_params md)@[puinst p'] ×
    All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A) (pparams p) (pparams p').
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros h h' Eu hall hd.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h)
    as (ps & md1 & id1 & hd1 & _ & _ & hsc & _).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h')
    as (ps' & md2 & id2 & hd2 & _ & _ & hsc' & _).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (wfΣ := wfΣ) hd1)) as [-> ->].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (wfΣ := wfΣ) hd2)) as [-> ->].
  pose proof hsc as [_ wf_pred cons _ _ _ _ ind_inst _ _ indices_eq _].
  pose proof hsc' as [_ wf_pred' cons' _ _ _ _ _ _ _ _ _].
  pose proof (wfΓ := typing_wf_local h).
  assert (Enp : forall q, wf_predicate md id q -> context_assumptions (ind_params md) = #|pparams q|).
  { intros q wq. pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wfΣ) hd) as [oi _].
    rewrite (onNpars oi). symmetry. exact (proj1 wq). }
  assert (cmp : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) (puinst p) (puinst p'))
    by (rewrite <- Eu; reflexivity).
  assert (hrc : All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ)
    (pparams p ++ pindices p) (pparams p' ++ pindices p')).
  { refine (All2_impl hall _). intros a a' (A & _ & cv) A' hA'. exact (ValueTypedSubst.conv_at wfΣ cv hA'). }
  pose proof (hcum := @PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_typed_of_All2 _ _ _ _ _ _
    wfΣ _ _ _ _ ind_inst hrc).
  destruct (@PCUICAlphaCase.alpha_case_params_conv_subslet _ _ _ _ _ _ wfΣ Γ ci md id (puinst p) (puinst p')
    (pparams p) (pparams p') (pindices p) (pindices p') wfΓ hd cons cons' cmp (Enp _ wf_pred) (Enp _ wf_pred') hcum)
    as (sp & sp' & hsp & hsp' & hsub).
  exists sp, sp'. refine (Enp _ wf_pred, (Enp _ wf_pred', (cons, (cons', (cmp, (hsp, (hsp', (hsub, _)))))))).
  assert (El : #|pparams p| = #|pparams p'|) by (rewrite <- (Enp _ wf_pred), <- (Enp _ wf_pred'); reflexivity).
  exact (fst (@All2_app_inv _ _ _ _ _ _ _ El hall)).
Qed.

(** The predicate contexts of two such cases are pointwise convertible
    ([PCUICAlphaCase.alpha_predicate_ctx_cc_names]). *)
Lemma case_pred_cvb {Γ ci p c brs B p' c' brs' B' md id} :
  typing Σ Γ (tCase ci p c brs) B -> typing Σ Γ (tCase ci p' c' brs') B' -> puinst p = puinst p' ->
  All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A)
    (pparams p ++ pindices p) (pparams p' ++ pindices p') ->
  declared_inductive Σ ci md id ->
  cvb Γ (case_predicate_context ci md id p) (inst_case_predicate_context p').
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros h h' Eu hall hd.
  destruct (case_pars_subslet h h' Eu hall hd) as (sp & sp' & e1 & e2 & cons & cons' & cmp & hsp & hsp' & hsub & hpars).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h)
    as (ps & md1 & id1 & hd1 & hp & _ & hsc & _).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h')
    as (ps' & md2 & id2 & hd2 & hp' & _ & hsc' & _).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (wfΣ := wfΣ) hd1)) as [-> ->].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (wfΣ := wfΣ) hd2)) as [-> ->].
  pose proof hsc as [_ _ _ _ conv_pctx _ _ _ _ _ _ _].
  pose proof hsc' as [_ _ _ _ conv_pctx' _ _ _ _ _ _ _].
  pose proof (w := typing_wf_local hp). pose proof (w' := typing_wf_local hp').
  rewrite (PCUICRenameTyp.case_predicate_context_eq conv_pctx) in w |- *.
  rewrite (PCUICRenameTyp.case_predicate_context_eq conv_pctx') in w'.
  apply cvb_of_conv_ctx.
  exact (@PCUICAlphaCase.alpha_predicate_ctx_cc_names _ _ _ _ _ _ wfΣ Γ ci md id (puinst p) (puinst p')
    (pparams p) (pparams p') sp sp' (pcontext p) (pcontext p') (typing_wf_local h) hd cons cons' cmp e1 e2
    hsp hsp' hsub hpars conv_pctx conv_pctx' w w').
Qed.

(** The branch contexts of two such cases are pointwise convertible
    ([PCUICAlphaCase.alpha_branch_ctx_cc_names]). *)
Lemma case_br_cvb {Γ ci p c brs B p' c' brs' B' md id i cd br br'} :
  typing Σ Γ (tCase ci p c brs) B -> typing Σ Γ (tCase ci p' c' brs') B' -> puinst p = puinst p' ->
  All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A)
    (pparams p ++ pindices p) (pparams p' ++ pindices p') ->
  declared_constructor Σ (ci.(ci_ind), i) md id cd -> nth_error brs i = Some br -> nth_error brs' i = Some br' ->
  cvb Γ (case_branch_context ci md p (forget_types (bcontext br)) cd) (inst_case_branch_context p' br').
Proof.
  pose proof HS as (wfΣ & _ & _).
  intros h h' Eu hall hd Ebr Ebr'.
  destruct (case_pars_subslet h h' Eu hall (proj1 hd)) as (sp & sp' & e1 & e2 & cons & cons' & cmp & hsp & hsp' & hsub & _).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h)
    as (ps & md1 & id1 & hd1 & _ & _ & _ & [_ hbt]).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h')
    as (ps' & md2 & id2 & hd2 & _ & _ & _ & [_ hbt']).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 hd))
    (declared_inductive_to_gen (wfΣ := wfΣ) hd1)) as [-> ->].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 hd))
    (declared_inductive_to_gen (wfΣ := wfΣ) hd2)) as [-> ->].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hbt Ebr) as [cd1 [hcd1 [alpha [_ [hbody _]]]]].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hbt' Ebr') as [cd2 [hcd2 [alpha' [_ [hbody' _]]]]].
  pose proof (Ecd := proj2 hd). cbn in hcd1, hcd2, Ecd. rewrite Ecd in hcd1, hcd2. injection hcd1 as <-. injection hcd2 as <-.
  rewrite PCUICCases.case_branch_type_fst in hbody, hbody'.
  pose proof (w := typing_wf_local hbody). pose proof (w' := typing_wf_local hbody').
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha) in w |- *.
  rewrite (PCUICRenameTyp.case_branch_context_eq alpha') in w'.
  apply cvb_of_conv_ctx.
  exact (@PCUICAlphaCase.alpha_branch_ctx_cc_names _ _ _ _ _ _ wfΣ Γ ci i md id cd (puinst p) (puinst p')
    (pparams p) (pparams p') sp sp' (bcontext br) (bcontext br') (typing_wf_local h) hd cons cons' cmp e1 e2
    hsp hsp' hsub alpha alpha' w w').
Qed.

(** Typed code instances of a list of codes are pointwise convertible to targets with the same canons. *)
Lemma codes_conv {Γ rho es s Ξ} : vctx_ok declarations Q Γ -> vtysQ Γ rho s Ξ -> ILLazyDecode.tdecs rho es ->
  forall pars ts0 l, All2 (fun c t => code_atQ Γ #|Ξ| c t) pars ts0 -> All (fun t => ∑ T, typing Σ (Γ ,,, Ξ) t T) ts0 ->
  map (ILDecode.dsubst es 0) pars = map (fun a => canonQ Γ a) l -> All (fun a => ∑ A, typing Σ Γ a A) l ->
  Forall (fun a => LV Γ a) l ->
  ∥ All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A) l (map (subst0 s) ts0) ∥.
Proof.
  intros Hc0 hs Hes pars ts0 l hc. induction hc as [|c0 t0 pars ts0 hc0 hc IH] in l |- *;
    intros hts El hl HL; destruct l as [|a l]; try discriminate El; [constructor; constructor|].
  cbn [map] in El |- *. injection El as Ea El.
  inversion hts as [|? ? (T & ht) hts']; subst. inversion hl as [|? ? (A & ha) hl']; subst.
  inversion HL as [|? ? HLa HL']; subst.
  destruct (code_conv Hc0 hs hc0 ht Hes Ea ha HLa) as [cv].
  destruct (IH l hts' El hl' HL') as [IH'].
  constructor. constructor; [exists A; split; [exact ha|exact cv]|exact IH'].
Qed.

(** The coupling of a λ-nest closure to its binders [Δ] (the premises of [VGClosHolds.CL_gen]):
    [rho] typed at [s] over [Ξ], the body's code typed under [Ξ ,,, Δ0], and the binders of
    [Δ] pointwise convertible to those of the instance of [Δ0] at an [s'] convertible to [s]. *)
Local Abbreviation cpl Γ rho c Δ := (∥ ∑ Ξ Δ0 s s' t0 A0, vtysQ Γ rho s Ξ ×
  ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ × code_atQ Γ (#|Δ0| + #|Ξ|) c t0 × typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ×
  cvb Γ Δ (subst_context s' 0 Δ0) ∥).

(** The actual arguments ([CL_gen]'s clause 2): the environment [rev vs ++ rho] typed. *)
Lemma cpl_args Γ rho c Δ vs ts : cpl Γ rho c Δ -> Forall2 (gw Γ) vs ts -> subslet Σ Γ (List.rev ts) Δ ->
  ttri Γ (List.rev vs ++ rho) c.
Proof.
  intros [(Ξ & Δ0 & s & s' & t0 & A0 & hs & hcs & hcode & ht0 & EΔ)] Hvs hsl.
  destruct (gw_wits Γ vs ts Hvs) as [(rs & hvr & hrt)].
  destruct (cvb_vtys hs hcs (typing_wf_local ht0) EΔ (All2_rev _ _ _ _ _ hvr) (All2_rev _ _ _ _ _ hrt) hsl) as [hs2 _].
  constructor. exists (List.rev rs ++ s), (Ξ ,,, Δ0), t0, A0. split; [exact hs2|split].
  - rewrite app_context_length. exact hcode.
  - rewrite app_context_assoc. exact ht0.
Qed.

(** Weakening the coupling ([CL_gen]'s clause 1, the lifts). *)
Lemma cpl_lift Γ R rho c Δ : vctx_ok declarations Q Γ -> wf_local Σ (Γ ,,, R) -> cpl Γ rho c Δ ->
  cpl (Γ ,,, R) rho c (lift_context #|R| 0 Δ).
Proof.
  intros Hc wR [(Ξ & Δ0 & s & s' & t0 & A0 & hs & hcs & hcode & ht0 & EΔ)].
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & Er & _). pose proof (vctx_len Hc) as Hle.
  pose proof (l1 := ValueTypedSubst.csub_length hcs).
  assert (HE' : LazyFrontEnv.env_ok (vp_decls Q)) by (rewrite Ed; exact (VGClosHolds.HE HS)).
  assert (ht0' : typing Σ (Γ ,,, (Ξ ,,, Δ0)) t0 A0) by (rewrite app_context_assoc; exact ht0).
  destruct (ValueTypedWeaken.vtys_lift wfΣ HE' #|vp_ctx Q|
    (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
    (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Γ R Hle wR hs) as [hs1 _].
  pose proof (hc1 := VGClosHolds.csub_lift wfΣ wR hcs).
  pose proof (ht1 := PCUICWeakeningTyp.weakening_typing (wfΣ := wfΣ) wR ht0').
  rewrite lift_context_app, Nat.add_0_r, <- app_context_assoc in ht1.
  pose proof (hcode1 := ValueTypedWeaken.code_lift (Ξ := R) HE' #|vp_ctx Q|
    (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
    (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Hle hcode).
  pose proof (EΔ1 := cvb_lift wR EΔ).
  rewrite distr_lift_subst_context, (snd l1), Nat.add_0_r in EΔ1.
  constructor. eexists (lift_context #|R| 0 Ξ), (lift_context #|R| #|Ξ| Δ0), _, _, _, _.
  split; [exact hs1|]. split; [exact hc1|]. split; [rewrite !lift_context_length; exact hcode1|].
  split; [rewrite app_context_length, !app_context_assoc in ht1; exact ht1|].
  exact EΔ1.
Qed.

(** The fresh variables ([CL_gen]'s clause 1): the environment [rev (vfresh_args) ++ rho] typed at [Γ ,,, Δ]. *)
Lemma cpl_fresh Γ rho c Δ : vctx_ok declarations Q Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> cpl Γ rho c Δ ->
  ttri (Γ ,,, Δ) (List.rev (VGInject.vfresh_args Q #|Γ| Δ) ++ rho) c.
Proof.
  intros Hc HΔ wΔ Hcp. pose proof HS as (wfΣ & hInj & _).
  destruct (cpl_lift Γ Δ rho c Δ Hc wΔ Hcp) as [(Ξ & Δ0 & s & s' & t0 & A0 & hs & hcs & hcode & ht0 & EΔ)].
  pose proof (self := PCUICConstructorObserver.observer_subslet_self (wfΣ := wfΣ)
    (VGClosHolds.assumptions_assumption_context _ HΔ) wΔ).
  destruct (cvb_vtys hs hcs (typing_wf_local ht0) EΔ (VGClosHolds.vfresh_vty_all Q Γ Δ Hc wΔ)
    (VGClosHolds.subslet_all2_refl self) self) as [hs2 _].
  constructor. eexists _, (Ξ ,,, Δ0), t0, A0. split; [exact hs2|split].
  - rewrite app_context_length. exact hcode.
  - rewrite app_context_assoc. exact ht0.
Qed.

(** The code and the leaves of a lifted body (LAZY_URP_NOFUEL §2.11.3; [H_wit_lift_ok] at binder depth [k]). *)
Lemma code_lift Γ R k b : vctx_ok declarations Q Γ ->
  tsQ (Γ ,,, R) k (trans (lift #|R| k b)) = tsQ Γ k (trans b).
Proof.
  intros Hc. pose proof (VGClosHolds.HE HS) as HE. pose proof (vctx_len Hc) as Hle.
  assert (Ek : (#|Γ ,,, R| - #|vp_ctx Q| = #|R| + (#|Γ| - #|vp_ctx Q|))%nat) by (rewrite app_context_length; lia).
  unfold vtbd. rewrite Ek, OriginSyntactic.tred_trans_lift.
  pose proof (ValueDepth.lift_all_plus _ _ k _ _ _ _
    (ValueDepth.tb_at_shift (LazyFront.lp_tb (vp_P Q)) (LazyFront.lp_ngi (vp_P Q)) (#|Γ| - #|vp_ctx Q|) #|R|)) as Hl.
  rewrite !Nat.add_0_r in Hl.
  exact (ValueDepth.tr_lift2 declarations HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) lvl _ #|R| k k k Hl).
Qed.

Lemma leaves_lift Γ R k b : vctx_ok declarations Q Γ ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations k (trans b)) ->
  Forall (vL Q #|Γ ,,, R|) (LazyFront.leaves_at lvl declarations k (trans (lift #|R| k b))).
Proof.
  intros Hc HL. pose proof (VGClosHolds.HE HS) as HE. pose proof (vctx_len Hc) as Hle.
  assert (Ek : (#|Γ ,,, R| - #|vp_ctx Q| = #|R| + (#|Γ| - #|vp_ctx Q|))%nat) by (rewrite app_context_length; lia).
  unfold vL in *. rewrite Ek, OriginSyntactic.tred_trans_lift, (ValueDepth.lv_lift_sh declarations HE _ _ k).
  apply LazyReflect.Forall_map_intro. apply Forall_forall. intros l Hl. apply ValueDepth.L_at_shift.
  exact (proj1 (Forall_forall _ _) HL l Hl).
Qed.

Definition fcQ (Γ : context) (k : nat) := VGClosHolds.fcodes (LazyFront.lp_ngi (vp_P Q)) (#|Γ| - #|vp_ctx Q|) k.

Lemma dsubst_split as_ es k body : forallb (IL.iclosed 0) es = true -> #|as_| = k ->
  ILDecode.dsubst (as_ ++ es) 0 body = IL.isubst as_ 0 (ILDecode.dsubst es k body).
Proof.
  intros Hes Ek. unfold ILDecode.dsubst. rewrite <- IL.isubst_compose by exact Hes. rewrite Nat.add_0_r, Ek. reflexivity.
Qed.

Lemma subst_code Γ' rs b' : vctx_ok declarations Q Γ' -> forallb (fun x => IL.iclosed 0 (canonQ Γ' x)) rs = true ->
  canonQ Γ' (subst0 rs b') = IL.isubst (map (fun x => canonQ Γ' x) rs) 0 (tsQ Γ' #|rs| (trans b')).
Proof.
  intros Hc Hcls. pose proof Hc as (Ed & _).
  rewrite <- (VGInject.icode_subst Q Γ' rs b' Ed Hcls). unfold VGInject.icode. rewrite Ed.
  unfold ILDecode.dsubst. rewrite LazyReflect.strip_tr. reflexivity.
Qed.

Lemma fresh_canon Γ Δ b : vctx_ok declarations Q Γ ->
  canonQ (Γ ,,, Δ) b = IL.isubst (fcQ Γ #|Δ|) 0 (tsQ Γ #|Δ| (trans b)).
Proof.
  intros Hc. rewrite <- (VGClosHolds.fresh_code HS Q Γ Δ [] (tsQ Γ #|Δ| (trans b)) b Hc eq_refl).
  - unfold ILDecode.dsubst. rewrite app_nil_r, LazyReflect.strip_tr. reflexivity.
  - unfold ILDecode.dsubst. rewrite IL.isubst_nil, LazyReflect.strip_tr. reflexivity.
Qed.

Lemma fcodes_length Γ k : #|fcQ Γ k| = k.
Proof. unfold fcQ, VGClosHolds.fcodes. rewrite List.length_rev, length_map, length_seq. reflexivity. Qed.

(** The application conjunct at ONE context [Γ'] (the core lemma's substitution reading); the body's
    code a reduct of the target's at depth [#|Δ'|]. *)
Lemma clos_app_g Γ' Δ' t rho es b' :
  vctx_ok declarations Q Γ' -> vtwf Q (Tclos t rho) -> good (kΓ Γ') (Tclos t rho) -> ILLazyDecode.tdecs rho es ->
  tnest_arity t = #|Δ'| -> #|Δ'| <> 0 -> cpl Γ' rho (tnest_body t) Δ' ->
  IRq (tsQ Γ' #|Δ'| (trans b')) (ILDecode.dsubst es #|Δ'| (tnest_body t)) ->
  Forall (vL Q #|Γ'|) (LazyFront.leaves_at lvl declarations #|Δ'| (trans b')) ->
  forall vs ts, Forall2 (fun v t => gw Γ' v t) vs ts -> subslet Σ Γ' (List.rev ts) Δ' ->
  (exists C, ∥ typing Σ Γ' (subst0 (List.rev ts) b') C ∥) ->
  Dom (Capply P (Tclos t rho) vs) /\
  forall w, G (Capply P (Tclos t rho) vs) (Some w) -> exists r, gw Γ' w r /\ ValueTypedChain.rredc (Σ := Σ) Γ' (subst0 (List.rev ts) b') r.
Proof.
  intros Hc Hw Hg Hes Ha Hk Hcp Ecode HL vs ts Hvs hs [C [hC]]. pose proof Hc as (Ed & Er & _).
  destruct (gw_split Γ' vs ts Hvs) as (Hws & Hgs & Hds & HLs & Hcls).
  pose proof (Forall2_length Hvs) as Elv. pose proof (subslet_length hs) as Elt. rewrite List.length_rev in Elt.
  set (rs := List.rev ts) in *.
  assert (Has : ILLazyDecode.tdecs (List.rev vs) (map (fun x => canonQ Γ' x) rs)).
  { unfold rs. rewrite map_rev. exact (ILLazyDecode.tdecs_rev _ _ Hds). }
  assert (Hcls' : forallb (fun x => IL.iclosed 0 (canonQ Γ' x)) rs = true) by (unfold rs; rewrite forallb_rev; exact Hcls).
  assert (Elr : #|rs| = #|Δ'|) by (unfold rs; rewrite List.length_rev; lia).
  assert (Ecan : IRq (canonQ Γ' (subst0 rs b')) (ILDecode.dsubst (map (fun x => canonQ Γ' x) rs ++ es) 0 (tnest_body t))).
  { rewrite (subst_code Γ' rs b' Hc Hcls'), (dsubst_split _ es #|Δ'| _ (ILLazyDecode.tdecs_closed _ _ Hes))
      by (rewrite length_map; exact Elr).
    rewrite Elr. apply ired_nb_isubst_t; [exact (glob_closed Γ' Hc)|exact Ecode]. }
  assert (HLS : LV Γ' (subst0 rs b')).
  { rewrite OriginSyntactic.tred_trans_subst.
    apply (LazyReflect.lv_subst lvl declarations _ (trans b') (map trans rs) 0 0).
    - apply Forall_map. unfold rs. apply Forall_rev. exact HLs.
    - rewrite length_map, Nat.add_0_r. cbn [Nat.add]. rewrite Elr. exact HL. }
  exact (ap_nest_g Γ' t rho vs _ es _ C Hc Hw Hg Hws Hgs Has Hes ltac:(lia)
    ltac:(intros E; subst vs; cbn in Elv; lia) (cpl_args Γ' rho _ Δ' vs ts Hcp Hvs hs) Ecan hC HLS).
Qed.

(** [clos_wit] (Kripke, the Iface's at [gwit]) of a well-formed [good] λ-nest of arity [#|Δ| <> 0] whose body decodes to a
    reduct of the body [b]'s code at depth [#|Δ|] (the view's closures: [CL_vclos], [CL_case_pred],
    [CL_prod_cod] shapes, and the cofixpoint bodies read back). *)
Lemma clos_g Γ Δ t rho es b :
  vctx_ok declarations Q Γ -> vtwf Q (Tclos t rho) -> good (kΓ Γ) (Tclos t rho) -> ILLazyDecode.tdecs rho es ->
  tnest_arity t = #|Δ| -> #|Δ| <> 0 -> cpl Γ rho (tnest_body t) Δ ->
  IRq (tsQ Γ #|Δ| (trans b)) (ILDecode.dsubst es #|Δ| (tnest_body t)) ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  gcw Γ Δ (Tclos t rho) b.
Proof.
  intros Hc Hw Hg Hes Ha Hk Hcp Ecode HL. split.
  - intros R HR wR vs ts hw sl hty. revert vs ts hw sl hty.
    pose proof (VGClosHolds.vctx_ok_app (declarations := declarations) Q Γ R Hc HR) as Hc'.
    pose proof (lift_context_length #|R| 0 Δ) as El.
    apply (clos_app_g (Γ ,,, R) (lift_context #|R| 0 Δ) t rho es (lift #|R| #|Δ| b) Hc' Hw
      (ValueTreeGood.good_k_mono Q (kΓ Γ) (kΓ (Γ ,,, R)) _ ltac:(rewrite app_context_length; lia) Hg) Hes);
      try rewrite El; [exact Ha|exact Hk|exact (cpl_lift Γ R rho _ Δ Hc wR Hcp)| |].
    + rewrite (code_lift Γ R #|Δ| b Hc). exact Ecode.
    + exact (leaves_lift Γ R #|Δ| b Hc HL).
  - intros HΔ wΔ [B [hb]]. pose proof Hc as (Ed & Er & _).
    pose proof (VGClosHolds.vctx_ok_app (declarations := declarations) Q Γ Δ Hc HΔ) as Hc'.
    assert (Hfr : Forall (good (kΓ (Γ ,,, Δ))) (VGInject.vfresh_args Q #|Γ| Δ)).
    { unfold VGInject.vfresh_args. apply Forall_map, Forall_forall. intros i _. apply ValueTreeGood.good_fresh. }
    apply (ap_nest_g (Γ ,,, Δ) t rho _ _ es b B Hc' Hw
      (ValueTreeGood.good_k_mono Q (kΓ Γ) (kΓ (Γ ,,, Δ)) _ ltac:(rewrite app_context_length; lia) Hg)
      (VGClosHolds.fresh_twfnb Q Γ Δ Hc) Hfr
      (VGClosHolds.fresh_tdecs (declarations := declarations) Q Γ Δ Hc) Hes
      ltac:(rewrite VGClosHolds.vfresh_args_length; exact Ha)
      ltac:(intros E; apply Hk; rewrite <- (VGClosHolds.vfresh_args_length Q #|Γ| Δ), E; reflexivity)
      (cpl_fresh Γ rho _ Δ Hc HΔ wΔ Hcp)).
    + rewrite (fresh_canon Γ Δ b Hc), (dsubst_split _ es #|Δ| _ (ILLazyDecode.tdecs_closed _ _ Hes) (fcodes_length Γ #|Δ|)).
      apply ired_nb_isubst_t; [exact (glob_closed Γ Hc)|exact Ecode].
    + exact hb.
    + exact (VGClosHolds.fresh_leaves HS Q Γ Δ b Hc HL).
Qed.

(** No binder: a witnessed value applied to nothing is itself. *)
Lemma apply_nil_graph v o : G (Capply P v []) o -> o = ValueCall.pdef v.
Proof.
  intros Hgr. unfold PartialLazy.graph in Hgr.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Capply P v [])
    (PartialLazy.orec_bind (ILLazyTree.ev_body F0 mr (ValueCall.Eapply (vp_G Q) v []))
      (fun w => PartialLazy.o_ret (ValueCall.pdef w))) o) in Hgr.
  apply PartialLazy.orec_graph_returns in Hgr. cbn in Hgr. apply PartialLazy.orec_returns_ret_inv in Hgr. symmetry; exact Hgr.
Qed.

Lemma apply_nil_dom v : Dom (Capply P v []).
Proof.
  apply ValueTreeOpsDomain.apply_domain. exists v. unfold PartialLazy.graph.
  rewrite ValueTreeOps.ebody_ev. cbn. constructor.
Qed.

Lemma clos0_g Γ x b : gw Γ x b -> gcw Γ [] x b.
Proof.
  intros Hx. pose proof (twf_not_bot_g Γ x b Hx) as Hnb.
  assert (H : forall w, G (Capply P x []) (Some w) -> w = x).
  { intros w Hg. apply apply_nil_graph in Hg. unfold ValueCall.pdef in Hg. rewrite Hnb in Hg. injection Hg as E. exact E. }
  split.
  - intros R HR wR vs ts Hvs hs _. pose proof (subslet_length hs) as El. rewrite List.length_rev in El.
    cbn in El. destruct ts; [|discriminate]. inversion Hvs; subst. split; [apply apply_nil_dom|].
    intros w Hw. rewrite (H w Hw). exists (lift0 #|R| b). cbn [List.rev length]. rewrite subst_empty.
    destruct Hx as [Hr Hg]. split; [|apply ValueTypedChain.rredc_refl]. split.
    + exact (ValueTreeGood.H_wit_lift_ok HS Q Γ R x b Hr HR wR).
    + exact (ValueTreeGood.good_k_mono Q (kΓ Γ) (kΓ (Γ ,,, R)) _ ltac:(rewrite app_context_length; lia) Hg).
  - intros _ _ _. split; [apply apply_nil_dom|]. intros w Hw. rewrite (H w Hw). exists b.
    split; [exact Hx|apply ValueTypedChain.rredc_refl].
Qed.

(** ** 3. The [gwit] reading of the view interface (LAZY_URP_NOFUEL §2.10.2, with the input
    premise of the coordinator's repair (b) of WP-urp-u7v5): the Iface's [rcase_of] … [view_wit]
    at [wit := gwit Q] (the Iface is generic in [wit], urp-u7root), under local names. *)

Local Abbreviation ccw := (ValueTreeDomain.case_code_wit (declarations := declarations) Q).
Local Abbreviation epo := (ValueTreeDomain.endpoint_ok (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation xrcase_of := (ValueTreeDomain.rcase_of (Σ := Σ) (declarations := declarations) Q gw).
Local Abbreviation xframes_of := (ValueTreeDomain.xframes_of (Σ := Σ) (declarations := declarations) Q gw).
Local Abbreviation xrblock_of := (ValueTreeDomain.rblock_of (Σ := Σ) Q gw).
Local Abbreviation xrhead_of := (ValueTreeDomain.rhead_of (Σ := Σ) (declarations := declarations) Q gw).
Local Abbreviation xhead_wit := (ValueTreeDomain.head_wit (Σ := Σ) (declarations := declarations) Q gw).
Local Abbreviation xrview_of := (ValueTreeDomain.rview_of (Σ := Σ) (declarations := declarations) Q gw).
Local Abbreviation xview_wit := (ValueTreeDomain.view_wit (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xxfr_nil := (ValueTreeDomain.xfr_nil (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xxfr_app := (ValueTreeDomain.xfr_app (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xxfr_proj := (ValueTreeDomain.xfr_proj (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xxfr_fix := (ValueTreeDomain.xfr_fix (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xxfr_case := (ValueTreeDomain.xfr_case (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_sort := (ValueTreeDomain.rho_sort (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_prod := (ValueTreeDomain.rho_prod (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_lambda := (ValueTreeDomain.rho_lambda (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_level := (ValueTreeDomain.rho_level (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_const := (ValueTreeDomain.rho_const (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrho_case := (ValueTreeDomain.rho_case (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrvo_head := (ValueTreeDomain.rvo_head (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrvo_ind := (ValueTreeDomain.rvo_ind (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrvo_construct := (ValueTreeDomain.rvo_construct (Σ := Σ) (declarations := declarations) Q gw).
Local Notation xrvo_fix := (ValueTreeDomain.rvo_fix (Σ := Σ) (declarations := declarations) Q gw).

(** The statement of this packet: the Iface's [H_view_spec] at [wit := gwit Q]. *)
Local Abbreviation H_view_g_spec := (ValueTreeDomain.H_view_spec (Σ := Σ) (declarations := declarations) Q gw).

(** ** 4. The exact-witness spine recursion *)

Local Abbreviation gcode := (LazyFront.lp_gcode (vp_P Q)).
Local Abbreviation Gon := (vp_Gon Q).
(** [H2]: [hh2] at a table fuel [Mr] where the thunk table is the link (WP-urp-u7f4: any fuel at
    δ off, a refuel fuel at δ on; [ValueTreeGood.good_iff]). *)
Section Fuel.
Variable Mr : nat.
Hypothesis HMr : Gon = tlink (LazyFront.lp_F (vp_P Q)) mr gr_none hk_none gcode (LazyFront.lp_ng (vp_P Q)) Mr.
Local Abbreviation H2 k v := (ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k Mr) Gon k v).

Lemma good_H2 k v : good k v -> H2 k v.
Proof. intros H. exact (ValueTreeGood.good_at Q Hrf k v H Mr). Qed.
Lemma H2_good k v : H2 k v -> good k v.
Proof. exact (ValueTreeGood.good_of Q Hrf k v Mr HMr). Qed.

Lemma frame_app_x Γ vs spine x acc t : Forall2 (gw Γ) vs (map aa_arg spine) ->
  xframes_of Γ (mkApps x spine) acc t -> xframes_of Γ x (VGView.cons_app vs acc) t.
Proof.
  intros H Hf. destruct vs as [|v vs].
  - destruct spine; [exact Hf|inversion H].
  - apply xxfr_app with (args := spine); assumption.
Qed.

Section Spine.
Variable Γ : context.
Hypotheses (Hc : vctx_ok declarations Q Γ) (wΓ : wf_local Σ Γ).
Local Abbreviation k := (kΓ Γ).
Local Abbreviation tb := (vtbd Q #|Γ|).
Local Abbreviation T := (LazyFront.lp_tb (vp_P Q)).
Local Abbreviation L := (vL Q #|Γ|).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd Q #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd Q #|Γ|) 0).

Lemma FO_Γ : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd (vp_P Q))
  (LazyFront.lp_glob (vp_P Q)) (LazyFront.lp_F (vp_P Q)) (LazyFront.lp_body (vp_P Q)) L.
Proof. exact (proj1 (VGOps.inst_at HS Q Γ Hc wΓ)). Qed.

Lemma img_canon_x {x B'} : typing Σ Γ x B' -> LV Γ x -> img (canonQ Γ x) = trans x.
Proof. pose proof HS as (wfΣ' & hInj & translated). intros h HLx. exact (canon_back wfΣ' translated Γ _ _ _ _ _ _ FO_Γ h HLx). Qed.

Lemma pfrag_x {x B} : typing Σ Γ x B -> LazyFrontOk.pfrag declarations (trans x) = true.
Proof. intros hx. pose proof HS as (wfΣ' & _ & translated). exact (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hx). Qed.

Lemma spine_args_x {x B h spine} : typing Σ Γ x B -> x = mkApps h spine ->
  forall a, In a spine -> ∥ ∑ A, typing Σ Γ a.(aa_arg) A ∥.
Proof.
  intros hx -> a Ha. destruct (In_nth_error _ _ Ha) as [n E]. constructor. exists a.(aa_dom).
  exact (fst (OriginReady.spine_argument_typing hx E)).
Qed.

(** The arguments of a spine node, exact. *)
Lemma args_gw x B h spine args :
  typing Σ Γ x B -> x = mkApps h spine -> Forall (vtwf Q) args -> All (fun v => ∑ t A, vtyQ Γ v t A) args ->
  (forall a, In a args -> H2 k a) ->
  ILLazyDecode.tdecs args (map (fun a => canonQ Γ a.(aa_arg)) spine) ->
  Forall (fun a => LV Γ a.(aa_arg)) spine ->
  Forall2 (gw Γ) args (map aa_arg spine).
Proof.
  intros hx Ex Hw Hv Hg Hd HL. pose proof (spine_args_x hx Ex) as Ht. clear hx Ex.
  revert spine Hd HL Ht. induction args as [|v args IH]; intros spine Hd HL Ht.
  - destruct spine; inversion Hd; constructor.
  - destruct spine as [|a spine]; inversion Hd as [|? ? ? ? Hd1 Hds]; subst.
    apply Forall_cons_iff in Hw as [Hw1 Hws]. apply Forall_cons_iff in HL as [HL1 HLs].
    inversion Hv as [|? ? Hv1 Hvs]; subst.
    constructor.
    + split; [|apply H2_good; exact (Hg v (or_introl eq_refl))].
      split; [exact Hc|]. split; [exact Hw1|]. split; [exact Hd1|]. split; [exact HL1|].
      destruct (Ht a (or_introl eq_refl)) as [hA]. constructor. split; [exact hA|exact Hv1].
    + apply IH; [exact Hws|exact Hvs|intros b Hb; exact (Hg b (or_intror Hb))|exact Hds|exact HLs|].
      intros b Hb. exact (Ht b (or_intror Hb)).
Qed.

(** The PCUIC spine of a canonical code with a non-atom, non-application head. *)
Lemma spine_of x B ta tas : typing Σ Γ x B -> LV Γ x -> IL.mkIApps ta tas = canonQ Γ x ->
  LazyReflect.nonapp ta -> (forall g, ta <> IL.Iatom g) ->
  exists th targs, trans x = Ast.mkApps th targs /\ Ast.isApp th = false /\ ts 0 th = ta /\
    tas = map (ts 0) targs /\ LazyFrontOk.pfrag declarations th = true /\
    Forall L (LazyFront.leaves_at lvl declarations 0 th) /\
    Forall (fun a => LazyFrontOk.pfrag declarations a = true /\ Forall L (LazyFront.leaves_at lvl declarations 0 a)) targs.
Proof.
  intros hx HL E Hna Hg. pose proof (pfrag_x hx) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans x) ta tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    Hna Hg (eq_sym E)) as (th & targs & Es & Hna' & Eh & Etas).
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna' pf' HL') as (pfh & HLh & Hargs').
  exists th, targs. auto 8.
Qed.

Lemma spine_pcuic x B th targs : typing Σ Γ x B -> trans x = Ast.mkApps th targs -> Ast.isApp th = false ->
  LazyEngineTyped.not_saturated th ->
  Forall (fun a => LazyFrontOk.pfrag declarations a = true /\ Forall L (LazyFront.leaves_at lvl declarations 0 a)) targs ->
  ∑ h spine U, (x = mkApps h spine) × (trans h = th) × (map (fun a => trans a.(aa_arg)) spine = targs) ×
    typing Σ Γ h U × (Forall (fun a => LV Γ a.(aa_arg)) spine) ×
    (map (ts 0) targs = map (fun a => canonQ Γ a.(aa_arg)) spine).
Proof.
  intros hx Es Hna Hns HLa.
  destruct (LazyEngineTyped.origin_spine hx Es Hna Hns) as [h [spine [U [-> [eh [ess hh]]]]]].
  exists h, spine, U. split; [reflexivity|]. split; [exact eh|]. split; [exact ess|]. split; [exact hh|].
  split.
  - rewrite <- ess in HLa. apply Forall_map_inv in HLa. eapply Forall_impl; [exact HLa|]. intros a [_ H]. exact H.
  - rewrite <- ess, map_map. reflexivity.
Qed.

Definition XV (w : tvalue) : Prop := forall x acc t, gw Γ w x -> ILLazyInv.is_thunk w = false ->
  xframes_of Γ x acc t -> epo Γ t ->
  forall hK, ValueTreeDomain.tres (pspine_t P w acc) hK ->
    exists r0, rred Γ t r0 /\ xrview_of Γ r0 (fst hK) (snd hK) (phead_val P w) /\ epo Γ r0.

Lemma xv_proj p w0 args : XV w0 -> XV (Taccu (TAproj p w0) args).
Proof.
  intros IH x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg] _ Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & translated).
  apply good_H2 in Hg. pose proof (Hvargs := ValueTypedViewInv.vty_accu_args _ _ _ hv).
  destruct (ValueTypedViewInv.vty_accu_atom _ _ _ hv ltac:(discriminate) ltac:(discriminate)) as (ta0 & hta0).
  destruct (ValueTypedUnfold.vatom_proj_inv _ _ _ hta0) as (tsc & Tsc & _ & _ & _ & _ & hsc & _).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst. inversion Ha as [| | | | |? ? Hw0 Ht0 _| |]; subst.
  inversion Hg as [| | | | | | |? ? Hga Hgargs|]; subst. inversion Hga as [| | | | |? ? Hg0| |]; subst.
  assert (Hd2 : exists tw tas, ILLazyDecode.tdec w0 tw /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (IL.Iproj p tw) tas = canonQ Γ x).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda as [| | | | |? ? tw Hdw E3 E4| |].
    exists tw, tas. subst. split; [exact Hdw|split; [exact Hds|reflexivity]]. }
  clear Hd. destruct Hd2 as (tw & tas & Hdw & Hds & ETr).
  destruct (spine_of x B _ _ hx HL ETr ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
    as (th & targs & Es & Hna & Eh & Etas & pfh & HLh & HLa).
  destruct (LazyEngineFrag.ts_inv_proj declarations tb lvl 0 th p tw (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (q & c0 & -> & -> & Ep).
  destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
  destruct (OriginSyntactic.tred_proj_inv eh) as (u & pars & sr & c1 & -> & ->).
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ') hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  rewrite LazyReflect.lv_proj in HLh. apply Forall_cons_iff in HLh as [_ HLh']. apply Forall_cons_iff in HLh' as [_ HLc].
  assert (Eq : LazyFront.tb_proj_of (LazyFront.lp_tb (pp_P P)) p = q).
  { pose proof (img_canon_x hx (proj2 (conj I HL))) as EI. rewrite <- ETr in EI.
    rewrite LazyReadbackWhnf.img_spine_nonatom in EI by first [intros ? ? ?; discriminate | reflexivity].
    rewrite trans_mkApps in EI. cbn [LazyReadback.il_to_tterm trans] in EI.
    destruct (VGViewHolds.tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [Eh' _]. injection Eh' as Eq _. exact Eq. }
  cbn [pspine_t phead_val] in Ht |- *. rewrite Eq in Ht.
  apply (IH c1 (FProj q :: VGView.cons_app args acc) t); [|exact Ht0| |exact Het|exact Ht].
  - split; [|apply H2_good; exact Hg0]. split; [exact Hc|]. split; [exact Hw0|]. split; [exact Hdw|].
    split; [exact HLc|]. constructor. split; [eexists; exact hc|exists tsc, Tsc; exact hsc].
  - apply xxfr_proj with (u := u) (pars := pars) (s := sr).
    apply (frame_app_x Γ args spine); [|exact Hfr].
    apply (args_gw _ _ _ spine args hx eq_refl Hargs Hvargs Hgargs); [|exact HLs].
    rewrite <- Ecs, <- Etas. exact Hds.
Qed.

Lemma fvs_lams : forall n c j, IL.fvs j (VGView.lams n c) = IL.fvs (n + j) c.
Proof. induction n as [|n IH]; intros c j; [reflexivity|]. cbn [VGView.lams IL.fvs app]. rewrite IH. f_equal. lia. Qed.

Lemma atoms_lams : forall n c, IL.atoms_of (VGView.lams n c) = IL.atoms_of c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [VGView.lams IL.atoms_of app]. exact (IH c). Qed.

(** The view's closures [pclos_t (S n)] ([lams (S n) (Iforce c)]). *)
Lemma vclos_g Δ c rho es b :
  #|Δ| <> 0 -> Forall (vtwf Q) rho -> IL.iclosed (#|Δ| + #|rho|) c = true -> IL.ifix_ok c = true ->
  ILLazyTermBase.acode k c -> (forall j v, In j (IL.fvs #|Δ| c) -> nth_error rho j = Some v -> H2 k v) ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| c = tsQ Γ #|Δ| (trans b) ->
  cpl Γ rho (IL.Iforce c) Δ ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b)) ->
  gcw Γ Δ (Tclos (VGView.lams #|Δ| (IL.Iforce c)) rho) b.
Proof.
  intros Hk Hrho Hcl Hfx Hat Henv Hes Ec Hcp HL.
  apply (clos_g Γ Δ _ rho es b Hc); [| | exact Hes | | exact Hk | rewrite VGClosHolds.tnest_body_lams; exact Hcp | | exact HL].
  - constructor; [exact Hrho| |rewrite VGClosHolds.ifix_ok_lams; exact Hfx|destruct #|Δ|; [congruence|reflexivity]].
    rewrite VGClosHolds.iclosed_lams. exact Hcl.
  - apply H2_good. constructor.
    + unfold ILLazyTermBase.acode. rewrite atoms_lams. exact Hat.
    + intros j v Hj Hv. rewrite fvs_lams, Nat.add_0_r in Hj. exact (Henv j v Hj Hv).
  - rewrite VGClosHolds.tnest_arity_lams. cbn. lia.
  - rewrite VGClosHolds.tnest_body_lams. apply ir_eq. exact Ec.
Qed.

Lemma tfix_eq m i : canonQ Γ (tFix m i) = ts 0 (trans (tFix m i)).
Proof. reflexivity. Qed.

(** The typed environment of a fixpoint's type, from the block's [vty] ([vty_fix_inv]). *)
Lemma fix_ty_tri Γ0 mfix rho i r A j na0 ty0 ra0 b0 : vtyQ Γ0 (Tfix mfix rho i) r A ->
  nth_error mfix j = Some (na0, ty0, ra0, b0) -> ttri Γ0 rho ty0.
Proof.
  intros h Ej. pose proof HS as (wfΣ & _ & _). destruct (ValueTypedViewInv.vty_fix_inv (vp_decls Q) (vtbd Q) (vL Q) h) as (Δ & s & mfix0 & A0 & hs & hc & ht & _).
  pose proof (ValueTypedReadback.code_fix_len hc) as hl.
  destruct (nth_error mfix0 j) as [d0|] eqn:Ej0.
  2:{ exfalso. apply nth_error_None in Ej0. apply nth_error_Some_length in Ej. lia. }
  destruct (ValueTypedViewInv.code_at_fix (vp_decls Q) (vtbd Q) (vL Q) hc Ej Ej0) as [hty _].
  destruct (PCUICAlphaAdmissible.inversion_tFix ht) as (decl & _ & _ & _ & htys & _).
  constructor. eexists s, Δ, (dtype d0), _. split; [exact hs|split; [exact hty|]].
  exact (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Ej0)).
Qed.

(** A fixpoint head: [HFix] with the block's components, the arguments as the first frame. *)
Lemma fix_head_x mfix rho i vs es tas x B acc t fv :
  typing Σ Γ x B -> LV Γ x -> vtwf Q (Tfix mfix rho i) -> ∥ ∑ r A, vtyQ Γ (Tfix mfix rho i) r A ∥ ->
  H2 k (Tfix mfix rho i) -> Forall (vtwf Q) vs -> All (fun v => ∑ t A, vtyQ Γ v t A) vs -> (forall a, In a vs -> H2 k a) ->
  ILLazyDecode.tdecs rho es -> ILLazyDecode.tdecs vs tas -> i < #|mfix| ->
  IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tas = canonQ Γ x ->
  xframes_of Γ x acc t -> epo Γ t ->
  ValueTreeDomain.tres (pfix_vals_t P mfix rho) fv ->
  xrview_of Γ t (HFix fv i) (VGView.cons_app vs acc) (Tfix mfix rho i).
Proof.
  intros hx HL Hw [(rf & Af & hf)] Hg Hvs Hvvs Hgvs Hes Htas Hi ETr Hfr Het Hfv. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| |? ? ? Hrhon Hcl Hfxo| | | |]; subst. pose proof (ValueTreeGood.nbs_twf0 Q _ Hrhon) as Hrho.
  inversion Hg as [| |? ? ? Hat Henv| | | | | |]; subst.
  pose proof ETr as ETr0. rewrite ILStepCalc.dsubst_fix in ETr0.
  destruct (spine_of x B _ _ hx HL ETr0 ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
    as (th & targs & Es & Hna & Eh & Etas & pfh & HLh & HLa).
  destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th (ILStepCalc.fix_dec es mfix) i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (mfix0 & -> & Em').
  destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
  destruct (VGViewHolds.trans_fix_inv _ _ _ eh) as (m & -> & Em0).
  assert (Eh0 : ILDecode.dsubst es 0 (IL.Ifix mfix i) = canonQ Γ (tFix m i)).
  { rewrite tfix_eq, eh, ILStepCalc.dsubst_fix. exact (eq_sym Eh). }
  rewrite <- eh in HLh.
  destruct (PCUICAlphaAdmissible.inversion_tFix hh) as (decl & _ & _ & Edl & htys & hbods & _).
  apply (xrvo_fix Γ t fv m i).
  - (* the block *)
    pose proof (ValueTreeGoodView.tres_map_t _ _ _ Hfv) as Hf2.
    split.
    + rewrite <- (Forall2_length Hf2). destruct mfix as [|d0 mfix']; [cbn in Hi; lia|].
      destruct d0 as [[[na0 ty0] ra0] b0].
      exact (fst (VGViewHolds.fix_code_nth Q Γ es _ m i 0 _ _ _ _ Eh0 eq_refl)).
    + intros j na ty' ra b' d Ej Ed.
      destruct (ValueTreeGoodView.f2_nth _ _ _ _ _ (Forall2_flip Hf2) Ej) as ([[[na0 ty0] ra0] b0] & Emj & Hj).
      cbn beta in Hj.
      destruct (ValueTreeDomain.tres_bind _ _ _ Hj) as (vty & Hty & H1).
      destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (vb & Hb & H3).
      apply ValueTreeDomain.tres_ret_inv in H3. injection H3 as <- <- <- <-.
      destruct (VGViewHolds.fix_code_nth Q Γ es _ m i j _ _ _ _ Eh0 Emj) as (Elen & d' & Ed' & En & Er & Ety & Eb).
      rewrite Ed in Ed'. injection Ed' as <-.
      destruct (VGViewHolds.fix_iclosed_nth _ _ _ _ _ _ _ _ Hcl Hfxo Emj) as (Hcty & Hcb & Hfty & Hfb).
      destruct (VGViewHolds.fix_leaves_nth Q Γ m i j d HLh Ed) as [HLty HLb].
      pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Ed)) as hty. cbn in hty.
      pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Ele.
      assert (Hin : forall j0, In j0 (IL.fvs 0 ty0) \/ In j0 (IL.fvs (#|mfix| + 0) b0) -> In j0 (IL.fvs 0 (IL.Ifix mfix i))).
      { intros j0 Hj0. cbn [IL.fvs]. apply in_flat_map. exists (na0, ty0, ra0, b0).
        split; [exact (nth_error_In _ _ Emj)|]. cbn. apply in_or_app. exact Hj0. }
      split; [exact En|]. split; [exact Er|]. split.
      * assert (He0 : ILLazyTerm.envh (good k) (IL.fvs 0 ty0) rho).
        { intros j0 v Hj0 Hv. apply H2_good. exact (Henv j0 v (Hin j0 (or_introl Hj0)) Hv). }
        exact (psusp_g_typed Γ ty0 rho es (dtype d) _ Hc Hrho He0 Hes Hcty Hfty Ety hty HLty Hrhon
          (fix_ty_tri Γ mfix rho i rf Af j na0 ty0 ra0 b0 hf Emj) _ Hty).
      * assert (Ek : #|fix_context m| = #|mfix|) by (rewrite fix_context_length; congruence).
        destruct #|mfix| as [|n] eqn:En0; [lia|]. cbn [pclos_t] in Hb. apply ValueTreeDomain.tres_ret_inv in Hb. subst vb.
        rewrite <- Ek.
        apply (vclos_g (fix_context m) b0 rho es (dbody d)); rewrite ?Ek.
        -- discriminate.
        -- exact Hrhon.
        -- exact Hcb.
        -- exact Hfb.
        -- unfold ILLazyTermBase.acode in Hat |- *. cbn [IL.atoms_of] in Hat. rewrite Forall_forall in Hat |- *.
           intros g Hgg. apply Hat. apply in_flat_map. exists (na0, ty0, ra0, b0). split; [exact (nth_error_In _ _ Emj)|].
           cbn. apply in_or_app. right. exact Hgg.
        -- intros j0 v Hj0 Hv. apply (Henv j0 v); [apply Hin; right; rewrite Nat.add_0_r; exact Hj0|exact Hv].
        -- exact Hes.
        -- rewrite Eb. f_equal. lia.
        -- (* the block's binders against the code block's, typewise by [code_conv] *)
           destruct (ValueTypedViewInv.vty_fix_inv (vp_decls Q) (vtbd Q) (vL Q) hf)
             as (Ξ & sΞ & mfc & A0f & hsΞ & hcf & htf & _).
           pose proof (ValueTypedReadback.code_fix_len hcf) as hl0.
           destruct (PCUICAlphaAdmissible.inversion_tFix htf) as (decl0 & _ & _ & _ & htys0 & hbods0 & _).
           destruct (nth_error mfc j) as [d0|] eqn:Ej0.
           2:{ exfalso. apply nth_error_None in Ej0. apply nth_error_Some_length in Emj. lia. }
           destruct (ValueTypedViewInv.code_at_fix (vp_decls Q) (vtbd Q) (vL Q) hcf Emj Ej0) as [_ hcb0].
           assert (Hall : ∥ All2 (fun d1 d2 => ∑ s0, cumulSpec0 typing Σ Γ Conv d1.(dtype) d2.(dtype) (tSort s0))
             m (map (map_def (subst0 sΞ) (subst sΞ #|mfc|)) mfc) ∥).
           { apply All2_sq. apply All2_from_nth_error; [rewrite length_map; lia|].
             intros j' dm dc _ Edm Edc. rewrite nth_error_map in Edc.
             destruct (nth_error mfc j') as [dc0|] eqn:Edc0; [|discriminate]. injection Edc as <-.
             cbn [dtype map_def].
             destruct (nth_error mfix j') as [[[[na1 ty1] ra1] b1]|] eqn:Emj'.
             2:{ exfalso. apply nth_error_None in Emj'. apply nth_error_Some_length in Edc0. lia. }
             destruct (VGViewHolds.fix_code_nth Q Γ es _ m i j' _ _ _ _ Eh0 Emj') as (_ & dm' & Edm' & _ & _ & Ety1 & _).
             rewrite Edm in Edm'. injection Edm' as <-.
             destruct (ValueTypedViewInv.code_at_fix (vp_decls Q) (vtbd Q) (vL Q) hcf Emj' Edc0) as [hcty1 _].
             destruct (VGViewHolds.fix_leaves_nth Q Γ m i j' dm HLh Edm) as [HLty1 _].
             pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys Edm)) as hty1.
             pose proof (unlift_TypUniv (All_nth_error _ _ _ _ _ htys0 Edc0)) as hty0'.
             destruct (code_conv Hc hsΞ hcty1 hty0' Hes Ety1 hty1 HLty1) as [cv]. constructor. eexists. exact cv. }
           destruct Hall as [Hall].
           pose proof (hbc := unlift_TermTyp (All_nth_error _ _ _ _ _ hbods0 Ej0)).
           pose proof (hbm := unlift_TermTyp (All_nth_error _ _ _ _ _ hbods Ed)).
           constructor. exists Ξ, (fix_context mfc), sΞ, sΞ, (dbody d0), (lift0 #|fix_context mfc| (dtype d0)).
           split; [exact hsΞ|]. split; [exact (ValueTyped.vtys_csub wfΣ' hInj hsΞ)|]. split.
           { rewrite fix_context_length, <- hl0. destruct hcb0 as (e1 & e2 & e3).
             split; [exact e1|split; [exact e2|exact e3]]. }
           split; [exact hbc|].
           rewrite <- (subst_fix_context0 sΞ (subst sΞ #|mfc|) mfc).
           exact (cvb_fix Γ _ _ (typing_wf_local hbm) Hall).
        -- first [rewrite Elen; exact HLb | rewrite <- Elen; exact HLb].
  - split; [|apply H2_good; exact Hg]. split; [exact Hc|]. split; [exact Hw|]. split.
    { rewrite <- Eh0. constructor; assumption. }
    split; [exact HLh|]. constructor. split; [eexists; exact hh|exact (rf; (Af; hf))].
  - apply (frame_app_x Γ vs spine); [|exact Hfr].
    apply (args_gw _ _ _ spine vs hx eq_refl Hvs Hvvs Hgvs); [|exact HLs]. rewrite <- Ecs, <- Etas. exact Htas.
  - exact Het.
Qed.

Lemma xv_fix mfix rho i : XV (Tfix mfix rho i).
Proof.
  intros x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rf & Af & hf))]) Hg] _ Hfr Het hK Ht. apply good_H2 in Hg.
  assert (Hd2 : exists es, ILLazyDecode.tdecs rho es /\ i < #|mfix| /\ ILDecode.dsubst es 0 (IL.Ifix mfix i) = canonQ Γ x).
  { inversion Hd as [| |? ? ? es Hes _ Hi E1 E2| | | | |]. exists es. split; [exact Hes|]. split; [exact Hi|first [reflexivity|exact E2]]. }
  destruct Hd2 as (es & Hes & Hi & ETr).
  cbn [pspine_t phead_val] in Ht |- *. destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (fv & Hfv & Hr).
  apply ValueTreeDomain.tres_ret_inv in Hr. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  exact (fix_head_x mfix rho i [] es [] x B acc t fv hx HL Hw (sq (rf; (Af; hf))) Hg (Forall_nil _) All_nil (fun a H => False_ind _ H) Hes
    ILLazyDecode.tds_nil Hi ETr Hfr Het Hfv).
Qed.

Lemma xv_pap_fix mfix rho i args : XV (Tpap (Tfix mfix rho i) args false).
Proof.
  intros x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rp & Ap & hp))]) Hg] _ Hfr Het hK Ht. apply good_H2 in Hg.
  destruct (ValueTypedViewInv.vty_pap_inv (vp_decls Q) (vtbd Q) (vL Q) hp) as (rf & Af & hf).
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  inversion Hg as [|? ? ? Hgf Hgargs| | | | | | |]; subst.
  assert (Hd2 : exists es tas, ILLazyDecode.tdecs rho es /\ i < #|mfix| /\ ILLazyDecode.tdecs args tas /\
     IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tas = canonQ Γ x).
  { inversion Hd as [|? ? ? tf tas Hdf Hds E1 E2| | | | | |]; subst.
    inversion Hdf as [| |? ? ? es Hes _ Hi E3 E4| | | | |]; subst. exists es, tas.
    split; [exact Hes|split; [exact Hi|split; [exact Hds|first [reflexivity|assumption]]]]. }
  destruct Hd2 as (es & tas & Hes & Hi & Hds & ETr).
  cbn [pspine_t phead_val] in Ht |- *. destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (fv & Hfv & Hr).
  apply ValueTreeDomain.tres_ret_inv in Hr. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  exact (fix_head_x mfix rho i args es tas x B acc t fv hx HL Hwf (sq (rf; (Af; hf))) Hgf Hargs (ValueTypedViewInv.vty_pap_args _ _ _ hp) Hgargs Hes Hds Hi ETr Hfr Het Hfv).
Qed.

Lemma xv_afix r0 fp args : XV r0 -> XV (Taccu (TAfix r0 fp) args).
Proof.
  intros IH x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg] _ Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & translated).
  apply good_H2 in Hg. pose proof (Hvargs := ValueTypedViewInv.vty_accu_args _ _ _ hv).
  destruct (ValueTypedViewInv.vty_accu_atom _ _ _ hv ltac:(discriminate) ltac:(discriminate)) as (ta0 & hta0).
  destruct (ValueTypedUnfold.vatom_fix_inv _ _ _ hta0) as (Tr0 & tfp0 & Tfp0 & a0 & hr0 & hfp & _).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | |? mfix rho i pre d0 Hr0 Hfx Hpre Ed Hlpre Hnc| | |]; subst.
  inversion Hg as [| | | | | | |? ? Hga Hgargs|]; subst.
  inversion Hga as [| | | |? ? Hgr0 Hgfp| | |]; subst.
  inversion Hgfp as [|? ? ? Hgf Hgpre| | | | | | |]; subst.
  destruct d0 as [[[na0 ty0] ra0] b0]. cbn [IL.fd_rarg] in Hlpre.
  pose proof (Hvpre := ValueTypedViewInv.vty_pap_args _ _ _ hfp).
  destruct (ValueTypedViewInv.vty_pap_inv (vp_decls Q) (vtbd Q) (vL Q) hfp) as (rf & Af & hf).
  assert (Hd2 : exists tr es tpre tas, ILLazyDecode.tdec r0 tr /\ ILLazyDecode.tdecs rho es /\ i < #|mfix| /\
    ILLazyDecode.tdecs pre tpre /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (IL.Iapp (IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tpre) tr) tas = canonQ Γ x).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2].
    inversion Hda as [| | | |? ? tr tfp Hdr Hdfp E3 E4| | |]; subst.
    inversion Hdfp as [|? ? ? tf tpre Hdf Hdpre E5 E6| | | | | |]; subst.
    inversion Hdf as [| |? ? ? es Hes _ Hi E7 E8| | | | |]; subst.
    exists tr, es, tpre, tas. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. first [reflexivity|assumption]. }
  destruct Hd2 as (tr & es & tpre & tas & Hdr & Hes & Hi & Htpre & Htas & ETr).
  assert (Hflat : forall Y (l1 : list IL.il) y l2, IL.mkIApps (IL.Iapp (IL.mkIApps Y l1) y) l2 = IL.mkIApps Y (l1 ++ y :: l2)).
  { intros. rewrite <- IL.mkIApps_snoc, <- IL.mkIApps_app, <- app_assoc. reflexivity. }
  rewrite Hflat in ETr.
  cbn [pspine_t phead_val] in Ht |- *. unfold ILRed.fix_rel_ok in Ht |- *. rewrite Ed in Ht |- *.
  destruct (ILRed.fd_rel_ok (na0, ty0, ra0, b0)) eqn:Erel.
  2:{ (* an irrelevant recursive argument: the fixpoint is the head *)
    destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (fv & Hfv & Hr).
    apply ValueTreeDomain.tres_ret_inv in Hr. subst hK. cbn [fst snd].
    exists t. split; [apply rred_refl|]. split; [|exact Het].
    apply (fix_head_x mfix rho i (pre ++ r0 :: args) es (tpre ++ tr :: tas) x B acc t fv hx HL Hfx (sq (rf; (Af; hf))) Hgf).
    - apply (proj2 (List.Forall_app _ _ _)). split; [exact Hpre|constructor; [exact Hr0|exact Hargs]].
    - apply All_app_inv; [exact Hvpre|constructor; [exact (_; (_; hr0))|exact Hvargs]].
    - intros a Hin. apply in_app_iff in Hin as [Hin|[<-|Hin]]; [exact (Hgpre a Hin)|exact Hgr0|exact (Hgargs a Hin)].
    - exact Hes.
    - apply ILLazyDecode.tdecs_app; [exact Htpre|constructor; [exact Hdr|exact Htas]].
    - exact Hi.
    - exact ETr.
    - exact Hfr.
    - exact Het.
    - exact Hfv. }
  (* a relevant recursive argument: descend *)
  destruct (Hnc ltac:(pose proof Hc as (_ & Er & _); exact (f_vfix Q Er)) eq_refl) as [_ Ht0].
  pose proof ETr as ETr0. rewrite ILStepCalc.dsubst_fix in ETr0.
  destruct (spine_of x B _ _ hx HL ETr0 ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
    as (th & targs & Es & Hna & Eh & Etas & pfh & HLh & HLa).
  destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th (ILStepCalc.fix_dec es mfix) i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (mfix0 & -> & Em').
  destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
  destruct (VGViewHolds.trans_fix_inv _ _ _ eh) as (m & -> & Em0).
  assert (Eh0 : ILDecode.dsubst es 0 (IL.Ifix mfix i) = canonQ Γ (tFix m i)).
  { rewrite tfix_eq, eh, ILStepCalc.dsubst_fix. exact (eq_sym Eh). }
  rewrite <- eh in HLh.
  rewrite Ecs in Etas. symmetry in Etas.
  destruct (VGViewHolds.map_split_mid _ _ _ _ _ Etas) as (sp1 & arg & sp2 & -> & E1 & E2 & E3).
  cbn beta in E2.
  apply Forall_app in HLs as [HLs1 HLs2]. apply Forall_cons_iff in HLs2 as [HLarg HLs3].
  pose proof (ILLazyDecode.tdecs_length _ _ Htpre) as Elp.
  assert (Hsp1 : #|sp1| = #|pre|) by (rewrite Elp, <- E1, length_map; reflexivity).
  assert (Earg0 : nth_error (sp1 ++ arg :: sp2) #|sp1| = Some arg) by apply Red1aSpine.nth_error_mid_eq.
  pose proof (fst (OriginReady.spine_argument_typing hx Earg0)) as harg.
  rewrite mkApps_app in Hfr. cbn [mkApps] in Hfr. unfold mkApp in Hfr.
  apply (IH (aa_arg arg) (FFix (Tpap (Tfix mfix rho i) pre false) :: VGView.cons_app args acc) t); [|exact Ht0| |exact Het|exact Ht].
  - split; [|apply H2_good; exact Hgr0]. split; [exact Hc|]. split; [exact Hr0|]. split; [rewrite E2; exact Hdr|].
    split; [exact HLarg|]. constructor. split; [eexists; exact harg|exact (_; (_; hr0))].
  - apply xxfr_fix with (na := aa_name arg) (sA := aa_sdom arg) (sB := aa_scod arg) (A := aa_dom arg)
      (B := aa_cod arg) (f := mkApps (tFix m i) sp1).
    + (* the pending fixpoint *)
      pose proof (PCUICAnnotatedSpine.annotated_mkApps_head (f := mkApps (tFix m i) sp1) (args := arg :: sp2)
        ltac:(rewrite <- mkApps_app; exact hx)) as [U0 h0].
      assert (Ecn : canonQ Γ (mkApps (tFix m i) sp1) = IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tpre).
      { unfold ValueOrigin.canon. rewrite trans_mkApps, LazyReflect.tr_mkApps, map_map. f_equal; [exact (eq_sym Eh0)|exact E1]. }
      split; [|apply H2_good; constructor; assumption].
      split; [exact Hc|]. split.
      { constructor; [exact Hfx|exact Hpre|]. cbn. exists (na0, ty0, ra0, b0). split; [exact Ed|]. cbn. lia. }
      split.
      { rewrite Ecn. constructor; [|exact Htpre]. inversion Hfx as [| |? ? ? Hrho Hcl _| | | |]; subst. constructor; assumption. }
      split; [exact (VGViewHolds.leaves_mkApps_of Q Γ HLh HLs1)|]. constructor. split; [exists U0; exact h0|exact (_; (_; ValueTypedViewInv.vty_pap_skip _ _ _ false hfp))].
    + apply (frame_app_x Γ args sp2); [|exact Hfr].
      pose proof hx as hx'. rewrite mkApps_app in hx'. cbn [mkApps] in hx'. unfold mkApp in hx'.
      apply (args_gw _ _ _ sp2 args hx' eq_refl Hargs Hvargs Hgargs); [|exact HLs3]. rewrite E3. exact Htas.
Qed.

Lemma xv_tprod na vA vB : XV (Tprod na vA vB).
Proof.
  intros x acc t Hx _ Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & translated).
  pose proof Hx as [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg]. apply good_H2 in Hg.
  destruct (ValueTypedViewInv.vty_prod_dom _ _ _ hv) as (cA & sA0 & hvA).
  inversion Hw as [| | | | |? ? tc rho HwA Hwc|]; subst.
  inversion Hwc as [? ? Hrho Hcl Hfx Hlam| | | | | |]; subst.
  inversion Hg as [| | | | | |? ? ? HgA HgB| |]; subst.
  destruct tc as [| | |na' A0 B0| | | | | | | |]; try discriminate Hlam.
  assert (Hd2 : exists tA es, ILLazyDecode.tdec vA tA /\ ILLazyDecode.tdecs rho es /\
     canonQ Γ x = IL.Iprod na tA (ILDecode.dsubst es 1 B0)).
  { inversion Hd as [| | | | | |? ? ? tA ? ? B' HdA HdB E1 E2|]; subst.
    inversion HdB as [? ? es Hes _ _ E3 E4| | | | | | |].
    exists tA, es. split; [exact HdA|split; [exact Hes|]].
    reflexivity. }
  destruct Hd2 as (tA & es & HdA & Hes & Er).
  change (canonQ Γ x) with (ts 0 (trans x)) in Er.
  destruct (LazyEngineFrag.ts_inv_prod declarations tb lvl 0 (trans x) na _ _ (LazyFrontOk.pfrag_rfrag _ _ (pfrag_x hx)) Er)
    as (Ar0 & Br0 & Etr).
  destruct (OriginSyntactic.tred_prod_inv Etr) as (sA & sB & Ar & Br & -> & _ & _).
  cbn [trans] in Er. rewrite LazyReflect.tr_prod in Er. injection Er as EA EB.
  pose proof HL as HL0. cbn [trans] in HL0. rewrite LazyReflect.lv_prod in HL0. apply Forall_app in HL0 as [HLA HLB].
  destruct (PCUICAlphaAdmissible.inversion_tProd hx) as [hA hB]. pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  cbn [pspine_t phead_val] in Ht |- *. apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  apply (xrvo_head Γ t (tProd na sA sB Ar Br)); [|exists (tProd na sA sB Ar Br), t; split; [exact Hx|split; [apply ValueTypedChain.rredc_refl|split; assumption]]|exact Hfr].
  assert (HgwA : gw Γ vA Ar).
  { split; [|apply H2_good; exact HgA]. split; [exact Hc|]. split; [exact HwA|]. split; [rewrite <- EA in HdA; exact HdA|].
    split; [exact HLA|]. constructor. split; [eexists; exact hA'|exact (_; (_; hvA))]. }
  apply xrho_prod; [exact HgwA|].
  - assert (Ha0 : tnest_arity B0 = 0).
    { destruct B0 as [| | |nb Ab bb| | | | | | | |]; try reflexivity. exfalso.
      rewrite ILStepCalc.dsubst_lam in EB.
      destruct (LazyReflect.ts_inv_lam declarations tb lvl 1 (trans Br) _ _ _
        (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hB)) EB) as (? & ? & Eb & _).
      destruct (OriginSyntactic.tred_lambda_inv Eb) as (? & ? & ? & ? & ? & -> & _).
      exact (VGViewHolds.lambda_not_sort wfΣ' hInj hB). }
    apply (clos_g Γ [vass na sA Ar] (IL.Ilam na' A0 B0) rho es Br Hc Hwc (H2_good _ _ HgB) Hes);
      [cbn [tnest_arity]; rewrite Ha0; reflexivity|discriminate| | |exact HLB].
    + (* the coupling: [rho] typed over the code's [Ξ], the codomain under [Ξ ,, vass A0t], and
         [Ar] convertible to the instance of [A0t] (the witness [Ar] and the typed domain [cA] are
         coherent, [gw_vty_conv]; [vty_prod] converts the instance to [cA]) *)
      destruct (ValueTypedViewInv.vty_prod_full _ _ _ hv)
        as (cA' & Ac & Bc & rho' & Ξ & s & A0t & B0t & sA' & sB' & Ecl & hvA' & hs & hcode & hty & cvA & _).
      injection Ecl; intros; subst Ac Bc rho'.
      pose proof (ValueTypedViewInv.code_at_prod _ _ _ hcode) as [_ hcB].
      destruct (PCUICAlphaAdmissible.inversion_tProd hty) as [_ hB0].
      destruct (gw_vty_conv HgwA hvA' hA') as [cAr].
      pose proof (cA2 := ValueTypedSubst.conv_at wfΣ' (ValueTypedSubst.conv_sym cvA) (ValueTypedSubst.conv_r wfΣ' cAr)).
      pose proof (cv := ValueTypedSubst.conv_trans wfΣ' cAr cA2).
      cbn [tnest_body]. rewrite (VGClosHolds.tnest_body_0 _ Ha0).
      constructor. exists Ξ, [vass na sA' A0t], s, s, B0t, (tSort sB').
      split; [exact hs|]. split; [exact (ValueTyped.vtys_csub wfΣ' hInj hs)|]. split; [exact hcB|].
      split; [exact hB0|].
      exact (cvb_ass Γ [] [] na na sA sA' Ar (subst s 0 A0t) sA (cvb_nil Γ) cv).
    + cbn [tnest_body length]. rewrite (VGClosHolds.tnest_body_0 _ Ha0). apply ir_eq. exact (eq_sym EB).
Qed.

Lemma xv_clos c rho : XV (Tclos c rho).
Proof.
  intros x acc t Hx _ Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & translated).
  pose proof Hx as [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg]. apply good_H2 in Hg.
  inversion Hw as [? ? Hrhon Hcl Hfx Hlam| | | | | |]; subst. pose proof (ValueTreeGood.nbs_twf0 Q _ Hrhon) as Hrho.
  inversion Hg as [? ? Hat Henv| | | | | | | |]; subst.
  destruct c as [| | |na A b| | | | | | | |]; try discriminate Hlam.
  destruct (ValueTypedViewInv.vty_clos_inv _ _ _ hv) as (Δc & sc & tc0 & Ac0 & hsc & hcc & _ & htc).
  destruct (VGViewHolds.code_lam_dom Q Γ hcc) as (sA1 & sB1 & A1 & B1 & b1 & -> & hcA & _).
  destruct (PCUICAlphaAdmissible.inversion_tLambda htc) as (hA1 & _ & _).
  assert (Htri : ttri Γ rho A) by (constructor; eexists sc, Δc, A1, _; split; [exact hsc|split; [exact hcA|exact (unlift_TypUniv hA1)]]).
  cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx. apply andb_prop in Hcl as [HclA _]. apply andb_prop in Hfx as [HfxA _].
  assert (Hd2 : exists es, ILLazyDecode.tdecs rho es /\ canonQ Γ x = ILDecode.dsubst es 0 (IL.Ilam na A b)).
  { inversion Hd as [? ? es Hes _ _ E1 E2| | | | | | |]; subst. exists es. split; [exact Hes|reflexivity]. }
  destruct Hd2 as (es & Hes & Er). rewrite ILStepCalc.dsubst_lam in Er.
  change (canonQ Γ x) with (ts 0 (trans x)) in Er.
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 (trans x) _ _ _
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_x hx)) Er) as (A0 & b0 & Etr & EA & _).
  destruct (OriginSyntactic.tred_lambda_inv Etr) as (sA & sB & Ar & Br & br & -> & -> & _).
  pose proof HL as HL0. cbn [trans] in HL0. rewrite LazyReflect.lv_lam in HL0. apply Forall_app in HL0 as [HLA _].
  destruct (PCUICAlphaAdmissible.inversion_tLambda hx) as (hA & _ & _). pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  cbn [pspine_t phead_val] in Ht |- *. destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (vA & HvA & Hr).
  apply ValueTreeDomain.tres_ret_inv in Hr. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  apply (xrvo_head Γ t (tLambda na sA sB Ar Br br)); [|exists (tLambda na sA sB Ar Br br), t; split; [exact Hx|split; [apply ValueTypedChain.rredc_refl|split; assumption]]|exact Hfr].
  apply xrho_lambda.
  assert (He : ILLazyTerm.envh (good k) (IL.fvs 0 A) rho).
  { intros j v Hj Hv. apply H2_good. apply (Henv j v); [cbn [IL.fvs]; apply in_or_app; left; exact Hj|exact Hv]. }
  exact (psusp_g_typed Γ A rho es Ar _ Hc Hrho He Hes HclA HfxA EA hA' HLA Hrhon Htri vA HvA).
Qed.

(** A product applied: recursion into the product. *)
Lemma xv_aapp w args : XV w -> XV (Taccu (TAapp w) args).
Proof.
  (* vacuous: no [vatom] types an applied product *)
  intros _ x acc t [(_ & _ & _ & _ & [(_ & (rv & Bv & hv))]) _]. exfalso.
  destruct (ValueTypedViewInv.vty_accu_atom _ _ _ hv ltac:(discriminate) ltac:(discriminate)) as (ta0 & hta0).
  inversion hta0.
Qed.

Lemma xv_aclos w args : XV (Taccu (TAclos w) args).
Proof.
  intros x acc t [(_ & Hw & _) _]. exfalso. pose proof Hc as (_ & Er & _).
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [|? |? ? Eb _| | | | |]; subst.
  rewrite (f_vbeta Q Er) in Eb. discriminate.
Qed.

Lemma xv_alet na d A b rho args : XV (Taccu (TAlet na d A b rho) args).
Proof.
  intros x acc t [(_ & Hw & _) _]. exfalso. pose proof Hc as (_ & Er & _).
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [| | |? ? ? ? ? Ez _ _ _| | | |]; subst.
  rewrite (f_vzeta Q Er) in Ez. discriminate.
Qed.

Lemma xv_thunk o th : XV (Tthunk o th).
Proof. intros x acc t _ Ht. discriminate Ht. Qed.

Lemma xv_bot : XV Tbot.
Proof. intros x acc t [(_ & Hw & _) _]. exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ (ValueTreeGood.nb_twf0 Q _ Hw)). Qed.

Lemma xreds_cong (C : term -> term) : (forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (C a) (C b)) ->
  forall a b, rred Γ a b -> rred Γ (C a) (C b).
Proof. intros HC a b [H]. constructor. exact (VGReductPlug.reds_cong C HC a b H). Qed.

(** The frames around a reduct of the head (as [ValueTreeDomain.xframes_rred]). *)
Lemma xframes_rred_x {x0 K t0 y} : xframes_of Γ x0 K t0 -> rred Γ x0 y ->
  exists t, xframes_of Γ y K t /\ rred Γ t0 t.
Proof.
  intros fo. revert y.
  induction fo as [|x0 vs args K t hvs fo ih|x0 p u pars s K t fo ih|x0 fixapp na sA sB A B f K t hf fo ih
    |x0 ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros z rr.
  - exists z. split; [constructor|exact rr].
  - destruct (ih (mkApps z args) (xreds_cong (fun y => mkApps y args) (VGReductPlug.red1a_mkApps_head args) _ _ rr)) as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tProj p u pars s z) (xreds_cong (fun y => tProj p u pars s y) (fun a b r => Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tApp na sA sB A B f z) (xreds_cong (fun y => tApp na sA sB A B f y) (fun a b r => Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tCase ci p z brs) (xreds_cong (fun y => tCase ci p y brs) (fun a b r => Red1aNb.rn_case_scr _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
Qed.

(** *** Atoms *)

Lemma Hng_x : forall a, LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P Q)) (LazyFront.Latom a) ->
  GIdx.gidx_to_nat (LazyFront.tb_atom T a) < ng.
Proof. exact (VGViewHolds.Hng Q Γ Hc). Qed.

Lemma pview_hyp j args acc : L (LazyFront.Latom (LazyFront.AHyp j)) -> j < #|Γ| ->
  patom_view_t P (LazyFront.tb_atom tb (LazyFront.AHyp j)) args acc = o_ret (HLevel (#|Γ| - 1 - j), VGView.cons_app args acc) /\
  phead_val P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) args) = Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) [].
Proof.
  intros HLj Hj. pose proof (vctx_len Hc) as Hl. pose proof (VGView.L_inv Q Γ FO_Γ _ HLj) as Hi.
  cbn [LazyReadbackTrans.leaf_inv] in Hi.
  cbn [phead_val]. unfold patom_view_t. cbn [pp_P pp_ctx strip_lazy].
  destruct (Nat.ltb_spec j (#|Γ| - #|vp_ctx Q|)) as [Hjk|Hjk].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P Q)) (#|Γ| - #|vp_ctx Q| - 1 - j))
      by exact (ValueDepth.tb_at_binder T _ _ j Hjk).
    rewrite Eb, GIdx.gidx_leb_spec, GIdx.gidx_to_nat_add.
    destruct (Nat.leb_spec (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P Q))) (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P Q)) + (#|Γ| - #|vp_ctx Q| - 1 - j))); [|lia].
    rewrite GIdx.gidx_diff_spec, GIdx.gidx_to_nat_add.
    split; [f_equal; f_equal; f_equal; lia|reflexivity].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx Q|))))
      by exact (ValueDepth.tb_at_hyp T _ _ j Hjk).
    rewrite Eb in Hi |- *. cbn in HLj. destruct HLj as [Hlt|[_ HL0]]; [lia|].
    pose proof (Hng_x _ HL0) as Hg.
    rewrite GIdx.gidx_leb_spec, VGInstance.vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P Q)) (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx Q|)))))); [lia|].
    unfold vtbd in Hi. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in Hi.
    rewrite GIdx.gidx_ltb_spec, VGInstance.vngi_nat in Hi.
    destruct (Nat.ltb_spec (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx Q|))))) (LazyFront.lp_ng (vp_P Q))); [|lia].
    destruct (LazyFront.tb_atom_of T (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx Q|))))) eqn:Ea; try discriminate.
    injection Hi as Hi. split; [f_equal; f_equal; f_equal; lia|reflexivity].
Qed.

Lemma pview_loaded a : L (LazyFront.Latom a) -> (forall j, a <> LazyFront.AHyp j) ->
  GIdx.gidx_leb (LazyFront.lp_ngi (vp_P Q)) (LazyFront.tb_atom tb a) = false /\
  LazyFront.tb_atom_of T (LazyFront.tb_atom tb a) = a.
Proof.
  intros HLa Hn. destruct (VGView.atom_loaded Q Γ FO_Γ Hng_x (vctx_len Hc) _ HLa Hn) as (Ea & Hg & Hi).
  rewrite Ea. split; [|exact Hi].
  rewrite GIdx.gidx_leb_spec, VGInstance.vngi_nat. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P Q)) (GIdx.gidx_to_nat (LazyFront.tb_atom T a))); [lia|reflexivity].
Qed.

(** The head value of a variable, sort or constant atom, at the head itself. *)
Lemma id_head_gw g h U : ILLazyInv.ktwf_atom F0 (ILRed.f_delta F0) Ft mr (ILRed.ired_nb (ILMachine.mr_rd mr) glob Ft) (TAid g) ->
  ts 0 (trans h) = IL.Iatom g -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans h)) -> typing Σ Γ h U ->
  ValueTyped.is_atom_term h = true -> gw Γ (Taccu (TAid g) []) h.
Proof.
  intros Ha Eh HLh hh Hat. split; [|apply ValueTreeGood.good_fresh].
  split; [exact Hc|]. split; [constructor; [exact Ha|constructor]|]. split.
  { change (canonQ Γ h) with (ts 0 (trans h)). rewrite Eh.
    exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_id g) ILLazyDecode.tds_nil). }
  split; [exact HLh|]. constructor. split; [exists U; exact hh|].
  assert (hca : code_atQ Γ 0 (IL.Iatom g) h).
  { pose proof Hc as (Ed & _). unfold ValueTyped.code_at, ValueTyped.tsd. rewrite Ed.
    split; [exact (eq_sym Eh)|]. split; [exact HLh|reflexivity]. }
  exists (mkApps h []), U.
  exact (ValueTyped.vty_accu _ _ _ _ _ (TAid g) [] h [] U (ValueTyped.va_id _ _ _ _ _ g h U Hat hca hh)
    (ValueTyped.vsp_nil _ _ _ _ _) hh).
Qed.

Lemma args_gw_l vs l : Forall (vtwf Q) vs -> All (fun v => ∑ t A, vtyQ Γ v t A) vs -> (forall a, In a vs -> H2 k a) ->
  ILLazyDecode.tdecs vs (map (fun a => canonQ Γ a) l) -> Forall (fun a => LV Γ a) l ->
  (forall a, In a l -> ∥ ∑ A, typing Σ Γ a A ∥) -> Forall2 (gw Γ) vs l.
Proof.
  revert l. induction vs as [|v vs IH]; intros l Hw Hv Hg Hd HL Ht.
  - destruct l; inversion Hd; constructor.
  - destruct l as [|a l]; inversion Hd as [|? ? ? ? Hd1 Hds]; subst.
    apply Forall_cons_iff in Hw as [Hw1 Hws]. apply Forall_cons_iff in HL as [HL1 HLs].
    inversion Hv as [|? ? Hv1 Hvs]; subst.
    constructor.
    + split; [|apply H2_good; exact (Hg v (or_introl eq_refl))].
      split; [exact Hc|]. split; [exact Hw1|]. split; [exact Hd1|]. split; [exact HL1|].
      destruct (Ht a (or_introl eq_refl)) as [hA]. constructor. split; [exact hA|exact Hv1].
    + apply IH; [exact Hws|exact Hvs|intros b Hb; exact (Hg b (or_intror Hb))|exact Hds|exact HLs|].
      intros b Hb. exact (Ht b (or_intror Hb)).
Qed.

Lemma xv_id g args : XV (Taccu (TAid g) args).
Proof.
  intros x acc t Hx Hnt Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & translated).
  pose proof Hx as [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg]. apply good_H2 in Hg.
  pose proof (Hvargs := ValueTypedViewInv.vty_accu_args _ _ _ hv).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Hg as [| | | | | | |? ? Hga Hgargs|]; subst.
  assert (Hd2 : exists tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (IL.Iatom g) tas = canonQ Γ x).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst. exists tas. split; [exact Hds|reflexivity]. }
  destruct Hd2 as (tas & Hds & ETr).
  pose proof (pfrag_x hx) as pf.
  destruct (LazyEngineFrag.ts_atom_spine declarations tb lvl 0 (trans x) g tas (LazyFrontOk.pfrag_rfrag _ _ pf) (eq_sym ETr))
    as (th & targs & Es & Hna & Hfh & Eh & Etas).
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & HLa).
  (* a cofixpoint head is a [Lbad] leaf, outside the tables *)
  assert (Hnc : forall mfix i, th <> Ast.tCoFix mfix i).
  { intros mf ii ->. rewrite LazyReflect.lv_cofix in HLh. inversion HLh as [|? ? HLk _]; subst.
    exact (VGView.L_inv Q Γ FO_Γ _ HLk). }
  assert (Hnp : LazyEngineFrag.prim_head th = false).
  { destruct th; try reflexivity;
      rewrite ?LazyReflect.lv_int, ?LazyReflect.lv_float, ?LazyReflect.lv_string, ?LazyReflect.lv_array in HLh;
      inversion HLh as [|? ? HLk _]; subst; exfalso; exact (VGView.L_inv Q Γ FO_Γ _ HLk). }
  destruct (LazyEngineFrag.ts_atom_head declarations tb lvl 0 th g Hfh Hna Hnc Hnp Eh)
    as [(j & -> & _ & ->)|[(s & -> & ->)|[(c & u & -> & ->)|(i & u & -> & ->)]]].
  - (* a variable *)
    rewrite Nat.sub_0_r in Eh, Ha, Ht |- *.
    assert (Hj : j < #|Γ|).
    { pose proof (LazyEngineTyped.typed_rel wfΣ' Γ x B hx j targs) as H.
      rewrite Es in H. specialize (H (LazyEngineFrag.tp_refl _)). unfold trans_local in H. rewrite length_map in H. exact H. }
    destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
    apply VGViewHolds.trans_rel_inv in eh as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_rel in HLh. cbn in HLh.
    inversion HLh as [|? ? HLj _]; subst. rewrite Nat.sub_0_r in HLj.
    destruct (pview_hyp j args acc HLj Hj) as [Ev Ehv].
    cbn [pspine_t] in Ht. rewrite Ev in Ht. apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. rewrite Ehv. cbn [fst snd].
    exists t. split; [apply rred_refl|]. split; [|exact Het].
    assert (Hfr' : xframes_of Γ (tRel j) (VGView.cons_app args acc) t).
    { apply (frame_app_x Γ args spine); [|exact Hfr].
      apply (args_gw _ _ _ spine args hx eq_refl Hargs Hvargs Hgargs); [|exact HLs]. first [rewrite <- Ecs, <- Etas; exact Hds | rewrite <- Ecs; exact Hds | exact Hds]. }
    apply (xrvo_head Γ t (tRel j)); [| |exact Hfr'].
    + replace (tRel j) with (tRel (#|Γ| - 1 - (#|Γ| - 1 - j))) by (f_equal; lia). apply xrho_level. lia.
    + exists (tRel j), t. split; [exact (id_head_gw _ (tRel j) U Ha Eh HLh0 hh eq_refl)|]. split; [apply ValueTypedChain.rredc_refl|]. split; assumption.
  - (* a sort *)
    destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
    apply LazyEngineTyped.tred_sort_inv in eh as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_sort in HLh. inversion HLh as [|? ? HLs0 _]; subst.
    destruct (pview_loaded _ HLs0 ltac:(discriminate)) as [Eleb Eat].
    cbn [pspine_t phead_val] in Ht |- *. unfold patom_view_t in Ht. cbn [pp_P strip_lazy] in Ht |- *. rewrite Eleb, Eat in Ht.
    apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. cbn [fst snd].
    exists t. split; [apply rred_refl|]. split; [|exact Het].
    assert (Hfr' : xframes_of Γ (tSort s) (VGView.cons_app args acc) t).
    { apply (frame_app_x Γ args spine); [|exact Hfr].
      apply (args_gw _ _ _ spine args hx eq_refl Hargs Hvargs Hgargs); [|exact HLs]. first [rewrite <- Ecs, <- Etas; exact Hds | rewrite <- Ecs; exact Hds | exact Hds]. }
    apply (xrvo_head Γ t (tSort s)); [apply xrho_sort| |exact Hfr'].
    exists (tSort s), t. split; [exact (id_head_gw _ (tSort s) U Ha Eh HLh0 hh eq_refl)|]. split; [apply ValueTypedChain.rredc_refl|]. split; assumption.
  - (* a constant *)
    destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
    apply VGViewHolds.trans_const_inv in eh as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_const in HLh. inversion HLh as [|? ? HLs0 _]; subst.
    destruct (pview_loaded _ HLs0 ltac:(discriminate)) as [Eleb Eat].
    cbn [pspine_t phead_val] in Ht |- *. unfold patom_view_t in Ht. cbn [pp_P strip_lazy] in Ht |- *. rewrite Eleb, Eat in Ht.
    apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. cbn [fst snd].
    exists t. split; [apply rred_refl|]. split; [|exact Het].
    assert (Hfr' : xframes_of Γ (tConst c u) (VGView.cons_app args acc) t).
    { apply (frame_app_x Γ args spine); [|exact Hfr].
      apply (args_gw _ _ _ spine args hx eq_refl Hargs Hvargs Hgargs); [|exact HLs]. first [rewrite <- Ecs, <- Etas; exact Hds | rewrite <- Ecs; exact Hds | exact Hds]. }
    apply (xrvo_head Γ t (tConst c u)); [apply xrho_const| |exact Hfr'].
    exists (tConst c u), t. split; [exact (id_head_gw _ (tConst c u) U Ha Eh HLh0 hh eq_refl)|]. split; [apply ValueTypedChain.rredc_refl|]. split; assumption.
  - (* an inductive: a saturated node *)
    destruct (VGViewHolds.ind_of_trans HS hx Es) as (l & -> & El).
    pose proof HLh as HLh0. rewrite LazyReflect.lv_ind in HLh. inversion HLh as [|? ? HLs0 _]; subst.
    destruct (pview_loaded _ HLs0 ltac:(discriminate)) as [Eleb Eat].
    cbn [pspine_t phead_val] in Ht |- *. unfold patom_view_t in Ht. cbn [pp_P strip_lazy] in Ht |- *. rewrite Eleb, Eat in Ht.
    apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. cbn [fst snd].
    exists t. split; [apply rred_refl|]. split; [|exact Het].
    replace (VGView.cons_app args acc) with (VGViewHolds.vapp_frame args acc) by (destruct args; reflexivity).
    apply (xrvo_ind Γ t i u l args acc); [|exact Hfr].
    destruct (PCUICAlphaAdmissible.inversion_tInd hx) as (? & ? & _ & _ & _ & hi).
    apply (args_gw_l args l Hargs Hvargs Hgargs).
    + subst. rewrite map_map in Hds. exact Hds.
    + subst. apply Forall_map_inv in HLa. eapply Forall_impl; [exact HLa|]. intros a [_ H]. exact H.
    + intros a Ha'. destruct (In_nth_error _ _ Ha') as [n En].
      destruct (All_nth_error _ _ _ _ _ (VGViewHolds.ctx_inst_typed hi) En) as [T' hT]. constructor. exists T'. exact hT.
Qed.

(** *** Constructors *)

Lemma ctor_spine x B r tas : typing Σ Γ x B -> LV Γ x -> IL.mkIApps (IL.Ictor r) tas = canonQ Γ x ->
  exists i k0 u l, x = tConstruct i k0 u l /\ LazyFront.tb_ctor_of T r = (i, k0, u) /\
    tas = map (fun a => canonQ Γ a) l /\ Forall (fun a => LV Γ a) l /\
    (forall a, In a l -> ∥ ∑ A, typing Σ Γ a A ∥).
Proof.
  intros hx HL Er. pose proof HS as (wfΣ' & hInj & translated).
  change (LazyFront.tb_ctor_of T r) with (LazyFront.tb_ctor_of tb r).
  destruct (LazyFront.tb_ctor_of tb r) as [[i k0] u] eqn:Ec.
  pose proof (img_canon_x hx HL) as Ir. rewrite <- Er in Ir.
  rewrite LazyReadbackWhnf.img_spine_nonatom in Ir by first [intros ? ? ?; discriminate|reflexivity].
  cbn [LazyReadback.il_to_tterm] in Ir. rewrite Ec in Ir.
  destruct (VGViewHolds.ctor_of_trans HS hx (eq_sym Ir)) as (l & -> & El).
  exists i, k0, u, l. split; [reflexivity|]. split; [reflexivity|].
  assert (Etas : tas = map (fun a => canonQ Γ a) l).
  { change (canonQ Γ (tConstruct i k0 u l)) with (ts 0 (trans (tConstruct i k0 u l))) in Er. cbn [trans] in Er.
    rewrite LazyReflect.tr_mkApps in Er. apply LazyReflect.mkIApps_inj in Er as [_ Er];
      [|intros ? ? ?; discriminate|rewrite LazyReflect.tr_ctor; intros ? ? ?; discriminate].
    rewrite Er, map_map. reflexivity. }
  split; [exact Etas|]. split.
  - cbn [trans] in HL. rewrite LazyReflect.lv_mkApps in HL. apply Forall_app in HL as [_ HL].
    rewrite map_map in HL. exact (VGViewHolds.Forall_concat_map_elim _ _ _ HL).
  - destruct (PCUICAlphaAdmissible.inversion_tConstruct hx) as (? & ? & ? & _ & _ & _ & hi).
    intros a Ha'. destruct (In_nth_error _ _ Ha') as [n En].
    destruct (All_nth_error _ _ _ _ _ (VGViewHolds.ctx_inst_typed hi) En) as [T' hT]. constructor. exists T'. exact hT.
Qed.

Lemma xv_actor r args : XV (Taccu (TActor r) args).
Proof.
  intros x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg] _ Hfr Het hK Ht. apply good_H2 in Hg.
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Hg as [| | | | | | |? ? Hga Hgargs|]; subst.
  assert (Hd2 : exists tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (IL.Ictor r) tas = canonQ Γ x).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst. exists tas. split; [exact Hds|reflexivity]. }
  destruct Hd2 as (tas & Hds & ETr).
  destruct (ctor_spine x B r tas hx HL ETr) as (i & k0 & u & l & -> & Ec & Etas & HLl & Htl).
  cbn [pspine_t] in Ht. cbn [pp_P strip_lazy] in Ht. rewrite Ec in Ht.
  apply ValueTreeDomain.tres_ret_inv in Ht. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  replace (VGView.cons_app args acc) with (VGViewHolds.vapp_frame args acc) by (destruct args; reflexivity).
  apply (xrvo_construct Γ t i k0 u l args acc); [|exact Hfr].
  apply (args_gw_l args l Hargs (ValueTypedViewInv.vty_accu_args _ _ _ hv) Hgargs); [rewrite <- Etas; exact Hds|exact HLl|exact Htl].
Qed.

Lemma xv_block r np bt prho fs : XV (Tblock r np bt prho fs).
Proof.
  intros x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg] _ Hfr Het hK Ht. apply good_H2 in Hg.
  inversion Hw as [| | | |? ? ? ? ? Hrho Hfs _ Hcl Hfx _ _| |]; subst.
  inversion Hg as [| | | | |? ? ? ? ? Hat Henv Hgfs| | |]; subst.
  assert (Hd2 : exists es tsf, ILLazyDecode.tdecs prho es /\ ILLazyDecode.tdecs fs tsf /\
    IL.mkIApps (IL.Ictor r) (map (ILDecode.dsubst es 0) (tblock_pars np bt) ++ tsf) = canonQ Γ x).
  { inversion Hd as [| | | | |? ? ? ? ? es tsf Hes _ Hdf E1 E2| |]; subst. exists es, tsf.
    split; [exact Hes|split; [exact Hdf|reflexivity]]. }
  destruct Hd2 as (es & tsf & Hes & Hdf & ETr).
  destruct (ctor_spine x B r _ hx HL ETr) as (i & k0 & u & l & -> & Ec & Etas & HLl & Htl).
  cbn [pspine_t] in Ht. cbn [pp_P strip_lazy] in Ht. rewrite Ec in Ht.
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (ps & Hps & Hr). apply ValueTreeDomain.tres_ret_inv in Hr. subst hK. cbn [fst snd].
  exists t. split; [apply rred_refl|]. split; [|exact Het].
  destruct (VGViewHolds.map_app_split _ _ _ _ (eq_sym Etas)) as [E1 E2].
  set (n := #|map (ILDecode.dsubst es 0) (tblock_pars np bt)|) in *.
  pose proof (ValueTreeGoodView.tres_map_t _ _ _ Hps) as Hf2.
  replace (VGView.cons_app (ps ++ fs) acc) with (VGViewHolds.vapp_frame (ps ++ fs) acc) by (destruct (ps ++ fs); reflexivity).
  apply (xrvo_construct Γ t i k0 u l (ps ++ fs) acc); [|exact Hfr].
  rewrite <- (firstn_skipn n l). apply Forall2_app.
  - (* the parameter suspensions *)
    assert (Hpars : forall p a, In p (tblock_pars np bt) -> ILDecode.dsubst es 0 p = canonQ Γ a -> In a l ->
      forall x0, ValueTreeDomain.tres (psusp_t P p prho) x0 -> gw Γ x0 a).
    { intros p a Hp Ep Ha x0 Hx0. destruct (Htl a Ha) as [(A & ha)].
      destruct (ValueTypedViewInv.vty_block_inv _ _ _ hv) as (Δb & sb & ps0 & hsb & hps0).
      assert (Htri : ttri Γ prho p).
      { clear - hsb hps0 Hp. induction hps0 as [|p1 p0 l1 l0 [hc1 [T1 ht1]] _ IH]; [destruct Hp|].
        destruct Hp as [<-|Hp]; [|exact (IH Hp)]. constructor. exists sb, Δb, p0, T1. split; [exact hsb|split; assumption]. }
      apply (psusp_g_typed Γ p prho es a A Hc (ValueTreeGood.nbs_twf0 Q _ Hrho)); [| exact Hes | | | exact Ep | exact ha | | exact Hrho | exact Htri | exact Hx0].
      - intros j v Hj Hv. apply H2_good. apply (Henv j v); [apply in_flat_map; exists p; split; assumption|exact Hv].
      - exact (proj1 (forallb_forall _ _) Hcl _ Hp).
      - exact (proj1 (forallb_forall _ _) Hfx _ Hp).
      - exact (proj1 (Forall_forall _ _) HLl a Ha). }
    assert (Hsub : forall a, In a (firstn n l) -> In a l).
    { intros a Ha. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact Ha. }
    clear - Hf2 E1 Hpars Hsub. revert E1 Hsub. generalize (firstn n l) as l1.
    induction Hf2 as [|p x0 pars ps Hx0 _ IH]; intros l1 E1 Hsub; destruct l1 as [|a l1]; try discriminate E1; [constructor|].
    cbn [map] in E1. injection E1 as Ea Es. constructor.
    + exact (Hpars p a (or_introl eq_refl) (eq_sym Ea) (Hsub a (or_introl eq_refl)) x0 Hx0).
    + apply IH; [intros p' a' Hp'; exact (Hpars p' a' (or_intror Hp'))|exact Es|intros a' Ha'; exact (Hsub a' (or_intror Ha'))].
  - (* the fields *)
    apply (args_gw_l fs (skipn n l) Hfs (ValueTypedViewInv.vty_block_fields _ _ _ hv) Hgfs).
    + rewrite E2. exact Hdf.
    + apply Forall_forall. intros a Ha. apply (proj1 (Forall_forall _ _) HLl). rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Ha.
    + intros a Ha. apply Htl. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Ha.
Qed.

(** *** Case frames *)

Lemma susps_gw rho es pars ps l1 :
  Forall2 (fun p x => ValueTreeDomain.tres (psusp_t P p rho) x) pars ps ->
  map (ILDecode.dsubst es 0) pars = map (fun a => canonQ Γ a) l1 ->
  (forall p a, In p pars -> ILDecode.dsubst es 0 p = canonQ Γ a -> In a l1 ->
     forall x0, ValueTreeDomain.tres (psusp_t P p rho) x0 -> gw Γ x0 a) ->
  Forall2 (gw Γ) ps l1.
Proof.
  intros Hf2. revert l1. induction Hf2 as [|p x0 pars ps Hx0 _ IH]; intros l1 E1 Hpars;
    destruct l1 as [|a l1]; try discriminate E1; [constructor|].
  cbn [map] in E1. injection E1 as Ea Es. constructor.
  - exact (Hpars p a (or_introl eq_refl) Ea (or_introl eq_refl) x0 Hx0).
  - apply IH; [exact Es|]. intros p' a' Hp' Ep' Ha'. exact (Hpars p' a' (or_intror Hp') Ep' (or_intror Ha')).
Qed.

Lemma case_parts_x ci pars pr brs rho es ci0 p c brs0 B Fr :
  typing Σ Γ (tCase ci0 p c brs0) B -> LV Γ (tCase ci0 p c brs0) ->
  Forall twf0 rho -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) = true ->
  ILLazyTermBase.acode k (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) ->
  (forall i w, In i (IL.fvs 0 (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs)) -> nth_error rho i = Some w -> H2 k w) ->
  ILLazyDecode.tdecs rho es -> Forall (vtwf Q) rho ->
  ∥ ∑ c' Ξ s t0 T, vtysQ Γ rho s Ξ × code_atQ Γ #|Ξ| (IL.Icase ci pars pr c' brs) t0 × typing Σ (Γ ,,, Ξ) t0 T ∥ ->
  ILDecode.switch_term es ci pars pr (ts 0 (trans c)) brs = canonQ Γ (tCase ci0 p c brs0) ->
  ValueTreeDomain.tres (pcase_frame_t P ci pars pr brs rho) Fr ->
  exists md id pv pinvs pred bv, declared_inductive Σ ci0.(ci_ind) md id /\
    Fr = FCase ci0 p.(puinst) pv (Some pinvs) (map decl_name p.(pcontext)) pred bv /\
    xrcase_of Γ ci0 p brs0 md id pv pinvs pred bv.
Proof.
  pose proof HS as (wfΣ' & hInj & translated).
  intros hr HL Hrho Hsc Hfx Hat Henv Hes Hrhov Htri Ec Hfr.
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Ele.
  pose proof Ec as Ec0.
  change (canonQ Γ (tCase ci0 p c brs0)) with (ts 0 (trans (tCase ci0 p c brs0))) in Ec.
  rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in Ec.
  unfold ILDecode.switch_term in Ec.
  pose proof (f_equal VGViewHolds.icase_ci Ec) as Eci. pose proof (f_equal VGViewHolds.icase_pars Ec) as Epars.
  pose proof (f_equal VGViewHolds.icase_pr Ec) as Epr. pose proof (f_equal VGViewHolds.icase_brs Ec) as Ebrs.
  cbn [VGViewHolds.icase_ci VGViewHolds.icase_pars VGViewHolds.icase_pr VGViewHolds.icase_brs] in Eci, Epars, Epr, Ebrs.
  injection Eci as Eci. clear Ec.
  destruct (VGViewHolds.case_leaves Q Γ HL) as (HLind & HLinst & HLpar & HLind' & HLpr & HLc & HLbr).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hr) as (ps & md & id & hd & hp & hc & hsc & hb).
  pose proof hsc as [_ wf_pred cons _ _ _ _ ind_inst _ _ _ _].
  pose proof (VGView.L_inv Q Γ FO_Γ _ HLind) as Hi1. cbn [LazyReadbackTrans.leaf_inv] in Hi1.
  pose proof (VGView.L_inv Q Γ FO_Γ _ HLinst) as Hi2. cbn [LazyReadbackTrans.leaf_inv] in Hi2.
  (* the parameters and indices *)
  unfold LazyReflect.case_pars in Epars.
  cbn [OriginSyntactic.tred_erased_predicate Ast.pparams Ast.pinvert] in Epars.
  rewrite !map_map in Epars.
  pose proof (f_equal (@length _) Epars) as Elpars. rewrite length_app, !length_map in Elpars.
  destruct (VGViewHolds.map_app_split _ _ _ _ Epars) as [EparsP EparsI]. rewrite length_map in EparsP, EparsI.
  set (n := #|pparams p|) in *.
  pose proof ind_inst as ind_inst0.
  apply VGViewHolds.ctx_inst_typed in ind_inst. apply All_app in ind_inst as [tyP tyI].
  pose proof Hsc as Hsc0. unfold ILDecode.switch_closed in Hsc0. cbn [IL.iclosed] in Hsc0.
  apply andb_prop in Hsc0 as [Hsc0 Hcbrs]. apply andb_prop in Hsc0 as [Hsc0 _].
  apply andb_prop in Hsc0 as [Hcpars Hcpr].
  pose proof Hfx as Hfx0. cbn [IL.ifix_ok] in Hfx0.
  apply andb_prop in Hfx0 as [Hfx0 Hfbrs]. apply andb_prop in Hfx0 as [Hfx0 _].
  apply andb_prop in Hfx0 as [Hfpars Hfpr].
  (* the frame *)
  assert (Hu : LazyFront.tb_inst_of T (IL.ci_inst_i ci) = (puinst p, Some #|pindices p|)).
  { rewrite Eci. cbn [IL.ci_inst_i LazyFront.cinfo_of]. transitivity (puinst p, LazyFront.ninv (OriginSyntactic.tred_erased_predicate p));
      [exact Hi2|]. unfold LazyFront.ninv. cbn. rewrite length_map. reflexivity. }
  assert (Hcio : pcase_info_of P ci = ci0).
  { rewrite Eci. unfold pcase_info_of. cbn [IL.ci_ind_i IL.ci_npar_i IL.ci_rel_i LazyFront.cinfo_of].
    change (LazyFront.tb_ind_of (LazyFront.lp_tb (pp_P P))) with (LazyFront.tb_ind_of tb). rewrite Hi1. destruct ci0; reflexivity. }
  assert (Hpn : IL.ci_pnames ci = map decl_name (pcontext p)).
  { rewrite Eci. cbn [IL.ci_pnames LazyFront.cinfo_of OriginSyntactic.tred_erased_predicate Ast.pcontext]. reflexivity. }
  unfold pcase_frame_t in Hfr. change (LazyFront.lp_tb (pp_P P)) with T in Hfr. rewrite Hu in Hfr.
  destruct (ValueTreeDomain.tres_bind _ _ _ Hfr) as (vals & Hvals & H1).
  cbn [VGView.split_pars] in H1.
  destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (pred & Hpred & H3).
  destruct (ValueTreeDomain.tres_bind _ _ _ H3) as (bv & Hbv & H4).
  apply ValueTreeDomain.tres_ret_inv in H4. subst Fr.
  pose proof (ValueTreeGoodView.tres_map_t _ _ _ Hvals) as Hv2.
  pose proof (Forall2_length Hv2) as Elv.
  (* the per-parameter typed triples, from the switch code's typing *)
  assert (Htris : forall p0, In p0 pars -> ttri Γ rho p0).
  { intros p0 Hp0. destruct Htri as [(cc & Ξ & s & t0 & T & hs & hcode & ht0)].
    destruct (ValueTypedViewInv.code_case_shape _ _ _ hcode) as (ci1 & p1 & c1 & brs1 & ->).
    destruct (ValueTypedViewInv.code_at_case _ _ _ hcode) as (cpars & _).
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht0)
      as (ps1 & md1 & id1 & hd1 & hp1 & hc1 & hsc1 & hb1).
    pose proof hsc1 as [_ _ _ _ _ _ _ ind_inst1 _ _ _ _].
    apply VGViewHolds.ctx_inst_typed in ind_inst1.
    destruct (In_nth_error _ _ Hp0) as [m Em].
    destruct (All2_nth_error_Some _ _ cpars Em) as (a1 & Ea1 & hca).
    destruct (All_nth_error _ _ _ _ _ ind_inst1 Ea1) as [A1 ha1].
    constructor. exists s, Ξ, a1, A1. split; [exact hs|split; [exact hca|exact ha1]]. }
  assert (Hsusp : forall p0 a, In p0 pars -> ILDecode.dsubst es 0 p0 = canonQ Γ a -> In a (pparams p ++ pindices p) ->
     forall x0, ValueTreeDomain.tres (psusp_t P p0 rho) x0 -> gw Γ x0 a).
  { intros p0 a Hp0 Ep0 Ha x0 Hx0.
    destruct (In_nth_error _ _ Ha) as [m Em].
    destruct (All_nth_error _ _ _ _ _ (All_app_inv _ _ _ tyP tyI) Em) as [A ha].
    apply (psusp_g_typed Γ p0 rho es a A Hc Hrho); [| exact Hes | | | exact Ep0 | exact ha | | exact Hrhov
      | exact (Htris p0 Hp0) | exact Hx0].
    - intros j v Hj Hv. apply H2_good. apply (Henv j v); [|exact Hv]. cbn [IL.fvs]. apply in_or_app. left.
      apply in_flat_map. exists p0. split; assumption.
    - exact (proj1 (forallb_forall _ _) Hcpars _ Hp0).
    - exact (proj1 (forallb_forall _ _) Hfpars _ Hp0).
    - apply in_app_iff in Ha as [Ha|Ha]; [exact (proj1 (Forall_forall _ _) HLpar a Ha)|exact (proj1 (Forall_forall _ _) HLind' a Ha)]. }
  assert (Hvals2 : Forall2 (gw Γ) vals (pparams p ++ pindices p)).
  { apply (susps_gw rho es pars vals _ Hv2); [rewrite map_app; exact Epars|exact Hsusp]. }
  (* the switch code's own case, at the same instance and with convertible parameters *)
  assert (Hcd : ∥ ∑ c' Ξ s p1 c1 brs1 T1, vtysQ Γ rho s Ξ ×
      code_atQ Γ #|Ξ| (IL.Icase ci pars pr c' brs) (tCase ci0 p1 c1 brs1) ×
      typing Σ (Γ ,,, Ξ) (tCase ci0 p1 c1 brs1) T1 × (puinst p = puinst p1) ×
      All2 (fun a a' => ∑ A, typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv a a' A)
        (pparams p ++ pindices p) (map (subst s 0) (pparams p1 ++ pindices p1)) ∥).
  { destruct Htri as [(c' & Ξ & s & t0 & T1 & hs & hcode & ht0)].
    destruct (ValueTypedViewInv.code_case_shape _ _ _ hcode) as (ci1 & p1 & c1 & brs1 & ->).
    destruct (VGViewHolds.code_case_info HS Q Γ Hc (typing_wf_local hr) hcode) as (Eci1 & Eu1 & _).
    assert (E1 : ci1 = ci0) by (rewrite <- Eci1, <- Hcio; reflexivity). rewrite E1 in hcode, ht0. clear Eci1 E1.
    rewrite Hu in Eu1. injection Eu1 as Eu1 _.
    destruct (ValueTypedViewInv.code_at_case _ _ _ hcode) as (cpars & _).
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht0)
      as (? & ? & ? & ? & _ & _ & hsc1 & _).
    pose proof hsc1 as [_ _ _ _ _ _ _ ind_inst1 _ _ _ _]. apply VGViewHolds.ctx_inst_typed in ind_inst1.
    destruct (codes_conv Hc hs Hes pars _ _ cpars ind_inst1 ltac:(rewrite map_app; exact Epars)
      (All_app_inv _ _ _ tyP tyI) (proj2 (List.Forall_app _ _ _) (conj HLpar HLind'))) as [hcv].
    constructor. exists c', Ξ, s, p1, c1, brs1, T1. exact (hs, (hcode, (ht0, (Eu1, hcv)))). }
  assert (Esplit : #|vals| - #|pindices p| = n) by (rewrite (Forall2_length Hvals2), length_app; lia).
  rewrite Esplit, Hcio, Hpn.
  exists md, id, (firstn n vals), (skipn n vals), pred, bv.
  split; [exact hd|]. split; [reflexivity|].
  pose proof (Forall2_length Hvals2) as Elvals.
  split; [|split; [|split; [|split; [|split]]]].
  - destruct (Forall2_app_inv_r _ _ Hvals2) as (l1 & l2 & H1' & H2' & ->).
    assert (El1 : #|l1| = n) by (rewrite (Forall2_length H1'); reflexivity).
    replace (firstn n (l1 ++ l2)) with l1; [exact H1'|]. rewrite <- El1, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. symmetry. apply List.app_nil_r.
  - destruct (Forall2_app_inv_r _ _ Hvals2) as (l1 & l2 & H1' & H2' & ->).
    assert (El1 : #|l1| = n) by (rewrite (Forall2_length H1'); reflexivity).
    replace (skipn n (l1 ++ l2)) with l2; [exact H2'|]. rewrite <- El1, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - (* the predicate *)
    set (Δ := case_predicate_context (ci_ind ci0) md id p) in *.
    assert (ElΔ : #|Δ| = #|pcontext p|) by exact (case_predicate_context_length (ci := ci0) wf_pred).
    assert (Ek : #|IL.ci_pnames ci| = #|Δ|) by (rewrite Hpn, length_map, ElΔ; reflexivity).
    assert (HkΔ : #|Δ| <> 0) by (unfold Δ; rewrite (case_predicate_context_length_indices (ci := ci0) wf_pred); discriminate).
    assert (Ha0 : tnest_arity pr = 0).
    { destruct pr as [| | |na A0 b0| | | | | | | |]; try reflexivity. exfalso.
      unfold ILDecode.dsubst in Epr. cbn [IL.strip IL.isubst] in Epr.
      cbn [OriginSyntactic.tred_erased_predicate Ast.preturn Ast.pcontext] in Epr.
      destruct (LazyReflect.ts_inv_lam declarations tb lvl _ (trans (preturn p)) _ _ _
        (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hp)) (eq_sym Epr))
        as (A1 & b1 & E & _).
      destruct (OriginSyntactic.tred_lambda_inv E) as (sA & sB & A2 & B2' & b2 & Eret & _).
      rewrite Eret in hp. exact (VGViewHolds.lambda_not_sort wfΣ' hInj hp). }
    unfold pcase_pred_t in Hpred. destruct #|IL.ci_pnames ci| as [|k'] eqn:Ekn; [lia|].
    apply ValueTreeDomain.tres_ret_inv in Hpred. subst pred.
    pose proof Hsc as Hsc'. unfold ILDecode.switch_closed in Hsc'.
    apply (clos_g Γ Δ _ rho es (preturn p) Hc).
    + constructor; [exact Hrhov| | |reflexivity].
      * change (IL.iclosed #|rho| (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) && IL.iclosed (S #|rho|) (VGView.lams k' pr) = true).
        rewrite Hsc', VGClosHolds.iclosed_lams. cbn [andb].
        replace (k' + S #|rho|) with (S k' + #|rho|) by lia. exact Hcpr.
      * change (IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) && IL.ifix_ok (VGView.lams k' pr) = true).
        rewrite Hfx, VGClosHolds.ifix_ok_lams. exact Hfpr.
    + apply H2_good. constructor.
      * unfold ILLazyTermBase.acode in Hat |- *. cbn [IL.atoms_of]. rewrite atoms_lams. apply (proj2 (List.Forall_app _ _ _)). split; [exact Hat|].
        cbn [IL.atoms_of] in Hat. apply Forall_app in Hat as [_ Hat]. apply Forall_app in Hat as [Hat _]. exact Hat.
      * intros j v Hj Hv. apply (Henv j v); [|exact Hv]. cbn [IL.fvs] in Hj. apply in_app_iff in Hj as [Hj|Hj]; [exact Hj|].
        rewrite fvs_lams in Hj. cbn [IL.fvs]. apply in_or_app. right. apply in_or_app. left. rewrite Ekn.
        replace (S k' + 0) with (k' + 1) by lia. exact Hj.
    + exact Hes.
    + cbn [tnest_arity]. rewrite VGClosHolds.tnest_arity_lams, Ha0. lia.
    + exact HkΔ.
    + cbn [tnest_body]. rewrite VGClosHolds.tnest_body_lams, (VGClosHolds.tnest_body_0 _ Ha0).
      destruct Hcd as [(c' & Ξ & s & p1 & c1 & brs1 & T1 & hs & hcode & ht0 & Eu1 & hcv)].
      destruct (ValueTypedViewInv.code_at_case _ _ _ hcode) as (_ & cpr & _).
      destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht0)
        as (ps1 & md1 & id1 & hd1 & hp1 & _ & hsc1 & _).
      pose proof hsc1 as [_ wf_pred1 _ _ conv_pctx1 _ _ _ _ _ _ _].
      assert (Enp1 : #|pparams p1| = context_assumptions md1.(ind_params)).
      { pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wfΣ') hd1) as [oi _].
        rewrite (onNpars oi). exact (proj1 wf_pred1). }
      assert (Hcl1 : closedn_ctx #|pparams p1| (pcontext p1)).
      { apply (ValueTypedRowsIota.IotaPcuic.closedn_ctx_upto_names conv_pctx1). rewrite Enp1.
        exact (PCUICClosed.closed_ind_predicate_context hd1 (PCUICClosedTyp.declared_minductive_closed (wfΣ := wfΣ') (proj1 hd1))). }
      rewrite (PCUICRenameTyp.case_predicate_context_eq conv_pctx1) in hp1.
      pose proof (hcs := ValueTyped.vtys_csub wfΣ' hInj hs).
      pose proof (ht1 := ValueTypedSubst.csub_typing_r wfΣ' hInj hcs ht0). cbn [subst] in ht1.
      rewrite map_app in hcv. pose proof (hcvb := case_pred_cvb hr ht1 Eu1 hcv hd).
      rewrite (VGViewHolds.subst_inst_case_predicate_context s p1 Hcl1) in hcvb.
      constructor. exists Ξ, (inst_case_predicate_context p1), s, s, (preturn p1), (tSort ps1).
      refine (hs, (hcs, (_, (hp1, hcvb)))).
      rewrite PCUICCases.inst_case_predicate_context_length. exact cpr.
    + cbn [tnest_body]. rewrite VGClosHolds.tnest_body_lams, (VGClosHolds.tnest_body_0 _ Ha0).
      rewrite <- Ek, Epr. cbn [OriginSyntactic.tred_erased_predicate Ast.preturn Ast.pcontext].
      rewrite length_map, Nat.add_0_r, <- ElΔ, <- Ek. apply rt_refl.
    + rewrite ElΔ. exact HLpr.
  - (* the number of branches *)
    rewrite <- (Forall2_length (ValueTreeGoodView.tres_map_t _ _ _ Hbv)).
    pose proof (f_equal (@length _) Ebrs) as El. unfold ILDecode.dbrs in El.
    rewrite length_map, length_combine, !length_map in El.
    pose proof (Forall2_length (LazyReflect.case_ctxs_lengths declarations tb lvl ci0 (OriginSyntactic.tred_erased_predicate p)
      (map OriginSyntactic.tred_erased_branch brs0))) as Elc. rewrite length_map in Elc. lia.
  - (* the branches *)
    intros i names b br cdecl Ebv Ebr Ecd.
    destruct (ValueTreeGoodView.f2_nth _ _ _ _ _ (Forall2_flip (ValueTreeGoodView.tres_map_t _ _ _ Hbv)) Ebv) as ([ctx bc] & Ebc & Hb1).
    cbn beta in Hb1. destruct (ValueTreeDomain.tres_bind _ _ _ Hb1) as (vb & Hvb & Hr).
    apply ValueTreeDomain.tres_ret_inv in Hr. injection Hr as <- <-. cbn [fst snd] in Hvb |- *.
    assert (Ecode : map fst ctx = map decl_name (bcontext br) /\ ILDecode.dsubst es #|ctx| bc = ts #|bcontext br| (trans (bbody br))).
    { apply (f_equal (fun l => nth_error l i)) in Ebrs. unfold ILDecode.dbrs in Ebrs.
      rewrite nth_error_map, Ebc in Ebrs. cbn in Ebrs. symmetry in Ebrs.
      destruct (LazyReflect.nth_error_combine_inv _ _ _ _ _ Ebrs) as [Ex Ey].
      rewrite !nth_error_map, Ebr in Ey. cbn in Ey. injection Ey as Ey.
      pose proof (VGViewHolds.Forall2_nth' _ _ _ i _ _ (LazyReadbackTrans.case_ctxs_names declarations tb lvl ci0
        (OriginSyntactic.tred_erased_predicate p) (map OriginSyntactic.tred_erased_branch brs0))
        ltac:(rewrite nth_error_map, Ebr; reflexivity) Ex) as En.
      cbn in En. unfold ILDecode.dctx in En. rewrite map_map in En. cbn in En.
      split; [exact En|]. rewrite length_map, Nat.add_0_r in Ey. exact (eq_sym Ey). }
    destruct Ecode as [En Ec0'].
    split; [exact En|].
    set (Δb := case_branch_context (ci_ind ci0) md p (forget_types (bcontext br)) cdecl).
    destruct hb as [wf_brs brs_ty].
    destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty Ebr) as (cd1 & Ecd1 & (he & hwb & hbody & _)).
    cbn in Ecd1. rewrite Ecd in Ecd1. injection Ecd1 as <-.
    pose proof (VGViewHolds.Forall2_nth' _ _ _ _ _ _ wf_brs Ecd Ebr) as wfb.
    assert (ElΔb : #|Δb| = #|bcontext br|) by exact (case_branch_context_length wfb).
    assert (Elctx : #|ctx| = #|Δb|) by (rewrite ElΔb, <- (length_map fst ctx), En, length_map; reflexivity).
    assert (Hclb : IL.iclosed (#|ctx| + #|rho|) bc = true /\ IL.ifix_ok bc = true).
    { pose proof (proj1 (forallb_forall _ _) Hcbrs _ (nth_error_In _ _ Ebc)) as Hq1. cbn in Hq1.
      apply andb_prop in Hq1 as [_ Hq1].
      pose proof (proj1 (forallb_forall _ _) Hfbrs _ (nth_error_In _ _ Ebc)) as Hq2. cbn in Hq2.
      apply andb_prop in Hq2 as [_ Hq2]. split; assumption. }
    assert (HLb : Forall L (LazyFront.leaves_at lvl declarations #|Δb| (trans (bbody br)))).
    { rewrite ElΔb. exact (proj1 (Forall_forall _ _) HLbr _ (nth_error_In _ _ Ebr)). }
    assert (HatB : ILLazyTermBase.acode k bc).
    { unfold ILLazyTermBase.acode in Hat |- *. cbn [IL.atoms_of] in Hat. rewrite Forall_forall in Hat |- *.
      intros g Hg0. apply Hat. apply in_app_iff. right. apply in_app_iff. right. apply in_app_iff. right.
      apply in_flat_map. exists (ctx, bc). split; [exact (nth_error_In _ _ Ebc)|cbn [fst snd]; apply in_or_app; right; exact Hg0]. }
    assert (HenvB : forall j v, In j (IL.fvs #|ctx| bc) -> nth_error rho j = Some v -> H2 k v).
    { intros j v Hj Hv. apply (Henv j v); [|exact Hv]. cbn [IL.fvs]. apply in_or_app. right. apply in_or_app. right.
      apply in_or_app. right. apply in_flat_map. exists (ctx, bc). split; [exact (nth_error_In _ _ Ebc)|].
      cbn [fst snd]. rewrite Nat.add_0_r. exact Hj. }
    rewrite Elctx in Hclb, Ec0', Hvb, HenvB. rewrite <- ElΔb in Ec0'. destruct Hclb as [Hclb Hfxb].
    destruct (Nat.eq_dec #|Δb| 0) as [E0|E0].
    + assert (EΔ : Δb = []) by (apply length_zero_iff_nil; exact E0).
      rewrite EΔ. rewrite E0 in Hvb, Hclb, Ec0', HLb. cbn [pclos_t] in Hvb.
      apply clos0_g.
      assert (hbody' : ∑ T0, typing Σ (Γ ,,, Δb) (bbody br) T0) by (eexists; exact hbody).
      rewrite EΔ in hbody'. destruct hbody' as [T0 hb0].
      apply (psusp_g_typed Γ bc rho es (bbody br) T0 Hc Hrho); [| exact Hes | exact Hclb | exact Hfxb | | exact hb0 | |
        exact Hrhov | | exact Hvb].
      * intros j v Hj Hv. apply H2_good. exact (HenvB j v ltac:(rewrite E0; exact Hj) Hv).
      * exact Ec0'.
      * exact HLb.
      * destruct Htri as [(cc & Ξ & s & t0 & T & hs & hcode & ht0)].
        destruct (ValueTypedViewInv.code_case_shape _ _ _ hcode) as (ci1 & p1 & c1 & brs1 & ->).
        destruct (ValueTypedViewInv.code_at_case _ _ _ hcode) as (_ & _ & _ & cbrs).
        destruct (All2_nth_error_Some _ _ cbrs Ebc) as (br1 & Ebr1 & hcb).
        pose proof (ValueTypedViewInv.code_case_brs_ctx _ _ _ hcode i _ _ Ebc Ebr1) as Elb1. cbn [fst] in Elb1.
        assert (E01 : #|bcontext br1| = 0) by lia.
        rewrite E01 in hcb. cbn [snd Nat.add] in hcb.
        destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht0)
          as (ps1 & md1 & id1 & hd1 & hp1 & hc1 & hsc1 & [wf_brs1 brs_ty1]).
        destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty1 Ebr1) as (cd2 & Ecd2 & (_ & _ & hbody1 & _)).
        pose proof (VGViewHolds.Forall2_nth' _ _ _ _ _ _ wf_brs1 Ecd2 Ebr1) as wfb1.
        pose proof (case_branch_context_length (ind := ci_ind ci1) (mdecl := md1) (p := p1) wfb1) as Elc1. rewrite E01 in Elc1.
        unfold case_branch_type, case_branch_type_gen in hbody1. cbn [fst] in hbody1. unfold case_branch_context in Elc1. apply length_zero_iff_nil in Elc1. rewrite Elc1 in hbody1. cbn [app_context app] in hbody1.
        constructor. eexists s, Ξ, (bbody br1), _. split; [exact hs|split; [exact hcb|exact hbody1]].
    + destruct #|Δb| as [|m] eqn:EΔb; [congruence|]. cbn [pclos_t] in Hvb.
      apply ValueTreeDomain.tres_ret_inv in Hvb. subst vb. rewrite <- EΔb.
      apply (vclos_g Δb bc rho es (bbody br)); rewrite ?EΔb.
      * discriminate.
      * exact Hrhov.
      * exact Hclb.
      * exact Hfxb.
      * exact HatB.
      * exact HenvB.
      * exact Hes.
      * exact Ec0'.
      * destruct Hcd as [(c' & Ξ & s & p1 & c1 & brs1 & T1 & hs & hcode & ht0 & Eu1 & hcv)].
        destruct (ValueTypedViewInv.code_at_case _ _ _ hcode) as (_ & _ & _ & cbrs).
        destruct (All2_nth_error_Some _ _ cbrs Ebc) as (br1 & Ebr1 & hcb). cbn [snd] in hcb.
        destruct (ValueTypedRowsIota.case_branch_facts wfΣ' ht0 Ebr1) as [[A1 hb1] hcl1].
        pose proof (hcs := ValueTyped.vtys_csub wfΣ' hInj hs).
        pose proof (ht1 := ValueTypedSubst.csub_typing_r wfΣ' hInj hcs ht0). cbn [subst] in ht1.
        assert (Ebr1' : nth_error (map_branches_k (subst s) Datatypes.id 0 brs1) i = Some (map_branch_k (subst s) Datatypes.id 0 br1))
          by (rewrite List.nth_error_map, Ebr1; reflexivity).
        rewrite map_app in hcv. pose proof (hcvb := case_br_cvb hr ht1 Eu1 hcv (conj hd Ecd) Ebr Ebr1').
        rewrite (ValueTypedRowsIota.IotaPcuic.subst_inst_case_branch_context s p1 br1 hcl1) in hcvb.
        constructor. exists Ξ, (inst_case_branch_context p1 br1), s, s, (bbody br1), A1.
        refine (hs, (hcs, (_, (hb1, hcvb)))).
        rewrite PCUICCases.inst_case_branch_context_length. destruct hcb as (e1 & e2 & e3).
        split; [exact e1|split; [exact e2|exact e3]].
      * exact HLb.
  - (* the code *)
    assert (Hcode : forall x0, ILDecode.switch_term es ci pars pr (canonQ Γ x0) brs = canonQ Γ (tCase ci0 p x0 brs0)).
    { intros x0. clear - Ec0. change (canonQ Γ (tCase ci0 p x0 brs0)) with (ts 0 (trans (tCase ci0 p x0 brs0))).
      change (canonQ Γ (tCase ci0 p c brs0)) with (ts 0 (trans (tCase ci0 p c brs0))) in Ec0.
      rewrite OriginSyntactic.tred_trans_case, LazyReflect.tr_case in Ec0 |- *.
      unfold ILDecode.switch_term in Ec0 |- *. injection Ec0. intros. f_equal; assumption. }
    unfold pcase_pred_t in Hpred.
    assert (Hk1 : #|IL.ci_pnames ci| <> 0).
    { rewrite Hpn, length_map, <- (case_predicate_context_length (ci := ci0) wf_pred),
        (case_predicate_context_length_indices (ci := ci0) wf_pred). discriminate. }
    destruct #|IL.ci_pnames ci| as [|k'] eqn:Ekn; [congruence|].
    apply ValueTreeDomain.tres_ret_inv in Hpred. subst pred.
    exists ci, pars, pr, brs, rho, es. split; [reflexivity|]. split; [exact Hrho|]. split; [exact Hes|].
    split; [exact Hcode|]. split; [exact Hrhov|]. exact Htri.
Qed.

Lemma xv_switch ci pars pr w brs rho args : XV w -> XV (Taccu (TAswitch ci pars pr w brs rho) args).
Proof.
  intros IH x acc t [(_ & Hw & Hd & HL & [((B & hx) & (rv & Bv & hv))]) Hg] _ Hfr Het hK Ht.
  pose proof HS as (wfΣ' & hInj & translated).
  apply good_H2 in Hg. pose proof (Hvargs := ValueTypedViewInv.vty_accu_args _ _ _ hv).
  destruct (ValueTypedViewInv.vty_accu_atom _ _ _ hv ltac:(discriminate) ltac:(discriminate)) as (ta0 & hta0).
  destruct (ValueTypedUnfold.vatom_switch_inv _ _ _ hta0) as (cc & Ξ & sΞ & t0 & T0 & tsc & Tsc & hsΞ & hcode & ht0 & hsc & _).
  assert (Htri : ∥ ∑ c' Ξ s t0 T, vtysQ Γ rho s Ξ × code_atQ Γ #|Ξ| (IL.Icase ci pars pr c' brs) t0
    × typing Σ (Γ ,,, Ξ) t0 T ∥) by (constructor; exists cc, Ξ, sΞ, t0, T0; split; [exact hsΞ|split; [exact hcode|exact ht0]]).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | | | |? ? ? ? ? ? Hw' Ht' _ Hrho Hsc Hfx|]; subst.
  inversion Hg as [| | | | | | |? ? Hga Hgargs|]; subst.
  inversion Hga as [| | | | | |? ? ? ? ? ? Hgw Hat Henv|]; subst.
  assert (Hd2 : exists tw es tas, ILLazyDecode.tdec w tw /\ ILLazyDecode.tdecs rho es /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (ILDecode.switch_term es ci pars pr tw brs) tas = canonQ Γ x).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2].
    inversion Hda as [| | | | | |? ? ? ? ? ? tv es Hdv Hes _ E3 E4|]; subst.
    exists tv, es, tas. split; [assumption|]. split; [assumption|]. split; [assumption|]. first [reflexivity|assumption]. }
  destruct Hd2 as (tw & es & tas & Hdw & Hes & Htas & ETr).
  destruct (spine_of x B _ _ hx HL ETr ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E)
    ltac:(intros ? E; unfold ILDecode.switch_term in E; discriminate E)) as (th & targs & Es & Hna & Eh & Etas & pfh & HLh & HLa).
  unfold ILDecode.switch_term in Eh.
  destruct (LazyEngineFrag.ts_inv_case declarations tb lvl 0 th _ _ _ _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (ci0 & p0 & c0 & brs0 & -> & Ec0 & _).
  destruct (spine_pcuic x B _ targs hx Es Hna I HLa) as (h & spine & U & -> & eh & ess & hh & HLs & Ecs).
  destruct (OriginSyntactic.tred_case_inv eh) as (p & c & brs1 & -> & _ & Ec1 & _). subst c0.
  assert (ETc : ILDecode.switch_term es ci pars pr (ts 0 (trans c)) brs = canonQ Γ (tCase ci0 p c brs1)).
  { change (canonQ Γ (tCase ci0 p c brs1)) with (ts 0 (trans (tCase ci0 p c brs1))). rewrite eh, <- Ec0. unfold ILDecode.switch_term. exact (eq_sym Eh). }
  rewrite <- eh in HLh.
  destruct (VGViewHolds.case_leaves Q Γ HLh) as (HLind & _ & _ & _ & _ & HLc & _).
  pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh) as hc.
  assert (Hscr : gw Γ w c).
  { split; [|apply H2_good; exact Hgw]. split; [exact Hc|]. split; [exact Hw'|].
    split; [change (canonQ Γ c) with (ts 0 (trans c)); rewrite <- Ec0; exact Hdw|]. split; [exact HLc|].
    constructor. split; [eexists; exact hc|exists tsc, Tsc; exact hsc]. }
  assert (Hframes : xframes_of Γ (tCase ci0 p c brs1) (VGView.cons_app args acc) t).
  { apply (frame_app_x Γ args spine); [|exact Hfr].
    apply (args_gw _ _ _ spine args hx eq_refl Hargs Hvargs Hgargs); [|exact HLs]. rewrite <- Ecs, <- Etas. exact Htas. }
  cbn [pspine_t phead_val] in Ht |- *.
  destruct (pfrozen P ci).
  - (* frozen: the match is the head *)
    destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (hd0 & Hhd & Hr). apply ValueTreeDomain.tres_ret_inv in Hr. subst hK.
    unfold pcase_head_t in Hhd. destruct (ValueTreeDomain.tres_bind _ _ _ Hhd) as (Fr & HFr & Hr).
    apply ValueTreeDomain.tres_ret_inv in Hr. subst hd0.
    destruct (case_parts_x ci pars pr brs rho es ci0 p c brs1 U Fr hh HLh (ValueTreeGood.nbs_twf0 Q _ Hrho) Hsc Hfx Hat Henv Hes Hrho Htri ETc HFr)
      as (md & id & pv & pinvs & pred & bv & hd & -> & Hco).
    cbn [fst snd]. exists t. split; [apply rred_refl|]. split; [|exact Het].
    apply (xrvo_head Γ t (tCase ci0 p c brs1)); [|exists (tCase ci0 p c brs1), t; split; [|split; [apply ValueTypedChain.rredc_refl|split; assumption]]|exact Hframes].
    + apply (xrho_case Γ ci0 p c brs1 md id); assumption.
    + split; [|apply H2_good; constructor; [exact Hga|intros ? []]]. split; [exact Hc|].
      split; [constructor; [exact Ha|constructor]|]. split.
      { rewrite <- ETc, <- Ec0. exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_switch _ _ _ _ _ _ _ _ Hdw Hes Hsc)
          ILLazyDecode.tds_nil). }
      split; [exact HLh|]. constructor. split; [eexists; exact hh|].
      exact (ValueTypedViewInv.vty_accu_head _ _ _ hv ltac:(discriminate) ltac:(discriminate)).
  - (* relevant: descend into the scrutinee *)
    destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (Fr & HFr & Hr).
    destruct (case_parts_x ci pars pr brs rho es ci0 p c brs1 U Fr hh HLh (ValueTreeGood.nbs_twf0 Q _ Hrho) Hsc Hfx Hat Henv Hes Hrho Htri ETc HFr)
      as (md & id & pv & pinvs & pred & bv & hd & -> & Hco).
    apply (IH c (FCase ci0 (puinst p) pv (Some pinvs) (map decl_name (pcontext p)) pred bv :: VGView.cons_app args acc) t Hscr Ht'); [|exact Het|exact Hr].
    apply xxfr_case with (brs := brs1) (mdecl := md) (idecl := id); [exact hd|exact Hco|exact Hframes].
Qed.

(** *** Partial applications of λ-nests: the readback route (LAZY_URP_NOFUEL §2.10.3) *)

Lemma drop_lams_lam : forall n t, n < tnest_arity t -> exists na A b, LazyReadback.drop_lams n t = IL.Ilam na A b.
Proof.
  induction n as [|n IH]; intros t H; destruct t as [| | |na A b| | | | | | | |]; cbn in H |- *; try lia.
  - eauto.
  - apply IH. lia.
Qed.

(** The domain's typed environment: the closure's (resp. the fixpoint body's) own environment
    extended by the arguments, from the partial application's [vty]. *)
Lemma lam_dom_ty e s Δ c t1 B1 na A b :
  ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ e s Δ ->
  ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| c t1 -> typing Σ (Γ ,,, Δ) t1 B1 -> c = IL.Ilam na A b ->
  ∥ ∑ s Δ t0 A0, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ e s Δ ×
    ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| A t0 × typing Σ (Γ ,,, Δ) t0 A0 ∥.
Proof.
  intros hs hc ht ->. pose proof HS as (wfΣ' & _ & _).
  destruct (VGViewHolds.code_lam_dom Q Γ hc) as (sA & sB & A0 & B0 & b0 & -> & hcA & _).
  destruct (PCUICAlphaAdmissible.inversion_tLambda (wfΣ := wfΣ') ht) as (hA & _ & _). pose proof (hA' := unlift_TypUniv hA).
  constructor. exists s, Δ, A0, (tSort sA). split; [exact hs|split; [exact hcA|exact hA']].
Qed.

(** A λ-headed partial application: the head is reached from [x] by the β (and ι) steps of
    [canon_ired_cnb] (non-block); the domain child is the domain code suspended over the extended
    environment (GF-4, [cClosure.ml:798-815]). *)
Lemma lam_pap_x w x acc t na A b env es hK :
  gw Γ w x -> ppap_dom_t P w = psusp_t P A env -> Forall (vtwf Q) env ->
  ILLazyTerm.envh (good k) (IL.fvs 0 A) env -> ILLazyDecode.tdecs env es ->
  IL.iclosed #|env| A = true -> IL.ifix_ok A = true ->
  ILRed.ired_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q))
    (LazyFront.lp_F (vp_P Q)) (canonQ Γ x) (ILDecode.dsubst es 0 (IL.Ilam na A b)) ->
  ∥ ∑ s Δ t0 A0, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ env s Δ ×
    ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| A t0 × typing Σ (Γ ,,, Δ) t0 A0 ∥ ->
  xframes_of Γ x acc t -> epo Γ t ->
  ValueTreeDomain.tres (orec_bind (ppap_dom_t P w) (fun dv => o_ret (HLambda na dv w, acc))) hK ->
  exists r0, rred Γ t r0 /\ xrview_of Γ r0 (fst hK) (snd hK) w /\ epo Γ r0.
Proof.
  intros Hx Ep Hwe He Hes Hcl Hfx HR Hty Hfr Het Ht. pose proof HS as (wfΣ' & hInj & translated).
  pose proof Hx as [(_ & Hw & Hd & HL & [((B & hx) & _)]) _].
  destruct (VGOps.inst_at HS Q Γ Hc wΓ) as [FO Emr]. rewrite Emr in HR.
  destruct (ValueRepNb.canon_ired_cnb wfΣ' hInj translated Γ _ _ _ _ _ _ FO hx HL HR) as [(x' & Ex' & rr & hx' & HLx')].
  rewrite ILStepCalc.dsubst_lam in Ex'.
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 (trans x') _ _ _
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_x hx')) (eq_sym Ex')) as (A0 & b0 & Etr & EA & _).
  destruct (OriginSyntactic.tred_lambda_inv Etr) as (sA & sB & A1 & B1 & b1 & -> & -> & _).
  destruct (ValueTreeDomain.xframes_ctx (Σ := Σ) (declarations := declarations) Q gw Hfr) as (C & -> & fC & _ & nC & cC & lC).
  pose proof (rc0 := ValueTypedChain.rredc_of_nb wfΣ' hInj rr).
  pose proof (rc := cC wfΣ' _ _ rc0).
  assert (rn : rred Γ (C x) (C (tLambda na sA sB A1 B1 b1))).
  { clear -rr nC. induction rr as [t|t u w r _ IH]; [constructor; apply Red1aNb.rnb_refl|].
    destruct (nC _ _ (sq r)) as [r']. destruct IH as [IH]. constructor. exact (Red1aNb.rnb_step _ _ _ _ _ r' IH). }
  rewrite Ep in Ht. destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (dv & Hdv & Hr').
  apply ValueTreeDomain.tres_ret_inv in Hr'. subst hK. cbn [fst snd].
  exists (C (tLambda na sA sB A1 B1 b1)). split; [exact rn|]. split.
  2:{ destruct Het as [(T & [hT]) HLt]. split; [|exact (lC _ HLt HLx')].
      destruct (proj2 rc T hT) as [(hT' & _)]. exists T. constructor. exact hT'. }
  apply (xrvo_head Γ (C (tLambda na sA sB A1 B1 b1)) (tLambda na sA sB A1 B1 b1)); [|exists x, (C x); split; [exact Hx|split; [exact rc0|split; assumption]]|exact (fC _)].
  apply xrho_lambda.
  pose proof HLx' as HL0. cbn [trans] in HL0. rewrite LazyReflect.lv_lam in HL0. apply Forall_app in HL0 as [HLA _].
  destruct (PCUICAlphaAdmissible.inversion_tLambda hx') as (hA & _ & _). pose proof (unlift_TypUniv hA) as hA'. cbn in hA'.
  apply (psusp_g_typed Γ A env es A1 (tSort sA) Hc (ValueTreeGood.nbs_twf0 Q _ Hwe) He Hes Hcl Hfx
    ltac:(rewrite EA; first [reflexivity|apply LazyReflect.strip_tr]) hA' HLA Hwe Hty _ Hdv).
Qed.

Lemma xv_pap f args skip : XV (Tpap f args skip).
Proof.
  intros x acc t Hx Hnt Hfr Het hK Ht. pose proof HS as (wfΣ' & hInj & _).
  pose proof Hx as [(_ & Hw & Hd & _ & [(_ & (r & B & h))]) Hg].
  pose proof Hw as Hw0.
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct f as [c rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
  - (* a closure *)
    destruct Hpap as (-> & _ & Hlt).
    destruct (drop_lams_lam _ _ Hlt) as (na & A & b & Edl).
    destruct (ValueTreeGoodView.pap_dom_parts Q Hrf Mr HMr _ k _ _ Hw0 (good_H2 _ _ Hg) Hd)
      as [Ep|(env & es & na' & A' & b' & Ep & Hsh & Hwe & He & Hes & Hcl & Hfx & _ & HR)].
    { unfold ppap_dom_t in Ep. rewrite Edl in Ep. discriminate Ep. }
    destruct Hsh as [(c' & rho' & args' & Ev & Edl' & ->)|(? & ? & ? & ? & ? & Ev & _)]; [|discriminate Ev].
    injection Ev as <- <- <-. rewrite Edl in Edl'. injection Edl' as <- <- <-.
    destruct (ValueTypedRowsCase.pap_dom_clos wfΣ' hInj (vp_decls Q) (vtbd Q) (vL Q) h Hlt) as (s & Δ & t1 & B1 & hs & hc1 & ht1 & _).
    cbn [pspine_t phead_val] in Ht |- *. rewrite Edl in Ht.
    exact (lam_pap_x _ x acc t na A b _ es hK Hx Ep Hwe He Hes Hcl Hfx HR (lam_dom_ty _ _ _ _ _ _ na A b hs hc1 ht1 Edl) Hfr Het Ht).
  - destruct skip; [|exact (xv_pap_fix mfix rho i args x acc t Hx Hnt Hfr Het hK Ht)].
    destruct Hpap as (d & Ed & _ & Hrel & _ & (a & Ea & Hca) & Hlt).
    destruct (drop_lams_lam _ _ Hlt) as (na & A & b & Edl).
    pose proof (nth_error_Some_length Ea) as Hra.
    destruct (ValueTreeGoodView.pap_dom_parts Q Hrf Mr HMr _ k _ _ Hw0 (good_H2 _ _ Hg) Hd)
      as [Ep|(env & es & na' & A' & b' & Ep & Hsh & Hwe & He & Hes & Hcl & Hfx & _ & HR)].
    { unfold ppap_dom_t in Ep. rewrite Ed, Edl in Ep. discriminate Ep. }
    destruct Hsh as [(? & ? & ? & Ev & _)|(mfix' & rho' & i' & args' & d' & Ev & Ed' & Edl' & ->)]; [discriminate Ev|].
    injection Ev as <- <- <- <-. rewrite Ed in Ed'. injection Ed' as <-. rewrite Edl in Edl'. injection Edl' as <- <- <-.
    destruct (ValueTypedRowsCase.pap_dom_fix wfΣ' hInj (vp_decls Q) (vtbd Q) (vL Q) h Ed Hrel Ea Hca Hra Hlt)
      as (s & Δ & t1 & B1 & hs & hc1 & ht1 & _).
    cbn [pspine_t phead_val] in Ht |- *. rewrite Ed, Edl in Ht.
    exact (lam_pap_x _ x acc t na A b _ es hK Hx Ep Hwe He Hes Hcl Hfx HR (lam_dom_ty _ _ _ _ _ _ na A b hs hc1 ht1 Edl) Hfr Het Ht).
Qed.

(** *** Every value *)

Lemma xv_all : forall w, XV w.
Proof.
  apply (ValueTreeGoodView.sok_tv_ind XV (fun a => forall args, XV (Taccu a args))).
  - intros t rho. exact (xv_clos t rho).
  - intros f _ args skip. exact (xv_pap f args skip).
  - intros mfix rho i. exact (xv_fix mfix rho i).
  - intros o th. exact (xv_thunk o th).
  - intros r np bt prho fs. exact (xv_block r np bt prho fs).
  - intros na vA _ vB _. exact (xv_tprod na vA vB).
  - intros a IHa args. exact (IHa args).
  - exact xv_bot.
  - intros g args. exact (xv_id g args).
  - intros r args. exact (xv_actor r args).
  - intros w _ args. exact (xv_aclos w args).
  - intros na d A b rho args. exact (xv_alet na d A b rho args).
  - intros r IHr fp _ args. exact (xv_afix r fp args IHr).
  - intros p w IHw args. exact (xv_proj p w args IHw).
  - intros ci pars pr w IHw brs rho args. exact (xv_switch ci pars pr w brs rho args IHw).
  - intros w IHw args. exact (xv_aapp w args IHw).
Qed.

End Spine.
End Fuel.

(** ** 5. [H_view_ok_g] *)

Theorem H_view_ok_g : H_view_g_spec.
Proof.
  intros Γ v w r (Γ' & r' & Hv) Hg Hw. split.
  - exact (ValueTreeGoodView.view_domain_g HS hInjA snA Q Hrf sn Γ w r Hw).
  - intros hK Ht.
    destruct (proj2 (ValueTreeGood.H_whnf_ok_g HS hInjA snA Q Hrf sn Γ' v r' Hv) w Hg) as (_ & Hnt).
    pose proof Hw as [(Hc & _ & _ & HL & [((B & hr) & _)]) _].
    pose proof (typing_wf_local hr) as wΓ.
    unfold pview_t in Ht.
    destruct (ValueTreeGood.tables_eq Q Hrf 0) as (Mr & _ & _ & HMr).
    destruct (xv_all Mr HMr Γ Hc wΓ w r [] r Hw Hnt (xxfr_nil Γ r)
      (conj (ex_intro _ B (sq hr)) HL) hK Ht) as (r0 & rr & Hvo & He).
    exists r0. split; [pose proof HS as (wfΣ0 & hInj0 & _); exact (VGReduct.rred_rredc wfΣ0 hInj0 rr)|split; [exact Hvo|exact He]].
Qed.


End Exact.
