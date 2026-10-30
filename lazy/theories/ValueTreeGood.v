(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGood.v — WP-U7f3i (plan [LAZY_URP_NOFUEL.md] §2.8 (2)), PARTIAL
    Gate [lazy/gates/WP-U7f3i.md] (STOP recorded there).

    §1 The plain facts of the [ValueTreeDomain] interface that are not
       domain facts: [H_wit_lift] and [H_fresh] (proved, statements as in
       [ValueTreeDomain.v]).
    The [good] invariant of §2.8 (2) is NOT defined here: it is false on the
    lazy engine's values (G-mix, see the gate file and the probe
    [gates/u7f3i/wp_u7f3i_stop.v]). *)
From Stdlib Require Import List Arith Lia Relations Transitive_Closure.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICWeakeningTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyReflect.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGClosHolds VGReduct ValueTreeDomain.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From IL2 Require GIdx ILLazyTerm ILLazyTermBase ILLazyTermInst ILLazyTermOk ILLazyGext ILLazyMono ILLazyTree ILLazyOrd Thunk.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall ValueTreeEngine ValueTreeOps ValueTableSN ValueTreeVerdict
  ValueLoadDomain VGOps VGWhnf Normalization NormalizationNb LazyFrontOk LazyFrontTotal ValueDepth ValueTreeOpsDomain ValueRep
  ValueWhnf LazyEngineProofs LazyReadbackFacts.
From IL2 Require ILLazySound ILLazyDecode ILDecode.
From MetaRocq.Lazy Require Import VGTree.
From MetaRocq.Lazy Require ValueOrigin.

Set Default Goal Selector "!".

Section Plain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

(** **H_wit_lift**: [VGInstance.holds_lift] for exact witnesses. *)
Theorem H_wit_lift_ok Q : H_wit_lift_spec (Σ := Σ) (rwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ Δ v r (Hc & Htw & Hd & HL & [((B & hr) & (r' & B' & hv))]) HΔ wfx.
  pose proof HS as (wfΣ & hInj & translated).
  pose proof (VGClosHolds.HE HS) as HE.
  pose proof (vctx_len Hc) as Hle.
  assert (Ek : (#|Γ ,,, Δ| - #|vp_ctx Q| = #|Δ| + (#|Γ| - #|vp_ctx Q|))%nat) by (rewrite app_context_length; lia).
  split; [exact (vctx_ok_app Q Γ Δ Hc HΔ)|]. split; [exact Htw|]. split; [|split].
  - assert (Ecode : canon (decls := declarations) (vtbd Q #|Γ|) (trans r) =
                    canon (decls := declarations) (vtbd Q #|Γ ,,, Δ|) (trans (lift0 #|Δ| r))).
    { unfold canon, vtbd. rewrite Ek, OriginSyntactic.tred_trans_lift. symmetry.
      exact (ValueDepth.tr_lift2 declarations HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) _ _ _ _ _ _
        (ValueDepth.tb_at_shift (LazyFront.lp_tb (vp_P Q)) (LazyFront.lp_ngi (vp_P Q)) _ #|Δ|)). }
    rewrite <- Ecode. exact Hd.
  - unfold vL in *. rewrite Ek, OriginSyntactic.tred_trans_lift, (ValueDepth.lv_lift_sh declarations HE _ _ 0).
    apply LazyReflect.Forall_map_intro. apply Forall_forall. intros l Hl. apply ValueDepth.L_at_shift.
    exact (proj1 (Forall_forall _ _) HL l Hl).
  - constructor. split; [exists (lift0 #|Δ| B); exact (weakening Σ _ Δ r B wfΣ wfx hr)|].
    exists (lift0 #|Δ| r'), (lift0 #|Δ| B'). exact (VGInstance.vty_lift_at HS Q Γ Δ v r' B' Hc wfx hv).
Qed.

(** **H_fresh**: [VGInstance.fresh_holds] at the [i]-th binder of [Δ]. *)
Theorem H_fresh_ok Q : H_fresh_spec (Σ := Σ) (declarations := declarations) Q (rwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ Δ i Hc HΔ wfx Hi. pose proof (vctx_len Hc) as Hle. pose proof Hc as (Ed & Er & _).
  set (k := (#|Γ ,,, Δ| - #|vp_ctx Q|)).
  assert (Ek : k = #|Δ| + (#|Γ| - #|vp_ctx Q|)) by (unfold k; rewrite app_context_length; lia).
  assert (Eg : LazyFront.tb_atom (vtbd Q #|Γ ,,, Δ|) (LazyFront.AHyp (#|Δ| - 1 - i)) =
               GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P Q)) (#|Γ| + i - #|vp_ctx Q|)).
  { unfold vtbd. fold k. rewrite ValueDepth.tb_at_binder by lia. f_equal. lia. }
  split; [exact (vctx_ok_app Q Γ Δ Hc HΔ)|]. split; [|split; [|split]].
  - constructor; [|constructor]. constructor. unfold vF. destruct (vp_delta Q); [|reflexivity].
    rewrite (f_F Q Er). cbn. rewrite (f_body_add Q Er). reflexivity.
  - cbn [trans]. unfold canon. rewrite LazyReflect.tr_rel. cbn [Nat.ltb]. rewrite Nat.sub_0_r, Eg.
    change (IL.Iatom (GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P Q)) (#|Γ| + i - #|vp_ctx Q|)))
      with (IL.mkIApps (IL.Iatom (GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P Q)) (#|Γ| + i - #|vp_ctx Q|))) []).
    constructor; constructor.
  - cbn [trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left. lia.
  - destruct (nth_error Δ (#|Δ| - 1 - i)) as [d|] eqn:Ed'.
    2:{ apply nth_error_None in Ed'. lia. }
    assert (ht : typing Σ (Γ ,,, Δ) (tRel (#|Δ| - 1 - i)) (lift0 (S (#|Δ| - 1 - i)) (decl_type d))).
    { apply type_Rel; [exact wfx|]. unfold app_context. rewrite nth_error_app1 by lia. exact Ed'. }
    constructor. split; [eexists; exact ht|].
    (* the fresh accumulator's [vty] ([VGClosHolds.vfresh_vty_all]'s slot) *)
    exists (tRel (#|Δ| - 1 - i)), (lift0 (S (#|Δ| - 1 - i)) (decl_type d)).
    change (tRel (#|Δ| - 1 - i)) with (mkApps (tRel (#|Δ| - 1 - i)) []). unfold vfresh.
    apply ValueTyped.vty_accu; [|constructor|exact ht].
    apply (ValueTyped.va_id _ _ _ _ _ _ _ (lift0 (S (#|Δ| - 1 - i)) (decl_type d))); [reflexivity| |exact ht].
    split; [|split].
    + unfold ValueTyped.tsd. cbn [mkApps trans]. rewrite LazyReflect.tr_rel. cbn [Nat.ltb]. rewrite Nat.sub_0_r, Eg.
      reflexivity.
    + cbn [mkApps trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left. lia.
    + reflexivity.
Qed.

End Plain.


(** ** 2. The lazy instance of the G-mix halting theory (LAZY_URP_NOFUEL §2.9 (2))

    The thunk table is the program's δ-on table [vp_Gon Q] itself, CONSTANT
    in the table fuel (deviation from §2.9 (2)'s [Gt M := tlink lp_F … lp_ng M],
    recorded in [WP-U7f3i.md]): [refuel Q] gives [vp_Gon Q = tlink lp_F … lp_ng M]
    for UNBOUNDEDLY many [M], not for all large [M], so a value holding a slot
    of [vp_Gon Q] is [hh2_gthunk_t]-good at the constant table at every [M],
    while at [tlink lp_F … lp_ng M] it would need the slot's forcing to be
    eventually constant in [M].  The machine table of the lazy engine
    ([vF Q = nodelta lp_F]) has accumulator slots only and does not depend on
    the fuel ([tlink_nd_eq]). *)

Section Swap.
Import IL ILRed ILMachine ILLazyMachine GIdx.

Lemma tlink_nd_eq F mr gcode k M M' : (forall g, f_delta F g = false) ->
  tlink F mr gr_none hk_none gcode k M = tlink F mr gr_none hk_none gcode k M'.
Proof.
  intros Hd. unfold tlink. generalize (@PLeaf tvalue) as G. induction (gidx_seq k) as [|g l IH]; intros G; [reflexivity|].
  cbn [fold_left].
  assert (E : tlink_slot F mr gr_none hk_none gcode M G g = tlink_slot F mr gr_none hk_none gcode M' G g) by (unfold tlink_slot; rewrite Hd; reflexivity).
  rewrite E. apply IH.
Qed.

(** Goodness moves to another machine table and a bigger bound when every
    global thunk of the first table is one of the second or of the thunk
    table. *)
Lemma hh2_swap_all G1 G2 Gt k1 k2 : k1 <= k2 ->
  (forall g p e th, gget G1 g = Some (Tthunk (Some g, p, e) th) ->
     gget G2 g = Some (Tthunk (Some g, p, e) th) \/
     (gidx_to_nat g < k2 /\ gget Gt g = Some (Tthunk (Some g, p, e) th))) ->
  (forall v, ILLazyTerm.hh2 G1 Gt k1 v -> ILLazyTerm.hh2 G2 Gt k2 v) /\
  (forall a, ILLazyTerm.hh2_atom G1 Gt k1 a -> ILLazyTerm.hh2_atom G2 Gt k2 a).
Proof.
  intros Hk Hs.
  assert (Ac : forall t, ILLazyTermBase.acode k1 t -> ILLazyTermBase.acode k2 t)
    by (intros t; apply ILLazyTermBase.acode_mono, Hk).
  apply (ILLazyTerm.hh2_mutind G1 Gt k1 (fun v _ => ILLazyTerm.hh2 G2 Gt k2 v)
           (fun a _ => ILLazyTerm.hh2_atom G2 Gt k2 a)); intros.
  all: try solve [econstructor; eauto].
  all: first
    [ solve [match goal with Hf : Forall (ILLazyTermBase.acode _) _ |- _ => constructor; [|assumption|assumption]; apply Forall_forall; intros x Hx; apply Ac; exact (proj1 (Forall_forall _ _) Hf x Hx) end]
    | solve [apply ILLazyTerm.hh2_gthunk_t; [lia|assumption]]
    | match goal with E : _ |- _ => pose proof (Hs _ _ _ _ E) as HH; case HH; clear HH; intros HH;
        [apply ILLazyTerm.hh2_gthunk; exact HH|apply ILLazyTerm.hh2_gthunk_t; apply HH] end ].
Qed.

Lemma hh2_swap G1 G2 Gt k1 k2 v : k1 <= k2 ->
  (forall g p e th, gget G1 g = Some (Tthunk (Some g, p, e) th) ->
     gget G2 g = Some (Tthunk (Some g, p, e) th) \/
     (gidx_to_nat g < k2 /\ gget Gt g = Some (Tthunk (Some g, p, e) th))) ->
  ILLazyTerm.hh2 G1 Gt k1 v -> ILLazyTerm.hh2 G2 Gt k2 v.
Proof. intros Hk Hs. apply (hh2_swap_all G1 G2 Gt k1 k2 Hk Hs). Qed.

(** The graph value of an evaluator call is the fuelled machine at every large fuel. *)
Lemma ev_graph_fuel F mr c w : PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cev F mr c) w ->
  exists n0, forall n, n0 <= n -> ILLazyTree.ev_fuelled F mr n c = w.
Proof.
  intros Hg. destruct (PartialLazyFuel.graph_fuel_exact ValueTreeEngine.ebody ValueCall.ebot _ _ Hg) as [N0 HN0].
  exists N0. intros n Hn. rewrite <- (ILLazyTree.ev_fuel_eq ValueTreeEngine.ebody ValueTreeOps.ebody_ev F mr N0 n c).
  apply HN0; lia.
Qed.

End Swap.

(** ** 3. [good] and [gwit] *)

(** [good Q k v]: [v] is [hh2]-good at the machine table of [Q] of size [k]
    (fresh atoms below [k]) and the thunk table [vp_Gon Q], from some table
    fuel on.  For the lazy engine the machine table does not depend on the
    fuel ([good_nd]). *)
Definition good (Q : vprog) (k : nat) (v : ILLazyMachine.tvalue) : Prop :=
  exists M0, forall M, M0 <= M ->
    ILLazyTerm.hh2 (ILLazyMachine.tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) ILLazyMachine.gr_none ILLazyMachine.hk_none (LazyFront.lp_gcode (vp_P Q)) k M)
      (vp_Gon Q) k v.

Section Good.
Import IL ILRed ILMachine ILLazyMachine GIdx.

Lemma good_k_mono Q k k' v : k <= k' -> good Q k v -> good Q k' v.
Proof.
  intros Hk [M0 H]. exists M0. intros M HM.
  apply (hh2_swap (tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k M)
                  (tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k' M) (vp_Gon Q) k k');
    [exact Hk| |exact (H M HM)].
  intros g p e th E. left. pose proof (ILLazyTermBase.gget_tlink_some _ _ gr_none hk_none _ _ _ _ _ E) as Hl.
  rewrite <- (ILLazyTermBase.gget_tlink_prefix _ _ gr_none hk_none _ k k' M g Hl Hk). exact E.
Qed.

Lemma good_strip Q Q' : ValueCall.strip_lazy Q' = ValueCall.strip_lazy Q -> good Q' = good Q.
Proof.
  intros E. pose proof (f_equal ValueCall.pp_P E) as E1. pose proof (f_equal ValueCall.pp_delta E) as E2.
  pose proof (f_equal ValueCall.pp_Gon E) as E3. cbn in E1, E2, E3.
  unfold good, vF. rewrite E1, E2, E3. reflexivity.
Qed.

Lemma good_fresh Q k g : good Q k (Taccu (TAid g) []).
Proof. exists 0. intros M _. constructor; [constructor|intros x []]. Qed.

Lemma good_nd Q k v : vp_delta Q = false ->
  good Q k v <-> ILLazyTerm.hh2 (tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k 0) (vp_Gon Q) k v.
Proof.
  intros Hd. assert (E : forall M, tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k M =
                                 tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k 0).
  { intros M. apply tlink_nd_eq. intros g. rewrite (vF_off Q Hd). reflexivity. }
  split; [intros [M0 H]; rewrite <- (E M0); exact (H M0 (le_n _))|intros H; exists 0; intros M _; rewrite E; exact H].
Qed.

End Good.

Section Gwit.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** The interface's witness (LAZY_URP_NOFUEL §2.9 (3)): a witness and [good]
    at the context's bound [lp_ng + #|Γ|]. *)
Definition gwit (Q : vprog) (Γ : context) (v : ILLazyMachine.tvalue) (r : term) : Prop :=
  rwit (Σ := Σ) (declarations := declarations) Q Γ v r /\ good Q (LazyFront.lp_ng (vp_P Q) + #|Γ|) v.

Lemma gwit_rwit Q Γ v r : gwit Q Γ v r -> rwit (Σ := Σ) (declarations := declarations) Q Γ v r.
Proof. exact (@proj1 _ _). Qed.

Lemma gwit_good Q Γ v r : gwit Q Γ v r -> good Q (LazyFront.lp_ng (vp_P Q) + #|Γ|) v.
Proof. exact (@proj2 _ _). Qed.

(** [gwit]'s extra content depends on the value and the context's length only
    ([ValueTreeDomain]'s section hypothesis [wit_retype]). *)
Lemma gwit_retype Q Γ Γ' v r r' : #|Γ'| = #|Γ| -> gwit Q Γ v r ->
  rwit (Σ := Σ) (declarations := declarations) Q Γ' v r' -> gwit Q Γ' v r'.
Proof. intros E [_ Hg] Hr. split; [exact Hr|]. rewrite E. exact Hg. Qed.

End Gwit.

Section GwitPlain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

(** **H_wit_lift** and **H_fresh** at [wit := gwit Q] ([good_k_mono], [good_fresh]). *)
Theorem H_wit_lift_ok_g Q : H_wit_lift_spec (Σ := Σ) (gwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ Δ v r [Hr Hg] HΔ wfx. split; [exact (H_wit_lift_ok HS Q Γ Δ v r Hr HΔ wfx)|].
  refine (good_k_mono Q _ _ v _ Hg). rewrite app_context_length. lia.
Qed.

Theorem H_fresh_ok_g Q : H_fresh_spec (Σ := Σ) (declarations := declarations) Q (gwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ Δ i Hc HΔ wfx Hi. split; [exact (H_fresh_ok Q Γ Δ i Hc HΔ wfx Hi)|]. apply good_fresh.
Qed.

End GwitPlain.

(** ** 4. The lazy instance: tables, flags, the thunk table's slots *)

Section Lazy.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.

Local Abbreviation P0 := (vp_P Q).
Local Abbreviation F0 := (vF Q).
Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation gcode := (LazyFront.lp_gcode (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation Gon := (vp_Gon Q).

Lemma Gon_eq N0 : exists M, N0 <= M /\ Gon = tlink Ft mr gr_none hk_none gcode ng M.
Proof.
  destruct (Hrf N0) as (Q' & HN & E & _). exists (vp_fuel Q'). split; [exact HN|].
  pose proof (f_equal ValueCall.pp_Gon E) as E1. pose proof (f_equal ValueCall.pp_P E) as E2. cbn in E1, E2.
  rewrite <- E1, (vp_Gon_eq Q'), E2. reflexivity.
Qed.

(** Both instances (WP-urp-u7f4): the machine table [vp_G Q] and the thunk table are the links at
    unboundedly many table fuels — at every fuel for the lazy machine table (δ off: accumulator slots
    only), and the eager machine table IS the thunk table ([vF Q = lp_F]). *)
Lemma tables_eq N0 : exists M, N0 <= M /\ vp_G Q = tlink F0 mr gr_none hk_none gcode ng M /\ Gon = tlink Ft mr gr_none hk_none gcode ng M.
Proof.
  destruct (Gon_eq N0) as (M & HM & EG). exists M. split; [exact HM|]. split; [|exact EG].
  rewrite vp_G_vF. unfold vlink. destruct (vp_delta Q) eqn:Edl.
  - rewrite (vF_on Q Edl), <- EG, (vp_Gon_eq Q). reflexivity.
  - apply tlink_nd_eq. intros g. rewrite (vF_off Q Edl). reflexivity.
Qed.

(** The front facts of the program, from [refuel] alone. *)
Lemma FFr : LazyFrontFacts.front_facts (vp_decls Q) (vp_ctx Q) (vp_goal Q) P0.
Proof.
  destruct (Hrf 0) as (Q' & _ & E & R).
  destruct (ValueTreeVerdict.refuel_fields Q Q' E) as (EP & Ed & Ec & Eg & _).
  rewrite <- EP, <- Ed, <- Ec, <- Eg. exact (LazyFrontFacts.lazy_front_facts _ _ _ _ _ R).
Qed.

Lemma F0_out k : forall g, ng <= gidx_to_nat g < k -> f_delta F0 g = false.
Proof. intros g Hg. apply vF_dA. apply (LazyFrontFacts.fo_delta_out _ _ _ _ FFr). lia. Qed.

(** A thunk slot of the machine table at a fuel where the thunk table is the link: a slot of the
    thunk table (none at δ off). *)
Lemma F0_slot k M g og p e th : Gon = tlink Ft mr gr_none hk_none gcode ng M ->
  gget (tlink F0 mr gr_none hk_none gcode k M) g = Some (Tthunk (og, p, e) th) ->
  gidx_to_nat g < k /\ gget Gon g = Some (Tthunk (og, p, e) th).
Proof.
  intros EG E. pose proof (ILLazyTermBase.gget_tlink_some _ _ gr_none hk_none _ _ _ _ _ E) as Hl. split; [exact Hl|].
  assert (Hd : f_delta F0 g = true).
  { rewrite ILLazyTermBase.gget_tlink in E. destruct (Nat.ltb _ _); [|discriminate].
    unfold tlink_slot in E. destruct (f_delta F0 g); [reflexivity|discriminate]. }
  assert (Hg : gidx_to_nat g < ng).
  { destruct (Nat.ltb_spec (gidx_to_nat g) ng) as [|Hge]; [assumption|].
    rewrite (F0_out (S (gidx_to_nat g)) g ltac:(lia)) in Hd. discriminate. }
  destruct (vp_delta Q) eqn:Edl.
  - rewrite (vF_on Q Edl) in E. rewrite EG, (ILLazyTermBase.gget_tlink_lt _ _ gr_none hk_none _ _ _ _ Hg), <- E.
    rewrite (ILLazyTermBase.gget_tlink_lt _ _ gr_none hk_none _ _ _ _ Hl). reflexivity.
  - rewrite (vF_off Q Edl) in Hd. discriminate.
Qed.

(** Goodness at a fuel where the thunk table is the link is goodness at every fuel. *)
Lemma hh2_refuel k M M' v : Gon = tlink Ft mr gr_none hk_none gcode ng M ->
  ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) Gon k v -> ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M') Gon k v.
Proof.
  intros EG. apply (hh2_swap (tlink F0 mr gr_none hk_none gcode k M) _ Gon k k); [lia|].
  intros g p e th E. right. exact (F0_slot k M g (Some g) p e th EG E).
Qed.

Lemma ctx_FF Γ : vctx_ok declarations Q Γ -> LazyFrontFacts.front_facts (vp_decls Q) (vp_ctx Q) (vp_goal Q) P0.
Proof. intros (_ & Er & _). exact (LazyFrontFacts.lazy_front_facts _ _ _ _ _ Er). Qed.

(** The δ slots' codes are accessible for the guard-free order ([ValueTableSN.delta_sn_nb],
    SN at the constants' universe contexts; W3-HALT H3b). *)
Lemma slots_acc Γ : vctx_ok declarations Q Γ -> wf_local Σ Γ ->
  forall g, f_delta Ft g = true -> Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) (glob g).
Proof.
  intros (Ed & Er & Γ0 & Δ & -> & Et & _) wf g Hg. pose proof HS as (wfΣ & _ & translated).
  apply (ValueTableSN.delta_sn_nb wfΣ hInjA snA translated Γ0 (fst (All_local_env_app_inv wf)) (vp_fuel Q) (vp_goal Q) P0);
    [|exact Hg].
  rewrite Et, <- Ed. exact Er.
Qed.

(** [Gt_slots] for the constant thunk table [vp_Gon Q], at any machine flags. *)
Lemma Gon_slots Γ F : vctx_ok declarations Q Γ -> wf_local Σ Γ ->
  exists h0, forall M, h0 <= M -> forall g og p e th, gget ((fun _ : nat => Gon) M) g = Some (Tthunk (og, p, e) th) ->
    Thunk.Thunk.force th <> Tbot /\
    forall k, gidx_to_nat g < k -> ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k (Thunk.Thunk.force th).
Proof.
  intros Hc wf. pose proof (ctx_FF Γ Hc) as FF.
  destruct (ValueLoadDomain.heights' (fun n g => f_delta Ft g = true ->
     whnf Ft mr gr_none hk_none (pred n) (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) n) (gcode g) [] <> Tbot /\
     ILLazyTerm.hh (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) n) (gidx_to_nat g)
       (whnf Ft mr gr_none hk_none (pred n) (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) n) (gcode g) [])) (gidx_seq ng)) as [h Hh].
  { apply Forall_forall. intros g _. destruct (f_delta Ft g) eqn:Ed; [|exists 0; intros; discriminate].
    destruct (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g Ed) as [Hst Hsc]. unfold iscoped in Hsc.
    apply andb_prop in Hsc as [Hsc Hat]. apply andb_prop in Hsc as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_ok_c_h Ft (f_delta Ft) mr gcode glob ng (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF)
                (LazyFrontFacts.fo_glob_below _ _ _ _ FF) (fun g h => h) (glob g) (slots_acc Γ Hc wf g Ed)
                (gidx_to_nat g) (gcode g)) as [h Hh].
    - unfold ILDecode.dsubst. rewrite isubst_nil. exact Hst.
    - exact Hcl.
    - exact Hfx.
    - rewrite <- atoms_of_strip, Hst. apply (LazyFrontFacts.fo_glob_below _ _ _ _ FF). exact Ed.
    - exists (S h). intros n Hn _. destruct (Hh n (pred n) ltac:(lia) ltac:(lia)) as (H1 & H2 & _). split; assumption. }
  destruct (Gon_eq h) as (M1 & HM1 & EG). exists 0. intros M _ g og p e th E. cbv beta in E |- *.
  rewrite EG, ILLazyTermBase.gget_tlink in E.
  destruct (Nat.ltb_spec (gidx_to_nat g) ng) as [Hlt|]; [|discriminate].
  unfold tlink_slot in E. destruct (f_delta Ft g) eqn:Ed; [|discriminate].
  injection E as E1 E2 E3 E4. subst og p e th. rewrite Thunk.Thunk.force_delay.
  pose proof (proj1 (Forall_forall _ _) (Hh M1 HM1) g (proj2 (In_gidx_seq g ng) Hlt) Ed) as [Hne Hhh].
  split; [exact Hne|]. intros k Hk.
  apply (hh2_swap (tlink Ft mr gr_none hk_none gcode (gidx_to_nat g) M1) (tlink F mr gr_none hk_none gcode k M) Gon (gidx_to_nat g) k);
    [lia| |apply ILLazyTerm.hh_hh2; exact Hhh].
  intros g' p' e' th' E'. right. pose proof (ILLazyTermBase.gget_tlink_some _ _ gr_none hk_none _ _ _ _ _ E') as Hl'.
  split; [lia|]. rewrite EG, <- (ILLazyTermBase.gget_tlink_prefix Ft mr gr_none hk_none gcode (gidx_to_nat g) ng M1 g' Hl' ltac:(lia)).
  exact E'.
Qed.

Local Abbreviation twf0 := (ILLazyInv.twf F0 (f_delta F0) Ft mr glob).
(** [rwit] carries the non-block invariant ([vtwf] = [twf_nb]); the evaluator lemmas read [twf]. *)
Lemma nb_twf0 v : vtwf Q v -> twf0 v.
Proof. exact (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) v). Qed.
Lemma nbs_twf0 vs : Forall (vtwf Q) vs -> Forall twf0 vs.
Proof. exact (ILLazyInv.ktwfs_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) vs). Qed.
Local Abbreviation CRacc T := (Acc (fun u v => cred (mr_rd mr) glob Ft v u) T).

Lemma good_at k v : good Q k v -> forall M, ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) Gon k v.
Proof.
  intros [M0 H] M. destruct (tables_eq M0) as (M1 & HM1 & _ & EG).
  exact (hh2_refuel k M1 M v EG (H M1 HM1)).
Qed.

Lemma good_of k v M : Gon = tlink Ft mr gr_none hk_none gcode ng M -> ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) Gon k v -> good Q k v.
Proof. intros EG H. exists 0. intros M' _. exact (hh2_refuel k M M' v EG H). Qed.

(** [good] is [hh2] at any fuel where the thunk table is the link. *)
Lemma good_iff k v M : Gon = tlink Ft mr gr_none hk_none gcode ng M -> good Q k v <-> ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) Gon k v.
Proof. intros EG. split; [intros H; exact (good_at k v H M)|exact (good_of k v M EG)]. Qed.

(** The hypotheses of the G-mix theorems at the machine flags [F0]. *)
Lemma F0_gcode_ok : forall g, f_delta F0 g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Proof. intros g Hg. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FFr g (vF_delta Q g Hg)). Qed.
Lemma F0_gbelow : glob_below F0 glob.
Proof. intros g Hg. exact (LazyFrontFacts.fo_glob_below _ _ _ _ FFr g (vF_delta Q g Hg)). Qed.
Lemma F0_HdA : forall g, f_delta F0 g = false -> f_delta F0 g = false.
Proof. exact (fun g h => h). Qed.
Lemma F0_HFt_d : forall g, f_delta F0 g = true -> f_delta Ft g = true.
Proof. exact (vF_delta Q). Qed.
Lemma F0_HFt_c : forall t u, cred (mr_rd mr) glob F0 t u -> cred (mr_rd mr) glob Ft t u.
Proof. apply ValueOrigin.cred_mono_flags, vF_le. Qed.

(** An evaluator run of the machine ([pp_G]) on held values. *)
Theorem ev_good Γ k t E es : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  Forall twf0 E -> ILLazyTerm.envh (good Q k) (fvs 0 t) E -> ILLazyDecode.tdecs E es -> CRacc (ILDecode.dsubst es 0 t) ->
  iclosed #|es| t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cev F0 mr (ValueCall.Eeval (vp_G Q) t E [])) /\
  forall w, PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cev F0 mr (ValueCall.Eeval (vp_G Q) t E [])) w ->
    w <> Tbot /\ good Q k w /\ force_val w <> Tbot /\ good Q k (force_val w).
Proof.
  intros Hc wf Hk Hw Hg Hd HA Hcl Hfx Hat.
  pose proof (Gon_slots Γ F0 Hc wf) as Hsl.
  assert (Hm : forall M M', 0 <= M -> M <= M' -> ILLazyMono.tles ((fun _ : nat => E) M) ((fun _ : nat => E) M'))
    by (intros; apply VGOps.tles_refl).
  assert (Ho : forall M, 0 <= M -> Forall twf0 ((fun _ : nat => E) M) /\
             ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k) (fvs 0 t) ((fun _ : nat => E) M)).
  { intros M _. split; [exact Hw|]. intros i v Hi Hv. exact (good_at k v (Hg i v Hi Hv) M). }
  destruct (ILLazyTermInst.halts_env_ok_mix F0 (f_delta F0) Ft mr gcode glob ng (fun _ => Gon) F0_gcode_ok F0_gbelow F0_HdA
              F0_HFt_d F0_HFt_c Hsl _ HA k t (fun _ => E) 0 es Hm Ho Hd eq_refl Hcl Hfx Hat) as [h Hh].
  split.
  - destruct (ILLazyGext.eval_env_domain_mix_gext ValueTreeEngine.ebody ValueTreeOps.ebody_ev F0 (f_delta F0) Ft mr gcode glob ng
                (fun _ => Gon) F0_gcode_ok F0_gbelow F0_HdA F0_HFt_d F0_HFt_c Hsl _ HA ng k t (fun _ => E) 0 es Hk
                (F0_out k) Hm Ho Hd eq_refl Hcl Hfx Hat) as [h' Hh'].
    destruct (tables_eq h') as (M & HM & EG & _). rewrite EG. exact (Hh' M HM).
  - intros w Hgr. destruct (PartialLazyFuel.graph_fuel_exact ValueTreeEngine.ebody ValueCall.ebot _ _ Hgr) as [N0 HN0].
    destruct (tables_eq (Nat.max h N0)) as (M & HM & EG & EGt).
    pose proof (HN0 M M ltac:(lia) ltac:(lia)) as Ew.
    rewrite (ILLazyTree.ev_fuel_eq ValueTreeEngine.ebody ValueTreeOps.ebody_ev) in Ew. rewrite <- ?eval_def, <- ?apply_def in Ew.
    rewrite EG, (ILLazyGext.eval_gext F0 mr gcode ng k _ _ t E [] Hk (F0_out k)) in Ew.
    destruct (Hh M M ltac:(lia) ltac:(lia)) as (H1 & H2 & H3 & H4 & _).
    rewrite Ew in H1, H2, H3, H4.
    split; [exact H1|]. split; [exact (good_of k w _ EGt H2)|]. split; [exact H3|exact (good_of k _ _ EGt H4)].
Qed.

(** An application of held values ([Eapply] on [pp_G]). *)
Theorem ap_good Γ k v vs u us : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  twf0 v -> good Q k v -> Forall twf0 vs -> Forall (good Q k) vs ->
  ILLazyDecode.tdec v u -> ILLazyDecode.tdecs vs us -> CRacc (mkIApps u us) ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cev F0 mr (ValueCall.Eapply (vp_G Q) v vs)) /\
  forall w, PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cev F0 mr (ValueCall.Eapply (vp_G Q) v vs)) w ->
    w <> Tbot /\ good Q k w.
Proof.
  intros Hc wf Hk Hw Hg Hws Hgs Hd Hds HA.
  pose proof (Gon_slots Γ F0 Hc wf) as Hsl.
  assert (Hm : forall M M', 0 <= M -> M <= M' ->
             ILLazyMono.tle ((fun _ : nat => v) M) ((fun _ : nat => v) M') /\ ILLazyMono.tles ((fun _ : nat => vs) M) ((fun _ : nat => vs) M'))
    by (intros; split; [apply VGOps.tle_refl|apply VGOps.tles_refl]).
  assert (Ho : forall M, 0 <= M -> twf0 ((fun _ : nat => v) M) /\
             ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k ((fun _ : nat => v) M) /\
             Forall twf0 ((fun _ : nat => vs) M) /\
             Forall (ILLazyTerm.hh2 (tlink F0 mr gr_none hk_none gcode k M) ((fun _ : nat => Gon) M) k) ((fun _ : nat => vs) M)).
  { intros M _. split; [exact Hw|]. split; [exact (good_at k v Hg M)|]. split; [exact Hws|].
    apply Forall_forall. intros x Hx. exact (good_at k x (proj1 (Forall_forall _ _) Hgs x Hx) M). }
  destruct (ILLazyTermInst.halts_apply_ok_mix F0 (f_delta F0) Ft mr gcode glob ng (fun _ => Gon) F0_gcode_ok F0_gbelow F0_HdA
              F0_HFt_d F0_HFt_c Hsl _ HA k (fun _ => v) (fun _ => vs) 0 u us Hm Ho Hd Hds eq_refl) as [h Hh].
  split.
  - destruct (ILLazyGext.apply_domain_mix_gext ValueTreeEngine.ebody ValueTreeOps.ebody_ev F0 (f_delta F0) Ft mr gcode glob ng
                (fun _ => Gon) F0_gcode_ok F0_gbelow F0_HdA F0_HFt_d F0_HFt_c Hsl _ HA ng k (fun _ => v) (fun _ => vs) 0 u us Hk
                (F0_out k) Hm Ho Hd Hds eq_refl) as [h' Hh'].
    destruct (tables_eq h') as (M & HM & EG & _). rewrite EG. exact (Hh' M HM).
  - intros w Hgr. destruct (PartialLazyFuel.graph_fuel_exact ValueTreeEngine.ebody ValueCall.ebot _ _ Hgr) as [N0 HN0].
    destruct (tables_eq (Nat.max h N0)) as (M & HM & EG & EGt).
    pose proof (HN0 M M ltac:(lia) ltac:(lia)) as Ew.
    rewrite (ILLazyTree.ev_fuel_eq ValueTreeEngine.ebody ValueTreeOps.ebody_ev) in Ew. rewrite <- ?eval_def, <- ?apply_def in Ew.
    rewrite EG, (ILLazyGext.apply_gext F0 mr gcode ng k _ _ v vs Hk (F0_out k)) in Ew.
    destruct (Hh M M ltac:(lia) ltac:(lia)) as (H1 & H2 & _).
    rewrite Ew in H1, H2. split; [exact H1|exact (good_of k w _ EGt H2)].
Qed.

(** ** Codes of witnesses: accessible, closed, atoms below the context's bound *)

Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).

Lemma canon_acc (sn : EngineSpec.SN Σ) Γ u B : vctx_ok declarations Q Γ -> typing Σ Γ u B ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) -> CRacc (canonQ Γ u).
Proof.
  intros Hc hu HL. pose proof HS as (wfΣ & hInj & translated).
  destruct (VGOps.inst_at HS Q Γ Hc (typing_wf_local hu)) as [FO Emr].
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  pose proof (LazyReflect.sn_cred declarations (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans u)
    (Normalization.acc_red1t wfΣ hInj translated sn Γ u B hu)
    (LazyFrontOk.pfrag_rfrag _ _ (ValueOrigin.pfrag_of' wfΣ translated hu)) HL) as HA.
  rewrite LazyReflect.strip_tr in HA. rewrite Emr. exact HA.
Qed.

(** [canon_acc] for the guard-free order (W3-HALT H3b; [NormalizationNb.acc_olt_nb_trans_SN]).
    The [CRacc] consumers (ev_good, ap_good, ValueTreeGoodUnfold, the GF-4 view files) still
    take [canon_acc]; they move to this form with the view files. *)
Lemma canon_acc_nb (sn : EngineSpec.SN Σ) Γ u B : vctx_ok declarations Q Γ -> typing Σ Γ u B ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) (canonQ Γ u).
Proof.
  intros Hc hu HL. pose proof HS as (wfΣ & hInj & translated).
  destruct (VGOps.inst_at HS Q Γ Hc (typing_wf_local hu)) as [FO Emr].
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  pose proof (NormalizationNb.acc_olt_nb_trans_SN wfΣ hInj translated sn Γ u B hu lvl _ _ _ _ _ FH LazyFront.strict_policy
    (LazyFrontOk.pfrag_rfrag _ _ (ValueOrigin.pfrag_of' wfΣ translated hu)) HL) as HA.
  rewrite LazyReflect.strip_tr in HA. rewrite Emr. exact HA.
Qed.

Lemma canon_atoms Γ u B : vctx_ok declarations Q Γ -> typing Σ Γ u B ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  Forall (fun g => gidx_to_nat g < ng + #|Γ|) (atoms_of (canonQ Γ u)).
Proof.
  intros Hc hu HL. pose proof (ctx_FF Γ Hc) as FF. pose proof (vctx_len Hc) as Hle.
  destruct (VGWhnf.typed_frag HS Q Γ u B Hc hu) as [_ Hf].
  pose proof (LazyFrontTotal.code_ok declarations (vtbd Q #|Γ|) (fun g => gidx_to_nat g < ng + #|Γ|) lvl
                LazyFront.strict_policy (trans u) 0) as H.
  assert (HLOK : Forall (LazyFrontTotal.LOK (vtbd Q #|Γ|) (fun g => gidx_to_nat g < ng + #|Γ|))
                   (LazyFront.leaves_at lvl declarations 0 (trans u))).
  { apply Forall_forall. intros l Hl. pose proof (proj1 (Forall_forall _ _) HL l Hl) as Hl'. clear H Hl HL.
    unfold vL, vtbd in *. set (k' := #|Γ| - #|vp_ctx Q|) in *.
    destruct l as [[j| | |]| | | | |]; cbn [LazyFrontTotal.LOK ValueDepth.L_at] in *; try exact I; try exact Hl'.
    1: { destruct Hl' as [Hj|[Hj Hm]].
      - rewrite ValueDepth.tb_at_binder by exact Hj. rewrite gidx_to_nat_add, vngi_nat. lia.
      - rewrite ValueDepth.tb_at_hyp by exact Hj. pose proof (LazyFrontFacts.fo_atom_lt _ _ _ _ FF _ Hm). lia. }
    all: match goal with Hm : LazyFrontFacts.tbl_mem _ _ |- _ => pose proof (LazyFrontFacts.fo_atom_lt _ _ _ _ FF _ Hm) end;
        cbn in *; lia. }
  apply Forall_forall. intros g Hg. exact (proj2 (proj2 (H HLOK Hf)) g Hg).
Qed.
(** ** [whnf] *)

Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation gw := (gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation kΓ Γ := (ng + #|Γ|).

(** The strict reduct order is accessible on typed terms. *)
Lemma acc_rred1 (sn : EngineSpec.SN Σ) Γ r B : typing Σ Γ r B -> Acc (fun a b => rred1 (Σ := Σ) Γ b a) r.
Proof.
  intros hr. pose proof (Acc_clos_trans _ _ r (sn Γ r B hr)) as HA.
  assert (Hinc : forall a b, rred1 (Σ := Σ) Γ b a -> clos_trans _ (fun u v => ∥ EngineSpec.red1a Σ Γ v u ∥) a b).
  { intros a b [(r1 & s1 & rs)].
    assert (Hst : forall x, Red1aNb.reds_nb Σ Γ x a -> clos_trans _ (fun u v => ∥ EngineSpec.red1a Σ Γ v u ∥) x b ->
                    clos_trans _ (fun u v => ∥ EngineSpec.red1a Σ Γ v u ∥) a b).
    { clear rs s1. intros x rx. induction rx as [t|t u w0 s _ IH]; intros H; [exact H|].
      apply IH. apply Relation_Operators.t_trans with t; [apply Relation_Operators.t_step; constructor; exact (Red1aNb.red1a_of_nb Σ s)|exact H]. }
    apply (Hst r1 rs). apply Relation_Operators.t_step. constructor. exact (Red1aNb.red1a_of_nb Σ s1). }
  clear hr. induction HA as [x _ IHx]. constructor. intros y Hy. apply IHx, Hinc, Hy.
Qed.

(** Forcing keeps goodness. *)
Lemma good_force Γ k v : vctx_ok declarations Q Γ -> wf_local Σ Γ -> good Q k v ->
  good Q k (force_val v) /\ (ILLazyInv.is_thunk v = true -> force_val v <> Tbot).
Proof.
  intros Hc wf Hg. destruct v as [| | |[[og p] e] th| | | |]; try (split; [exact Hg|discriminate]).
  destruct (Gon_slots Γ F0 Hc wf) as [h0 Hh0]. destruct (tables_eq h0) as (M & HM & _ & EG).
  pose proof (good_at k _ Hg M) as H. cbn [force_val].
  inversion H as [| | | p' e' th' Hne Hf| g p' e' th' E| | | |g p' e' th' Hl E]; subst.
  - split; [exact (good_of k _ M EG Hf)|intros _; exact Hne].
  - destruct (F0_slot k M g _ _ _ th EG E) as [Hl E'].
    destruct (Hh0 M HM g _ _ _ th E') as [Hne Hgood].
    split; [exact (good_of k _ M EG (Hgood k Hl))|intros _; exact Hne].
  - destruct (Hh0 M HM g _ _ _ th E) as [Hne Hgood].
    split; [exact (good_of k _ M EG (Hgood k Hl))|intros _; exact Hne].
Qed.

(** **H_whnf** for [gwit]. *)
Theorem H_whnf_ok_g (sn : EngineSpec.SN Σ) Γ v r : gw Γ v r ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) /\
  forall w, PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (Some w) ->
    (exists r', gw Γ w r' /\ ValueTypedChain.rredc (Σ := Σ) Γ r r') /\ ILLazyInv.is_thunk w = false.
Proof.
  intros [Hw Hg]. pose proof (rwit_ctx Hw) as Hc. destruct (rwit_typed Hw) as [[B hr]].
  pose proof (typing_wf_local hr) as wf.
  split.
  { apply (ValueTreeOpsDomain.domain_comp ValueTreeEngine.ebody). change (PartialLazy.comp_domain ValueTreeEngine.ebody (whnf_body PQ v)).
    unfold whnf_body. destruct (is_bot (force_val v)); exact I. }
  intros w Hgr. unfold PartialLazy.graph in Hgr. change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (whnf_body PQ v) (Some w)) in Hgr.
  unfold whnf_body in Hgr. destruct (is_bot (force_val v)) eqn:Eb.
  - discriminate (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cwhnf PQ v) None (Some w) Hgr).
  - injection (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cwhnf PQ v) _ (Some w) Hgr) as <-.
    assert (Ew : vwhnf' 0 Q v = Some (force_val v)) by (unfold vwhnf', vwhnf; rewrite Eb; reflexivity).
    destruct (vwhnf'_red HS 0 Q Γ v r _ Hw Ew) as (r0 & Hr0 & R0 & Hnt0).
    pose proof (proj1 (good_force Γ _ v Hc wf Hg)) as Hg0.
    (* [vwhnf'_red]'s chain is non-block (R2): [rred_rredc] needs no guard *)
    pose proof HS as (wfΣ0 & hInj0 & _).
    split; [|exact Hnt0]. exists r0. split; [exact (conj Hr0 Hg0)|exact (VGReduct.rred_rredc wfΣ0 hInj0 R0)].
Qed.
Lemma returns_functional {C} (t : tree C) x y :
  PartialLazy.orec_returns ValueTreeEngine.ebody t x -> PartialLazy.orec_returns ValueTreeEngine.ebody t y -> x = y.
Proof.
  intros Hx. revert y. induction Hx as [x|a k v res Hg _ IH|md a k v res Hg _ IH|a e v res Hg Hr]; intros y Hy.
  - exact (PartialLazy.orec_returns_ret_inv _ _ _ Hy).
  - destruct (PartialLazy.orec_returns_call_inv _ _ _ _ Hy) as (v' & Hg' & Hr').
    rewrite <- (PartialLazy.graph_functional _ _ _ _ Hg Hg') in Hr'. exact (IH y Hr').
  - destruct (PartialLazy.orec_returns_lazy_inv _ _ _ _ _ Hy) as (v' & Hg' & Hr').
    rewrite <- (PartialLazy.graph_functional _ _ _ _ Hg Hg') in Hr'. exact (IH y Hr').
  - destruct (PartialLazy.orec_returns_tail_inv _ _ _ _ Hy) as (v' & Hg' & Hr').
    rewrite <- (PartialLazy.graph_functional _ _ _ _ Hg Hg') in Hr'.
    rewrite <- (PartialLazy.orec_returns_ret_inv _ _ _ Hr), <- (PartialLazy.orec_returns_ret_inv _ _ _ Hr').
    reflexivity.
Qed.

Lemma twf0_not_bot v : twf0 v -> is_bot v = false.
Proof. intros H. destruct v; try reflexivity. inversion H. Qed.

Lemma not_thunk_force v : ILLazyInv.is_thunk v = false -> force_val v = v.
Proof. destruct v; try reflexivity. discriminate. Qed.

(** **H_whnf_idem** for [gwit] (LAZY_URP_NOFUEL §2.9 (4), the restated text). *)
Theorem H_whnf_idem_ok_g (sn : EngineSpec.SN Σ) Γ v r w w' : gw Γ v r ->
  PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cwhnf PQ v) (Some w) ->
  PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cwhnf PQ w) (Some w') -> w' = w.
Proof.
  intros Hv H1 H2. destruct (proj2 (H_whnf_ok_g sn Γ v r Hv) w H1) as ((r' & [Hw _] & _) & Hnt).
  pose proof (twf0_not_bot w (nb_twf0 _ (rwit_twf Hw))) as Eb. pose proof (not_thunk_force w Hnt) as Ef.
  unfold PartialLazy.graph in H2.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cwhnf PQ w) (whnf_body PQ w) (Some w')) in H2.
  unfold whnf_body in H2. rewrite Ef, Eb in H2.
  injection (PartialLazy.orec_graph_ret_inv ValueTreeEngine.ebody (a := ValueCall.Cwhnf PQ w) _ (Some w') H2) as E. symmetry. exact E.
Qed.
(** ** [apply] *)

Lemma gw_args Γ : forall xs vs, Forall2 (fun v a => gw Γ v a) vs xs ->
  Forall2 (fun v a => rwit (Σ := Σ) (declarations := declarations) Q Γ v a) vs xs /\ Forall (good Q (kΓ Γ)) vs.
Proof.
  induction xs as [|x xs IH]; intros vs H; inversion H as [|v x' vs' xs' [Hv Hg] Hvs E1 E2]; subst.
  - split; constructor.
  - destruct (IH vs' Hvs) as [H1 H2]. split; constructor; assumption.
Qed.

(** The graph of a tree [ev c] (the evaluator inlined) is the graph of [Cev c]. *)
Lemma returns_ev F mr c w : PartialLazy.orec_returns ValueTreeEngine.ebody (ILLazyTree.ev_body F mr c) w ->
  PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cev F mr c) w.
Proof. intros H. apply PartialLazy.orec_returns_graph. rewrite ValueTreeOps.ebody_ev. exact H. Qed.

(** **H_apply** for [gwit]. *)
Theorem H_apply_ok_g (sn : EngineSpec.SN Σ) Γ f args A v vs : typing Σ Γ (mkApps f args) A -> gw Γ v f ->
  Forall2 (fun v a => gw Γ v a) vs (map aa_arg args) ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Capply PQ v vs) /\
  forall v', PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Capply PQ v vs) (Some v') ->
    exists r', gw Γ v' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ (mkApps f args) r'.
Proof.
  intros ht [Hv Hg] Hvs. destruct (gw_args Γ _ _ Hvs) as [Hvs' Hgs].
  pose proof Hv as (Hc & Hw & Hdf & HLf & _). destruct (rwit_args _ _ Hvs') as (Hws & Hds & HLs).
  pose proof (typing_wf_local ht) as wf.
  assert (Hcode : IL.mkIApps (canonQ Γ f) (map (fun x => canonQ Γ x) (map aa_arg args)) = canonQ Γ (mkApps f args)).
  { unfold ValueOrigin.canon. rewrite trans_mkApps, LazyReflect.tr_mkApps, !map_map. reflexivity. }
  assert (HLS : Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans (mkApps f args)))).
  { rewrite trans_mkApps, LazyReflect.lv_mkApps. apply List.Forall_app. split; [exact HLf|].
    apply LazyReflect.Forall_concat_map_intro. rewrite <- map_map with (g := trans) (f := aa_arg).
    apply LazyReflect.Forall_map_intro. exact HLs. }
  assert (HA : CRacc (IL.mkIApps (canonQ Γ f) (map (fun x => canonQ Γ x) (map aa_arg args))))
    by (rewrite Hcode; exact (canon_acc sn Γ _ A Hc ht HLS)).
  destruct (ap_good Γ (kΓ Γ) v vs _ _ Hc wf ltac:(lia) (nb_twf0 _ Hw) Hg (nbs_twf0 _ Hws) Hgs Hdf Hds HA) as [Hd Hr].
  split.
  - apply ValueTreeOpsDomain.apply_domain. exact Hd.
  - intros v' Hgr. unfold PartialLazy.graph in Hgr.
    change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Capply PQ v vs)
      (PartialLazy.orec_bind (ILLazyTree.ev_body F0 mr (ValueCall.Eapply (vp_G Q) v vs)) (fun w => PartialLazy.o_ret (ValueCall.pdef w)))
      (Some v')) in Hgr.
    apply PartialLazy.orec_graph_returns in Hgr. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hgr) as (w & Hw1 & Hk).
    apply PartialLazy.orec_returns_ret_inv in Hk. unfold ValueCall.pdef in Hk.
    destruct (is_bot w) eqn:Eb; [discriminate|]. injection Hk as <-.
    apply returns_ev in Hw1. destruct (Hr w Hw1) as [_ Hgw].
    destruct (ev_graph_fuel _ _ _ w Hw1) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)). rewrite <- ?eval_def, <- ?apply_def in Hn0.
    assert (Ea : VGOps.vapply n0 Q v vs = Some w) by (unfold VGOps.vapply; rewrite Hn0, Eb; reflexivity).
    destruct (apply_red HS hNorm n0 Q Γ f args A v vs w ht Hv Hvs' Ea) as (r' & Hr' & rr).
    (* bridge: [apply_red]'s chain (rwit-driven) carries no conversion until W3b-1 *)
    pose proof HS as (wfΣ0 & hInj0 & _).
    exists r'. split; [split; [exact Hr'|exact Hgw]|exact (VGReduct.rred_rredc wfΣ0 hInj0 rr)].
Qed.
(** ** [H_bare]: the inversion of a witness of an assumption variable *)

Lemma mkIApps_atom_inv f ts g : mkIApps f ts = Iatom g -> ts = [] /\ f = Iatom g.
Proof.
  revert f. induction ts as [|t ts IH]; intros f E; [split; [reflexivity|exact E]|].
  cbn in E. destruct (IH _ E) as [_ E']. discriminate.
Qed.

Lemma ired_atom_nd rd gl F g u : f_delta F g = false -> ired rd gl F (Iatom g) u -> u = Iatom g.
Proof.
  intros Hd H. apply clos_rt_rt1n in H. inversion H; subst; [reflexivity|]. exfalso.
  match goal with s : cred _ _ _ (Iatom _) _ |- _ => inversion s; subst end.
  match goal with Hh : ihead _ _ _ _ _ |- _ => inversion Hh; subst end.
  all: first [congruence
             | match goal with E : Iatom _ = mkIApps _ _ |- _ =>
                 destruct (mkIApps_atom_inv _ _ _ (eq_sym E)) as [_ E']; discriminate end
             | match goal with E : mkIApps _ _ = Iatom _ |- _ =>
                 destruct (mkIApps_atom_inv _ _ _ E) as [_ E']; discriminate end].
Qed.

Lemma dsubst_lam es k t : is_lam t = true -> exists na A b, ILDecode.dsubst es k t = Ilam na A b.
Proof. destruct t; try discriminate. intros _. cbn. eexists _, _, _. reflexivity. Qed.

Local Ltac lam_contra := match goal with Hl : is_lam ?t = true |- _ =>
  match goal with E : context [ILDecode.dsubst ?es 0 t] |- _ =>
    destruct (dsubst_lam es 0 t Hl) as (? & ? & ? & Elam); rewrite Elam in E; discriminate end end.

(** A well-formed non-thunk value decoding to a non-δ atom is that atom's accumulator. *)
Lemma atom_dec_nt v g : twf0 v -> ILLazyInv.is_thunk v = false -> ILLazyDecode.tdec v (Iatom g) -> v = Taccu (TAid g) [].
Proof.
  intros Hw Hnt Hd. destruct v as [t rho|f args skip|mfix rho i|og th|r np bt prho fs|na vA vB|a args|]; try discriminate.
  - inversion Hd; subst. inversion Hw; subst. lam_contra.
  - inversion Hd; subst. match goal with E : mkIApps _ _ = _ |- _ => destruct (mkIApps_atom_inv _ _ _ E) as [-> ->] end.
    inversion Hw; subst. destruct f; cbn in *; try contradiction.
    + match goal with H : ILLazyDecode.tdec (Tclos _ _) _ |- _ => inversion H; subst end.
      match goal with H : twf0 (Tclos _ _) |- _ => inversion H; subst end.
      lam_contra.
    + match goal with H : ILLazyDecode.tdec (Tfix _ _ _) _ |- _ => inversion H; subst end; try discriminate.
  - inversion Hd; subst; try discriminate.
  - inversion Hd; subst. match goal with E : mkIApps _ _ = _ |- _ => destruct (mkIApps_atom_inv _ _ _ E) as [_ E'] end;
    try discriminate.
  - inversion Hd.
  - inversion Hd as [| | | | | | |a' args' ta ts Ha Hs E1 E2]; subst.
    destruct (mkIApps_atom_inv _ _ _ E2) as [-> ->]. inversion Hs; subst.
    inversion Ha; subst; try reflexivity.
    all: inversion Hw as [| | | | | |a0 args0 Hwa _]; subst; inversion Hwa; subst.
    all: first
      [ match goal with H : ILLazyDecode.tdec (Tprod _ _ _) _ |- _ => inversion H end
      | match goal with H : ILLazyDecode.tdec (Tclos _ _) _ |- _ => inversion H; subst end;
        match goal with H : twf0 (Tclos _ _) |- _ => inversion H; subst end;
        match goal with Hl : is_lam ?t = true, E : ILDecode.dsubst ?es 0 ?t = Iatom _ |- _ =>
          destruct (dsubst_lam es 0 t Hl) as (? & ? & ? & Elam); rewrite Elam in E; discriminate end
      | unfold ILDecode.switch_term in *; cbn in *; discriminate ].
  - inversion Hw.
Qed.
(** The same for any good value: its forcing is the atom's accumulator. *)
Lemma atom_dec k v g : twf0 v -> good Q k v -> f_delta Ft g = false -> ILLazyDecode.tdec v (Iatom g) ->
  force_val v = Taccu (TAid g) [].
Proof.
  intros Hw Hg Hd Hdec. destruct (ILLazyInv.is_thunk v) eqn:Ht.
  2:{ rewrite (not_thunk_force v Ht). exact (atom_dec_nt v g Hw Ht Hdec). }
  destruct v as [| | |[[og p] e] th| | | |]; try discriminate. cbn [force_val].
  destruct og as [g'|].
  - inversion Hdec; subst. inversion Hw; subst. congruence.
  - destruct Hg as [M0 HM0]. pose proof (HM0 M0 (le_n _)) as Hh.
    assert (Hne : Thunk.Thunk.force th <> Tbot) by (inversion Hh; subst; assumption).
    inversion Hw as [| | |og' p' e' th' He Hog Hth| | | ]; subst.
    destruct Hth as [Hb|(Hw' & Hnt & Hfd)]; [contradiction|].
    destruct (Hfd _ Hdec) as (u & Hu & Hr). rewrite (ired_atom_nd _ _ _ g u Hd Hr) in Hu.
    exact (atom_dec_nt _ g Hw' Hnt Hu).
Qed.
End Lazy.
