(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodView.v — WP-U7f3i′ continuation (branch [urp-u7v]): the view's op facts
    for the lazy instance, [gwit] versions.  Gate [lazy/gates/WP-urp-u7v.md].

    §1 [H_handle_ok] / [H_handle_ok_g] (call-free: [view_head] + [pdecl_of_eq] + [VGDecl.vdecl_handle]).
    §2 The [gwit] reading of [ValueTreeDomain]'s exact view ([clos_wit] … [view_wit]
       with [wit := gwit Q], texts verbatim otherwise) and the statement of [H_view_ok_g].
    §3 (urp-u7v2, gate [lazy/gates/WP-urp-u7v2.md]) STOP: the repaired [H_view_spec]'s
       [vframe_ok] conjunct pins the load fuel ([case_frame_pin], [case_frame_not_ok]).
    §4–§5 (urp-u7v3, gate [lazy/gates/WP-urp-u7v3.md]) STOP: [head_wit]'s [rframes_of] asks
       [case_letfree] of every case frame; a view's case frame on a let-bearing constructor is
       not let-free ([case_letfree_lets]).  The [gwit]/[gframe_okR] statement [H_view_gR_spec]
       and its refutation [H_view_gR_letful_false] were removed with urp-u7f3q's Iface repair ([498961bce]).
    §5 (urp-u7v4, gate [lazy/gates/WP-urp-u7v4.md]) the [gwit] reading of the CURRENT [H_view_spec]
       ([H_view_gR_spec fg]); [rvo_fix]'s unguarded plug stack is false ([H_view_gR_fix_letful_false]);
       the frame conjunct [view_frames_okR]; section [GDom]: first pieces of [CD (pview_t P w)].
    §5 GDom (urp-u7vd, gate [lazy/gates/WP-urp-u7vd.md]) [view_domain_g]: [CD (pview_t P w)] at a [gwit]
       witness ([RD]: SN, atoms, fixpoint headers and strippedness along the reducts of the decoding;
       the suspensions of fixpoint types, block parameters, switch frames and pap domains; the
       recursion [spine_sok_all] over [pspine_t]). *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyTerm Thunk.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec ValueOrigin
  VGInstance VGReduct VGReductPlug.
From MetaRocq.Lazy Require PartialLazyFuel ValueTreeOps ValueTreeVerdict ValueTreeDomain ValueTreeGood ValueTreeGoodOps
  ValueTreeOpsDomain ValueTreeGoodPlug VGView VGDecl VGInject VGViewHolds EngineSpec LazyFront VGOps VGPlugHolds.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueRep.
From MetaRocq.Lazy Require OriginTyped.
From MetaRocq.Lazy Require ValueRep VGWhnf LazyReadbackFacts LazyReadback.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 1. [H_handle] *)

Section Handle.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).

Lemma key_name {V} (h : vhead V) k : vhead_key h = Some k -> head_name h <> None.
Proof. destruct h; cbn; congruence. Qed.

(** The call-free core: no witness is read. *)
Lemma handle_core v w h K h' K' n D D' k k' :
  ValueTreeDomain.tres (pview_t P v) (h, K) -> ValueTreeDomain.tres (pview_t P w) (h', K') ->
  ot_decl_of otree P v = Some (n, D) -> ot_decl_of otree P w = Some (n, D') ->
  vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.
Proof.
  intros Hv Hw Ed Ed' Hk Hk'.
  pose proof (ValueTreeGoodOps.view_head Q Hrf v (h, K) Hv (key_name h k Hk)) as Ev.
  pose proof (ValueTreeGoodOps.view_head Q Hrf w (h', K') Hw (key_name h' k' Hk')) as Ew. cbn [fst] in Ev, Ew.
  change (ot_decl_of otree P v) with (pdecl_of P v) in Ed. rewrite ValueTreeOps.pdecl_of_eq in Ed.
  change (ot_decl_of otree P w) with (pdecl_of P w) in Ed'. rewrite ValueTreeOps.pdecl_of_eq in Ed'.
  exact (VGDecl.vdecl_handle Q v w h _ h' _ n D D' k k' Ev Ew Ed Ed' Hk Hk').
Qed.

Theorem H_handle_ok : ValueTreeDomain.H_handle_spec Q (rwit (Σ := Σ) (declarations := declarations) Q).
Proof. intros Γ Γ' v w r r' h K h' K' n D D' k k' _ _. apply handle_core. Qed.

(** [H_handle_spec] at [wit := gwit Q]. *)
Theorem H_handle_ok_g : ValueTreeDomain.H_handle_spec Q gw.
Proof. intros Γ Γ' v w r r' h K h' K' n D D' k k' _ _. apply handle_core. Qed.

End Handle.

(** ** 2. (historical) [H_view_spec] with exact heads was refuted by a partial application of a λ-nest

    STOP record (gate [lazy/gates/WP-urp-u7v.md]).  The view of a partial
    application [Tpap (Tclos t rho) args false] ([args <> []], [drop_lams #|args| t]
    a λ) is [(HLambda na dv w, [])] with head value [phead_val P w = w]; the only
    [rview_of] clause with a λ head is [rvo_head], which asks [wit Γ w x] for a
    [tLambda] [x]; but [w] decodes to the application [mkIApps tf ts]
    ([td_pap], [ts <> []]), never the code of a λ ([ts_lam]).  Such [w] are the
    lazy machine's answers on under-applied λ-nests ([ILLazyMachine.bind_nest]'s
    [nil] case), e.g. [(fun x y => y) a]. *)

Section Refute.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Import ILLazyMachine.

Lemma tres_bind_intro {C D} (t : tree C) (k : C -> tree D) v w :
  ValueTreeDomain.tres t v -> ValueTreeDomain.tres (k v) w -> ValueTreeDomain.tres (orec_bind t k) w.
Proof.
  induction 1 as [x|x k' v0 w0 Hg _ IH|m x k' v0 w0 Hg _ IH|x e v0 w0 Hg H0]; intros Hk; cbn; [exact Hk| | |].
  - econstructor; [exact Hg|exact (IH Hk)].
  - econstructor; [exact Hg|exact (IH Hk)].
  - econstructor; [exact Hg|]. rewrite <- (ValueTreeDomain.tres_ret_inv _ _ H0) in Hk. exact Hk.
Qed.

(** No partial application is an exact witness of a λ. *)
Lemma pap_not_lam Γ f args skip na sA sB A B b : args <> [] ->
  ~ rwit (Σ := Σ) (declarations := declarations) Q Γ (Tpap f args skip) (tLambda na sA sB A B b).
Proof.
  intros Ha (_ & _ & Hd & _). inversion Hd as [| ? ? ? tf ts0 _ Hds E1 E2| | | | | |]; subst.
  destruct args as [|a args]; [exact (Ha eq_refl)|]. inversion Hds as [|? ? t0 ts1 _ _ E3 E4]; subst.
  unfold ValueOrigin.canon in E2. cbn [trans] in E2. rewrite LazyReflect.tr_lam in E2.
  assert (Happ : forall l g, (exists f0 a0, g = IL.Iapp f0 a0) -> exists f0 a0, IL.mkIApps g l = IL.Iapp f0 a0).
  { induction l as [|x xs IH]; intros g Hg; [exact Hg|]. cbn [IL.mkIApps]. apply IH. eexists _, _. reflexivity. }
  destruct (Happ ts1 (IL.Iapp tf t0) ltac:(eexists _, _; reflexivity)) as (f0 & a0 & E).
  cbn [IL.mkIApps] in E2. rewrite E in E2. discriminate E2.
Qed.

(** [rview_lam_pap] and [H_view_spec_pap_false] (the refutation of the
    EXACT-head [H_view_spec], urp-u7v) were removed with the Iface repair of
    urp-u7f3p: [rvo_head] now asks only [head_wit] (a witness of a term
    reducing to the head) and [clos_wit] no λ-nest, so a partial application
    no longer contradicts the view clause.  [pap_not_lam] stays (a fact about
    exact witnesses). *)

End Refute.

(** ** 3. STOP (urp-u7v2): [vframe_ok] of a view's case frame pins the load fuel

    The repaired [H_view_spec] concludes [Forall (VGPlugHolds.vframe_ok Q Γ) (snd hK)].
    For a case frame, [vframe_ok] is [case_frame_ok]: the frame IS
    [VGView.case_frame Q ci pars pr brs rho], whose branch closures of zero
    binders are [VGView.vsusp Q] suspensions, thunks running the machine at
    the program's LOAD fuel [vp_fuel Q].  The view of the fuel-free tree
    ([pcase_frame_t]) suspends the branch body by an [o_lazy] call: its thunk
    forces to the graph value of the evaluation.  So [vframe_ok] of the view's
    frame says that the evaluation of every zero-binder branch body converges
    within [vp_fuel Q] steps ([case_frame_pin]).  Nothing in the premises
    bounds [vp_fuel Q] from below (the loader's fuel bounds only the global
    closure, [LazyFront.mk_lazy_prog]), so [H_view_spec] is false for a
    stuck [match] whose branch needs more fuel than the loader had. *)

Section Pin.
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation G := (graph ebody).
Import ILLazyMachine.

Lemma susp_pin c env c' env' th : Tthunk (None, c, env) th = VGView.vsusp Q c' env' ->
  c' = c /\ env' = env /\
  Thunk.Thunk.force th = whnf (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (vp_fuel Q) (vp_G Q) c env.
Proof.
  unfold VGView.vsusp. intros E. injection E as Ec Ee Eth. subst c' env'.
  split; [reflexivity|]. split; [reflexivity|]. rewrite Eth, Thunk.Thunk.force_delay. reflexivity.
Qed.

Lemma tres_psusp c env x : ValueTreeDomain.tres (psusp_t P c env) x ->
  exists v th, G (Cev (pF P) (pmr P) (Eeval (pp_G P) c env [])) v /\ x = Tthunk (None, c, env) th /\
    Thunk.Thunk.force th = force_val v.
Proof.
  unfold psusp_t. intros H. destruct (ValueTreeDomain.tres_lazy_inv _ _ _ _ H) as (v & Hg & Hr).
  apply ValueTreeDomain.tres_ret_inv in Hr. subst x.
  eexists v, _. split; [exact Hg|]. split; [reflexivity|].
  rewrite Thunk.Thunk.force_delay, Thunk.Thunk.force_pure. reflexivity.
Qed.

Lemma tres_map_t {X Y} (h : X -> tree Y) : forall l ys, ValueTreeDomain.tres (map_t h l) ys ->
  Forall2 (fun x y => ValueTreeDomain.tres (h x) y) l ys.
Proof.
  induction l as [|x l IH]; intros ys H; cbn [map_t] in H.
  - apply ValueTreeDomain.tres_ret_inv in H. subst ys. constructor.
  - destruct (ValueTreeDomain.tres_bind _ _ _ H) as (y & Hy & H1).
    destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (ys' & Hys & H2).
    apply ValueTreeDomain.tres_ret_inv in H2. subst ys. constructor; [exact Hy|exact (IH _ Hys)].
Qed.

Lemma f2_nth {A B} (R : A -> B -> Prop) : forall l1 l2 i a, Forall2 R l1 l2 -> nth_error l1 i = Some a ->
  exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  intros l1 l2 i a H. revert i. induction H as [|x y l1 l2 Hxy _ IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. exists y. split; [reflexivity|exact Hxy].
  - exact (IH i E).
Qed.

(** The pin: [vframe_ok] of a frame of the tree view runs every
    zero-binder branch body to its graph value within the load fuel. *)
Theorem case_frame_pin {declarations : Ast.Env.global_declarations} Γ ci pars pr brs rho Fr i br :
  ValueTreeDomain.tres (pcase_frame_t P ci pars pr brs rho) Fr ->
  VGPlugHolds.vframe_ok (declarations := declarations) Q Γ Fr ->
  nth_error brs i = Some br -> fst br = [] ->
  exists v, G (Cev (pF P) (pmr P) (Eeval (pp_G P) (snd br) rho [])) v /\
    force_val v = whnf (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (vp_fuel Q) (vp_G Q) (snd br) rho.
Proof.
  intros Ht Hok Ei Eb. unfold pcase_frame_t in Ht.
  destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (pp_P P)) (IL.ci_inst_i ci)) as [u o].
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (vals & _ & H1).
  destruct (VGView.split_pars o vals) as [pv pinv].
  destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (pred & _ & H2).
  destruct (ValueTreeDomain.tres_bind _ _ _ H2) as (bv & Hbv & H3).
  apply ValueTreeDomain.tres_ret_inv in H3. subst Fr.
  pose proof (tres_map_t _ _ _ Hbv) as Hf.
  destruct (f2_nth _ _ _ _ _ Hf Ei) as ([names vb] & Ebv & Hb).
  cbn beta in Hb. destruct br as [cx body]. cbn [fst snd] in Eb |- *. subst cx. cbn [length] in Hb.
  destruct (ValueTreeDomain.tres_bind _ _ _ Hb) as (vb' & Hvb & Hr). apply ValueTreeDomain.tres_ret_inv in Hr.
  injection Hr as _ <-. cbn [pclos_t] in Hvb.
  destruct (tres_psusp _ _ _ Hvb) as (v & th & Hg & -> & Eth).
  cbn [VGPlugHolds.vframe_ok VGPlugHolds.case_frame_ok] in Hok.
  destruct Hok as (ci' & pars' & pr' & brs' & rho' & _ & _ & _ & _ & _ & Efr & _).
  unfold VGView.case_frame in Efr.
  destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P Q)) (IL.ci_inst_i ci')) as [u' o'].
  destruct (VGView.split_pars o' _) as [pv' pinv'].
  apply (f_equal (fun F : vframe tvalue => match F with FCase _ _ _ _ _ _ b => b | _ => [] end)) in Efr.
  cbv beta iota in Efr. rewrite Efr in Ebv. rewrite nth_error_map in Ebv.
  destruct (nth_error brs' i) as [[cx' body']|]; cbn in Ebv; [|discriminate].
  injection Ebv as _ Evb. destruct #|cx'|; cbn [VGView.vclos] in Evb; [|discriminate].
  destruct (susp_pin _ _ _ _ _ (eq_sym Evb)) as (_ & _ & E). exists v. split; [exact Hg|]. rewrite <- Eth, E. reflexivity.
Qed.

(** At load fuel [0] the machine answers [Tbot]: then no view frame with a
    zero-binder branch whose evaluation answers a non-[Tbot] value
    ([ValueTreeGood.ev_good] gives that for every witnessed program state)
    is [vframe_ok]. *)
Corollary case_frame_not_ok {declarations : Ast.Env.global_declarations} Γ ci pars pr brs rho Fr i br :
  vp_fuel Q = 0 -> ValueTreeDomain.tres (pcase_frame_t P ci pars pr brs rho) Fr ->
  nth_error brs i = Some br -> fst br = [] ->
  (forall v, G (Cev (pF P) (pmr P) (Eeval (pp_G P) (snd br) rho [])) v -> force_val v <> Tbot) ->
  ~ VGPlugHolds.vframe_ok (declarations := declarations) Q Γ Fr.
Proof.
  intros E0 Ht Ei Eb Hnb Hok. destruct (case_frame_pin Γ ci pars pr brs rho Fr i br Ht Hok Ei Eb) as (v & Hg & E).
  rewrite E0 in E. unfold ILLazyMachine.whnf in E. rewrite ILLazyMachine.M.eval_0 in E. exact (Hnb v Hg E).
Qed.

End Pin.

(** ** 4. STOP (urp-u7v3): [head_wit] asks a let-free case frame

    The repaired [rvo_head] asks [head_wit Γ hv x K], whose
    [∥ rframes_of Q Γ x0 K t0 ∥] carries, at every case frame of [K],
    [VGPlugHolds.case_letfree] of the TYPED case [t0]'s branch contexts
    ([rfr_case]).  The view does not check let-freeness: a stuck [match]
    of a RELEVANT inductive whose constructor has a let-bound field is not
    frozen ([LazyFront.case_view] builds its contexts with the let bodies,
    [lz_fields_context]), so the view of the stuck switch on a level is
    [(HLevel l, [FCase …])] ([view_switch_level]); its only [rview_of]
    clause is [rvo_head] ([rview_level_case]), whose case is typed, so
    [case_letfree] fails ([case_letfree_lets]). *)

Section LetStop.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Import ILLazyMachine.

(** The let shape of a context. *)
Definition bshape (Δ : context) : list bool := map (fun d => match decl_body d with Some _ => true | None => false end) Δ.

Lemma bshape_mapi_rec (g : nat -> term -> term) : forall Δ n,
  bshape (mapi_rec (fun k d => map_decl (g k) d) Δ n) = bshape Δ.
Proof.
  induction Δ as [|d Δ IH]; intros n; [reflexivity|]. cbn [mapi_rec bshape map]. unfold bshape in IH. rewrite IH.
  destruct d as [na [b|] ty s]; reflexivity.
Qed.

Lemma bshape_fold g Δ : bshape (fold_context_k g Δ) = bshape Δ.
Proof. rewrite fold_context_k_alt. unfold mapi. apply bshape_mapi_rec. Qed.


Lemma bshape_su fs (g : term -> term) Δ : bshape (map_context_su fs g Δ) = bshape Δ.
Proof. unfold bshape, map_context_su. rewrite map_map. apply map_ext. intros [na [b|] ty s]; reflexivity. Qed.

Lemma bshape_length Δ : #|bshape Δ| = #|Δ|.
Proof. apply length_map. Qed.

Lemma bshape_map2 : forall (l : list aname) Δ, #|l| = #|Δ| -> bshape (map2 set_binder_name l Δ) = bshape Δ.
Proof.
  induction l as [|a l IH]; intros [|d Δ] E; cbn in E; try discriminate; [reflexivity|].
  cbn [map2 bshape map]. unfold bshape in IH. rewrite IH by lia. reflexivity.
Qed.

Lemma bshape_asm : forall Δ Δ', bshape Δ = bshape Δ' -> ValueOrigin.assumptions Δ -> ValueOrigin.assumptions Δ'.
Proof.
  induction Δ as [|d Δ IH]; intros [|d' Δ'] E H; cbn in E; try discriminate; [constructor|].
  injection E as E1 E2. inversion H as [|? ? Hd HΔ]; subst. constructor; [|exact (IH Δ' E2 HΔ)].
  rewrite Hd in E1. destruct (decl_body d'); [discriminate|reflexivity].
Qed.

Lemma bshape_branch ci mdecl p bctx cdecl : #|bctx| = #|cdecl.(cstr_args)| ->
  bshape (case_branch_context ci mdecl p bctx cdecl) = bshape cdecl.(cstr_args).
Proof.
  intros E. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen, inst_case_context,
    cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  rewrite bshape_map2.
  - rewrite bshape_fold. unfold subst_instance; cbn. unfold subst_instance_context.
    rewrite bshape_su, bshape_fold, bshape_fold. reflexivity.
  - rewrite E. unfold subst_instance; cbn. unfold subst_instance_context, map_context_su.
    rewrite fold_context_k_length, length_map, fold_context_k_length, fold_context_k_length. reflexivity.
Qed.

(** A typed case on an inductive one of whose constructors has a let-bound
    field is not [case_letfree]: its branch context keeps the let
    ([wf_branches]: the branch binds all the fields). *)
Lemma case_letfree_lets Γ ci p x0 brs T mdecl idecl i cdecl :
  typing Σ Γ (tCase ci p x0 brs) T -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error idecl.(ind_ctors) i = Some cdecl -> ~ ValueOrigin.assumptions cdecl.(cstr_args) ->
  ~ VGPlugHolds.case_letfree ci p brs mdecl idecl.
Proof.
  intros ht Hdecl hc hna [_ Hb]. pose proof HS as (wfΣ & _ & _).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht)
    as (ps & md & id & hd & _ & _ & _ & hb).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (wfΣ := wfΣ) Hdecl)) as [<- <-].
  destruct hb as [wf_brs _].
  destruct (f2_nth _ _ _ _ _ wf_brs hc) as (br & Ebr & wfb).
  pose proof (Forall2_length wfb) as El. unfold forget_types in El. rewrite length_map in El.
  apply hna. eapply bshape_asm; [|exact (Hb i br cdecl Ebr hc)].
  rewrite bshape_branch; [reflexivity|unfold forget_types; rewrite length_map; exact El].
Qed.

(** [rview_level_case] (the old [head_wit]'s plug stack of a level head with one case frame: typed and
    let-free) was REMOVED with the Iface repair of urp-u7f3q (option (b): [head_wit] asks the plug stack
    only of let-free frames); its [gwit] reading [grview_level_case] stays. *)

(** Every case frame of the tree view is an [FCase] at [pcase_info_of]. *)
Lemma tres_case_frame ci pars pr brs rho Fr : ValueTreeDomain.tres (pcase_frame_t P ci pars pr brs rho) Fr ->
  exists u pv pinv pn pred bv, Fr = FCase (pcase_info_of P ci) u pv pinv pn pred bv.
Proof.
  intros Ht. unfold pcase_frame_t in Ht.
  destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (pp_P P)) (IL.ci_inst_i ci)) as [u o].
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (vals & _ & H1).
  destruct (VGView.split_pars o vals) as [pv pinv].
  destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (pred & _ & H2).
  destruct (ValueTreeDomain.tres_bind _ _ _ H2) as (bv & _ & H3).
  apply ValueTreeDomain.tres_ret_inv in H3. subst Fr. eexists _, _, _, _, _, _. reflexivity.
Qed.

(** The view of a non-frozen switch stuck on a level: the level, under the
    one case frame. *)
Lemma view_switch_level ci pars pr g brs rho hK :
  pfrozen P ci = false ->
  (GIdx.gidx_leb (LazyFront.lp_ngi (pp_P P)) g = true \/
   exists j, LazyFront.tb_atom_of (LazyFront.lp_tb (pp_P P)) g = LazyFront.AHyp j) ->
  ValueTreeDomain.tres (pview_t P (Taccu (TAswitch ci pars pr (Taccu (TAid g) []) brs rho) [])) hK ->
  exists l Fr, ValueTreeDomain.tres (pcase_frame_t P ci pars pr brs rho) Fr /\ hK = (HLevel l, [Fr]).
Proof.
  intros Hf Hg Ht. unfold pview_t in Ht. cbn [pspine_t] in Ht. rewrite Hf in Ht.
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (Fr & HFr & H1). cbn [pspine_t VGView.cons_app] in H1.
  unfold patom_view_t in H1. cbn [VGView.cons_app] in H1.
  destruct (GIdx.gidx_leb (LazyFront.lp_ngi (pp_P P)) g) eqn:Eg.
  - apply ValueTreeDomain.tres_ret_inv in H1. subst hK. eexists _, Fr; split; [exact HFr|reflexivity].
  - destruct Hg as [Hg|(j & Ej)]; [discriminate|]. rewrite Ej in H1.
    apply ValueTreeDomain.tres_ret_inv in H1. subst hK. eexists _, Fr; split; [exact HFr|reflexivity].
Qed.

End LetStop.

(** ** 5. The [gwit] reading of [H_view_spec] (current Iface text: application-form [clos_wit],
    [head_wit] up to [rred] with the plug stack asked only of let-free frames (urp-u7f3q,
    [498961bce]), frames [vframe_okR] ([faa309acd]))

    [ValueTreeDomain]'s exact view ([clos_wit] … [view_wit]) with [wit := gwit Q], texts verbatim
    otherwise ([rframes_of] in [head_wit] and [rvo_fix] stays [H_plug]'s, at [rwit]).  The family
    [grview_of fg] takes a flag: [fg = false] is the Iface text; [fg = true] guards [rvo_fix]'s
    plug stack by [vframe_lets_ok] as [head_wit]'s (the Iface text is false there:
    [H_view_gR_fix_letful_false], urp-u7v4). *)

Section GView.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Variable Q : vprog.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation wit := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation G := (graph ebody).
Local Abbreviation Dom := (domain ebody).
Local Abbreviation CD := (comp_domain ebody).
Import ILLazyMachine.

(** A frame [plug_red] accepts at SOME load fuel (WP-urp-u7v2's repair (a)); moved here from the
    Iface of [ValueTreeDomain] by LAZY_URP_NOFUEL §2.10 (its only Iface consumer was the old
    [H_plug]); [view_frames_okR] below stays proved. *)
Definition vframe_okR (Γ : context) (F : vframe tvalue) : Prop :=
  exists Q', strip_lazy Q' = strip_lazy Q /\
    LazyEngine.reduce_front (vp_fuel Q') (vp_decls Q') (vp_ctx Q') (vp_goal Q') = Some (vp_P Q') /\
    VGPlugHolds.vframe_ok (declarations := declarations) Q' Γ F.

(** The Iface's Kripke [clos_wit] (§2.11.1) at [wit := gwit Q] (urp-u7root: the Iface is generic
    in [wit]; formerly a verbatim copy). *)
Definition gclos_wit (Γ Δ : context) (cl : tvalue) (b : term) : Prop :=
  ValueTreeDomain.clos_wit (Σ := Σ) Q wit Γ Δ cl b.

Definition grcase_of (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (pars pinvs : list tvalue) (pred : tvalue) (brs' : list (list aname * tvalue)) : Prop :=
  Forall2 (fun v a => wit Γ v a) pars p.(pparams) /\
  Forall2 (fun v a => wit Γ v a) pinvs p.(pindices) /\
  gclos_wit Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) pred p.(preturn) /\
  #|brs'| = #|brs| /\
  (forall i names b br cdecl,
     nth_error brs' i = Some (names, b) -> nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     names = map decl_name br.(bcontext) /\
     gclos_wit Γ (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) b br.(bbody)).

Inductive gxframes_of (Γ : context) (x : term) : list (vframe tvalue) -> term -> Prop :=
| gxfr_nil : gxframes_of Γ x [] x
| gxfr_app vs args K t :
    Forall2 (fun v a => wit Γ v a) vs (map aa_arg args) ->
    gxframes_of Γ (mkApps x args) K t -> gxframes_of Γ x (FApp vs :: K) t
| gxfr_proj p u pars s K t :
    gxframes_of Γ (tProj p u pars s x) K t -> gxframes_of Γ x (FProj p :: K) t
| gxfr_fix fixapp na sA sB A B f K t :
    wit Γ fixapp f ->
    gxframes_of Γ (tApp na sA sB A B f x) K t -> gxframes_of Γ x (FFix fixapp :: K) t
| gxfr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    grcase_of Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    gxframes_of Γ (tCase ci p x brs) K t ->
    gxframes_of Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

Definition grblock_of (Γ : context) (mfix : list (aname * tvalue * nat * tvalue)) (mfix' : mfixpoint) : Prop :=
  #|mfix| = #|mfix'| /\
  forall i na ty ra b d,
    nth_error mfix i = Some (na, ty, ra, b) -> nth_error mfix' i = Some d ->
    na = d.(dname) /\ ra = d.(rarg) /\ wit Γ ty d.(dtype) /\ gclos_wit Γ (fix_context mfix') b d.(dbody).

Inductive grhead_of (Γ : context) : term -> vhead tvalue -> Prop :=
| grho_sort s : grhead_of Γ (tSort s) (HSort s)
| grho_prod na sA sB A B dom cod :
    wit Γ dom A -> gclos_wit Γ [vass na sA A] cod B ->
    grhead_of Γ (tProd na sA sB A B) (HProd na dom cod)
| grho_lambda na sA sB A B b dom body :
    wit Γ dom A -> gclos_wit Γ [vass na sA A] body b ->
    grhead_of Γ (tLambda na sA sB A B b) (HLambda na dom body)
| grho_level l : l < #|Γ| -> grhead_of Γ (tRel (#|Γ| - 1 - l)) (HLevel l)
| grho_const c u : grhead_of Γ (tConst c u) (HConst c u)
| grho_cofix mfix mfix' idx : grblock_of Γ mfix mfix' -> grhead_of Γ (tCoFix mfix' idx) (HCoFix mfix idx)
| grho_case ci p c brs mdecl idecl pars pinvs pred cv brs' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    grcase_of Γ ci p brs mdecl idecl pars pinvs pred brs' -> wit Γ cv c ->
    grhead_of Γ (tCase ci p c brs) (HCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred cv brs').


Local Abbreviation lets_ok K := (forallb (vframe_lets_ok (vinductive_g (ot_lookup otree P))) K).

Definition ghead_wit (Γ : context) (hv : tvalue) (x : term) (K : list (vframe tvalue)) : Prop :=
  exists x0 t0, wit Γ hv x0 /\ rred Γ x0 x /\
    (lets_ok K = true ->
       ∥ rframes_of (Σ := Σ) (declarations := declarations) Q Γ x0 K t0 ∥ /\ exists T, ∥ typing Σ Γ t0 T ∥) /\
    gxframes_of Γ x0 K t0.

Inductive grview_of (fg : bool) (Γ : context) (t : term) : vhead tvalue -> list (vframe tvalue) -> tvalue -> Prop :=
| grvo_head x h K hv :
    grhead_of Γ x h -> ghead_wit Γ hv x K -> gxframes_of Γ x K t ->
    grview_of fg Γ t h K hv
| grvo_ind i u args vs K hv :
    Forall2 (fun v a => wit Γ v a) vs args ->
    gxframes_of Γ (tInd i u args) K t -> grview_of fg Γ t (HInd i u) (VGViewHolds.vapp_frame vs K) hv
| grvo_construct i k u args vs K hv :
    Forall2 (fun v a => wit Γ v a) vs args ->
    gxframes_of Γ (tConstruct i k u args) K t -> grview_of fg Γ t (HConstruct i k u) (VGViewHolds.vapp_frame vs K) hv
| grvo_fix mfix mfix' idx K hv :
    grblock_of Γ mfix mfix' -> wit Γ hv (tFix mfix' idx) ->
    gxframes_of Γ (tFix mfix' idx) K t ->
    (if fg then lets_ok K = true -> ∥ rframes_of (Σ := Σ) (declarations := declarations) Q Γ (tFix mfix' idx) K t ∥
     else ∥ rframes_of (Σ := Σ) (declarations := declarations) Q Γ (tFix mfix' idx) K t ∥) ->
    grview_of fg Γ t (HFix mfix idx) K hv.

Definition gview_wit (fg : bool) (Γ : context) (w : tvalue) (r : term) (hK : vview) : Prop :=
  exists r0, rred Γ r r0 /\ grview_of fg Γ r0 (fst hK) (snd hK) (phead_val P w).

(** The statement of this packet: [H_view_spec] at [wit := gwit Q] ([fg = false]: verbatim;
    [fg = true]: [rvo_fix] let-guarded). *)
Definition H_view_gR_spec (fg : bool) : Prop :=
  forall Γ v w r, G (Cwhnf P v) (Some w) -> wit Γ w r ->
    CD (pview_t P w) /\ forall hK, ValueTreeDomain.tres (pview_t P w) hK ->
      gview_wit fg Γ w r hK /\ Forall (vframe_okR Γ) (snd hK).

(** *** The Iface's unguarded [rvo_fix] plug stack is false at a let-bearing case frame

    A fixpoint whose recursive argument is irrelevant ([ILRed.fix_rel_ok = false]) is entered with
    fix off ([ILLazyMachine.enter_fix]/[grabrec]): applied to enough arguments it is the
    accumulator [TAfix], and its view is the [HFix] head ([pspine_t]).  Under a stuck non-frozen
    switch on a let-bearing inductive the view is [(HFix fv i, [FApp [a]; FCase …])]; the only
    clause for [HFix] is [rvo_fix], whose [rframes_of] carries [case_letfree] of a typed case
    (the endpoint is a reduct of the typed witness), false by [case_letfree_lets]. *)

Definition fix_letful_switch (w : tvalue) : Prop :=
  exists ci pars pr a mfix rho i brs rho' mdecl idecl j cdecl,
    w = Taccu (TAswitch ci pars pr (Taccu (TAfix a (Tpap (Tfix mfix rho i) [] true)) []) brs rho') [] /\
    pfrozen P ci = false /\ ILRed.fix_rel_ok mfix i = false /\
    declared_inductive Σ (ci_ind (pcase_info_of P ci)) mdecl idecl /\
    nth_error idecl.(ind_ctors) j = Some cdecl /\ ~ ValueOrigin.assumptions cdecl.(cstr_args).

Lemma fix_letful_view w hK : fix_letful_switch w -> ValueTreeDomain.tres (pview_t P w) hK ->
  exists fv i a ci u pars opinvs pn pred brs' mdecl idecl j cdecl,
    hK = (HFix fv i, [FApp [a]; FCase ci u pars opinvs pn pred brs']) /\ declared_inductive Σ ci.(ci_ind) mdecl idecl /\
    nth_error idecl.(ind_ctors) j = Some cdecl /\ ~ ValueOrigin.assumptions cdecl.(cstr_args).
Proof.
  intros (ci & pars & pr & a & mfix & rho & i & brs & rho' & mdecl & idecl & j & cdecl & -> & Hf & Hr & Hd & Hc & Hn) Ht.
  unfold pview_t in Ht. cbn [pspine_t] in Ht. rewrite Hf in Ht.
  destruct (ValueTreeDomain.tres_bind _ _ _ Ht) as (Fr & HFr & H1). cbn [pspine_t VGView.cons_app app] in H1.
  rewrite Hr in H1. destruct (ValueTreeDomain.tres_bind _ _ _ H1) as (fv & _ & H2).
  apply ValueTreeDomain.tres_ret_inv in H2. subst hK. cbn [VGView.cons_app].
  destruct (tres_case_frame Q ci pars pr brs rho' Fr HFr) as (u & pv & pinv & pn & pred & bv & ->).
  exists fv, i, a, (pcase_info_of P ci), u, pv, pinv, pn, pred, bv, mdecl, idecl, j, cdecl.
  split; [reflexivity|]. split; [exact Hd|]. split; [exact Hc|exact Hn].
Qed.

(** Subject reduction along a non-block chain (R2: [rred] is [reds_nb]; no guard hypothesis). *)
Lemma reds_typing_g Γ x y A : typing Σ Γ x A -> Red1aNb.reds_nb Σ Γ x y -> typing Σ Γ y A.
Proof. pose proof HS as (wfΣ & hInj & _). intros h r. exact (snd (Red1aNb.reds_nb_cumul wfΣ hInj h r)). Qed.

Theorem gview_wit_fix_letful Γ w r hK : fix_letful_switch w -> ValueTreeDomain.tres (pview_t P w) hK ->
  wit Γ w r -> ~ gview_wit false Γ w r hK.
Proof.
  intros Hl Ht Hw (r0 & [rr] & Hv). pose proof HS as (wfΣ & _ & _).
  destruct (fix_letful_view w hK Hl Ht)
    as (fv & i & a & ci & u & pars & opinvs & pn & pred & brs' & mdecl & idecl & j & cdecl & -> & Hd & Hc & Hn).
  destruct (rwit_typed (ValueTreeGood.gwit_rwit Q Γ w r Hw)) as [(B & hB)].
  pose proof (reds_typing_g Γ r r0 B hB rr) as h0.
  cbn [fst snd] in Hv. inversion Hv as [x h K hv0 Hh _ _| | |mfix mfix' idx K hv0 _ _ _ [D]]; subst.
  - inversion Hh.
  - inversion D as [|vs args K' t' _ D1| | |]; subst.
    inversion D1 as [| | | |ci' p' brs0 md id pars' pinvs' pred' brs'' K'' t'' Hd' _ Hlf D2]; subst.
    inversion D2; subst.
    destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hd)
      (declared_inductive_to_gen (wfΣ := wfΣ) Hd')) as [E1 E2]. subst.
    exact (case_letfree_lets HS Γ _ _ _ _ B _ _ j cdecl h0 Hd' Hc Hn Hlf).
Qed.

(** Hence the verbatim reading [H_view_gR_spec false] (and [ValueTreeDomain.H_view_spec], whose
    [rvo_fix] is the same) fails at every witnessed whnf answer that is such a switch. *)
Corollary H_view_gR_fix_letful_false Γ v w r hK : H_view_gR_spec false -> G (Cwhnf P v) (Some w) -> wit Γ w r ->
  fix_letful_switch w -> ValueTreeDomain.tres (pview_t P w) hK -> False.
Proof.
  intros H Hg Hw Hl Ht. exact (gview_wit_fix_letful Γ w r hK Hl Ht Hw (proj1 (proj2 (H Γ v w r Hg Hw) hK Ht))).
Qed.

(** *** The frame conjunct: the view's frames are [plug_red]'s good frames at the refuelled
    program of [view_fuel] ([VGPlugHolds.vspine_frames_ok] on the readback of a reduct of the
    witness, [held_canon]). *)
Lemma view_frames_okR (Hrf : ValueTreeVerdict.refuel Q) Γ w r hK : wit Γ w r ->
  ValueTreeDomain.tres (pview_t P w) hK -> Forall (vframe_okR Γ) (snd hK).
Proof.
  intros Hw Ht. pose proof HS as (wfΣ & hInj & translated).
  destruct (ValueTreeGoodOps.view_fuel Q Hrf w hK Ht) as (Q' & E & R & Ev).
  pose proof (ValueTreeGoodPlug.tr_rwit Q Q' E R Γ w r (ValueTreeGood.gwit_rwit _ _ _ _ Hw)) as Hw'.
  pose proof (rwit_ctx Hw') as Hc'.
  destruct (ILLazyInv.is_thunk w) eqn:Et.
  - destruct w; try discriminate. subst hK. constructor.
  - (* the [vty] half of the witness, read back ([holds_of_vty]); no conversion to [r] needed *)
    pose proof Hw' as (_ & _ & _ & _ & [((B & hB) & (r' & B' & hv))]).
    destruct (VGInstance.holds_of_vty HS Q' Γ w r' B' Hc' (typing_wf_local hB) (rwit_twf Hw') hv) as [(u & Hh & _)].
    destruct (VGView.held_canon HS Hh) as [(w0 & B0 & hw0 & HLw & Hx & _)].
    destruct (VGOps.inst_at HS Q' Γ Hc' (typing_wf_local hw0)) as [FO _].
    pose proof (VGPlugHolds.vspine_frames_ok wfΣ translated Q' Γ FO w w0 B0 [] hw0 HLw (vtwf_twf _ _ (rwit_twf Hw')) Et Hx (Forall_nil _)) as H.
    unfold VGView.vview in Ev. rewrite Ev in H.
    eapply Forall_impl; [exact H|]. intros F HF. exists Q'. split; [exact E|]. split; [exact R|exact HF].
Qed.

End GView.

(** *** Toward [CD (pview_t P w)] (urp-u7v4, WP-urp-u7v4 next step 1): the view's suspensions are
    defined calls ([ev_good]) when their decoded code is strongly normalising; strong
    normalisation passes to [cred]-congruence positions. *)

Section GDom.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ PCUICNormalInjectivity.Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation Dom := (domain ebody).
Local Abbreviation CRed := (ILRed.cred (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q))
  (LazyFront.lp_F (vp_P Q))).
Local Abbreviation CRacc T := (Acc (fun u v => CRed v u) T).
Local Abbreviation twf0 := (ILLazyInv.twf (vF Q) (ILRed.f_delta (vF Q)) (LazyFront.lp_F (vp_P Q))
  (LazyFront.lp_mr (vp_P Q)) (LazyFront.lp_glob (vp_P Q))).
Import ILLazyMachine.

(** Strong normalisation at a congruence position. *)
Lemma acc_cong (C : IL.il -> IL.il) : (forall a b, CRed a b -> CRed (C a) (C b)) -> forall x, CRacc (C x) -> CRacc x.
Proof.
  intros HC x H. remember (C x) as y eqn:Ey. revert x Ey.
  induction H as [y _ IH]. intros x ->. constructor. intros x' Hx'. exact (IH (C x') (HC x x' Hx') x' eq_refl).
Qed.

(** The calls a view tree makes are defined suspensions. *)
Definition SOK (x : ecall) : Prop :=
  (exists c rho, x = Cev (pF P) (pmr P) (Eeval (pp_G P) c rho [])) /\ Dom x.

Lemma SOK_domain x : SOK x -> Dom x.
Proof. exact (@proj2 _ _). Qed.

(** A suspension of a code whose decoding is strongly normalising. *)
Lemma susp_sok Γ k c rho es : vctx_ok declarations Q Γ -> wf_local Σ Γ -> LazyFront.lp_ng (vp_P Q) <= k ->
  Forall twf0 rho -> ILLazyTerm.envh (ValueTreeGood.good Q k) (IL.fvs 0 c) rho -> ILLazyDecode.tdecs rho es ->
  CRacc (ILDecode.dsubst es 0 c) -> IL.iclosed #|es| c = true -> IL.ifix_ok c = true ->
  Forall (fun g => GIdx.gidx_to_nat g < k) (IL.atoms_of c) ->
  ValueTreeOpsDomain.calls_ok SOK (psusp_t P c rho).
Proof.
  intros Hc wf Hk Hw Hg Hd HA Hcl Hfx Hat. cbn [ValueTreeOpsDomain.calls_ok psusp_t]. split; [|intros; exact I].
  split; [exists c, rho; reflexivity|].
  exact (proj1 (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ k c rho es Hc wf Hk Hw Hg Hd HA Hcl Hfx Hat)).
Qed.

(** [good] of a closure: its code's atoms and its environment at the code's free variables. *)
Lemma good_clos_inv k t rho : ValueTreeGood.good Q k (Tclos t rho) ->
  ILLazyTermBase.acode k t /\ ILLazyTerm.envh (ValueTreeGood.good Q k) (IL.fvs 0 t) rho.
Proof.
  intros [M0 H]. split.
  - pose proof (H M0 (le_n _)) as H0. inversion H0; subst. assumption.
  - intros i v Hi Hv. exists M0. intros M HM. pose proof (H M HM) as H1. inversion H1; subst. eauto.
Qed.

(** The λ-domain suspension of a closure head ([pspine_t]'s [Tclos] case). *)
Lemma clos_dom_sok Γ k na A b rho T : vctx_ok declarations Q Γ -> wf_local Σ Γ -> LazyFront.lp_ng (vp_P Q) <= k ->
  twf0 (Tclos (IL.Ilam na A b) rho) -> ValueTreeGood.good Q k (Tclos (IL.Ilam na A b) rho) ->
  ILLazyDecode.tdec (Tclos (IL.Ilam na A b) rho) T -> CRacc T ->
  ValueTreeOpsDomain.calls_ok SOK (psusp_t P A rho).
Proof.
  intros Hc wf Hk Hw Hg Hd HA.
  inversion Hw as [t rho' Hrho Hcl Hfx _| | | | | |]; subst.
  inversion Hd as [t rho' es Hes _ _| | | | | | | ]; subst.
  destruct (good_clos_inv k _ rho Hg) as [Hat Henv].
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as El.
  cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx. apply andb_true_iff in Hcl as [Hcl _]. apply andb_true_iff in Hfx as [Hfx _].
  unfold ILLazyTermBase.acode in Hat. cbn [IL.atoms_of] in Hat. apply Forall_app in Hat as [Hat _].
  apply (susp_sok Γ k A rho es Hc wf Hk Hrho); [| exact Hes | | rewrite <- El; exact Hcl | exact Hfx | exact Hat].
  - intros i v Hi Hv. apply (Henv i v); [cbn [IL.fvs]; apply in_or_app; left; exact Hi|exact Hv].
  - unfold ILDecode.dsubst in HA |- *. cbn [IL.strip IL.isubst] in HA.
    exact (acc_cong (fun x => IL.Ilam na x _) (fun a b' h => ILRed.cr_lam_l _ _ _ _ _ _ _ h) _ HA).
Qed.

(** **** Strong normalisation and scoping along the reducts of a decoding *)
Local Abbreviation IRed := (ILRed.ired (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q))
  (LazyFront.lp_F (vp_P Q))).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation IRedNb := (ILRed.ired_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q))
  (LazyFront.lp_F (vp_P Q))).

(** Every reduct of [T] is strongly normalising, has its atoms below [k], its fixpoint
    headers in order and is stripped: what the readback suspensions need. *)
Definition RD (k : nat) (T : IL.il) : Prop :=
  forall U, IRed T U -> CRacc U /\ ILLazyTermBase.acode k U /\ IL.ifix_ok U = true /\ IL.strip U = U.

Lemma RD_acc k T : RD k T -> CRacc T.
Proof. intros H. exact (proj1 (H T (rt_refl _ _ _))). Qed.

Lemma ired_map (C : IL.il -> IL.il) : (forall a b, CRed a b -> CRed (C a) (C b)) -> forall x y, IRed x y -> IRed (C x) (C y).
Proof.
  intros HC x y H. induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step, HC, H.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

Lemma RD_pos (C : IL.il -> IL.il) k : (forall a b, CRed a b -> CRed (C a) (C b)) ->
  (forall y, ILLazyTermBase.acode k (C y) -> ILLazyTermBase.acode k y) ->
  (forall y, IL.ifix_ok (C y) = true -> IL.ifix_ok y = true) ->
  (forall y, IL.strip (C y) = C y -> IL.strip y = y) ->
  forall x, RD k (C x) -> RD k x.
Proof.
  intros HC Ha Hf Hs x H U HU. destruct (H (C U) (ired_map C HC x U HU)) as (H1 & H2 & H3 & H4).
  split; [exact (acc_cong C HC U H1)|]. split; [exact (Ha U H2)|]. split; [exact (Hf U H3)|exact (Hs U H4)].
Qed.

Ltac pos_tac := intros;
  repeat match goal with
  | H : ILLazyTermBase.acode _ _ |- _ => unfold ILLazyTermBase.acode in H; cbn [IL.atoms_of] in H;
      repeat (apply Forall_app in H as [? H])
  | H : IL.ifix_ok _ = true |- _ => cbn [IL.ifix_ok] in H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : IL.strip _ = _ |- _ => cbn [IL.strip] in H; injection H; clear H; intros
  end; first [assumption | unfold ILLazyTermBase.acode; assumption | congruence].

Lemma RD_app_l k f a : RD k (IL.Iapp f a) -> RD k f.
Proof. apply (RD_pos (fun y => IL.Iapp y a)); [intros; apply ILRed.cr_app_l; assumption|pos_tac..]. Qed.

Lemma RD_app_r k f a : RD k (IL.Iapp f a) -> RD k a.
Proof. apply (RD_pos (fun y => IL.Iapp f y)); [intros; apply ILRed.cr_app_r; assumption|pos_tac..]. Qed.

Lemma RD_proj k p c : RD k (IL.Iproj p c) -> RD k c.
Proof. apply (RD_pos (fun y => IL.Iproj p y)); [intros; apply ILRed.cr_proj; assumption|pos_tac..]. Qed.

Lemma RD_case_scr k ci pars pr c brs : RD k (IL.Icase ci pars pr c brs) -> RD k c.
Proof. apply (RD_pos (fun y => IL.Icase ci pars pr y brs)); [intros; apply ILRed.cr_case_scr; assumption|pos_tac..]. Qed.

Lemma RD_mkIApps k : forall ts f, RD k (IL.mkIApps f ts) -> RD k f.
Proof. induction ts as [|t ts IH]; intros f H; [exact H|]. apply (RD_app_l k f t), IH, H. Qed.

(** At a witness's decoding: [SN] and the reflection of reducts ([canon_ired_a]). *)
Lemma RD_canon (sn : EngineSpec.SN Σ) Γ r B : vctx_ok declarations Q Γ -> typing Σ Γ r B ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans r)) ->
  RD (ng + #|Γ|) (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans r)).
Proof.
  intros Hc hr HL U HU. pose proof HS as (wfΣ & hInj & translated).
  destruct (VGOps.inst_at HS Q Γ Hc (typing_wf_local hr)) as [FO Emr].
  pose proof (ValueTreeGood.canon_acc HS Q sn Γ r B Hc hr HL) as HA.
  split.
  { clear -HA HU. apply clos_rt_rt1n in HU. induction HU as [|x y z s _ IH]; [exact HA|].
    apply IH. destruct HA as [HA]. exact (HA y s). }
  rewrite Emr in HU.
  destruct (ValueRep.canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HL HU) as [[w [-> [_ [hw HLw]]]]].
  split; [exact (ValueTreeGood.canon_atoms HS Q Γ w B Hc hw HLw)|].
  split; [exact (proj2 (VGWhnf.canon_scoped HS Q Γ w B Hc hw HLw))|].
  rewrite <- (ValueOrigin.canon_strip (decls := declarations) (vtbd Q #|Γ|) LazyFront.strict_policy (trans w)).
  apply IL.strip_idem.
Qed.

(** [RD_canon] along non-block chains: the reflection is [ValueRepNb.canon_ired_cnb] (guard-free);
    strong normalisation is still [ValueTreeGood.canon_acc] (H3c). *)
Lemma RD_canon_nb (sn : EngineSpec.SN Σ) Γ r B : vctx_ok declarations Q Γ -> typing Σ Γ r B ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans r)) ->
  forall U, IRedNb (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans r)) U ->
  CRacc U /\ ILLazyTermBase.acode (ng + #|Γ|) U /\ IL.ifix_ok U = true /\ IL.strip U = U.
Proof.
  intros Hc hr HL U HU. pose proof HS as (wfΣ & hInj & translated).
  destruct (VGOps.inst_at HS Q Γ Hc (typing_wf_local hr)) as [FO Emr].
  pose proof (ValueTreeGood.canon_acc HS Q sn Γ r B Hc hr HL) as HA.
  split.
  { pose proof (ILRed.ired_nb_ired _ _ _ _ _ HU) as HU'. clear -HA HU'. apply clos_rt_rt1n in HU'.
    induction HU' as [|x y z s _ IH]; [exact HA|].
    apply IH. destruct HA as [HA]. exact (HA y s). }
  rewrite Emr in HU.
  destruct (ValueRepNb.canon_ired_cnb wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HL HU) as [[w [-> [_ [hw HLw]]]]].
  split; [exact (ValueTreeGood.canon_atoms HS Q Γ w B Hc hw HLw)|].
  split; [exact (proj2 (VGWhnf.canon_scoped HS Q Γ w B Hc hw HLw))|].
  rewrite <- (ValueOrigin.canon_strip (decls := declarations) (vtbd Q #|Γ|) LazyFront.strict_policy (trans w)).
  apply IL.strip_idem.
Qed.

(** The machine flags' reduction is the table's. *)
Lemma ired_F0 x y : ILRed.ired (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q)) (vF Q) x y ->
  IRed x y.
Proof.
  intros H. induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step, ValueTreeGood.F0_HFt_c, H.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(** The same for non-block chains. *)
Lemma ired_F0_nb x y : ILRed.ired_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P Q))) (LazyFront.lp_glob (vp_P Q)) (vF Q) x y ->
  IRedNb x y.
Proof.
  intros H. induction H as [x y H|x|x y z _ IH1 _ IH2].
  - apply rt_step. induction H; try (econstructor; eassumption).
    apply ILRed.crn_head; [|assumption]. eapply ValueOrigin.ihead_mono_flags; [apply VGInstance.vF_le|eassumption].
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(** **** The suspensions of fixpoint types, block parameters and switch frames

    [H2]: [hh2] at a table fuel [Mr] where the thunk table is the link (WP-urp-u7f4: any fuel at δ off,
    a refuel fuel at δ on; [ValueTreeGood.good_iff]). *)
Section Fuel.
Variable Mr : nat.
Hypothesis HMr : vp_Gon Q = tlink (LazyFront.lp_F (vp_P Q)) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q))
  (LazyFront.lp_ng (vp_P Q)) Mr.
Local Abbreviation H2 k v := (ILLazyTerm.hh2 (tlink (vF Q) (LazyFront.lp_mr (vp_P Q)) gr_none hk_none (LazyFront.lp_gcode (vp_P Q)) k Mr)
  (vp_Gon Q) k v).
Local Abbreviation H2env k l rho := (forall i v, In i l -> nth_error rho i = Some v -> H2 k v).

Lemma env_good k (l1 l2 : list nat) rho : (forall i, In i l1 -> In i l2) -> H2env k l2 rho ->
  ILLazyTerm.envh (ValueTreeGood.good Q k) l1 rho.
Proof. intros Hs H i v Hi Hv. apply (ValueTreeGood.good_of Q Hrf k v Mr HMr). exact (H i v (Hs i Hi) Hv). Qed.

Lemma cred_mkIApps_h ts : forall f f', CRed f f' -> CRed (IL.mkIApps f ts) (IL.mkIApps f' ts).
Proof. induction ts as [|t ts IH]; intros f f' H; [exact H|]. cbn. apply IH. apply ILRed.cr_app_l. exact H. Qed.

Lemma acc_mkIApps_h f ts : CRacc (IL.mkIApps f ts) -> CRacc f.
Proof. exact (acc_cong (fun y => IL.mkIApps y ts) (fun a b h => cred_mkIApps_h ts a b h) f). Qed.

Lemma acc_mkIApps_arg h l1 x l2 : CRacc (IL.mkIApps h (l1 ++ x :: l2)) -> CRacc x.
Proof.
  rewrite IL.mkIApps_app. cbn [IL.mkIApps]. intros H. apply acc_mkIApps_h in H.
  exact (acc_cong (fun y => IL.Iapp (IL.mkIApps h l1) y) (fun a b h => ILRed.cr_app_r _ _ _ _ _ _ h) x H).
Qed.

Lemma pclos_nocall n c rho : ValueTreeOpsDomain.calls_ok SOK (pclos_t P (S n) c rho).
Proof. exact I. Qed.

Lemma fix_vals_sok Γ k mfix rho i T : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  twf0 (Tfix mfix rho i) -> H2 k (Tfix mfix rho i) -> ILLazyDecode.tdec (Tfix mfix rho i) T -> CRacc T ->
  ValueTreeOpsDomain.calls_ok SOK (pfix_vals_t P mfix rho).
Proof.
  intros Hc wf Hk Hw Hg Hd HA.
  inversion Hw as [| |? ? ? Hrho Hcl Hfx| | | |]; subst.
  inversion Hg as [| | ? ? ? Hat Henv | | | | | |]; subst.
  inversion Hd as [| |? ? ? es Hes _ _| | | | | ]; subst.
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as El.
  unfold pfix_vals_t. apply ValueTreeOpsDomain.map_calls. intros [[[na ty] ra] b] Hin.
  apply ValueTreeOpsDomain.calls_ok_bind.
  2:{ intros vty. apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
      destruct mfix as [|d0 mfix']; [destruct Hin|]. apply pclos_nocall. }
  cbn [IL.iclosed] in Hcl. pose proof (proj1 (forallb_forall _ _) Hcl _ Hin) as Hcl1. cbn in Hcl1.
  apply andb_true_iff in Hcl1 as [Hcl1 _].
  cbn [IL.ifix_ok] in Hfx. apply andb_true_iff in Hfx as [_ Hfx].
  pose proof (proj1 (forallb_forall _ _) Hfx _ Hin) as Hfx1. cbn in Hfx1. apply andb_true_iff in Hfx1 as [Hfx1 _].
  apply (susp_sok Γ k ty rho es Hc wf Hk Hrho); [| exact Hes | | rewrite <- El; exact Hcl1 | exact Hfx1 |].
  - eapply (env_good k _ _ rho); [|exact Henv]. intros j Hj. cbn [IL.fvs]. apply in_flat_map.
    exists (na, ty, ra, b). split; [exact Hin|]. apply in_or_app. left. exact Hj.
  - destruct (in_split _ _ Hin) as (m1 & m2 & ->). unfold ILDecode.dsubst in HA |- *.
    cbn [IL.strip IL.isubst] in HA. rewrite !map_app in HA. cbn [map] in HA.
    match type of HA with Acc _ (IL.Ifix (?M1 ++ (?na, ?x, ?ra, ?B) :: ?M2) ?i) =>
      exact (acc_cong (fun y => IL.Ifix (M1 ++ (na, y, ra, B) :: M2) i)
               (fun a b' h => ILRed.cr_fix_ty _ _ _ _ _ _ _ _ _ _ _ h) x HA) end.
  - unfold ILLazyTermBase.acode in Hat. cbn [IL.atoms_of] in Hat. rewrite Forall_forall in Hat |- *.
    intros g Hg'. apply Hat. apply in_flat_map. exists (na, ty, ra, b). split; [exact Hin|].
    apply in_or_app. left. exact Hg'.
Qed.

Lemma block_sok Γ k r np bt prho fs T : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  twf0 (Tblock r np bt prho fs) -> H2 k (Tblock r np bt prho fs) -> ILLazyDecode.tdec (Tblock r np bt prho fs) T ->
  CRacc T -> ValueTreeOpsDomain.calls_ok SOK (map_t (fun p => psusp_t P p prho) (tblock_pars np bt)).
Proof.
  intros Hc wf Hk Hw Hg Hd HA.
  inversion Hw as [| | | |? ? ? ? ? Hrho _ _ Hcl Hfx _ _| |]; subst.
  inversion Hg as [| | | | |? ? ? ? ? Hat Henv _| | |]; subst.
  inversion Hd as [| | | | |? ? ? ? ? es ts Hes _ _| | ]; subst.
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as El.
  apply ValueTreeOpsDomain.map_calls. intros p Hin.
  apply (susp_sok Γ k p prho es Hc wf Hk Hrho); [| exact Hes | | | |].
  - eapply (env_good k _ _ prho); [|exact Henv]. intros j Hj. apply in_flat_map. exists p. split; assumption.
  - destruct (in_split _ _ Hin) as (m1 & m2 & E). rewrite E, map_app, <- app_assoc in HA. cbn [map app] in HA.
    exact (acc_mkIApps_arg _ _ _ _ HA).
  - rewrite <- El. exact (proj1 (forallb_forall _ _) Hcl _ Hin).
  - exact (proj1 (forallb_forall _ _) Hfx _ Hin).
  - exact (proj1 (Forall_forall _ _) Hat _ Hin).
Qed.

Lemma frame_sok Γ k ci pars pr brs rho es tv : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  Forall twf0 rho -> ILLazyDecode.tdecs rho es -> ILDecode.switch_closed #|rho| ci pars pr brs = true ->
  IL.ifix_ok (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) = true ->
  ILLazyTermBase.acode k (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) ->
  H2env k (IL.fvs 0 (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs)) rho ->
  CRacc (ILDecode.switch_term es ci pars pr tv brs) ->
  ValueTreeOpsDomain.calls_ok SOK (pcase_frame_t P ci pars pr brs rho).
Proof.
  intros Hc wf Hk Hrho Hes Hcl Hfx Hat Henv HA.
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as El.
  unfold ILDecode.switch_closed in Hcl. cbn [IL.iclosed] in Hcl. cbn [IL.ifix_ok] in Hfx.
  apply andb_true_iff in Hcl as [Hcl Hclb]. apply andb_true_iff in Hcl as [Hcl _].
  apply andb_true_iff in Hcl as [Hclp Hclr].
  apply andb_true_iff in Hfx as [Hfx Hfxb]. apply andb_true_iff in Hfx as [Hfx _].
  apply andb_true_iff in Hfx as [Hfxp Hfxr].
  unfold ILLazyTermBase.acode in Hat. cbn [IL.atoms_of] in Hat.
  apply Forall_app in Hat as [Hatp Hat]. apply Forall_app in Hat as [Hatr Hat]. apply Forall_app in Hat as [_ Hatb].
  unfold ILDecode.switch_term in HA.
  unfold pcase_frame_t. destruct (LazyFront.tb_inst_of _ _) as [u o].
  apply ValueTreeOpsDomain.calls_ok_bind.
  { apply ValueTreeOpsDomain.map_calls. intros p Hin.
    apply (susp_sok Γ k p rho es Hc wf Hk Hrho); [| exact Hes | | | |].
    - eapply (env_good k _ _ rho); [|exact Henv]. intros j Hj. cbn [IL.fvs]. apply in_or_app. left.
      apply in_flat_map. exists p. split; assumption.
    - destruct (in_split _ _ Hin) as (m1 & m2 & E). rewrite E, map_app in HA. cbn [map] in HA.
      match type of HA with Acc _ (IL.Icase ?ci (?M1 ++ ?x :: ?M2) ?PR ?tv ?BR) =>
        exact (acc_cong (fun y => IL.Icase ci (M1 ++ y :: M2) PR tv BR)
                 (fun a b' h => ILRed.cr_case_par _ _ _ _ _ _ _ _ _ _ _ h) x HA) end.
    - rewrite <- El. exact (proj1 (forallb_forall _ _) Hclp _ Hin).
    - exact (proj1 (forallb_forall _ _) Hfxp _ Hin).
    - rewrite Forall_forall in Hatp |- *. intros g Hg. apply Hatp. apply in_flat_map. exists p. split; assumption. }
  intros vals. destruct (VGView.split_pars o vals) as [pv pinv].
  apply ValueTreeOpsDomain.calls_ok_bind.
  { unfold pcase_pred_t. destruct #|IL.ci_pnames ci| eqn:En; [|exact I].
    try rewrite En in Hclr; try rewrite En in HA. cbn [Nat.add] in Hclr.
    apply (susp_sok Γ k pr rho es Hc wf Hk Hrho); [| exact Hes | | rewrite <- El; exact Hclr | exact Hfxr | exact Hatr].
    - eapply (env_good k _ _ rho); [|exact Henv]. intros j Hj. cbn [IL.fvs]. try rewrite En. cbn [Nat.add].
      apply in_or_app. right. apply in_or_app. left. exact Hj.
    - match type of HA with Acc _ (IL.Icase ?ci ?PA ?x ?tv ?BR) =>
        exact (acc_cong (fun y => IL.Icase ci PA y tv BR)
                 (fun a b' h => ILRed.cr_case_ret _ _ _ _ _ _ _ _ _ h) x HA) end. }
  intros pred. apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
  apply ValueTreeOpsDomain.map_calls. intros [ctx b] Hin.
  apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I]. cbn [fst snd]. unfold pclos_t.
  destruct #|ctx| eqn:Ec; [|exact I]. destruct ctx; [|discriminate].
  pose proof (proj1 (forallb_forall _ _) Hclb _ Hin) as Hcl1. cbn in Hcl1.
  pose proof (proj1 (forallb_forall _ _) Hfxb _ Hin) as Hfx1. cbn in Hfx1.
  apply (susp_sok Γ k b rho es Hc wf Hk Hrho); [| exact Hes | | rewrite <- El; exact Hcl1 | exact Hfx1 |].
  - eapply (env_good k _ _ rho); [|exact Henv]. intros j Hj. cbn [IL.fvs]. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. right. apply in_flat_map. exists ([], b). split; [exact Hin|exact Hj].
  - destruct (in_split _ _ Hin) as (b1 & b2 & E). rewrite E in HA. unfold ILDecode.dbrs in HA.
    rewrite map_app in HA. cbn [map fst snd ILDecode.dctx length] in HA.
    match type of HA with Acc _ (IL.Icase ?ci ?PA ?PR ?tv (?B1 ++ (?cx, ?x) :: ?B2)) =>
      exact (acc_cong (fun y => IL.Icase ci PA PR tv (B1 ++ (cx, y) :: B2))
               (fun a b' h => ILRed.cr_case_br _ _ _ _ _ _ _ _ _ _ _ _ h) x HA) end.
  - rewrite Forall_forall in Hatb |- *. intros g Hg. apply Hatb. apply in_flat_map. exists ([], b).
    split; [exact Hin|]. cbn. exact Hg.
Qed.

(** **** The recursion over [pspine_t] *)
Lemma patom_view_sok g args acc : ValueTreeOpsDomain.calls_ok SOK (patom_view_t P g args acc).
Proof.
  unfold patom_view_t. destruct (GIdx.gidx_leb _ _); [exact I|].
  destruct (LazyFront.tb_atom_of _ _); exact I.
Qed.

(** GF-4: the code facts of the domain of a λ under [n] binders. *)
Lemma drop_lams_dom : forall n t na A b k, LazyReadback.drop_lams n t = IL.Ilam na A b -> ILLazyTermBase.acode k t ->
  ILLazyTermBase.acode k A /\ (forall j, In j (IL.fvs 0 A) -> n <= j -> In (j - n) (IL.fvs 0 t)).
Proof.
  induction n as [|n IH]; intros t na A b k E Ha.
  - cbn in E. subst t. unfold ILLazyTermBase.acode in *. cbn [IL.atoms_of IL.fvs] in *.
    apply Forall_app in Ha as [Ha _]. split; [exact Ha|]. intros j Hj _. rewrite Nat.sub_0_r. apply in_or_app. left. exact Hj.
  - destruct t as [| | |na0 A0 b0| | | | | | | |]; cbn in E; try discriminate.
    unfold ILLazyTermBase.acode in Ha. cbn [IL.atoms_of] in Ha. apply Forall_app in Ha as [_ Ha].
    destruct (IH b0 na A b k E Ha) as [HA Hf]. split; [exact HA|]. intros j Hj Hn.
    cbn [IL.fvs]. apply in_or_app. right. apply ILLazyTermBase.fvs_under1.
    replace (S (j - S n)) with (j - n) by lia. apply Hf; [exact Hj|lia].
Qed.

(** The λ-domain suspension of a partial application (GF-4): the domain code under the
    extended environment, as the kernel's [cClosure.ml] suspends it. The environment's
    decoding is the one the head's β (and, for a fixpoint, ι) steps produce from [T]. *)
Lemma pap_dom_parts R k v T :
  ILLazyInv.ktwf (vF Q) (ILRed.f_delta (vF Q)) (LazyFront.lp_F (vp_P Q)) (LazyFront.lp_mr (vp_P Q)) R v ->
  H2 k v -> ILLazyDecode.tdec v T ->
  ppap_dom_t P v = o_ret Tbot \/
  exists env es na A b, ppap_dom_t P v = psusp_t P A env /\
    ((exists t rho args, v = Tpap (Tclos t rho) args false /\ LazyReadback.drop_lams #|args| t = IL.Ilam na A b /\
        env = List.rev args ++ rho) \/
     (exists mfix rho i args d, v = Tpap (Tfix mfix rho i) args true /\ nth_error mfix i = Some d /\
        LazyReadback.drop_lams #|args| (IL.fd_body d) = IL.Ilam na A b /\
        env = List.rev args ++ ILLazyMachine.tfix_env_from mfix rho #|mfix|)) /\
    Forall (ILLazyInv.ktwf (vF Q) (ILRed.f_delta (vF Q)) (LazyFront.lp_F (vp_P Q)) (LazyFront.lp_mr (vp_P Q)) R) env /\
    ILLazyTerm.envh (ValueTreeGood.good Q k) (IL.fvs 0 A) env /\ ILLazyDecode.tdecs env es /\
    IL.iclosed #|env| A = true /\ IL.ifix_ok A = true /\ ILLazyTermBase.acode k A /\
    IRedNb T (ILDecode.dsubst es 0 (IL.Ilam na A b)).
Proof.
  intros Hw Hg Hd. unfold ppap_dom_t.
  destruct v as [|f args skip| | | | | |]; try (left; reflexivity).
  inversion Hw as [|? ? ? Hwf Hwa Hpap| | | | |]; subst.
  inversion Hg as [|? ? ? Hgf Hga| | | | | | |]; subst.
  inversion Hd as [|? ? ? tf ts Hdf Hda| | | | | |]; subst.
  pose proof (ILLazyDecode.tdecs_length _ _ Hda) as Ela.
  pose proof (ILLazyDecode.tdecs_closed _ _ Hda) as Hts.
  destruct f as [t rho| |mfix rho i| | | | |]; cbn [ILLazyInv.pap_ok] in Hpap; try (left; reflexivity); destruct skip; try (left; reflexivity).
  - (* closure *)
    destruct Hpap as (_ & Hb & Hlt).
    destruct (LazyReadback.drop_lams _ _) as [| | |na A b| | | | | | | |] eqn:Edl; try (left; reflexivity).
    inversion Hwf as [? ? Hwr Hct Hfx _| | | | | |]; subst.
    inversion Hgf as [? ? Hat Henv| | | | | | | |]; subst.
    inversion Hdf as [? ? es Hes _ _| | | | | | |]; subst.
    pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Ele. pose proof (ILLazyDecode.tdecs_closed _ _ Hes) as Hesc.
    destruct (drop_lams_dom _ _ _ _ _ k Edl Hat) as [HatA HfvA].
    assert (Hcl : IL.iclosed (#|args| + #|rho|) (IL.Ilam na A b) = true).
    { rewrite <- Edl. apply LazyReadbackFacts.iclosed_drop_lams; [lia|exact Hct]. }
    pose proof (LazyReadbackFacts.ifix_ok_drop_lams #|args| t Hfx) as Hfx'. rewrite Edl in Hfx'.
    cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx'. apply andb_true_iff in Hcl as [Hcl _]. apply andb_true_iff in Hfx' as [Hfx' _].
    assert (Hr : IRedNb (IL.mkIApps (ILDecode.dsubst es 0 t) ts) (ILDecode.dsubst (List.rev ts ++ es) 0 (IL.Ilam na A b))).
    { apply ired_F0_nb. rewrite <- Edl, Ela. apply LazyReadbackFacts.ired_drop_lams_nb; [exact Hb|lia|exact Hesc|exact Hts|rewrite <- Ele; exact Hct]. }
    right. exists (List.rev args ++ rho), (List.rev ts ++ es), na, A, b. split; [reflexivity|].
    split; [left; exists t, rho, args; split; [reflexivity|split; [exact Edl|reflexivity]]|].
    split; [apply List.Forall_app; split; [apply Forall_rev; exact Hwa|exact Hwr]|].
    split.
    { intros j v Hj Hv. apply (ValueTreeGood.good_of Q Hrf k v Mr HMr).
      destruct (Nat.ltb_spec j #|args|) as [Hj'|Hj'].
      * rewrite nth_error_app1 in Hv by (rewrite List.length_rev; exact Hj'). apply Hga. apply in_rev. exact (nth_error_In _ _ Hv).
      * rewrite nth_error_app2 in Hv by (rewrite List.length_rev; exact Hj'). rewrite List.length_rev in Hv.
        exact (Henv _ _ (HfvA j Hj Hj') Hv). }
    split; [exact (ILLazyDecode.tdecs_app _ _ _ _ (ILLazyDecode.tdecs_rev _ _ Hda) Hes)|].
    split; [rewrite List.length_app, List.length_rev; exact Hcl|].
    split; [exact Hfx'|]. split; [exact HatA|exact Hr].
  - (* fixpoint *)
    destruct Hpap as (d & Ed & Hf & Hrel & Hb & (a & Ena & Hca) & Hlt). rewrite Ed.
    destruct (LazyReadback.drop_lams _ _) as [| | |na A b| | | | | | | |] eqn:Edl; try (left; reflexivity).
    inversion Hwf as [| |? ? ? Hwr Hct Hfo| | | |]; subst.
    inversion Hgf as [| | ? ? ? Hat Henv | | | | | |]; subst.
    inversion Hdf as [| |? ? ? es Hes _ Hi| | | | | ]; subst.
    pose proof (ILLazyDecode.tdecs_length _ _ Hes) as Ele. pose proof (ILLazyDecode.tdecs_closed _ _ Hes) as Hesc.
    pose proof (nth_error_In _ _ Ed) as Hin.
    destruct (ILLazyTerm.fix_body_facts _ k _ _ _ Hct Hfo Hat Hin) as (Hcb & Hfb & Hab & Hfvb).
    destruct (drop_lams_dom _ _ _ _ _ k Edl Hab) as [HatA HfvA].
    assert (Hra : IL.fd_rarg d < #|args|) by (apply nth_error_Some; congruence).
    set (E := ILLazyMachine.tfix_env_from mfix rho #|mfix|).
    set (fs := ILRed.ifix_subst (ILStepCalc.fix_dec es mfix)).
    assert (Efs : ILLazyInv.fsub (ILStepCalc.fix_dec es mfix) #|mfix| = fs).
    { unfold fs. rewrite ILLazyInv.ifix_subst_fsub, ILStepCalc.length_fix_dec. reflexivity. }
    assert (HdE : ILLazyDecode.tdecs E (fs ++ es)).
    { rewrite <- Efs. apply ILLazyInv.tdecs_tfix_env_from; [exact Hes| |lia].
      cbn [IL.iclosed] in Hct |- *. exact Hct. }
    pose proof (ILLazyDecode.tdecs_length _ _ HdE) as ElE. pose proof (ILLazyDecode.tdecs_closed _ _ HdE) as HEc.
    assert (Hcl : IL.iclosed (#|args| + (#|mfix| + #|rho|)) (IL.Ilam na A b) = true).
    { rewrite <- Edl. apply LazyReadbackFacts.iclosed_drop_lams; [lia|exact Hcb]. }
    pose proof (LazyReadbackFacts.ifix_ok_drop_lams #|args| _ Hfb) as Hfx'. rewrite Edl in Hfx'.
    cbn [IL.iclosed IL.ifix_ok] in Hcl, Hfx'. apply andb_true_iff in Hcl as [Hcl _]. apply andb_true_iff in Hfx' as [Hfx' _].
    destruct (ILLazyDecode.tdecs_nth _ _ _ _ Hda Ena) as (tc & Etc & Hdc).
    assert (Hr : IRedNb (IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) ts)
                      (ILDecode.dsubst (List.rev ts ++ fs ++ es) 0 (IL.Ilam na A b))).
    { apply ired_F0_nb. eapply ILRed.ired_nb_trans.
      { apply ILRed.ired_nb_step. eapply ILStepCalc.fix_red_nb; try eassumption.
        - rewrite <- Ele. exact Hct.
        - exact (ILLazySound.tis_ctor_dec _ _ Hca Hdc). }
      rewrite <- Edl, Ela. apply LazyReadbackFacts.ired_drop_lams_nb; [exact Hb|lia| |exact Hts|].
      - rewrite forallb_app. apply andb_true_iff. split; [|exact Hesc].
        rewrite <- (ILLazyDecode.tdecs_closed _ _ HdE), forallb_app, Hesc, Bool.andb_true_r. reflexivity.
      - rewrite <- ElE. unfold E. rewrite ILLazyInv.length_tfix_env_from. exact Hcb. }
    right. exists (List.rev args ++ E), (List.rev ts ++ fs ++ es), na, A, b. split; [reflexivity|].
    split; [right; exists mfix, rho, i, args, d; split; [reflexivity|split; [exact Ed|split; [exact Edl|reflexivity]]]|].
    split.
    { apply List.Forall_app. split; [apply Forall_rev; exact Hwa|].
      unfold E. apply (ILLazyInv.ktwf_tfix_env_from _ _ _ _ _ mfix rho i); [exact Hwf|lia]. }
    split.
    { intros j v Hj Hv. apply (ValueTreeGood.good_of Q Hrf k v Mr HMr).
      destruct (Nat.ltb_spec j #|args|) as [Hj'|Hj'].
      * rewrite nth_error_app1 in Hv by (rewrite List.length_rev; exact Hj'). apply Hga. apply in_rev. exact (nth_error_In _ _ Hv).
      * rewrite nth_error_app2 in Hv by (rewrite List.length_rev; exact Hj'). rewrite List.length_rev in Hv.
        exact (ILLazyTerm.envh_fixenv _ _ k mfix rho i d Hat Hin Henv _ _ (HfvA j Hj Hj') Hv). }
    split; [exact (ILLazyDecode.tdecs_app _ _ _ _ (ILLazyDecode.tdecs_rev _ _ Hda) HdE)|].
    split; [rewrite List.length_app, List.length_rev; unfold E; rewrite ILLazyInv.length_tfix_env_from; exact Hcl|].
    split; [exact Hfx'|]. split; [exact HatA|exact Hr].
Qed.

Lemma pap_dom_sok Γ k v T : vctx_ok declarations Q Γ -> wf_local Σ Γ -> ng <= k ->
  twf0 v -> H2 k v -> ILLazyDecode.tdec v T -> RD k T -> ValueTreeOpsDomain.calls_ok SOK (ppap_dom_t P v).
Proof.
  intros Hc wf Hk Hw Hg Hd HR.
  destruct (pap_dom_parts _ k v T Hw Hg Hd) as [->|(env & es & na & A & b & -> & _ & Hwe & He & Hes & Hcl & Hfx & Hat & Hr)];
    [exact I|].
  destruct (HR _ (ILRed.ired_nb_ired _ _ _ _ _ Hr)) as (HA & _).
  apply (susp_sok Γ k A env es Hc wf Hk Hwe He Hes); [|rewrite <- (ILLazyDecode.tdecs_length _ _ Hes); exact Hcl|exact Hfx|exact Hat].
  unfold ILDecode.dsubst in HA |- *. cbn [IL.strip IL.isubst] in HA.
  exact (acc_cong (fun x => IL.Ilam na x _) (fun a b' h => ILRed.cr_lam_l _ _ _ _ _ _ _ h) _ HA).
Qed.

Scheme sok_tv_ind := Induction for tvalue Sort Prop with sok_ta_ind := Induction for tatom Sort Prop.

Section Spine.
Variables (Γ : context) (k : nat).
Hypotheses (Hc : vctx_ok declarations Q Γ) (wf : wf_local Σ Γ) (Hk : ng <= k).

Let PV (v : tvalue) : Prop := forall acc T, twf0 v -> H2 k v -> ILLazyDecode.tdec v T -> RD k T ->
  ValueTreeOpsDomain.calls_ok SOK (pspine_t P v acc).
Let PA (a : tatom) : Prop := forall args acc T, twf0 (Taccu a args) -> H2 k (Taccu a args) ->
  ILLazyDecode.tdec (Taccu a args) T -> RD k T -> ValueTreeOpsDomain.calls_ok SOK (pspine_t P (Taccu a args) acc).

Local Ltac accu_inv :=
  intros args acc T Hw Hg Hd HR;
  inversion Hw as [| | | | | |? ? Hwa _]; subst;
  inversion Hg as [| | | | | | |? ? Hga _|]; subst;
  inversion Hd as [| | | | | | |? ? ta ts Hda _]; subst;
  pose proof (RD_mkIApps k _ _ HR) as HRa; cbn [pspine_t].

Lemma spine_sok_all : forall v, PV v.
Proof.
  apply (sok_tv_ind PV PA); unfold PV, PA.
  - (* Tclos *) intros t rho acc T Hw Hg Hd HR. cbn [pspine_t]. destruct t; try exact I.
    apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
    exact (clos_dom_sok Γ k _ _ _ rho T Hc wf Hk Hw (ValueTreeGood.good_of Q Hrf k _ Mr HMr Hg) Hd (RD_acc k T HR)).
  - (* Tpap *) intros f _ args skip acc T Hw Hg Hd HR.
    inversion Hw as [|? ? ? Hwf _ _| | | | |]; subst.
    inversion Hg as [|? ? ? Hgf _| | | | | | |]; subst.
    inversion Hd as [|? ? ? tf ts Hdf _| | | | | |]; subst.
    pose proof (RD_mkIApps k _ _ HR) as HRf. cbn [pspine_t].
    destruct f as [t rho| |mfix rho i| | | | |]; try exact I; destruct skip; try exact I.
    + destruct (LazyReadback.drop_lams _ _); try exact I.
      apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I]. exact (pap_dom_sok Γ k _ _ Hc wf Hk Hw Hg Hd HR).
    + destruct (nth_error mfix i); try exact I. destruct (LazyReadback.drop_lams _ _); try exact I.
      apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I]. exact (pap_dom_sok Γ k _ _ Hc wf Hk Hw Hg Hd HR).
    + apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
      exact (fix_vals_sok Γ k mfix rho i tf Hc wf Hk Hwf Hgf Hdf (RD_acc k _ HRf)).
  - (* Tfix *) intros mfix rho i acc T Hw Hg Hd HR. cbn [pspine_t].
    apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
    exact (fix_vals_sok Γ k mfix rho i T Hc wf Hk Hw Hg Hd (RD_acc k _ HR)).
  - (* Tthunk *) intros; exact I.
  - (* Tblock *) intros r np bt prho fs acc T Hw Hg Hd HR. cbn [pspine_t].
    destruct (LazyFront.tb_ctor_of _ _) as [[i k'] u].
    apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
    exact (block_sok Γ k r np bt prho fs T Hc wf Hk Hw Hg Hd (RD_acc k _ HR)).
  - (* Tprod *) intros; exact I.
  - (* Taccu *) intros a IHa args acc T. exact (IHa args acc T).
  - (* Tbot *) intros; exact I.
  - (* TAid *) intros g args acc T _ _ _ _. apply patom_view_sok.
  - (* TActor *) intros r args acc T _ _ _ _. cbn [pspine_t]. destruct (LazyFront.tb_ctor_of _ _) as [[i k'] u]. exact I.
  - (* TAclos *) intros w IHw. accu_inv.
    inversion Hwa as [| |? ? _ Hww| | | | |]; subst.
    inversion Hga as [| |? Hgw| | | | |]; subst.
    inversion Hda as [| |? ? Hdw| | | | |]; subst.
    exact (IHw _ _ Hww Hgw Hdw HRa).
  - (* TAlet *) intros; cbn [pspine_t]; exact I.
  - (* TAfix *) intros r IHr fp _. accu_inv.
    inversion Hwa as [| | | |? ? ? ? ? ? Hwr Hwfx _ _ _ _| | |]; subst.
    inversion Hga as [| | | |? ? Hgr Hgfp| | |]; subst.
    inversion Hda as [| | | |? ? tr tfp Hdr Hdfp| | |]; subst.
    destruct (ILRed.fix_rel_ok _ _).
    + exact (IHr _ _ Hwr Hgr Hdr (RD_app_r k _ _ HRa)).
    + apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I].
      inversion Hgfp as [|? ? ? Hgfx _| | | | | | |]; subst.
      inversion Hdfp as [|? ? ? tfx tpre Hdfx _| | | | | |]; subst.
      exact (fix_vals_sok Γ k _ _ _ _ Hc wf Hk Hwfx Hgfx Hdfx (RD_acc k _ (RD_mkIApps k _ _ (RD_app_l k _ _ HRa)))).
  - (* TAproj *) intros p w IHw. accu_inv.
    inversion Hwa as [| | | | |? ? Hww _ _| |]; subst.
    inversion Hga as [| | | | |? ? Hgw| |]; subst.
    inversion Hda as [| | | | |? ? ? Hdw| |]; subst.
    exact (IHw _ _ Hww Hgw Hdw (RD_proj k _ _ HRa)).
  - (* TAswitch *) intros ci pars pr w IHw brs rho. accu_inv.
    inversion Hwa as [| | | | | |? ? ? ? ? ? Hww _ _ Hrho Hcl Hfx|]; subst.
    inversion Hga as [| | | | | |? ? ? ? ? ? Hgw Hat Henv|]; subst.
    inversion Hda as [| | | | | |? ? ? ? ? ? tv es Hdw Hes _|]; subst.
    pose proof (frame_sok Γ k ci pars pr brs rho es tv Hc wf Hk Hrho Hes Hcl Hfx Hat Henv (RD_acc k _ HRa)) as HF.
    destruct (pfrozen P ci).
    + apply ValueTreeOpsDomain.calls_ok_bind; [|intros; exact I]. unfold pcase_head_t.
      apply ValueTreeOpsDomain.calls_ok_bind; [exact HF|intros; exact I].
    + apply ValueTreeOpsDomain.calls_ok_bind; [exact HF|intros Fr].
      unfold ILDecode.switch_term in HRa. exact (IHw _ _ Hww Hgw Hdw (RD_case_scr k _ _ _ _ _ HRa)).
  - (* TAapp *) intros w IHw. accu_inv.
    inversion Hwa as [| | | | | | |? ? ? Hww]; subst.
    inversion Hga as [| | | | | | |? Hgw]; subst.
    inversion Hda as [| | | | | | |? ? Hdw]; subst.
    exact (IHw _ _ Hww Hgw Hdw HRa).
Qed.

End Spine.
End Fuel.

(** [CD (pview_t P w)] at a [gwit] witness. *)
Theorem view_domain_g (sn : EngineSpec.SN Σ) Γ w r : ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q Γ w r ->
  comp_domain ebody (pview_t P w).
Proof.
  intros [(Hc & Hw & Hd & HL & [((B & hr) & _)]) Hg].
  destruct (ValueTreeGood.tables_eq Q Hrf 0) as (Mr & _ & _ & HMr).
  apply (ValueTreeOpsDomain.calls_ok_domain _ SOK _ SOK_domain).
  exact (spine_sok_all Mr HMr Γ _ Hc (typing_wf_local hr) (Nat.le_add_r _ _) w [] _ (vtwf_twf _ _ Hw)
           (ValueTreeGood.good_at Q Hrf _ w Hg Mr) Hd (RD_canon sn Γ r B Hc hr HL)).
Qed.

End GDom.
