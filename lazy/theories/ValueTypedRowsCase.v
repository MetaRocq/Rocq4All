(** * W2 lane 2: the typed rows of constructors, matches, projections and fixpoints

    Rows of W1's lane-2 hypotheses (W-PLAN §7), in lane 1's shapes ([ceval], [capply], [post],
    sub-call rows [∑ T0 R0, ceval … [] T0 R0 × K]); each output is typed by [vty], each step is
    an [rs] (a [red1a_nb]-sound rewrite) or the identity.

    W1 hypothesis                                       row here
    - [H_fix] ([Ifix] → [Tfix mfix env i])               [row_fix]
    - [H_fix_unfold] (rec. arg a constructor; enters     [row_fix_unfold]: [ceval] of the body under
      the body under [tfix_env_from mfix rho #|mfix|])     [tfix_env_from] ([vtys_fix_env]: W0's
                                                           [subslet_fix_subst] shape, [P7_fix_instance])
                                                           and a one-step [reds_nb] ([rn_fix]);
                                                           relevance from [fd_rel_ok] as in [pap_fix_rb]
    - [H_fix_force] (the forced rec. arg in place)       [row_fix_force]
    - [H_fix_pap] ([#|all| <= rarg])                     [row_fix_pap]
    - [H_fix_stuck] ([TAfix] accumulator)                [row_fix_stuck]
    - [H_fix_accu_clos] (β off)                          [row_fix_accu_clos], needs
                                                           [tnest_arity (fd_body d) <> 0] (W1 has it)
    - [H_ctor0] / [H_ctor_accu]                          [row_ctor0] / [row_ctor_accu]
    - [H_ctor_block] (saturated spine: fields evaluated) [row_ctor_block]
    - [H_ctor_spine] (unsaturated spine)                 [row_ctor_spine]: vacuous under
                                                           [ctor_shape_ok] (typed nodes are saturated)
    - [H_apply_block], [H_accumulate] on [TActor]        [row_ctor_applied]: vacuous (a constructor
                                                           node is never applied)
    - [H_proj_scr] / [H_proj_stuck]                      [row_proj_scr] / [row_proj_stuck]
    - [H_proj_field] / [H_proj_accu] / [H_proj_par]      [row_proj_field] / [row_proj_accu] /
                                                           [row_proj_par], under [proj_ok]
    - [H_case_scr] / [H_case_stuck]                      [row_case_scr] / [row_case_stuck] ([va_switch])
    - [H_case_iota], [H_case_iota_let], [H_ctx_*],       NOT covered here (gate note §4)
      [H_sing0], [H_guard]

    Readings coherence ([ctor_shape_ok], [proj_ok]) is a hypothesis on the machine's
    [mreadings] against the codes; the instance (W3) discharges it from [LazyFront]'s tables. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICCases
  PCUICConversionChain.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILRed ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback ValueTypedIota
  ValueTypedRowsEval.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginReady.
From IL2 Require ILLazySound.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations ComputationalSoundness.
Local Abbreviation spine_args := ILLazySound.spine_args.
Local Abbreviation spine_decomp := ILLazySound.spine_decomp.
Local Abbreviation spine_len_args := ILLazySound.spine_len_args.
Local Abbreviation spine_args_app := ILLazySound.spine_args_app.

Local Open Scope type_scope.

(** ** Code inversion (front end, no typing) *)

Section Codes2.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables}.
Local Abbreviation tsd := (tsd decls tbd).

Ltac tsd_other e :=
  first
    [ lazymatch type of e with context [tPrim ?p] =>
        let pm := fresh in destruct p as [? pm]; destruct pm; unfold tsd in e; cbn in e; discriminate e end
    | rewrite tsd_tApp in e; discriminate e
    | rewrite tsd_ind in e;
      lazymatch type of e with context [tsd ?G ?D (tInd ?I ?U [])] =>
        let e0 := fresh in destruct (tsd_ind0 G D I U) as [? e0]; rewrite e0 in e end;
      let h := fresh in destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [? h];
      discriminate h
    | rewrite tsd_construct in e;
      lazymatch type of e with context [tsd ?G ?D (tConstruct ?I ?K ?U [])] =>
        let e0 := fresh in destruct (tsd_ctor0 G D I K U) as [? e0]; rewrite e0 in e end;
      let h := fresh in destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [? h];
      discriminate h
    | unfold tsd in e; cbn [trans] in e; autorewrite with tr in e;
      first [ discriminate e
            | (destruct (Nat.ltb _ _); discriminate e)
            | (destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ ?]; discriminate)
            | (match type of e with context [tPrim ?p] => destruct p as [? pm]; destruct pm;
                 cbn in e; autorewrite with tr in e; discriminate e end) ] ].

Lemma tsd_fix_inv Γ d t0 mfix i : tsd Γ d t0 = Ifix mfix i -> ∑ mfix0, t0 = tFix mfix0 i.
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  all: lazymatch type of e with
  | tsd _ _ (tInd ?I ?U ?args) = _ =>
    rewrite tsd_ind in e; destruct (tsd_ind0 (decls := decls) (tbd := tbd) Γ d I U) as [g e0]; rewrite e0 in e;
    destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ h]; discriminate h
  | tsd _ _ (tConstruct ?I ?K ?U ?args) = _ =>
    rewrite tsd_construct in e; destruct (tsd_ctor0 (decls := decls) (tbd := tbd) Γ d I K U) as [g e0]; rewrite e0 in e;
    destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ h]; discriminate h
  | tsd _ _ (tFix _ _) = _ =>
    unfold ValueTyped.tsd in e; cbn [trans] in e; rewrite LazyReflect.tr_fix in e; injection e as _ <-;
    eexists; reflexivity
  end.
Qed.
Lemma tsd_ctor_inv0 Γ d t0 r : tsd Γ d t0 = Ictor r -> ∑ ind k u, t0 = tConstruct ind k u [].
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  all: lazymatch type of e with
  | tsd _ _ (tInd ?I ?U ?args) = _ =>
    rewrite tsd_ind in e; destruct (tsd_ind0 (decls := decls) (tbd := tbd) Γ d I U) as [g e0]; rewrite e0 in e;
    destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ h]; discriminate h
  | tsd _ _ (tConstruct ?I ?K ?U ?args) = _ =>
    destruct (snoc_cases args) as [->|(l' & x & ->)]; [do 3 eexists; reflexivity|];
    rewrite tsd_construct, map_app, mkIApps_app in e; discriminate e
  | tsd _ _ (tFix _ _) = _ =>
    unfold ValueTyped.tsd in e; cbn [trans] in e; rewrite LazyReflect.tr_fix in e; discriminate e
  end.
Qed.

Lemma app_head_strip t r : app_head t = Ictor r -> app_head (strip t) = Ictor r.
Proof. induction t; cbn; try discriminate; [exact IHt1|intros e; exact e]. Qed.

(** A code whose head is a constructor: a constructor node, applied (the application is then
    untypable, [construct_not_applied]). *)
Lemma tsd_ctor_head Γ d t0 r : app_head (tsd Γ d t0) = Ictor r ->
  ∑ ind k u ts sp, (t0 = mkApps (tConstruct ind k u ts) sp) × (tsd Γ d (tConstruct ind k u []) = Ictor r).
Proof.
  induction t0; intros e.
  all: lazymatch goal with
  | |- ∑ _ _ _ _ _, (tApp ?na ?sA ?sB ?A ?B ?f ?a = _) × _ =>
    rewrite tsd_tApp in e; cbn [app_head] in e; destruct (IHt0_3 e) as (ind & k & u & ts & sp & -> & ec);
    exists ind, k, u, ts, (sp ++ [mk_app_annot na sA sB A B a]); split; [rewrite mkApps_app; reflexivity|exact ec]
  | |- ∑ _ _ _ _ _, (tConstruct ?I ?K ?U ?args = _) × _ =>
    rewrite tsd_construct in e; destruct (tsd_ctor0 (decls := decls) (tbd := tbd) Γ d I K U) as [g e0];
    rewrite e0, app_head_mkIApps in e; cbn in e; injection e as ->;
    exists I, K, U, args, []; split; [reflexivity|exact e0]
  | |- ∑ _ _ _ _ _, (tInd ?I ?U ?args = _) × _ =>
    rewrite tsd_ind in e; destruct (tsd_ind0 (decls := decls) (tbd := tbd) Γ d I U) as [g e0];
    rewrite e0, app_head_mkIApps in e; discriminate e
  | |- _ => idtac
  end.
  all: unfold ValueTyped.tsd in e; cbn [trans] in e; autorewrite with tr in e.
  all: try (cbn in e; discriminate e).
  all: try (destruct (Nat.ltb _ _); cbn in e; discriminate e).
  all: try (rewrite ?app_head_mkIApps in e; cbn in e; discriminate e).
  all: try (match type of e with context [tPrim ?p] => let pm := fresh in destruct p as [? pm]; destruct pm;
                 cbn in e; autorewrite with tr in e; cbn in e; discriminate e end).
  all: lazymatch type of e with context [trans_prim _ ?p] =>
    let pm := fresh in destruct p as [? pm]; destruct pm; cbn in e; discriminate e end.
Qed.


Lemma tsd_proj_inv Γ d t0 p c : tsd Γ d t0 = Iproj p c ->
  ∑ pr u pars sp c0, (t0 = tProj pr u pars sp c0) × (c = tsd Γ d c0).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  all: lazymatch type of e with
  | tsd _ _ (tProj _ _ _ _ _) = _ =>
    unfold ValueTyped.tsd in e; cbn [trans] in e; rewrite LazyReflect.tr_proj in e; injection e as _ <-;
    do 5 eexists; split; reflexivity
  | tsd ?G ?D (tInd ?I ?U ?args) = _ =>
    rewrite tsd_ind in e; destruct (tsd_ind0 (decls := decls) (tbd := tbd) G D I U) as [? e0]; rewrite e0 in e;
    destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ h]; discriminate h
  | tsd ?G ?D (tConstruct ?I ?K ?U ?args) = _ =>
    rewrite tsd_construct in e; destruct (tsd_ctor0 (decls := decls) (tbd := tbd) G D I K U) as [? e0]; rewrite e0 in e;
    destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ h]; discriminate h
  end.
Qed.

Lemma tsd_case_inv Γ d t0 ci pars pr c brs : tsd Γ d t0 = Icase ci pars pr c brs ->
  ∑ ci0 p0 c0 brs0, (t0 = tCase ci0 p0 c0 brs0) × (c = tsd Γ d c0).
Proof.
  intros e. destruct (tsd_case_shape _ _ _ _ _ _ _ _ e) as (ci0 & p0 & c0 & brs0 & ->).
  exists ci0, p0, c0, brs0. split; [reflexivity|].
  unfold ValueTyped.tsd in e |- *. cbn [trans] in e. rewrite LazyReflect.tr_case in e.
  injection e as _ _ _ ec _. exact (eq_sym ec).
Qed.

End Codes2.

Section Rows2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation ceval := (ceval (Σ := Σ) decls tbd Ld).
Local Abbreviation capply := (capply (Σ := Σ) decls tbd Ld).
Local Abbreviation post := (post (Σ := Σ) decls tbd Ld).
Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).
Local Abbreviation row_pap := (@ValueTypedRowsEval.row_pap _ _ Σ decls tbd Ld).
Local Abbreviation row_beta_off := (@ValueTypedRowsEval.row_beta_off _ _ Σ decls tbd Ld).

Local Abbreviation vty_retype := (@ValueTypedRowsEval.vty_retype _ _ gcc Σ wfΣ hInj decls tbd Ld).
Local Abbreviation rs_typing := (@ValueTypedRowsEval.rs_typing _ _ gcc Σ wfΣ).
Local Abbreviation head_applied := (@ValueTypedRowsEval.head_applied _ _ gcc Σ wfΣ).
Local Abbreviation csub_typing := (@ValueTypedSubst.csub_typing _ _ gcc Σ wfΣ hInj).
Local Abbreviation vtys_csub := (@ValueTyped.vtys_csub _ _ gcc Σ wfΣ hInj decls tbd Ld).
Local Abbreviation mkApps_rs := (@ValueTypedReadback.mkApps_rs _ _ gcc Σ wfΣ).
Local Abbreviation rs_of_conv := (@ValueTypedReadback.rs_of_conv _ _ gcc Σ wfΣ).

Ltac not_ind hc := let e := fresh "e" in
  destruct (ind_code_shape decls tbd Ld hc) as [(? & _ & e)|(? & ? & e)]; cbn [strip] in e; discriminate e.

(** *** Views *)

Lemma vty_fix_view {Γ mfix rho i t A} : vty Γ (Tfix mfix rho i) t A ->
  ∑ Δ s mfix0 A0, vtys Γ rho s Δ × code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) × (Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0)
    × (t = subst0 s (tFix mfix0 i)).
Proof.
  intros h. remember (Tfix mfix rho i) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. do 4 eexists. split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]].
Qed.

(** A forced constructor value ([tis_ctor]) stands for a constructor node. *)
Lemma vty_ctor_term {Γ v t A} : vty Γ v t A -> tis_ctor v = true -> ∑ ind k u ts, t = tConstruct ind k u ts.
Proof.
  intros h e. induction h; try discriminate e; try exact (IHh e).
  - do 4 eexists. reflexivity.
  - destruct a; try discriminate e. inversion v.
  - do 4 eexists. reflexivity.
Qed.

(** *** Fixpoint codes *)

Lemma code_fix_idx {Γ d mfix i mfix0} k : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> code_at Γ d (Ifix mfix k) (tFix mfix0 k).
Proof.
  intros [e [L N]]. split; [|split; [|exact N]].
  - unfold ValueTyped.tsd in e |- *. cbn [trans strip] in e |- *. rewrite LazyReflect.tr_fix in e |- *.
    injection e as e. rewrite e. reflexivity.
  - cbn [trans] in L |- *. autorewrite with lv in L |- *. exact L.
Qed.

Lemma code_fix_body {Γ d mfix i mfix0 j dd} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> nth_error mfix j = Some dd ->
  ∑ d0, (nth_error mfix0 j = Some d0) × (fd_rarg dd = rarg d0) × code_at Γ (#|mfix0| + d) (fd_body dd) (dbody d0)
    × (strip (fd_type dd) = tsd Γ d (dtype d0)).
Proof.
  intros hc hj. destruct (code_fix_comp hc hj) as (d0 & hd0 & er & eb & ety).
  exists d0. split; [exact hd0|split; [exact er|split; [split; [exact eb|split]|exact ety]]].
  2:{ destruct dd as [[[na ty] ra] b]. exact (proj2 (nmh_fix_comp _ _ _ _ _ _ _ (proj2 (proj2 hc)) hj)). }
  destruct hc as [_ [L _]]. cbn [trans] in L. autorewrite with lv in L.
  rewrite Forall_forall in L |- *. intros x hx. apply L. apply in_concat.
  eexists. split.
  - apply in_map_iff. eexists. split; [reflexivity|]. apply in_map_iff. exists d0. split; [reflexivity|].
    exact (nth_error_In _ _ hd0).
  - cbn. apply in_or_app. right. rewrite length_map. exact hx.
Qed.

Lemma subst_lift_app (P s : list term) T : subst0 (P ++ s) (lift #|P| 0 T) = subst0 s T.
Proof.
  rewrite subst_app_simpl. pose proof (e := commut_lift_subst_rec T s #|P| 0 0 (le_n 0)).
  cbn [Nat.add] in e |- *. rewrite <- e. apply simpl_subst_k. reflexivity.
Qed.

(** [tfix_env_from mfix ρ #|mfix|] instantiates [Δ ,,, fix_context mfix0] by the instance's
    components ([fix_subst]) and [s]: the environment [GRABREC] runs the body in. *)
Lemma vtys_fix_env {Γ mfix rho s Δ mfix0 i A0} : vtys Γ rho s Δ -> code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) ->
  Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0 ->
  vtys Γ (tfix_env_from mfix rho #|mfix|) (map (subst0 s) (fix_subst mfix0) ++ s) (Δ ,,, fix_context mfix0).
Proof.
  intros hs hc ht. rewrite (code_fix_len hc), fix_subst_pre. unfold fix_context.
  destruct (inversion_tFix (wfΣ := wfΣ) ht) as (decl & wfΓ & hg & hnth & htys & hbods & hwf & hob).
  assert (gen : forall n, n <= #|mfix0| ->
    vtys Γ (tfix_env_from mfix rho n) (map (subst0 s) (pre mfix0 n) ++ s)
      (Δ ,,, List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) (firstn n mfix0)))).
  { induction n as [|n IH]; intros hn.
    - exact hs.
    - destruct (nth_error mfix0 n) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
      rewrite (firstn_S_nth _ _ _ hd), mapi_app, rev_app_distr. cbn [mapi mapi_rec rev app].
      rewrite firstn_length_le; [|lia]. rewrite Nat.add_0_r. cbn [tfix_env_from pre map app].
      apply vtys_ass; [apply IH; lia|].
      pose proof (e := subst_lift_app (map (subst0 s) (pre mfix0 n)) s (dtype d)).
      rewrite length_map, pre_length in e. rewrite e.
      eapply vty_fix; [exact hs|exact (code_fix_idx n hc)|exact (type_Fix Σ _ mfix0 n d wfΓ hg hd htys hbods hwf hob)]. }
  specialize (gen #|mfix0| (le_n _)). rewrite firstn_all in gen. exact gen.
Qed.



Lemma vspine_nth {Γ vs sp r v} : vspine Γ vs sp -> nth_error vs r = Some v ->
  ∑ a, (nth_error sp r = Some a) × vty Γ v a.(aa_arg) a.(aa_dom).
Proof.
  intros h. induction h as [|v' vs a sp hv _ IH] in r |- *; intros e; [destruct r; discriminate e|].
  destruct r as [|r]; cbn in e |- *; [injection e as <-; exists a; split; [reflexivity|exact hv]|exact (IH r e)].
Qed.

Lemma vspine_length {Γ vs sp} : vspine Γ vs sp -> #|vs| = #|sp|.
Proof. induction 1; cbn; congruence. Qed.

Lemma vspine_firstn {Γ vs sp} n : vspine Γ vs sp -> vspine Γ (firstn n vs) (firstn n sp).
Proof.
  intros h. induction h as [|v vs a sp hv _ IH] in n |- *; destruct n; cbn; try constructor; [exact hv|exact (IH n)].
Qed.

Lemma vspine_skipn {Γ vs sp} n : vspine Γ vs sp -> vspine Γ (skipn n vs) (skipn n sp).
Proof.
  intros h. induction h as [|v vs a sp hv h' IH] in n |- *; destruct n; cbn; try constructor; try assumption.
  exact (IH n).
Qed.

(** *** Rows: fixpoints *)

(** [eval (Ifix mfix i) env args = apply (Tfix mfix env i) args]. *)
Lemma row_fix {Γ mfix i env args T R} : ceval Γ (Ifix mfix i) env args T R -> capply Γ (Tfix mfix env i) args T R.
Proof.
  intros h. destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (tsd_fix_inv _ _ _ _ _ (eq_sym (proj1 hc))) as [mfix0 ->].
  exists (subst0 s (tFix mfix0 i)), (subst0 s B), sp.
  split; [eapply vty_fix; [exact hs|exact hc|exact ht]|split; [exact hsp|split; [reflexivity|exact hT]]].
Qed.

(** [H_fix_pap]: too few arguments. *)
Lemma row_fix_pap {Γ mfix rho i all T R} : capply Γ (Tfix mfix rho i) all T R -> vty Γ (Tpap (Tfix mfix rho i) all false) T R.
Proof. apply row_pap. Qed.

(** [H_fix_stuck]: the recursive argument is not a constructor: the accumulator
    [TAfix recarg (Tpap fix (firstn r all) true)] applied to the rest. *)
Lemma row_fix_stuck {Γ mfix rho i all r recarg T R} : capply Γ (Tfix mfix rho i) all T R ->
  nth_error all r = Some recarg ->
  vty Γ (Taccu (TAfix recarg (Tpap (Tfix mfix rho i) (firstn r all) true)) (skipn (S r) all)) T R.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT) hr.
  destruct (vspine_nth hsp hr) as (a & ha & hva).
  assert (esp : sp = firstn r sp ++ a :: skipn (S r) sp).
  { rewrite <- (firstn_skipn r sp) at 1. f_equal. clear -ha. induction sp in r, ha |- *; destruct r; cbn in *;
      try discriminate; [injection ha as ->; reflexivity|exact (IHsp _ ha)]. }
  rewrite esp, mkApps_app in hT |- *. cbn [mkApps] in hT |- *.
  change (tApp _ _ _ _ _ (mkApps tv (firstn r sp)) (aa_arg a)) with (mkApps (mkApps tv (firstn r sp)) [a]) in hT |- *.
  destruct (annotated_mkApps_head hT) as [U hU].
  change (mkApp a (mkApps tv (firstn r sp))) with (mkApps (mkApps tv (firstn r sp)) [a]) in hU.
  destruct (annotated_mkApps_head hU) as [U' hU'].
  eapply vty_accu; [|exact (vspine_skipn (S r) hsp)|exact hT].
  eapply va_fix; [exact hva| |reflexivity].
  eapply vty_pap; [exact hv|exact (vspine_firstn r hsp)|exact hU'].
Qed.

(** [H_fix_force]: the recursive argument is a thunk; its value replaces it. *)
Lemma vspine_force {Γ vs sp r h th} : vspine Γ vs sp -> nth_error vs r = Some (Tthunk h th) -> Thunk.force th <> Tbot ->
  ∑ sp', vspine Γ (treplace r (Thunk.force th) vs) sp' × spine_rel (Σ := Σ) Γ sp sp'.
Proof.
  intros hsp. induction hsp as [|v vs a sp hv hsp IH] in r |- *; intros e nb; [destruct r; discriminate e|].
  destruct r as [|r]; cbn in e |- *.
  - injection e as ->. destruct (vty_thunk_view wfΣ hInj decls tbd Ld hv) as [eb|(t' & hf & c)]; [contradiction|].
    exists (set_arg a t' :: sp). split.
    + constructor; [exact hf|exact hsp].
    + constructor; [exists t'; split; [reflexivity|exact (rs_of_conv c)]|apply spine_rel_refl].
  - destruct (IH r e nb) as (sp' & h' & hr). exists (a :: sp'). split; [constructor; assumption|].
    constructor; [|exact hr]. exists a.(aa_arg). split; [destruct a; reflexivity|apply rs_refl].
Qed.

Lemma row_fix_force {Γ mfix rho i all r h th T R} : capply Γ (Tfix mfix rho i) all T R ->
  nth_error all r = Some (Tthunk h th) -> Thunk.force th <> Tbot ->
  ∑ T', capply Γ (Tfix mfix rho i) (treplace r (Thunk.force th) all) T' R × rs Γ T T'.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT) hr nb.
  destruct (vspine_force hsp hr nb) as (sp' & hsp' & hrel).
  pose proof (rr := mkApps_rs (rs_refl Γ tv) hrel).
  exists (mkApps tv sp'). split; [|exact rr].
  exists tv, Tv, sp'. split; [exact hv|split; [exact hsp'|split; [reflexivity|exact (snd (rs_typing rr hT))]]].
Qed.

(** [H_fix_unfold]: the recursive argument is a constructor; [GRABREC] runs the body over
    [tfix_env_from mfix ρ #|mfix|] = the components then [ρ] ([vtys_fix_env]); the step is one
    [rn_fix] under the spine (P7: the instance's unfolding is the body under [fix_subst ++ s]).
    The binder relevance [rn_fix] needs is the machine's [fd_rel_ok] read back. *)
Lemma row_fix_unfold {Γ mfix rho i dd all a T R} :
  capply Γ (Tfix mfix rho i) all T R -> nth_error mfix i = Some dd -> fd_rel_ok dd = true ->
  nth_error all (fd_rarg dd) = Some a -> tis_ctor a = true ->
  ∑ T', ceval Γ (fd_body dd) (tfix_env_from mfix rho #|mfix|) all T' R × reds_nb Σ Γ T T'.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT) hnth hrel hra hctor.
  destruct (vty_fix_view hv) as (Δ & s & mfix0 & A0 & hs & hcode & ht0 & ->).
  destruct (code_fix_body hcode hnth) as (d0 & hd0 & er & eb & ety).
  destruct (vspine_nth hsp hra) as (arg & harg & hva).
  destruct (vty_ctor_term hva hctor) as (ind & k & u & ts & ea).
  set (σ := map (subst0 s) (fix_subst mfix0) ++ s).
  cbn [subst] in hT |- *. rewrite Nat.add_0_r in hT |- *.
  set (mfixs := map (map_def (subst s 0) (subst s #|mfix0|)) mfix0) in hT |- *.
  assert (hnths : nth_error mfixs i = Some (map_def (subst s 0) (subst s #|mfix0|) d0))
    by (unfold mfixs; rewrite nth_error_map, hd0; reflexivity).
  assert (hsdom : isSortRel arg.(aa_sdom) Relevant).
  { unfold fd_rel_ok, rel_ok_binder in hrel. destruct (itele_binder (fd_rarg dd) (fd_type dd)) as [na|] eqn:eb'; [|discriminate].
    rewrite <- itele_binder_strip, ety, itele_binder_tsd in eb'. rewrite er in eb'.
    eapply (OriginReady.fix_spine_ready_typed wfΣ hInj hT mfixs i sp); [reflexivity|exact hnths| |].
    - cbn. rewrite <- er. exact harg.
    - rewrite OriginReady.tred_fix_relevance_trans, hnths. cbn.
      rewrite (telescope_binder_subst s _ _ 0 _ eb'). cbn. destruct (binder_relevance na); [reflexivity|discriminate]. }
  assert (r1 : red1a_nb Σ Γ (mkApps (tFix mfixs i) sp) (mkApps (subst0 σ (dbody d0)) sp)).
  { unfold σ. rewrite <- P7_fix_instance. rewrite er in harg. apply (rn_fix Σ Γ mfixs i sp (rarg d0) _ arg).
    - unfold unfold_fix. rewrite hnths. reflexivity.
    - unfold is_constructor. rewrite nth_error_map, harg. change (isConstruct_app (aa_arg arg) = true). rewrite ea. reflexivity.
    - exact harg.
    - exact hsdom. }
  pose proof (ht1 := red1a_nb_typing wfΣ hInj hT r1).
  destruct (inversion_tFix (wfΣ := wfΣ) ht0) as (decl & _ & _ & _ & _ & hbods & _).
  pose proof (hb := unlift_TermTyp (All_nth_error _ _ _ _ _ hbods hd0)). cbn in hb. rewrite <- app_context_assoc in hb.
  exists (mkApps (subst0 σ (dbody d0)) sp). split; [|exact (reds_nb_one Σ r1)].
  eapply ce_spine; [exact (vtys_fix_env hs hcode ht0)| |exact hb|exact hsp|exact ht1].
  rewrite app_context_length, fix_context_length. exact eb.
Qed.

(** A typed evaluation of a λ-code is a typed application of its closure. *)
Lemma ceval_clos {Γ c env args T R} : is_lam c = true -> ceval Γ c env args T R -> capply Γ (Tclos c env) args T R.
Proof.
  intros hl h. destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _].
  - exists (subst0 s t0), (subst0 s B), sp. split; [eapply vty_clos; eassumption|].
    split; [exact hsp|split; [reflexivity|exact hT]].
  - destruct (ind_code_shape decls tbd Ld hc) as [(? & _ & e)|(? & ? & e)]; destruct c; cbn in hl, e; discriminate.
Qed.

Lemma tnest_arity_lam t : tnest_arity t <> 0 -> is_lam t = true.
Proof. destruct t; cbn; congruence. Qed.

(** [H_fix_accu_clos] (β off): the unfolding is the accumulator [TAclos (Tclos body env)].
    The machine takes this branch only when [tnest_arity body <> 0] (a λ-code). *)
Lemma row_fix_accu_clos {Γ mfix rho i dd all a T R} :
  capply Γ (Tfix mfix rho i) all T R -> nth_error mfix i = Some dd -> fd_rel_ok dd = true ->
  nth_error all (fd_rarg dd) = Some a -> tis_ctor a = true -> tnest_arity (fd_body dd) <> 0 ->
  ∑ T', vty Γ (Taccu (TAclos (Tclos (fd_body dd) (tfix_env_from mfix rho #|mfix|))) all) T' R × reds_nb Σ Γ T T'.
Proof.
  intros h hnth hrel hra hctor har.
  destruct (row_fix_unfold h hnth hrel hra hctor) as (T' & hc & r). exists T'. split; [|exact r].
  apply row_beta_off. exact (ceval_clos (tnest_arity_lam _ har) hc).
Qed.

(** *** Rows: constructors *)

Lemma code_ctor_level {Γ d c ind k u} : code_at Γ d c (tConstruct ind k u []) -> code_at Γ 0 c (tConstruct ind k u []).
Proof.
  intros [e [L N]]. split; [|split; [|exact N]].
  - rewrite e. unfold ValueTyped.tsd. cbn [trans map Ast.mkApps]. autorewrite with tr. reflexivity.
  - cbn [trans map Ast.mkApps] in L |- *. autorewrite with lv in L |- *. exact L.
Qed.

(** P6 for constructors: a constructor node is saturated, its type an inductive, never applied. *)
Lemma construct_not_applied {Γ ind k u ts a sp T} : Σ ;;; Γ |- mkApps (tConstruct ind k u ts) (a :: sp) : T -> False.
Proof.
  intros h. destruct (head_applied h) as (? & ? & ? & ? & _ & _ & hf).
  pose proof (hi := inversion_tConstruct (wfΣ := wfΣ) hf).
  repeat match goal with x : ∑ _, _ |- _ => destruct x | x : _ × _ |- _ => destruct x end.
  eapply (OriginReady.prod_not_ind_typed wfΣ hInj hf). eapply type_Construct; eassumption.
Qed.

(** [H_apply_block] and [H_accumulate] on a [TActor] accumulator: a constructor value applied
    to an argument has no typed configuration. *)
Lemma row_ctor_applied {Γ v a args T R} : tis_ctor v = true -> capply Γ v (a :: args) T R -> False.
Proof.
  intros hc (tv & Tv & sp & hv & hsp & -> & hT). destruct (vty_ctor_term hv hc) as (ind & k & u & ts & ->).
  inversion hsp; subst. exact (construct_not_applied hT).
Qed.

Lemma ctor_cases {Γ r env args T R} : ceval Γ (Ictor r) env args T R ->
  ∑ ind k u U sp, code_at Γ 0 (Ictor r) (tConstruct ind k u []) × (Σ ;;; Γ |- tConstruct ind k u [] : U)
    × vspine Γ args sp × (T = mkApps (tConstruct ind k u []) sp) × (Σ ;;; Γ |- T : R).
Proof.
  intros h. destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (tsd_ctor_inv0 _ _ _ _ (eq_sym (proj1 hc))) as (ind & k & u & ->).
  cbn [subst map] in hT |- *. destruct (annotated_mkApps_head hT) as [U hU].
  exists ind, k, u, U, sp. split; [exact (code_ctor_level hc)|split; [exact hU|split; [exact hsp|split; [reflexivity|exact hT]]]].
Qed.

(** [H_ctor0]: a constructor with no parameter and no field is the empty block. *)
Lemma row_ctor0 {Γ r env args T R} : ceval Γ (Ictor r) env args T R -> capply Γ (Tblock r 0 (Ictor r) nil nil) args T R.
Proof.
  intros h. destruct (ctor_cases h) as (ind & k & u & U & sp & hc & hU & hsp & -> & hT).
  exists (tConstruct ind k u []), U, sp. split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  eapply (vty_block _ _ _ _ _ r 0 (Ictor r) nil nil [] [] [] [] ind k u U); [exact hc|constructor|constructor|constructor|exact hU|reflexivity].
Qed.

(** [H_ctor_accu]: the constructor alone as an accumulator. *)
Lemma row_ctor_accu {Γ r env args T R} : ceval Γ (Ictor r) env args T R -> capply Γ (Taccu (TActor r) nil) args T R.
Proof.
  intros h. destruct (ctor_cases h) as (ind & k & u & U & sp & hc & hU & hsp & -> & hT).
  exists (tConstruct ind k u []), U, sp. split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  eapply vty_accu_ctor; [exact hc|constructor|exact hU].
Qed.

Lemma ceval_sub0' {Γ env s Δ c t0 B} : vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : B ->
  ceval Γ c env [] (subst0 s t0) (subst0 s B).
Proof.
  intros hs hc ht. change (subst0 s t0) with (mkApps (subst0 s t0) []).
  eapply ce_spine; [exact hs|exact hc|exact ht|constructor|exact (csub_typing (vtys_csub hs) ht)].
Qed.

Lemma All2_rs_refl' Γ l : All2 (rs Γ) l l.
Proof. induction l; constructor; [apply ValueTypedReadback.rs_refl|assumption]. Qed.

(** The code of a constructor node: its spine arguments are the codes of the node's arguments. *)
Lemma code_ctor_args {Γ d c r ind k u ts} : code_at Γ d c (tConstruct ind k u ts) -> app_head c = Ictor r ->
  All2 (code_at Γ d) (spine_args c) ts × code_at Γ d (Ictor r) (tConstruct ind k u []).
Proof.
  intros [e [L N]] hh. pose proof (ec := spine_decomp c).
  rewrite ec in N. apply nmh_mkIApps in N as [_ N].
  rewrite ec, strip_mkIApps, hh in e. cbn [strip] in e.
  rewrite tsd_construct in e. destruct (tsd_ctor0 (decls := decls) (tbd := tbd) Γ d ind k u) as [r' e0].
  rewrite e0 in e. apply (f_equal spine) in e.
  rewrite !spine_mkIApps_head in e by (intros ? ? ?; discriminate). injection e as <- em.
  cbn [trans] in L. rewrite LazyReflect.lv_mkApps in L. apply Forall_app in L as [L0 L1].
  split; [|split; [cbn [strip]; symmetry; exact e0|split; [exact L0|reflexivity]]].
  clear ec hh. revert ts em L1 N. induction (spine_args c) as [|x xs IH]; intros [|t ts] em L1 N; try discriminate.
  - constructor.
  - cbn [map] in em. injection em as ex exs. cbn [map concat] in L1. apply Forall_app in L1 as [La Lb].
    constructor; [split; [exact ex|split; [exact La|exact (Forall_inv N)]]|exact (IH ts exs Lb (Forall_inv_tail N))].
Qed.

Lemma tpars_closed_spec t skip : tpars_closed t skip = true ->
  Forall (fun p => iclosed 0 p = true) (firstn (spine_len t - skip) (spine_args t)).
Proof.
  revert skip. induction t; intros skip e; cbn [tpars_closed] in e;
    try (rewrite spine_len_args; cbn; constructor).
  rewrite spine_len_args, spine_args_app, length_app. cbn [length]. destruct skip as [|k].
  - apply andb_prop in e as [ea ef]. rewrite Nat.sub_0_r, firstn_all2 by (rewrite length_app; cbn; lia).
    apply (proj2 (Stdlib.Lists.List.Forall_app _ _ _)); split; [|constructor; [exact ea|constructor]].
    specialize (IHt1 0 ef). rewrite spine_len_args, Nat.sub_0_r, firstn_all in IHt1. exact IHt1.
  - specialize (IHt1 k e). rewrite spine_len_args in IHt1.
    replace (#|spine_args t1| + 1 - S k) with (#|spine_args t1| - k) by lia.
    rewrite firstn_app. replace (#|spine_args t1| - k - #|spine_args t1|) with 0 by lia. rewrite app_nil_r. exact IHt1.
Qed.

(** A closed parameter code is the code of the instantiated parameter at level 0. *)
Lemma code_closed_inst {Γ env s Δ p t} : vtys Γ env s Δ -> code_at Γ #|Δ| p t -> iclosed 0 p = true ->
  code_at Γ 0 p (subst0 s t).
Proof.
  intros hs hc hcl. pose proof (hl := vtys_length hs). split.
  - rewrite <- (code_inst hc (snd hl)). unfold dsubst. rewrite isubst_closed_k; [reflexivity|].
    rewrite iclosed_strip. exact hcl.
  - split; [|exact (proj2 (proj2 hc))].
    eapply lv_trans_subst; [eapply vtys_leaves; eassumption|]. rewrite (snd hl). exact (proj1 (proj2 hc)).
Qed.

(** A constructor-headed code under a typed call: a saturated node, no argument. *)
Lemma ctor_eval_view {Γ c r env args T R} : ceval Γ c env args T R -> app_head c = Ictor r ->
  ∑ Δ s ind k u ts B, vtys Γ env s Δ × code_at Γ #|Δ| c (tConstruct ind k u ts)
    × (Σ ;;; Γ ,,, Δ |- tConstruct ind k u ts : B) × (args = [])
    × (T = tConstruct ind k u (map (subst0 s) ts)) × (Σ ;;; Γ |- T : R).
Proof.
  intros h hh. pose proof (h' := app_head_strip _ _ hh).
  destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _].
  - rewrite (proj1 hc) in h'. destruct (tsd_ctor_head _ _ _ _ h') as (ind & k & u & ts & sp0 & -> & _).
    destruct sp0 as [|a0 sp0]; [|destruct (construct_not_applied ht)]. cbn [mkApps] in *.
    destruct sp as [|a sp]; [|cbn [subst] in hT; destruct (construct_not_applied hT)].
    inversion hsp; subst. cbn [mkApps subst] in hT |- *.
    exists Δ, s, ind, k, u, ts, B. split; [exact hs|split; [exact hc|split; [exact ht|split; [reflexivity|split; [reflexivity|exact hT]]]]].
  - rewrite (proj1 hc) in h'. destruct (tsd_ctor_head _ _ _ _ h') as (? & ? & ? & ? & sp0 & e & _).
    destruct (snoc_cases sp0) as [->|(zl & zx & ->)]; [discriminate e|].
    rewrite mkApps_app in e. cbn [mkApps] in e. discriminate e.
Qed.

Lemma construct_args_typed {Γ ind k u ts B} : Σ ;;; Γ |- tConstruct ind k u ts : B ->
  All (fun t => ∑ T, Σ ;;; Γ |- t : T) ts.
Proof.
  intros h. pose proof (hi := inversion_tConstruct (wfΣ := wfΣ) h).
  repeat match goal with x : ∑ _, _ |- _ => destruct x | x : _ × _ |- _ => destruct x end.
  eapply ValueTypedRowsEval.ctx_inst_typed; eassumption.
Qed.

Lemma args_cevals {Γ env s Δ xs ts} : vtys Γ env s Δ -> All2 (code_at Γ #|Δ|) xs ts ->
  All (fun t => ∑ T, Σ ;;; Γ ,,, Δ |- t : T) ts ->
  ∑ pr : list (term × term), All2 (fun x p => ceval Γ x env [] p.1 p.2) xs pr × All2 (fun t p => p.1 = subst0 s t) ts pr.
Proof.
  intros hs hc. induction hc as [|x t xs ts hx _ IH]; intros ht; [exists []; split; constructor|].
  inversion ht as [|? ? (Tt & hTt) hts]; subst. destruct (IH hts) as (pr & h1 & h2).
  exists ((subst0 s t, subst0 s Tt) :: pr). split; constructor; [exact (ceval_sub0' hs hx hTt)|exact h1|reflexivity|exact h2].
Qed.

Lemma fields_vargs {Γ fs} {pr : list (term × term)} : All2 (fun v p => post Γ p.1 p.2 v × (v <> Tbot)) fs pr ->
  ∑ fts, vargs Γ fs fts × All2 (fun p t' => rs Γ p.1 t') pr fts.
Proof.
  induction 1 as [|v p fs pr [[->|(t' & hv & c)] nb] _ (fts & hf & hr)]; [exists []; split; constructor|congruence|].
  exists (t' :: fts). split; [econstructor; [exact hv|exact hf]|constructor; [exact (rs_of_conv c)|exact hr]].
Qed.

Lemma All2_rs_join {Γ s ts} {pr : list (term × term)} {fts} : All2 (fun t p => p.1 = subst0 s t) ts pr -> All2 (fun p t' => rs Γ p.1 t') pr fts ->
  All2 (rs Γ) (map (subst0 s) ts) fts.
Proof.
  intros h1. revert fts. induction h1 as [|t p ts pr e _ IH]; intros fts h2; inversion h2; subst; constructor; [|exact (IH _ X0)].
  rewrite <- e. assumption.
Qed.

Lemma map_subst_nil l : map (subst0 []) l = l.
Proof. induction l; cbn; [reflexivity|rewrite subst_empty, IHl; reflexivity]. Qed.

(** [H_ctor_block]: a saturated constructor spine.  The fields are the sub-calls on the last
    [ar] spine arguments ([skipn np] of them); the block's parameters are the first [np] codes,
    under the allocation environment or, when closed ([tpars_closed]), under none. *)
Lemma row_ctor_block {Γ c r np ar env args T R} :
  ceval Γ c env args T R -> app_head c = Ictor r -> spine_len c = (np + ar)%nat ->
  ∑ pr : list (term × term),
    All2 (fun x p => ceval Γ x env [] p.1 p.2) (skipn np (spine_args c)) pr ×
    (forall fs, All2 (fun v p => post Γ p.1 p.2 v × (v <> Tbot)) fs pr ->
       ∑ T', capply Γ (Tblock r np c (tblock_env c ar env) fs) args T' R × rs Γ T T').
Proof.
  intros h hh hl.
  destruct (ctor_eval_view h hh) as (Δ & s & ind & k & u & ts & B & hs & hc & ht & -> & -> & hT).
  destruct (code_ctor_args hc hh) as [hargs hc0].
  pose proof (hlen := All2_length hargs). rewrite spine_len_args in hl.
  pose proof (hts := construct_args_typed ht).
  destruct (args_cevals hs (All2_skipn _ _ _ _ _ np hargs) (All_skipn hts)) as (pr & hpr & hpe).
  exists pr. split; [exact hpr|]. intros fs hfs.
  destruct (fields_vargs hfs) as (fts & hf & hr).
  pose proof (hrs := All2_rs_join hpe hr).
  assert (rr : rs Γ (tConstruct ind k u (map (subst0 s) ts)) (tConstruct ind k u (map (subst0 s) (firstn np ts) ++ fts))).
  { replace (map (subst0 s) ts) with (map (subst0 s) (firstn np ts) ++ map (subst0 s) (skipn np ts))
      by (rewrite <- map_app, firstn_skipn; reflexivity).
    apply (ValueTypedReadback.construct_rs wfΣ), ValueTypedReadback.All2_app_rs; [apply All2_rs_refl'|exact hrs]. }
  pose proof (hT' := snd (rs_typing rr hT)).
  pose proof (hpars := All2_firstn _ _ _ _ _ np hargs).
  pose proof (htp := All_firstn (n := np) hts).
  unfold tblock_env. destruct (tpars_closed c ar) eqn:E.
  - pose proof (hcl := tpars_closed_spec _ _ E). rewrite spine_len_args in hcl.
    replace (#|spine_args c| - ar) with np in hcl by lia.
    assert (hv : vty Γ (Tblock r np c [] fs) (tConstruct ind k u (map (subst0 []) (map (subst0 s) (firstn np ts)) ++ fts)) R).
    2:{ rewrite map_subst_nil in hv. exists (tConstruct ind k u (map (subst0 s) (firstn np ts) ++ fts)). split; [|exact rr].
        exists (tConstruct ind k u (map (subst0 s) (firstn np ts) ++ fts)), R, [].
        split; [exact hv|split; [constructor|split; [reflexivity|exact hT']]]. }
    eapply vty_block; [exact (code_ctor_level hc0)|constructor| |exact hf|rewrite map_subst_nil; exact hT' |rewrite tblock_pars_eq, length_firstn; change (snd (spine c)) with (spine_args c); lia].
    rewrite tblock_pars_eq; change (snd (spine c)) with (spine_args c).
    clear rr hT' hf hfs hr hrs hpe hpr. revert hcl htp. induction hpars as [|p t ps ts' hp _ IH]; intros hcl htp; cbn [map]; constructor.
    + inversion htp as [|? ? (Tt & hTt) _]; subst. split; [exact (code_closed_inst hs hp (Forall_inv hcl))|].
      exists (subst0 s Tt). exact (csub_typing (vtys_csub hs) hTt).
    + inversion htp; subst. exact (IH (Forall_inv_tail hcl) ltac:(assumption)).
  - exists (tConstruct ind k u (map (subst0 s) (firstn np ts) ++ fts)). split; [|exact rr].
    exists (tConstruct ind k u (map (subst0 s) (firstn np ts) ++ fts)), R, [].
    split; [|split; [constructor|split; [reflexivity|exact hT']]].
    eapply vty_block; [exact (code_ctor_level hc0)|exact hs| |exact hf|exact hT' |rewrite tblock_pars_eq, length_firstn; change (snd (spine c)) with (spine_args c); lia].
    rewrite tblock_pars_eq; change (snd (spine c)) with (spine_args c).
    clear -hpars htp. induction hpars as [|p t ps ts' hp _ IH]; constructor;
      inversion htp as [|? ? hTt htp']; subst; [split; [exact hp|exact hTt]|exact (IH htp')].
Qed.

(** [H_ctor_spine]: a constructor spine whose length is not the constructor's shape has no typed
    configuration, given that the shape [(np, ar)] counts the arguments of the constructor's
    typed nodes ([ctor_shape_ok], a fact of the readings the instance proves). *)
Definition ctor_shape_ok (r : gidx) (np ar : nat) : Type :=
  forall Γ ind k u ts B, code_at Γ 0 (Ictor r) (tConstruct ind k u []) -> Σ ;;; Γ |- tConstruct ind k u ts : B ->
  #|ts| = (np + ar)%nat.

Lemma row_ctor_spine {Γ c r np ar env args T R} : ctor_shape_ok r np ar ->
  ceval Γ c env args T R -> app_head c = Ictor r -> spine_len c <> (np + ar)%nat -> False.
Proof.
  intros hsh h hh hl.
  destruct (ctor_eval_view h hh) as (Δ & s & ind & k & u & ts & B & hs & hc & ht & -> & -> & hT).
  destruct (code_ctor_args hc hh) as [hargs hc0]. apply hl. rewrite spine_len_args, (All2_length hargs).
  cbn [subst] in hT. rewrite <- (length_map (subst0 s) ts). exact (hsh _ _ _ _ _ _ (code_ctor_level hc0) hT).
Qed.


Lemma vty_block_view {Γ r np bt prho fs t A} : vty Γ (Tblock r np bt prho fs) t A ->
  ∑ ps0 fts s0 ind k u, (t = tConstruct ind k u (map (subst0 s0) ps0 ++ fts))
    × code_at Γ 0 (Ictor r) (tConstruct ind k u []) × (#|ps0| = #|tblock_pars np bt|) × vargs Γ fs fts.
Proof.
  intros h. remember (Tblock r np bt prho fs) as v eqn:ev. induction h; try discriminate ev; [|exact (IHh ev)].
  injection ev as <- <- <- <- <-. exists ps0, fts, s, ind, k, u.
  split; [reflexivity|split; [assumption|split; [symmetry; eapply All2_length; eassumption|assumption]]].
Qed.

(** A typed block carries exactly [np] ghost parameters (W2-WIRING-PLAN §4; [vty_block]'s premise,
    proved at [row_ctor_block]). *)
Lemma vty_block_np {Γ r np bt prho fs t A} : vty Γ (Tblock r np bt prho fs) t A -> #|tblock_pars np bt| = np.
Proof.
  intros h. remember (Tblock r np bt prho fs) as v eqn:ev. induction h; try discriminate ev; [|exact (IHh ev)].
  injection ev as <- <- <- <- <-. assumption.
Qed.

Lemma vty_actor_view {Γ r cargs t A} : vty Γ (Taccu (TActor r) cargs) t A ->
  ∑ ind k u ts, (t = tConstruct ind k u ts) × code_at Γ 0 (Ictor r) (tConstruct ind k u []) × vargs Γ cargs ts.
Proof.
  intros h. remember (Taccu (TActor r) cargs) as v eqn:ev. induction h; try discriminate ev; [| |exact (IHh ev)].
  - injection ev as -> ->. inversion v.
  - injection ev as <- <-. exists ind, k, u, ts. split; [reflexivity|split; assumption].
Qed.

(** *** Rows: projections *)

Lemma code_proj_sub {Γ d p c t0} : code_at Γ d (Iproj p c) t0 ->
  ∑ pr u pars sp c0, (t0 = tProj pr u pars sp c0) × code_at Γ d c c0
    × forall pars', code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars' sp (tRel 0)).
Proof.
  intros [e [L N]]. cbn [strip] in e. destruct (tsd_proj_inv _ _ _ _ _ (eq_sym e)) as (pr & u & pars & sp & c0 & -> & ec).
  exists pr, u, pars, sp, c0. cbn [trans] in L. rewrite LazyReflect.lv_proj in L.
  inversion L as [|? ? l1 L']; subst. inversion L' as [|? ? l2 L'']; subst.
  split; [reflexivity|split; [split; [exact ec|split; [exact L''|exact N]]|]]. intros pars'. split; [|split; [|reflexivity]].
  - cbn [strip]. unfold ValueTyped.tsd in e |- *. cbn [trans] in e |- *. rewrite LazyReflect.tr_proj in e |- *.
    injection e as ep _. rewrite <- ep. reflexivity.
  - cbn [trans]. rewrite LazyReflect.lv_proj. constructor; [exact l1|constructor; [exact l2|]].
    cbn. autorewrite with lv. constructor.
Qed.

(** A projection configuration: the forced scrutinee [sc], typed, under the projection node of
    the call's term, applied to the call's arguments. *)
Definition cproj (Γ : context) (p : gidx) (sc : tvalue) (args : list tvalue) (T R : term) : Type :=
  ∑ pr u pars sp t' Tc spine, vty Γ sc t' Tc × code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars sp (tRel 0))
    × vspine Γ args spine × (T = mkApps (tProj pr u pars sp t') spine) × (Σ ;;; Γ |- T : R).

(** [H_proj_scr]: the scrutinee is a sub-call; its typed value gives a projection configuration. *)
Lemma row_proj_scr {Γ p c env args T R} : ceval Γ (Iproj p c) env args T R ->
  ∑ T0 R0, ceval Γ c env [] T0 R0 ×
    forall sc t', vty Γ sc t' R0 -> conv Γ T0 t' R0 -> ∑ T', cproj Γ p sc args T' R × rs Γ T T'.
Proof.
  intros h. destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_proj_sub hc) as (pr & u & pars & sr & c0 & -> & hc0 & hcp).
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as (? & ? & ? & ? & _ & _ & hct & _).
  exists (subst0 s c0), (subst0 s (tInd (proj_ind pr) u pars)). split; [exact (ceval_sub0' hs hc0 hct)|].
  intros sc t' hv cv.
  pose proof (rr := mkApps_rs (OriginTyped.proj_c_sound wfΣ Γ pr u (map (subst0 s) pars) sr _ _ (rs_of_conv cv))
    (ValueTypedRowsEval.spine_rel_refl Γ sp)).
  cbn [subst] in hT, rr. exists (mkApps (tProj pr u (map (subst0 s) pars) sr t') sp). split; [|exact rr].
  exists pr, u, (map (subst0 s) pars), sr, t', (subst0 s (tInd (proj_ind pr) u pars)), sp.
  split; [exact hv|split; [exact (hcp _)|split; [exact hsp|split; [reflexivity|exact (snd (rs_typing rr hT))]]]].
Qed.

(** [H_proj_stuck]: the projection accumulator. *)
Lemma row_proj_stuck {Γ p sc args T R} : cproj Γ p sc args T R -> capply Γ (Taccu (TAproj p sc) nil) args T R.
Proof.
  intros (pr & u & pars & sr & t' & Tc & sp & hv & hc & hsp & -> & hT).
  destruct (annotated_mkApps_head hT) as [U hU].
  exists (tProj pr u pars sr t'), U, sp. split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  change (tProj pr u pars sr t') with (mkApps (tProj pr u pars sr t') []).
  eapply vty_accu; [eapply va_proj; [exact hv|exact hc]|constructor|exact hU].
Qed.

(** The readings of a projection code against a constructor code: [proj_fires]' tests on the
    machine's side mean the PCUIC projection's inductive, constructor 0 and its field index. *)
Definition proj_ok (rd : readings) (p : gidx) (r : gidx) : Type :=
  forall Γ pr u pars sp ind k u', code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars sp (tRel 0)) ->
  code_at Γ 0 (Ictor r) (tConstruct ind k u' []) ->
  gidx_eqb (cr_ind rd r) (pr_ind rd p) = true -> cr_c rd r = 0 ->
  (ind = proj_ind pr) × (k = 0) × (pr_npars rd p + pr_arg rd p = proj_npars pr + proj_arg pr)%nat.

Lemma proj_fire_step {Γ pr u pars sr ind u' ts i a spine R} :
  ind = proj_ind pr -> i = (proj_npars pr + proj_arg pr)%nat -> nth_error ts i = Some a ->
  Σ ;;; Γ |- mkApps (tProj pr u pars sr (tConstruct ind 0 u' ts)) spine : R ->
  rs Γ (mkApps (tProj pr u pars sr (tConstruct ind 0 u' ts)) spine) (mkApps a spine).
Proof.
  intros -> -> e _. exact (mkApps_rs (OriginTyped.proj_sound wfΣ hInj Γ pr u pars sr u' ts a e)
    (ValueTypedRowsEval.spine_rel_refl Γ spine)).
Qed.

Lemma vargs_nth {Γ vs ts i v} : vargs Γ vs ts -> nth_error vs i = Some v -> ∑ t T, (nth_error ts i = Some t) × vty Γ v t T.
Proof.
  intros h. revert i. induction h as [|v' vs t ts T hv _ IH]; intros [|i] e; cbn in e; try discriminate.
  - injection e as <-. exists t, T. split; [reflexivity|exact hv].
  - destruct (IH i e) as (t0 & T0 & e0 & h0). exists t0, T0. split; [exact e0|exact h0].
Qed.

(** [H_proj_field]: a field of the block. *)
Lemma row_proj_field {rd Γ p r np bt prho fs args T R a} : proj_ok rd p r ->
  cproj Γ p (Tblock r np bt prho fs) args T R ->
  gidx_eqb (cr_ind rd r) (pr_ind rd p) = true -> cr_c rd r = 0 ->
  np <= pr_npars rd p + pr_arg rd p -> nth_error fs (pr_npars rd p + pr_arg rd p - np) = Some a ->
  ∑ T', capply Γ a args T' R × rs Γ T T'.
Proof.
  intros hok (pr & u & pars & sr & t' & Tc & sp & hv & hc & hsp & -> & hT) e1 e2 hle ea.
  pose proof (hnp := vty_block_np hv). pose proof (hv' := hv). apply vty_block_view in hv' as (ps0 & fts & s0 & ind & k & u' & -> & hc0 & hpl & hf).
  destruct (hok _ _ _ _ _ _ _ _ hc hc0 e1 e2) as [-> [-> ei]].
  destruct (vargs_nth hf ea) as (ta & Ta & eta & hta).
  assert (en : nth_error (map (subst0 s0) ps0 ++ fts) (proj_npars pr + proj_arg pr) = Some ta).
  { rewrite <- ei, nth_error_app2; rewrite length_map, hpl, hnp; [exact eta|exact hle]. }
  pose proof (rr := proj_fire_step eq_refl eq_refl en hT).
  exists (mkApps ta sp). split; [|exact rr]. exists ta, Ta, sp. split; [exact hta|split; [exact hsp|split; [reflexivity|]]].
  exact (snd (rs_typing rr hT)).
Qed.

(** [H_proj_accu]: an argument of a constructor accumulator. *)
Lemma row_proj_accu {rd Γ p r cargs args T R a} : proj_ok rd p r ->
  cproj Γ p (Taccu (TActor r) cargs) args T R ->
  gidx_eqb (cr_ind rd r) (pr_ind rd p) = true -> cr_c rd r = 0 ->
  nth_error cargs (pr_npars rd p + pr_arg rd p) = Some a ->
  ∑ T', capply Γ a args T' R × rs Γ T T'.
Proof.
  intros hok (pr & u & pars & sr & t' & Tc & sp & hv & hc & hsp & -> & hT) e1 e2 ea.
  apply vty_actor_view in hv as (ind & k & u' & ts & -> & hc0 & hf).
  destruct (hok _ _ _ _ _ _ _ _ hc hc0 e1 e2) as [-> [-> ei]].
  destruct (vargs_nth hf ea) as (ta & Ta & eta & hta). rewrite ei in eta.
  pose proof (rr := proj_fire_step eq_refl eq_refl eta hT).
  exists (mkApps ta sp). split; [|exact rr]. exists ta, Ta, sp. split; [exact hta|split; [exact hsp|split; [reflexivity|]]].
  exact (snd (rs_typing rr hT)).
Qed.


Lemma vty_block_full {Γ r np bt prho fs t A} : vty Γ (Tblock r np bt prho fs) t A ->
  ∑ ps0 fts s0 Δ ind k u, (t = tConstruct ind k u (map (subst0 s0) ps0 ++ fts))
    × code_at Γ 0 (Ictor r) (tConstruct ind k u []) × vtys Γ prho s0 Δ
    × All2 (fun p p0 => code_at Γ #|Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Δ |- p0 : T) (tblock_pars np bt) ps0
    × vargs Γ fs fts.
Proof.
  intros h. remember (Tblock r np bt prho fs) as v eqn:ev. induction h; try discriminate ev; [|exact (IHh ev)].
  injection ev as <- <- <- <- <-. exists ps0, fts, s, Δ, ind, k, u.
  split; [reflexivity|split; [assumption|split; [assumption|split; assumption]]].
Qed.

(** [H_proj_par]: the projected position is a ghost parameter of the block (only when the
    block's [np] exceeds the projection's [pr_npars]: never for a block built by
    [row_ctor_block] under the readings, but proved in general).  The value is [mkthunk q prho]:
    the thunk clause is a sub-call on the parameter's code. *)
Lemma row_proj_par {rd Γ p r np bt prho fs args T R q} : proj_ok rd p r ->
  cproj Γ p (Tblock r np bt prho fs) args T R ->
  gidx_eqb (cr_ind rd r) (pr_ind rd p) = true -> cr_c rd r = 0 ->
  nth_error (tblock_pars np bt) (pr_npars rd p + pr_arg rd p) = Some q ->
  ∑ T0 R0, ceval Γ q prho [] T0 R0 ×
    forall th, ((Thunk.force th = Tbot) + ∑ t', vty Γ (Thunk.force th) t' R0 × (is_thunk (Thunk.force th) = false) × conv Γ T0 t' R0) ->
      ∑ T', capply Γ (Tthunk (None, q, prho) th) args T' R × rs Γ T T'.
Proof.
  intros hok (pr & u & pars & sr & t' & Tc & sp & hv & hc & hsp & -> & hT) e1 e2 eq.
  apply vty_block_full in hv as (ps0 & fts & s0 & Δ & ind & k & u' & -> & hc0 & hs & hpars & hf).
  destruct (hok _ _ _ _ _ _ _ _ hc hc0 e1 e2) as [-> [-> ei]].
  destruct (All2_nth_error_Some _ _ hpars eq) as (p0 & ep0 & hcp & B & hp0).
  assert (en : nth_error (map (subst0 s0) ps0 ++ fts) (proj_npars pr + proj_arg pr) = Some (subst0 s0 p0)).
  { rewrite <- ei, nth_error_app1; [rewrite nth_error_map, ep0; reflexivity|].
    rewrite length_map. apply nth_error_Some_length in ep0. exact ep0. }
  pose proof (rr := proj_fire_step eq_refl eq_refl en hT).
  exists (subst0 s0 p0), (subst0 s0 B). split; [exact (ceval_sub0' hs hcp hp0)|].
  intros th cl. exists (mkApps (subst0 s0 p0) sp). split; [|exact rr].
  exists (subst0 s0 p0), (subst0 s0 B), sp. split; [eapply vty_thunk; [exact hs|exact hcp|exact hp0|exact cl]|].
  split; [exact hsp|split; [reflexivity|exact (snd (rs_typing rr hT))]].
Qed.


(** *** Case *)

Lemma code_case_sub {Γ d ci pars pr c brs t0} : code_at Γ d (Icase ci pars pr c brs) t0 ->
  ∑ ci0 p0 c0 brs0, (t0 = tCase ci0 p0 c0 brs0) × code_at Γ d c c0.
Proof.
  intros [e [L N]]. cbn [strip] in e. destruct (tsd_case_inv _ _ _ _ _ _ _ _ (eq_sym e)) as (ci0 & p0 & c0 & brs0 & -> & ec).
  exists ci0, p0, c0, brs0. split; [reflexivity|split; [exact ec|split; [|nmh_inv N; assumption]]].
  cbn [trans] in L. rewrite LazyReflect.lv_case in L.
  apply Forall_inv_tail, Forall_inv_tail in L.
  do 3 (apply Stdlib.Lists.List.Forall_app in L as [_ L]). apply Stdlib.Lists.List.Forall_app in L as [L _]. exact L.
Qed.

(** A case configuration ([TAswitch]'s data, typed): the case node's code and instance under the
    environment, the forced scrutinee [sc] typed, its term in the scrutinee position. *)
Definition ccase (Γ : context) (ci : cinfo) (pars : list il) (pr : il) (c : il) (brs : list (list (aname * option il) * il))
    (env : list tvalue) (sc : tvalue) (args : list tvalue) (T R : term) : Type :=
  ∑ Δ s ci0 p0 c0 brs0 B tv Tv sp, vtys Γ env s Δ × code_at Γ #|Δ| (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0)
    × (Σ ;;; Γ ,,, Δ |- tCase ci0 p0 c0 brs0 : B) × vty Γ sc tv Tv × vspine Γ args sp
    × (T = mkApps (tCase ci0 (map_predicate_k id (subst s) 0 p0) tv (map_branches_k (subst s) id 0 brs0)) sp)
    × (Σ ;;; Γ |- T : R).

(** [H_case_scr]: the scrutinee is a sub-call; its typed value gives a case configuration. *)
Lemma row_case_scr {Γ ci pars pr c brs env args T R} : ceval Γ (Icase ci pars pr c brs) env args T R ->
  ∑ T0 R0, ceval Γ c env [] T0 R0 ×
    forall sc t', vty Γ sc t' R0 -> conv Γ T0 t' R0 -> ∑ T', ccase Γ ci pars pr c brs env sc args T' R × rs Γ T T'.
Proof.
  intros h. destruct h as [Δ s t0 B sp R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_case_sub hc) as (ci0 & p0 & c0 & brs0 & -> & hc0).
  destruct (ComputationalSoundness.annotated_case_parts ht) as (? & ? & ? & _ & _ & hct & _).
  eexists _, _. split; [exact (ceval_sub0' hs hc0 hct)|].
  intros sc t' hv cv.
  pose proof (rr := mkApps_rs (OriginTyped.case_scr_sound wfΣ Γ ci0 (map_predicate_k id (subst s) 0 p0) _ _ (map_branches_k (subst s) id 0 brs0) (rs_of_conv cv))
    (ValueTypedRowsEval.spine_rel_refl Γ sp)).
  cbn [subst] in hT, rr. eexists. split; [|exact rr].
  exists Δ, s, ci0, p0, c0, brs0, B, t', (subst0 s (tInd ci0 (puinst p0) (pparams p0 ++ pindices p0))), sp.
  split; [exact hs|split; [exact hc|split; [exact ht|split; [exact hv|split; [exact hsp|split; [reflexivity|exact (snd (rs_typing rr hT))]]]]]].
Qed.

(** [H_case_stuck]: the switch accumulator ([va_switch]). *)
Lemma row_case_stuck {Γ ci pars pr c brs env sc args T R} : ccase Γ ci pars pr c brs env sc args T R ->
  capply Γ (Taccu (TAswitch ci pars pr sc brs env) nil) args T R.
Proof.
  intros (Δ & s & ci0 & p0 & c0 & brs0 & B & tv & Tv & sp & hs & hc & ht & hv & hsp & -> & hT).
  destruct (annotated_mkApps_head hT) as [U hU].
  exists (set_scrut (subst0 s (tCase ci0 p0 c0 brs0)) tv), U, sp.
  split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  change (set_scrut (subst0 s (tCase ci0 p0 c0 brs0)) tv) with (mkApps (set_scrut (subst0 s (tCase ci0 p0 c0 brs0)) tv) []).
  eapply vty_accu; [eapply va_switch; [exact hs|exact hc|exact ht|exact hv]|constructor|exact hU].
Qed.

(** *** GF-4: the domain of a pap of a λ-nest over the extended environment

    The kernel takes the domain of a pap of a λ-closure as the domain code suspended over the
    environment extended by the arguments (cClosure.ml:798-815, conversion.ml:537-547); for a
    fixpoint past its recursive argument, over [tfix_env_from] extended by the arguments.
    [pap_dom_clos] and [pap_dom_fix] type that environment structurally: k β steps (and one ι-fix
    step) under the spine, the arguments retyped at the binders, and the substitution's readback
    is [rb h]'s, so the domain thunk's readback is the domain of [rb h]. *)

Lemma vty_cast_rb {Γ v t A A'} (h : vty Γ v t A) : A = A' -> ∑ h' : vty Γ v t A', rb h' = rb h.
Proof. intros <-. exists h. reflexivity. Qed.

Lemma vty_retype_rb {Γ v t A B} (h : vty Γ v t A) : Σ ;;; Γ |- t : B -> ∑ h' : vty Γ v t B, rb h' = rb h.
Proof.
  intros hB. pose proof (ch := typing_unique wfΣ Γ t A B (vty_typing wfΣ hInj h) hB).
  clear hB. induction ch as [X|X Y Z [s c] ch IH] in h |- *; [exists h; reflexivity|].
  destruct (IH (vty_cumul _ _ _ _ _ _ _ _ _ _ h (conv_r wfΣ c) c)) as [h' e]. exists h'. exact e.
Qed.

Lemma beta_vtys {Γ} : forall args sp (hsp : vspine Γ args sp) env s Δ (hs : vtys Γ env s Δ) c t0 B T,
  code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : B -> #|args| <= tnest_arity c ->
  Σ ;;; Γ |- mkApps (subst0 s t0) sp : T ->
  ∑ env1 s1 Δ1 B1 (hs1 : vtys Γ env1 s1 Δ1), (env1 = List.rev args ++ env) ×
    code_at Γ #|Δ1| (LazyReadback.drop_lams #|args| c) (drop_lams_t #|args| t0) ×
    (Σ ;;; Γ ,,, Δ1 |- drop_lams_t #|args| t0 : B1) ×
    (rbs hs1 = List.rev (map aa_arg (rbsp hsp)) ++ rbs hs).
Proof.
  intros args sp hsp. induction hsp as [|va args a sp hva hsp IH]; intros env s Δ hs c t0 B T hc ht hk hT.
  - exists env, s, Δ, B, hs. split; [reflexivity|]. split; [exact hc|]. split; [exact ht|reflexivity].
  - destruct c as [| | |na A b| | | | | | | |]; cbn [tnest_arity length] in hk; try lia.
    destruct (ValueTypedRowsEval.code_lam_sub decls tbd Ld hc) as (sA & sB & A0 & B0 & b0 & -> & hcb).
    cbn [subst mkApps] in hT. unfold mkApp in hT.
    destruct (annotated_mkApps_head hT) as [Th hh].
    destruct (beta_arg_retype wfΣ hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh) as [_ ha].
    destruct (inversion_tLambda (wfΣ := wfΣ) ht) as (_ & _ & hb).
    assert (r : red1a_nb Σ Γ (mkApps (tApp (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a)
                  (tLambda na sA sB (subst s 0 A0) (subst s 1 B0) (subst s 1 b0)) (aa_arg a)) sp)
                (mkApps (subst0 (aa_arg a :: s) b0) sp)).
    { apply red1a_nb_mkApps_head. rewrite (subst_cons0 (aa_arg a) s 0 b0). apply rn_beta. }
    destruct (vty_retype_rb hva ha) as [hva' ehva].
    destruct (IH (va :: env) (aa_arg a :: s) (Δ ,, vass na sA A0) (vtys_ass Σ decls tbd Ld Γ _ _ _ _ _ _ _ _ hs hva') b b0 _ T
                hcb hb ltac:(lia) (red1a_nb_typing wfΣ hInj hT r))
      as (env1 & s1 & Δ1 & B1 & hs1 & -> & hc1 & ht1 & e1).
    exists (List.rev args ++ va :: env), s1, Δ1, B1, hs1.
    split; [cbn [List.rev]; rewrite <- app_assoc; reflexivity|].
    cbn [LazyReadback.drop_lams drop_lams_t length]. split; [exact hc1|]. split; [exact ht1|].
    rewrite e1. transitivity (List.rev (map aa_arg (rbsp hsp)) ++ rb hva' :: rbs hs); [reflexivity|].
    symmetry. transitivity (List.rev (map aa_arg (set_arg a (rb hva) :: rbsp hsp)) ++ rbs hs); [reflexivity|].
    cbn [List.rev map aa_arg set_arg]. rewrite ehva, <- app_assoc. reflexivity.
Qed.

Lemma vtys_fix_env_rb {Γ mfix rho s Δ mfix0 i A0} (hs : vtys Γ rho s Δ) :
  code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) -> Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0 ->
  ∑ hs' : vtys Γ (tfix_env_from mfix rho #|mfix|) (map (subst0 s) (fix_subst mfix0) ++ s) (Δ ,,, fix_context mfix0),
    rbs hs' = map (subst0 (rbs hs)) (fix_subst mfix0) ++ rbs hs.
Proof.
  intros hc ht. rewrite (code_fix_len hc), fix_subst_pre. unfold fix_context.
  destruct (inversion_tFix (wfΣ := wfΣ) ht) as (decl & wfΓ & hg & hnth & htys & hbods & hwf & hob).
  assert (gen : forall n, n <= #|mfix0| ->
    ∑ hs' : vtys Γ (tfix_env_from mfix rho n) (map (subst0 s) (pre mfix0 n) ++ s)
      (Δ ,,, List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) (firstn n mfix0))),
      rbs hs' = map (subst0 (rbs hs)) (pre mfix0 n) ++ rbs hs).
  { induction n as [|n IH]; intros hn.
    - exists hs. reflexivity.
    - destruct (nth_error mfix0 n) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
      rewrite (firstn_S_nth _ _ _ hd), mapi_app, rev_app_distr. cbn [mapi mapi_rec rev app].
      rewrite firstn_length_le; [|lia]. rewrite Nat.add_0_r. cbn [tfix_env_from pre map app].
      destruct (IH ltac:(lia)) as [hs0 e0].
      pose proof (e := subst_lift_app (map (subst0 s) (pre mfix0 n)) s (dtype d)).
      rewrite length_map, pre_length in e.
      pose (hv := ltac:(eapply vty_fix; [exact hs|exact (code_fix_idx n hc)|exact (type_Fix Σ _ mfix0 n d wfΓ hg hd htys hbods hwf hob)])
        : vty Γ (Tfix mfix rho n) (subst0 s (tFix mfix0 n)) (subst0 s (dtype d))).
      destruct (vty_cast_rb hv (eq_sym e)) as [hv' ev].
      exists (vtys_ass Σ decls tbd Ld Γ _ _ _ _ _ _ _ _ hs0 hv').
      transitivity (rb hv' :: rbs hs0); [reflexivity|]. rewrite ev, e0. reflexivity. }
  specialize (gen #|mfix0| (le_n _)). rewrite firstn_all in gen. exact gen.
Qed.

Lemma rb_pap_view {Γ f args skip t A} (h : vty Γ (Tpap f args skip) t A) :
  ∑ tf Tf sp A' (hf : vty Γ f tf Tf) (hsp : vspine Γ args sp), (Σ ;;; Γ |- mkApps tf sp : A') ×
    (rb h = if pap_beta f args skip then
              match rbfun hf with
              | Some (b, env) => subst0 (List.rev (map aa_arg (rbsp hsp)) ++ env) (drop_lams_t #|args| b)
              | None => mkApps (rb hf) (rbsp hsp)
              end
            else mkApps (rb hf) (rbsp hsp)).
Proof.
  remember (Tpap f args skip) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> -> ->. do 6 eexists. split; [eassumption|reflexivity].
  - exact (IHh ev).
Qed.

Lemma rbfun_clos_view {Γ c rho t A} (h : vty Γ (Tclos c rho) t A) :
  ∑ Δ s t0 A0 (hs : vtys Γ rho s Δ), code_at Γ #|Δ| c t0 × (Σ ;;; Γ ,,, Δ |- t0 : A0) × (t = subst0 s t0) ×
    (rbfun h = Some (t0, rbs hs)).
Proof.
  remember (Tclos c rho) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> ->. do 5 eexists. split; [eassumption|split; [eassumption|split; reflexivity]].
  - exact (IHh ev).
Qed.

Lemma rbfun_fix_view {Γ mfix rho i t A} (h : vty Γ (Tfix mfix rho i) t A) :
  ∑ Δ s mfix0 A0 (hs : vtys Γ rho s Δ), code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) ×
    (Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0) × (t = subst0 s (tFix mfix0 i)) ×
    (rbfun h = match nth_error mfix0 i with
               | Some d0 => Some (dbody d0, map (subst0 (rbs hs)) (fix_subst mfix0) ++ rbs hs)
               | None => None
               end).
Proof.
  remember (Tfix mfix rho i) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> -> ->. do 5 eexists. split; [eassumption|split; [eassumption|split; reflexivity]].
  - exact (IHh ev).
Qed.

(** A closure pap: the arguments pushed onto the closure's environment. *)
Lemma pap_dom_clos {Γ c rho args r B} (h : vty Γ (Tpap (Tclos c rho) args false) r B) :
  #|args| < tnest_arity c ->
  ∑ s Δ t1 B1 (hs : vtys Γ (List.rev args ++ rho) s Δ),
    code_at Γ #|Δ| (LazyReadback.drop_lams #|args| c) t1 × (Σ ;;; Γ ,,, Δ |- t1 : B1) × (rb h = subst0 (rbs hs) t1).
Proof.
  intros hk.
  destruct (rb_pap_view h) as (tf & Tf & sp & A' & hf & hsp & hT & er).
  destruct (rbfun_clos_view hf) as (Δ & s & t0 & A0 & hs & hc & ht & -> & ef).
  cbn [pap_beta] in er. rewrite (proj2 (Nat.ltb_lt _ _) hk), ef in er.
  destruct (beta_vtys args sp hsp rho s Δ hs c t0 A0 A' hc ht ltac:(lia) hT)
    as (env1 & s1 & Δ1 & B1 & hs1 & -> & hc1 & ht1 & e1).
  exists s1, Δ1, (drop_lams_t #|args| t0), B1, hs1. split; [exact hc1|]. split; [exact ht1|]. rewrite er, e1. reflexivity.
Qed.

(** A fixpoint pap past its recursive argument: one ι-fix step ([row_fix_unfold]'s), then the
    arguments pushed onto [tfix_env_from]. *)
Lemma pap_dom_fix {Γ mfix rho i args r B dd a} (h : vty Γ (Tpap (Tfix mfix rho i) args true) r B) :
  nth_error mfix i = Some dd -> fd_rel_ok dd = true -> nth_error args (fd_rarg dd) = Some a -> tis_ctor a = true ->
  fd_rarg dd < #|args| -> #|args| < tnest_arity (fd_body dd) ->
  ∑ s Δ t1 B1 (hs : vtys Γ (List.rev args ++ tfix_env_from mfix rho #|mfix|) s Δ),
    code_at Γ #|Δ| (LazyReadback.drop_lams #|args| (fd_body dd)) t1 × (Σ ;;; Γ ,,, Δ |- t1 : B1) × (rb h = subst0 (rbs hs) t1).
Proof.
  intros hnth hrel hra hctor hr hk.
  destruct (rb_pap_view h) as (tf & Tf & sp & T & hf & hsp & hT & er).
  destruct (rbfun_fix_view hf) as (Δ & s & mfix0 & A0 & hs & hcode & ht0 & -> & ef).
  destruct (code_fix_body hcode hnth) as (d0 & hd0 & er0 & eb & ety).
  cbn [pap_beta] in er. rewrite hnth, (proj2 (Nat.ltb_lt _ _) hr), (proj2 (Nat.ltb_lt _ _) hk) in er.
  cbn [andb] in er. rewrite ef, hd0 in er.
  destruct (vspine_nth hsp hra) as (arg & harg & hva).
  destruct (vty_ctor_term hva hctor) as (ind & k & u & ts & ea).
  set (σ := map (subst0 s) (fix_subst mfix0) ++ s).
  cbn [subst] in hT. rewrite Nat.add_0_r in hT.
  set (mfixs := map (map_def (subst s 0) (subst s #|mfix0|)) mfix0) in hT.
  assert (hnths : nth_error mfixs i = Some (map_def (subst s 0) (subst s #|mfix0|) d0))
    by (unfold mfixs; rewrite nth_error_map, hd0; reflexivity).
  assert (hsdom : isSortRel arg.(aa_sdom) Relevant).
  { unfold fd_rel_ok, rel_ok_binder in hrel. destruct (itele_binder (fd_rarg dd) (fd_type dd)) as [na|] eqn:eb'; [|discriminate].
    rewrite <- itele_binder_strip, ety, itele_binder_tsd in eb'. rewrite er0 in eb'.
    eapply (OriginReady.fix_spine_ready_typed wfΣ hInj hT mfixs i sp); [reflexivity|exact hnths| |].
    - cbn. rewrite <- er0. exact harg.
    - rewrite OriginReady.tred_fix_relevance_trans, hnths. cbn.
      rewrite (telescope_binder_subst s _ _ 0 _ eb'). cbn. destruct (binder_relevance na); [reflexivity|discriminate]. }
  assert (r1 : red1a_nb Σ Γ (mkApps (tFix mfixs i) sp) (mkApps (subst0 σ (dbody d0)) sp)).
  { unfold σ. rewrite <- P7_fix_instance. rewrite er0 in harg. apply (rn_fix Σ Γ mfixs i sp (rarg d0) _ arg).
    - unfold unfold_fix. rewrite hnths. reflexivity.
    - unfold is_constructor. rewrite nth_error_map, harg. change (isConstruct_app (aa_arg arg) = true). rewrite ea. reflexivity.
    - exact harg.
    - exact hsdom. }
  pose proof (ht1 := red1a_nb_typing wfΣ hInj hT r1).
  destruct (inversion_tFix (wfΣ := wfΣ) ht0) as (decl & _ & _ & _ & _ & hbods & _).
  pose proof (hb := unlift_TermTyp (All_nth_error _ _ _ _ _ hbods hd0)). cbn in hb. rewrite <- app_context_assoc in hb.
  destruct (vtys_fix_env_rb hs hcode ht0) as [hs' ehs'].
  assert (eb1 : code_at Γ #|Δ ,,, fix_context mfix0| (fd_body dd) (dbody d0))
    by (rewrite app_context_length, fix_context_length; exact eb).
  destruct (beta_vtys args sp hsp _ _ _ hs' (fd_body dd) (dbody d0) _ T eb1 hb ltac:(lia) ht1)
    as (env1 & s1 & Δ1 & B1 & hs1 & -> & hc1 & ht2 & e1).
  exists s1, Δ1, (drop_lams_t #|args| (dbody d0)), B1, hs1. split; [exact hc1|]. split; [exact ht2|]. rewrite er, e1, ehs'. reflexivity.
Qed.

End Rows2.
