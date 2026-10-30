(** * ILStepCalc.v — the calculus steps of the fired rows (M1, agent core)

    β over a λ-nest ([nest_beta]), the fixpoint unfolding on the decoded
    fixpoint ([fix_red], [dvals_fix_comps]), constructor applications
    ([ctor_view_dval], [is_ctor_dval]), and the heap side of the rows that
    allocate several thunks ([ctor_arg], [ctor_args_from], [bind_ctx]). *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv ILStepLemmas.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. β over a λ-nest, and the fixpoint unfolding *)

Section Calc.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma dsubst_lam : forall es k na A b, dsubst es k (Ilam na A b) = Ilam na (dsubst es k A) (dsubst es (S k) b).
Proof. reflexivity. Qed.

Lemma nest_beta : forall t es ts1 ts2, (f_beta F = true \/ ts1 = []) -> nest_arity t = length ts1 ->
  forallb (iclosed 0) es = true -> iclosed (length es) t = true -> forallb (iclosed 0) (ts1 ++ ts2) = true ->
  ired rd glob F (mkIApps (dsubst es 0 t) (ts1 ++ ts2))
                 (mkIApps (dsubst (List.rev ts1 ++ es) 0 (nest_body t)) ts2).
Proof.
  induction t; intros es ts1 ts2 Hb Hn Hes Hcl Hts;
    try (destruct ts1; [apply ired_refl|cbn in Hn; discriminate]).
  rewrite nest_arity_lam in Hn. rewrite nest_body_lam.
  destruct ts1 as [|x ts1]; [discriminate|]. injection Hn as Hn.
  destruct Hb as [Hb|Hb]; [|discriminate].
  cbn in Hts. apply andb_prop in Hts as [Hx Hts].
  cbn in Hcl. apply andb_prop in Hcl as [HclA Hclb].
  rewrite dsubst_lam. cbn [app mkIApps].
  eapply ired_trans.
  - apply ired_step. apply cred_mkIApps_head. apply cr_head.
    + apply ih_beta. exact Hb.
    + cbn [iclosed]. rewrite Hx, Bool.andb_true_r.
      apply (dsubst_closed es 0 (Ilam a t1 t2)); [exact Hes|]. cbn. rewrite Nat.add_0_r, HclA.
      replace (length es + 1) with (S (length es)) by lia. exact Hclb.
  - replace (isubst [x] 0 (dsubst es 1 t2)) with (dsubst (x :: es) 0 t2)
      by (unfold dsubst; rewrite <- (isubst_compose0 _ [x] es Hes); reflexivity).
    replace (List.rev (x :: ts1) ++ es) with (List.rev ts1 ++ x :: es) by (cbn; rewrite <- app_assoc; reflexivity).
    apply IHt2; auto. cbn. rewrite Hx. exact Hes.
Qed.

Definition fix_dec (es : list il) (mfix : list (aname * il * nat * il)) : list (aname * il * nat * il) :=
  map (fun d => let '(na, ty, ra, b) := d in (na, isubst es 0 (strip ty), ra, isubst es (length mfix) (strip b))) mfix.

Lemma length_fix_dec : forall es mfix, length (fix_dec es mfix) = length mfix.
Proof. intros. apply length_map. Qed.

Lemma dsubst_fix : forall es mfix i, dsubst es 0 (Ifix mfix i) = Ifix (fix_dec es mfix) i.
Proof.
  intros. unfold dsubst, fix_dec. cbn [strip isubst]. f_equal. rewrite map_map, length_map, Nat.add_0_r.
  apply map_ext. intros [[[na ty] ra] b]. reflexivity.
Qed.

Lemma ifix_subst_seq : forall m, ifix_subst m = map (fun j => Ifix m (length m - 1 - j)) (seq 0 (length m)).
Proof.
  intros m. unfold ifix_subst. generalize (length m) as n. induction n as [|n IH]; [reflexivity|].
  cbn [seq map]. rewrite IH. f_equal; [f_equal; lia|]. rewrite <- seq_shift, map_map.
  apply map_ext. intros j. f_equal. lia.
Qed.

Lemma dvals_fix_comps : forall h l mfix rho0 es0,
  ih_get h l = Some (Ofix mfix rho0) -> dvals h rho0 es0 -> iclosed (length rho0) (Ifix mfix 0) = true ->
  dvals h (fix_comps l (length mfix)) (ifix_subst (fix_dec es0 mfix)).
Proof.
  intros h l mfix rho0 es0 Hg Hes Hcl. unfold fix_comps. rewrite ifix_subst_seq, length_fix_dec.
  assert (Hn : forall j, In j (seq 0 (length mfix)) -> length mfix - 1 - j < length mfix)
    by (intros j Hj; apply in_seq in Hj; lia).
  revert Hn. generalize (seq 0 (length mfix)). intros js Hn.
  induction js as [|j js IH]; cbn; constructor.
  - rewrite <- dsubst_fix. eapply dv_fix; [exact Hg|apply Hn; left; reflexivity|exact Hes|exact Hcl].
  - apply IH; intros; apply Hn; right; auto.
Qed.

Lemma fix_unfold_dec : forall es0 mfix i d, nth_error mfix i = Some d -> forallb (iclosed 0) es0 = true ->
  iunfold_fix (fix_dec es0 mfix) i = Some (fd_rarg d, dsubst (ifix_subst (fix_dec es0 mfix) ++ es0) 0 (fd_body d)).
Proof.
  intros es0 mfix i d E Hes. unfold iunfold_fix, fix_dec. rewrite nth_error_map, E.
  destruct d as [[[na ty] ra] b]. cbn. f_equal. f_equal. unfold dsubst.
  rewrite <- isubst_compose0 by exact Hes. rewrite length_ifix_subst, length_map. reflexivity.
Qed.

Lemma iis_ctor_app_mkIApps : forall r args, iis_ctor_app (mkIApps (Ictor r) args) = true.
Proof. intros. unfold iis_ctor_app. rewrite spine_mkIApps_head by discriminate. reflexivity. Qed.

(** FixRel: a component that may unfold on its code may unfold on its
    decoding ([ILRed.fd_rel_ok_dsubst]). *)
Lemma fix_rel_dec : forall es0 mfix i d, nth_error mfix i = Some d -> fd_rel_ok d = true ->
  fix_rel_ok (fix_dec es0 mfix) i = true.
Proof.
  intros es0 mfix i d E H. unfold fix_rel_ok, fix_dec. rewrite nth_error_map, E.
  destruct d as [[[na ty] ra] b]. eapply fd_rel_ok_dsubst. exact H.
Qed.

(** The fixpoint step on the decoded fixpoint: [ES] decodes [fix_comps ++ rho0]. *)
Lemma fix_red_nb : forall mfix i d es0 ts tc, f_fix F = true -> fd_rel_ok d = true ->
  nth_error mfix i = Some d -> forallb (iclosed 0) es0 = true -> iclosed (length es0) (Ifix mfix i) = true ->
  nth_error ts (fd_rarg d) = Some tc -> iis_ctor_app tc = true -> forallb (iclosed 0) ts = true ->
  cred_nb rd glob F (mkIApps (dsubst es0 0 (Ifix mfix i)) ts)
                 (mkIApps (dsubst (ifix_subst (fix_dec es0 mfix) ++ es0) 0 (fd_body d)) ts).
Proof.
  intros mfix i d es0 ts tc Hf Hr Ed Hes Hcl Et Hc Hts. apply crn_head.
  - rewrite dsubst_fix. eapply ih_fix; [exact Hf|eapply fix_rel_dec; eassumption|apply fix_unfold_dec; assumption|].
    unfold iis_constructor. rewrite Et. exact Hc.
  - rewrite iclosed_mkIApps, Hts, Bool.andb_true_r. apply dsubst_closed; [exact Hes|]. rewrite Nat.add_0_r. exact Hcl.
Qed.

Lemma fix_red : forall mfix i d es0 ts tc, f_fix F = true -> fd_rel_ok d = true ->
  nth_error mfix i = Some d -> forallb (iclosed 0) es0 = true -> iclosed (length es0) (Ifix mfix i) = true ->
  nth_error ts (fd_rarg d) = Some tc -> iis_ctor_app tc = true -> forallb (iclosed 0) ts = true ->
  cred rd glob F (mkIApps (dsubst es0 0 (Ifix mfix i)) ts)
                 (mkIApps (dsubst (ifix_subst (fix_dec es0 mfix) ++ es0) 0 (fd_body d)) ts).
Proof. intros. apply cred_nb_cred. eapply fix_red_nb; eassumption. Qed.

End Calc.

(** ** 2. Constructor applications *)

Lemma datom_ctor_inv : forall h r t, datom h (Actor r) t -> t = Ictor r.
Proof. intros h r t H. inversion H; reflexivity. Qed.

Lemma ctor_view_dval : forall h v r n t, ctor_view h v = Some (r, n) -> dval h v t ->
  exists args, t = mkIApps (Ictor r) args /\ length args = n.
Proof.
  intros h v r n t E Hd. unfold ctor_view in E. destruct (deref h v) as [o|] eqn:Ed; [|discriminate].
  destruct v as [l|l i|]; cbn in Ed; [|exfalso|discriminate].
  - destruct o as [| | | |r0 pars prho fs| |a args]; try discriminate.
    + injection E as <- <-. destruct (dval_blk_inv _ _ _ _ _ _ _ Ed Hd) as (es & ts & -> & Hes & _ & Hts).
      eexists; split; [reflexivity|]. rewrite length_app, length_map, (dvals_length _ _ _ Hts). reflexivity.
    + destruct a; try discriminate. injection E as <- <-.
      destruct (dval_accu_inv _ _ _ _ _ Ed Hd) as (ta & ts & -> & Ha & Hts).
      apply datom_ctor_inv in Ha. subst. eexists; split; [reflexivity|]. symmetry. apply (dvals_length _ _ _ Hts).
  - destruct (dval_vfixc_inv _ _ _ _ Hd) as (mfix & rho & es & Eg & _). rewrite Eg in Ed. injection Ed as <-.
    discriminate.
Qed.

Lemma is_ctor_dval : forall h v t, is_ctor h v = true -> dval h v t -> iis_ctor_app t = true.
Proof.
  intros h v t E Hd. unfold is_ctor in E. destruct (ctor_view h v) as [[r n]|] eqn:Ev; [|discriminate].
  destruct (ctor_view_dval _ _ _ _ _ Ev Hd) as (args & -> & _). apply iis_ctor_app_mkIApps.
Qed.

Lemma mkIApps_ctor_inj : forall r r' a a', mkIApps (Ictor r) a = mkIApps (Ictor r') a' -> r = r' /\ a = a'.
Proof.
  intros r r' a a' E. pose proof (f_equal spine E) as E'.
  rewrite !spine_mkIApps_head in E' by discriminate. injection E' as -> ->. auto.
Qed.

Lemma deref_nonfix : forall h v o t, deref h v = Some o -> dval h v t -> (forall mfix rho, o <> Ofix mfix rho) ->
  exists l, v = Vblk l /\ ih_get h l = Some o.
Proof.
  intros h v o t E Hd Hn. destruct v as [l|l i|]; cbn in E; [eauto| |discriminate].
  destruct (dval_vfixc_inv _ _ _ _ Hd) as (mfix & rho & es & Eg & _). rewrite Eg in E. injection E as <-.
  exfalso; eapply Hn; reflexivity.
Qed.

(** ** 3. The heap side of the rows that allocate thunks *)

Fixpoint ctx_scoped (c : ilconfig) (np : nat) (ctx : list (option il)) : Prop :=
  match ctx with
  | [] => True
  | None :: ctx' => ctx_scoped c np ctx'
  | Some b :: ctx' => ctx_scoped c np ctx' /\ cwf c (length ctx' + np) b
  end.

Section Alloc.
Variables (F : flags) (c : ilconfig) (glob : gidx -> il).

Lemma allocs_thunks : forall ps rho es h vs h', hinv F c glob h -> Forall (cwf c (length rho)) ps -> dvals h rho es ->
  ih_allocs h (map (fun p => Othunk None None p rho) ps) = (vs, h') ->
  hinv F c glob h' /\ heap_le h h' /\ dvals h' vs (map (dsubst es 0) ps).
Proof.
  induction ps as [|p ps IH]; intros rho es h vs h' Hi Hc Hes E; cbn [map ih_allocs] in E.
  - injection E as <- <-. split; [exact Hi|]. split; [apply heap_le_refl|constructor].
  - destruct (ih_alloc h (Othunk None None p rho)) as [l h1] eqn:Ea.
    destruct (ih_allocs h1 (map (fun p => Othunk None None p rho) ps)) as [vs1 h2] eqn:E2.
    injection E as <- <-. inversion Hc as [|? ? Hp Hps]; subst.
    destruct (hinv_alloc F c glob h _ l h1 Hi Ea) as (Hi1 & Hle1 & Hl1 & _).
    { split; [exact Hp|]. split; [intros tg ov p0 rho0 E; injection E; intros; subst; auto|intros ? ? E; discriminate]. }
    destruct (IH rho es h1 vs1 h2 Hi1 Hps (dvals_mono _ _ _ _ Hle1 Hes) E2) as (Hi2 & Hle2 & Hd2).
    split; [exact Hi2|]. split; [eapply heap_le_trans; eauto|].
    constructor; [|exact Hd2].
    destruct (heap_le_thunk _ _ _ _ _ _ _ Hle2 Hl1) as (ov' & Hl2).
    eapply dv_thunk; [exact Hl2|exact (dvals_mono _ _ _ _ (heap_le_trans _ _ _ Hle1 Hle2) Hes)|].
    apply (cwf_iclosed c). exact Hp.
Qed.

Lemma new_ok_thunk : forall h p rho, cwf c (length rho) p -> new_ok F c h (Othunk None None p rho).
Proof.
  intros h p rho Hp. split; [exact Hp|]. split; [intros tg ov p0 rho0 E; injection E; intros; subst; auto|].
  intros ? ? E; discriminate.
Qed.

Lemma alloc_thunk : forall h p rho es l h', hinv F c glob h -> cwf c (length rho) p -> dvals h rho es ->
  ih_alloc h (Othunk None None p rho) = (l, h') ->
  hinv F c glob h' /\ heap_le h h' /\ dval h' (Vblk l) (dsubst es 0 p).
Proof.
  intros h p rho es l h' Hi Hp Hes Ea.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea (new_ok_thunk h' p rho Hp)) as (Hi1 & Hle & Hl & _).
  split; [exact Hi1|]. split; [exact Hle|]. eapply dv_thunk; [exact Hl|eapply dvals_mono; eauto|].
  apply (cwf_iclosed c). exact Hp.
Qed.

Lemma ctor_arg_ok : forall h v r args i w h', hinv F c glob h -> dval h v (mkIApps (Ictor r) args) ->
  ctor_arg h i v = Some (w, h') ->
  hinv F c glob h' /\ heap_le h h' /\ exists tw, nth_error args i = Some tw /\ dval h' w tw.
Proof.
  intros h v r args i w h' Hi Hd E. unfold ctor_arg in E.
  destruct (deref h v) as [o|] eqn:Ed; [|discriminate].
  destruct o as [| | | |r0 pars prho fs| |a args0]; try discriminate.
  - destruct (deref_nonfix _ _ _ _ Ed Hd ltac:(discriminate)) as (l & -> & Eg).
    destruct (dval_blk_inv _ _ _ _ _ _ _ Eg Hd) as (es & ts & Et & Hes & Hcl & Hts).
    apply mkIApps_ctor_inj in Et as [_ ->].
    destruct (nth_error pars i) as [p|] eqn:Ep.
    + destruct (ih_alloc h (Othunk None None p prho)) as [l' h1] eqn:Ea. injection E as <- <-.
      destruct Hi as (Hw & Hg & Hh). pose proof (Hh _ _ Eg) as Ho. cbn in Ho.
      rewrite Forall_forall in Ho. pose proof (Ho p (nth_error_In _ _ Ep)) as Hp.
      destruct (alloc_thunk h p prho es l' h1 (conj Hw (conj Hg Hh)) Hp Hes Ea) as (Hi1 & Hle & Hd1).
      split; [exact Hi1|]. split; [exact Hle|]. exists (dsubst es 0 p). split; [|exact Hd1].
      rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence).
      rewrite nth_error_map, Ep. reflexivity.
    + destruct (nth_error fs (i - length pars)) as [a|] eqn:Ef; [|discriminate]. injection E as <- <-.
      split; [exact Hi|]. split; [apply heap_le_refl|].
      destruct (dvals_nth_error _ _ _ _ _ Hts Ef) as (ta & Eta & Ha). exists ta. split; [|exact Ha].
      apply nth_error_None in Ep. rewrite nth_error_app2 by (rewrite length_map; exact Ep).
      rewrite length_map. exact Eta.
  - destruct a; try discriminate.
    destruct (deref_nonfix _ _ _ _ Ed Hd ltac:(discriminate)) as (l & -> & Eg).
    destruct (dval_accu_inv _ _ _ _ _ Eg Hd) as (ta & ts & Et & Ha & Hts).
    apply datom_ctor_inv in Ha. subst. apply mkIApps_ctor_inj in Et as [_ ->].
    destruct (nth_error args0 i) as [a|] eqn:Ea; [|discriminate]. injection E as <- <-.
    split; [exact Hi|]. split; [apply heap_le_refl|].
    destruct (dvals_nth_error _ _ _ _ _ Hts Ea) as (ta & Eta & Ha). eauto.
Qed.

Lemma ctor_args_from_ok : forall h v r args n fields h', hinv F c glob h -> dval h v (mkIApps (Ictor r) args) ->
  ctor_args_from h n v = Some (fields, h') ->
  hinv F c glob h' /\ heap_le h h' /\ dvals h' fields (skipn n args).
Proof.
  intros h v r args n fields h' Hi Hd E. unfold ctor_args_from in E.
  destruct (deref h v) as [o|] eqn:Ed; [|discriminate].
  destruct o as [| | | |r0 pars prho fs| |a args0]; try discriminate.
  - destruct (deref_nonfix _ _ _ _ Ed Hd ltac:(discriminate)) as (l & -> & Eg).
    destruct (dval_blk_inv _ _ _ _ _ _ _ Eg Hd) as (es & ts & Et & Hes & Hcl & Hts).
    apply mkIApps_ctor_inj in Et as [_ ->].
    destruct (ih_allocs h (map (fun p => Othunk None None p prho) (skipn n pars))) as [ths h1] eqn:Ea.
    injection E as <- <-.
    assert (Hp : Forall (cwf c (length prho)) (skipn n pars)).
    { destruct Hi as (_ & _ & Hh). pose proof (Hh _ _ Eg) as Ho. cbn in Ho. apply Forall_skipn_. exact Ho. }
    destruct (allocs_thunks _ _ _ _ _ _ Hi Hp Hes Ea) as (Hi1 & Hle & Hd1).
    split; [exact Hi1|]. split; [exact Hle|].
    rewrite skipn_app, length_map, skipn_map. apply dvals_app; [exact Hd1|].
    eapply dvals_mono; [exact Hle|]. apply dvals_split. exact Hts.
  - destruct a; try discriminate.
    destruct (deref_nonfix _ _ _ _ Ed Hd ltac:(discriminate)) as (l & -> & Eg).
    destruct (dval_accu_inv _ _ _ _ _ Eg Hd) as (ta & ts & Et & Ha & Hts).
    apply datom_ctor_inv in Ha. subst. apply mkIApps_ctor_inj in Et as [_ ->].
    injection E as <- <-. split; [exact Hi|]. split; [apply heap_le_refl|]. apply dvals_split. exact Hts.
Qed.

Fixpoint nassum_c (ctx : list (option il)) : nat :=
  match ctx with [] => 0 | None :: c => S (nassum_c c) | Some _ :: c => nassum_c c end.

Lemma bind_ctx_ok : forall ctx h parv parts rf trf sv h', hinv F c glob h -> dvals h parv parts -> dvals h rf trf ->
  ctx_scoped c (length parv) ctx -> length rf = nassum_c ctx ->
  bind_ctx h parv ctx rf = (sv, h') ->
  hinv F c glob h' /\ heap_le h h' /\ length sv = length ctx /\
  dvals h' sv (ictx_subst parts (map (option_map strip) ctx) trf).
Proof.
  induction ctx as [|[b|] ctx IH]; intros h parv parts rf trf sv h' Hi Hp Hrf Hsc Hl E; cbn [bind_ctx] in E.
  - injection E as <- <-. split; [exact Hi|]. split; [apply heap_le_refl|]. split; [reflexivity|]. constructor.
  - destruct (bind_ctx h parv ctx rf) as [s h1] eqn:E1.
    destruct (ih_alloc h1 (Othunk None None b (s ++ List.rev parv))) as [l h2] eqn:Ea.
    injection E as <- <-. cbn in Hsc, Hl. destruct Hsc as [Hsc Hb].
    destruct (IH h parv parts rf trf s h1 Hi Hp Hrf Hsc Hl E1) as (Hi1 & Hle1 & Hls & Hd1).
    assert (Hb' : cwf c (length (s ++ List.rev parv)) b) by (rewrite length_app, length_rev, Hls; exact Hb).
    destruct (alloc_thunk h1 b (s ++ List.rev parv) _ l h2 Hi1 Hb'
                (dvals_app _ _ _ _ _ Hd1 (dvals_rev _ _ _ (dvals_mono _ _ _ _ Hle1 Hp))) Ea) as (Hi2 & Hle2 & Hd2).
    split; [exact Hi2|]. split; [eapply heap_le_trans; eauto|]. split; [cbn; rewrite Hls; reflexivity|].
    cbn [map option_map ictx_subst]. constructor; [exact Hd2|]. eapply dvals_mono; eauto.
  - destruct rf as [|a rf]; [cbn in Hl; discriminate|].
    inversion Hrf as [|? ? ta trf' Ha Hrf']; subst.
    destruct (bind_ctx h parv ctx rf) as [s h1] eqn:E1. injection E as <- <-. cbn in Hsc, Hl.
    destruct (IH h parv parts rf trf' s h1 Hi Hp Hrf' Hsc ltac:(lia) E1) as (Hi1 & Hle1 & Hls & Hd1).
    split; [exact Hi1|]. split; [exact Hle1|]. split; [cbn; rewrite Hls; reflexivity|].
    cbn [map option_map ictx_subst]. constructor; [eapply dval_mono1; eauto|exact Hd1].
Qed.

End Alloc.

Lemma ictx_subst_nolet : forall pars ctx rf, (forall d, In d ctx -> d = None) ->
  ictx_subst pars ctx rf = ictx_subst [] ctx rf.
Proof.
  intros pars ctx; induction ctx as [|[b|] ctx IH]; intros rf H; cbn; [reflexivity| |].
  - exfalso. specialize (H (Some b) (or_introl eq_refl)). discriminate.
  - destruct rf; [reflexivity|]. f_equal. apply IH. intros d Hd. apply H. right. exact Hd.
Qed.

Lemma ctx_scoped_nolet : forall c np ctx, (forall d, In d ctx -> d = None) -> ctx_scoped c np ctx.
Proof.
  intros c np ctx; induction ctx as [|[b|] ctx IH]; intros H; cbn; [exact I| |].
  - specialize (H (Some b) (or_introl eq_refl)). discriminate.
  - apply IH. intros d Hd. apply H. right. exact Hd.
Qed.

Lemma has_let_false : forall ctx, has_let ctx = false -> forall d, In d (map snd ctx) -> d = None.
Proof.
  intros ctx H d Hd. unfold has_let in H. apply in_map_iff in Hd as ([na o] & <- & Hin).
  cbn. destruct o as [b|]; [|reflexivity].
  pose proof (proj2 (existsb_exists (fun d => match snd d with Some _ => true | None => false end) ctx)
                (ex_intro _ (na, Some b) (conj Hin eq_refl))) as E. congruence.
Qed.

Lemma nassum_c_map : forall ctx, nassum_c (map snd ctx) = iassum ctx.
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma cwf_bindfields_ctx : forall c n ci pars ctx, cwf c n (Icase ci pars (Ictor gidx_first) (Ictor gidx_first) [(ctx, Ictor gidx_first)]) ->
  ctx_scoped c (length pars) (map snd ctx).
Proof.
  intros c n ci pars ctx H. apply cwf_split in H. cbn [iclosed ifix_ok atoms_of forallb fst snd] in H.
  rewrite ?Bool.andb_true_r in H. rewrite ?forallb_app, ?Bool.andb_true_iff in H.
  destruct H as ((_ & Hc) & (_ & Fc) & _ & _ & _ & Ac).
  cbn [flat_map fst snd atoms_of] in Ac. rewrite !app_nil_r in Ac.
  clear -Hc Fc Ac. induction ctx as [|[na [b|]] ctx IH]; cbn in *; [exact I| |].
  - apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Fc as [Fb Fc].
    rewrite forallb_app in Ac. apply andb_prop in Ac as [Ab Ac].
    split; [apply IH; assumption|]. rewrite length_map. apply cwf_split. auto.
  - apply IH; assumption.
Qed.
