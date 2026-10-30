(* Distributed under the terms of the MIT license. *)
(** * LazyFrontLevel.v — the level of [leaves_at]/[leaves_acc]/[trans_at] never binds
    on the checker's environments (REVIEW-urp-u8 §5, WP-urp-u8fix item 2)

    [leaves_at], [leaves_acc] and [trans_at] recurse on a level [lvl] that
    decreases only when a case's branch contexts are read from the
    DECLARATIONS ([case_view]: the let bodies of a constructor's fields);
    [lazy_front] runs them at [front_level Σ = S #|Σ|], and the [0] branch
    answers [Lbad] (resp. drops the let bodies).  This file proves that
    the [0] branch is unreachable at [front_level Σ]: on an environment
    with [env_ok] (a branch context's let bodies match only on inductives
    OLDER than the case's own, [eo_view]), every term is [below] the top
    position ([below_top]), and on a term [below k] the answers at any
    level [k' >= k] are the answers at [k] ([leaves_level_stable],
    [trans_level_stable]).  So at [front_level Σ] the three functions are
    their own limits: raising the level changes nothing
    ([front_level_never_binds]).  [env_ok] holds on every checker
    environment ([front_env_ok_checker]: [ValueClosHolds.HE], from [wf Σ]
    and the translation, through [LazyEngineImpl.front_env]).  The bound
    is a structural recursion in disguise (on the age of the inductive
    whose contexts are read), as the 13 accepted [NAT-data] let recs. *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadbackTrans LazyFrontFacts LazyFrontTotal TemplateRed
  LazyReflect LazyFrontEnv.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

Lemma ctx_leaves_ext (f g : nat -> T.term -> list leaf) np : forall ctx,
  (forall pre na b post, ctx = pre ++ (na, Some b) :: post -> f (#|post| + np) b = g (#|post| + np) b) ->
  ctx_leaves f np ctx = ctx_leaves g np ctx.
Proof.
  induction ctx as [|[na ob] ctx IH]; intros H; [reflexivity|].
  rewrite !ctx_leaves_cons. f_equal.
  - destruct ob as [b|]; [exact (H [] na b ctx eq_refl)|reflexivity].
  - apply IH. intros pre na' b post E. apply (H ((na, ob) :: pre) na' b post). rewrite E. reflexivity.
Qed.

Lemma ctx_trans_ext (f g : nat -> T.term -> il) np : forall ctx,
  (forall pre na b post, ctx = pre ++ (na, Some b) :: post -> f (#|post| + np) b = g (#|post| + np) b) ->
  ctx_trans f np ctx = ctx_trans g np ctx.
Proof.
  induction ctx as [|[na ob] ctx IH]; intros H; [reflexivity|].
  change (ctx_trans f np ((na, ob) :: ctx)) with ((na, option_map (f (#|ctx| + np)) ob) :: ctx_trans f np ctx).
  change (ctx_trans g np ((na, ob) :: ctx)) with ((na, option_map (g (#|ctx| + np)) ob) :: ctx_trans g np ctx).
  f_equal; [f_equal|].
  - destruct ob as [b|]; cbn; [f_equal; exact (H [] na b ctx eq_refl)|reflexivity].
  - apply IH. intros pre na' b post E. apply (H ((na, ob) :: pre) na' b post). rewrite E. reflexivity.
Qed.

Section Level.
Variable Σ : E.global_declarations.
Hypothesis HE : env_ok Σ.

Ltac bsplit := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

(** The let bodies of the contexts [case_view] reads are below a level one less than any
    level the case node is below. *)
Lemma view_below k ci p brs ctxs : (if is_declared_ind Σ ci.(ci_ind) then Nat.ltb (ilev Σ (inductive_mind ci.(ci_ind))) k else true) = true ->
  case_view Σ ci p brs = Some ctxs ->
  exists k0, k = S k0 /\ forall ctx, In ctx ctxs -> forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    below Σ k0 b = true.
Proof.
  intros Bd Ecv. pose proof (case_view_declared _ _ _ _ _ Ecv) as Hd. rewrite Hd in Bd. apply Nat.ltb_lt in Bd.
  destruct k as [|k0]; [lia|]. exists k0. split; [reflexivity|].
  intros ctx Hctx pre na b post E. destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & _ & T3).
  exact (below_mono Σ (ilev Σ (inductive_mind ci.(ci_ind))) k0 b ltac:(lia) T3).
Qed.

Theorem leaves_level_stable : forall k k', k <= k' -> forall t d, below Σ k t = true ->
  leaves_at k' Σ d t = leaves_at k Σ d t.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros k' Hk t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d Hb;
    unfold below in Hb; cbn [hered below_node andb] in Hb; fold (below Σ k) in Hb.
  all: try solve [destruct k, k'; reflexivity].
  - bsplit. rewrite !lv_cast. exact (IHt1 d ltac:(assumption)).
  - bsplit. rewrite !lv_prod, (IHt1 d), (IHt2 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !lv_lam, (IHt1 d), (IHt2 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !lv_let, (IHt1 d), (IHt2 d), (IHt3 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !lv_app, (IHt d) by assumption. f_equal. f_equal. apply map_ext_in. intros a Ha.
    destruct (All_In _ _ _ Ha X) as [Xa]. rewrite forallb_forall in *. apply Xa. auto.
  - (* case *)
    apply andb_true_iff in Hb as [Bd [[[[Bp Bi]%andb_true_iff Br]%andb_true_iff Bc]%andb_true_iff Bb]%andb_true_iff].
    fold (below Σ k) in Bp, Bi, Br, Bc, Bb.
    destruct X as (Xp & Xr & Xi). rewrite forallb_forall in Bp, Bb.
    rewrite !lv_case, (Xr _ Br), (IHt d Bc).
    assert (Ep : map (leaves_at k' Σ d) (T.pparams p0) = map (leaves_at k Σ d) (T.pparams p0)).
    { apply map_ext_in. intros a Ha. destruct (All_In _ _ _ Ha Xp) as [Xa]. exact (Xa d (Bp a Ha)). }
    assert (Ei : match T.pinvert p0 with Some l => concat (map (leaves_at k' Σ d) l) | None => [] end =
                 match T.pinvert p0 with Some l => concat (map (leaves_at k Σ d) l) | None => [] end).
    { destruct (T.pinvert p0) as [inds|]; [|reflexivity]. cbn in Xi, Bi. fold (below Σ k) in Bi.
      rewrite forallb_forall in Bi. f_equal. apply map_ext_in. intros a Ha.
      destruct (All_In _ _ _ Ha Xi) as [Xa]. exact (Xa d (Bi a Ha)). }
    assert (Eb : map (fun br => leaves_at k' Σ (#|T.bcontext br| + d) (T.bbody br)) l =
                 map (fun br => leaves_at k Σ (#|T.bcontext br| + d) (T.bbody br)) l).
    { apply map_ext_in. intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Xb]. exact (Xb _ (Bb br Hbr)). }
    assert (Ex : case_leaves Σ k' ci p0 l = case_leaves Σ k ci p0 l).
    { unfold case_leaves. destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv; [|reflexivity].
      destruct (view_below k ci p0 l ctxs Bd Ecv) as (k0 & -> & Hctx).
      destruct k' as [|k0']; [lia|].
      f_equal. apply map_ext_in. intros ctx Hc. apply ctx_leaves_ext. intros pre na b post E.
      exact (IHk k0 ltac:(lia) k0' ltac:(lia) b _ (Hctx ctx Hc pre na b post E)). }
    rewrite Ep, Ei, Eb, Ex. reflexivity.
  - rewrite !lv_proj, (IHt d Hb). reflexivity.
  - rewrite forallb_forall in Hb. rewrite !lv_fix. f_equal. apply map_ext_in. intros df Hdf.
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. apply Hb in Hdf as Hb'. bsplit.
    rewrite (Xt d), (Xb (#|m| + d)) by assumption. reflexivity.
Qed.

Theorem trans_level_stable tb : forall k k', k <= k' -> forall π t d, below Σ k t = true ->
  trans_at Σ tb k' π d t = trans_at Σ tb k π d t.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros k' Hk π t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d Hb;
    unfold below in Hb; cbn [hered below_node andb] in Hb; fold (below Σ k) in Hb.
  all: try solve [destruct k, k'; reflexivity].
  - bsplit. rewrite !tr_cast. exact (IHt1 d ltac:(assumption)).
  - bsplit. rewrite !tr_prod, (IHt1 d), (IHt2 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !tr_lam, (IHt1 d), (IHt2 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !tr_let, (IHt1 d), (IHt2 d), (IHt3 (S d)) by assumption. reflexivity.
  - bsplit. rewrite !tr_app, (IHt d) by assumption. f_equal. apply map_ext_in. intros a Ha.
    destruct (All_In _ _ _ Ha X) as [Xa]. rewrite forallb_forall in *. rewrite Xa by auto. reflexivity.
  - (* case *)
    apply andb_true_iff in Hb as [Bd [[[[Bp Bi]%andb_true_iff Br]%andb_true_iff Bc]%andb_true_iff Bb]%andb_true_iff].
    fold (below Σ k) in Bp, Bi, Br, Bc, Bb.
    destruct X as (Xp & Xr & Xi). rewrite forallb_forall in Bp, Bb.
    rewrite !tr_case, (Xr _ Br), (IHt d Bc).
    assert (Ep : case_pars (trans_at Σ tb k' π d) p0 = case_pars (trans_at Σ tb k π d) p0).
    { unfold case_pars. f_equal.
      - apply map_ext_in. intros a Ha. destruct (All_In _ _ _ Ha Xp) as [Xa]. exact (Xa d (Bp a Ha)).
      - destruct (T.pinvert p0) as [inds|]; [|reflexivity]. cbn in Xi, Bi. fold (below Σ k) in Bi.
        rewrite forallb_forall in Bi. apply map_ext_in. intros a Ha.
        destruct (All_In _ _ _ Ha Xi) as [Xa]. exact (Xa d (Bi a Ha)). }
    assert (Eb : map (fun br => trans_at Σ tb k' π (#|T.bcontext br| + d) (T.bbody br)) l =
                 map (fun br => trans_at Σ tb k π (#|T.bcontext br| + d) (T.bbody br)) l).
    { apply map_ext_in. intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Xb]. exact (Xb _ (Bb br Hbr)). }
    assert (Ex : case_ctxs Σ tb k' ci p0 l = case_ctxs Σ tb k ci p0 l).
    { unfold case_ctxs. destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv; [|reflexivity].
      destruct (view_below k ci p0 l ctxs Bd Ecv) as (k0 & -> & Hctx).
      destruct k' as [|k0']; [lia|].
      apply map_ext_in. intros ctx Hc. apply ctx_trans_ext. intros pre na b post E.
      exact (IHk k0 ltac:(lia) k0' ltac:(lia) strict_policy b _ (Hctx ctx Hc pre na b post E)). }
    rewrite Ep, Eb, Ex. reflexivity.
  - rewrite !tr_proj, (IHt d Hb). reflexivity.
  - rewrite forallb_forall in Hb. rewrite !tr_fix. f_equal. apply map_ext_in. intros df Hdf.
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. apply Hb in Hdf as Hb'. bsplit.
    rewrite (Xt d), (Xb (#|m| + d)) by assumption. reflexivity.
Qed.

(** At [front_level Σ] the level never binds: any higher level gives the same leaves (with
    or without the accumulator) and the same code; in particular no [Lbad] comes from the
    [0] branch. *)
Theorem front_level_never_binds : forall k, front_level Σ <= k ->
  (forall d t, leaves_at k Σ d t = leaves_at (front_level Σ) Σ d t) /\
  (forall d t acc, leaves_acc k Σ d t acc = leaves_acc (front_level Σ) Σ d t acc) /\
  (forall tb π d t, trans_at Σ tb k π d t = trans_at Σ tb (front_level Σ) π d t).
Proof.
  intros k Hk. split; [|split].
  - intros d t. exact (leaves_level_stable _ _ Hk t d (below_top Σ t)).
  - intros d t acc. rewrite !leaves_acc_app. f_equal. exact (leaves_level_stable _ _ Hk t d (below_top Σ t)).
  - intros tb π d t. exact (trans_level_stable tb _ _ Hk π t d (below_top Σ t)).
Qed.

End Level.

(** On the checker's environments ([wf Σ] and the translation, the [spec_env] of every
    engine): [env_ok] holds ([ValueClosHolds.HE]'s route), so the bound never binds. *)
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require StagedAgree LazyFrontOk LazyEngineImpl.

Corollary front_env_ok_checker {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : PCUICAst.PCUICEnvironment.global_env_ext} {declarations : E.global_declarations} :
  PCUICTyping.wf Σ.1 -> StagedAgree.env_agree Σ.1.(PCUICAst.PCUICEnvironment.declarations) declarations ->
  env_ok declarations.
Proof.
  intros wfΣ translated. apply (LazyFrontOk.env_front_env_ok _ (PCUICToTemplate.trans_local [])).
  exact (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) [] PCUICTyping.localenv_nil).
Qed.

Corollary front_level_never_binds_checker {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : PCUICAst.PCUICEnvironment.global_env_ext} {declarations : E.global_declarations} :
  PCUICTyping.wf Σ.1 -> StagedAgree.env_agree Σ.1.(PCUICAst.PCUICEnvironment.declarations) declarations ->
  forall k, front_level declarations <= k ->
  (forall d t, leaves_at k declarations d t = leaves_at (front_level declarations) declarations d t) /\
  (forall d t acc, leaves_acc k declarations d t acc = leaves_acc (front_level declarations) declarations d t acc) /\
  (forall tb π d t, trans_at declarations tb k π d t = trans_at declarations tb (front_level declarations) π d t).
Proof. intros wfΣ translated. exact (front_level_never_binds declarations (front_env_ok_checker wfΣ translated)). Qed.
