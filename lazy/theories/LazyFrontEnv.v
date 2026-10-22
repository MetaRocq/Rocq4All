(* Distributed under the terms of the MIT license. *)
(** * LazyFrontEnv.v — [front_input] from syntactic facts (WP-D2, part 3)

    [LazyFrontTotal.front_input] asks for conditions on the closure of the
    goal through the δ bodies.  Here they follow from three conditions on
    the inputs themselves, each true of a typed goal in a well-formed
    environment:

    - the goal and every hypothesis body of [Γ] are [tsyn]: no [tVar],
      [tEvar], cast, primitive, array; every fixpoint index in range and
      every recursive binder on the type's syntactic telescope;
    - the environment is [env_ok]: a transparent constant's body (at any
      instance) is [tsyn], closed, and [below] the constant's position
      (it mentions only OLDER transparent constants and matches only on
      older inductives), and the let bodies of a branch context the front
      end builds ([case_view]) are [tsyn], closed in their context, and
      below the inductive's position;
    - the search fits the step bound: [front_small].

    Positions: [ilev Σ kn] is the declaration's position counted from the
    oldest ([1] for the oldest, [#|Σ|] for the newest, [0] if undeclared).
    The rank of the search ([front_rank]) is [S (ilev c)] for a
    transparent constant and [S (#|Σ| + (#|Γ| - j))] for a let-bound
    hypothesis [j], [0] for the other atoms. *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadbackTrans LazyFrontFacts LazyFrontTotal TemplateRed.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The conditions *)

(** Hereditary node tests (every subterm, cast and evar and array positions
    included). *)
Fixpoint hered (P : T.term -> bool) (t : T.term) : bool :=
  P t &&
  match t with
  | T.tEvar _ args => forallb (hered P) args
  | T.tCast t _ v => hered P t && hered P v
  | T.tProd _ A B | T.tLambda _ A B => hered P A && hered P B
  | T.tLetIn _ b A t => hered P b && hered P A && hered P t
  | T.tApp f args => hered P f && forallb (hered P) args
  | T.tCase _ p c brs =>
      forallb (hered P) p.(T.pparams) && match p.(T.pinvert) with Some l => forallb (hered P) l | None => true end &&
      hered P p.(T.preturn) && hered P c && forallb (fun br => hered P br.(T.bbody)) brs
  | T.tProj _ c => hered P c
  | T.tFix mfix _ | T.tCoFix mfix _ => forallb (fun d => hered P d.(B.dtype) && hered P d.(B.dbody)) mfix
  | T.tArray _ arr d ty => forallb (hered P) arr && hered P d && hered P ty
  | _ => true
  end.

Lemma forallb_All_impl {X} (f g : X -> bool) l : All (fun x => f x = true -> g x = true) l -> forallb f l = true -> forallb g l = true.
Proof. induction 1; cbn; [auto|]. intros [H1 H2]%andb_true_iff. rewrite (p H1). cbn. auto. Qed.

Lemma hered_impl (P Q : T.term -> bool) : (forall t, P t = true -> Q t = true) -> forall t, hered P t = true -> hered Q t = true.
Proof.
  intros H. induction t using TemplateSyntaxEquality.term_forall_list_rect; cbn; intros Ht;
    apply andb_true_iff in Ht as [Hn Ht]; rewrite (H _ Hn); cbn; auto.
  all: repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
  - eapply forallb_All_impl; eassumption.
  - rewrite IHt by assumption. cbn. eapply forallb_All_impl; eassumption.
  - destruct X as (Xp & Xr & Xi). rewrite (forallb_All_impl _ _ _ Xp) by assumption. rewrite Xr, IHt by assumption.
    rewrite (forallb_All_impl _ _ _ X0) by assumption. cbn.
    destruct (T.pinvert p0) as [inds|]; cbn in *; [|reflexivity]. rewrite (forallb_All_impl _ _ _ Xi) by assumption. reflexivity.
  - eapply forallb_All_impl; [|eassumption]. eapply All_impl; [exact X|]. intros d [h1 h2] hd.
    apply andb_true_iff in hd as [hd1 hd2]. rewrite h1, h2; auto.
  - eapply forallb_All_impl; [|eassumption]. eapply All_impl; [exact X|]. intros d [h1 h2] hd.
    apply andb_true_iff in hd as [hd1 hd2]. rewrite h1, h2; auto.
  - rewrite (forallb_All_impl _ _ _ X) by assumption. rewrite IHt1, IHt2; auto.
Qed.

Lemma All_forallb {X} (f : X -> bool) l : All (fun x => f x = true) l -> forallb f l = true.
Proof. induction 1 as [|x l h _ IH]; cbn; [reflexivity|]. rewrite h. exact IH. Qed.

Lemma hered_all (P : T.term -> bool) : (forall t, P t = true) -> forall t, hered P t = true.
Proof.
  intros H. induction t using TemplateSyntaxEquality.term_forall_list_rect; cbn; rewrite H; cbn;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; auto.
  - apply All_forallb, X.
  - apply All_forallb, X.
  - destruct X as (Xp & Xr & Xi). rewrite (All_forallb _ _ Xp), Xr, (All_forallb _ _ (All_impl X0 (fun x h => h))). cbn.
    destruct (T.pinvert p0); cbn in *; [rewrite (All_forallb _ _ Xi)|]; reflexivity.
  - apply All_forallb. eapply All_impl; [exact X|]. intros d [h1 h2]. rewrite h1, h2. reflexivity.
  - apply All_forallb. eapply All_impl; [exact X|]. intros d [h1 h2]. rewrite h1, h2. reflexivity.
  - rewrite (All_forallb _ _ X). reflexivity.
Qed.

Definition tsyn_node (t : T.term) : bool :=
  match t with
  | T.tVar _ | T.tEvar _ _ | T.tCast _ _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => false
  | T.tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => tele_okb d.(B.rarg) d.(B.dtype)) mfix
  | _ => true
  end.

Definition tsyn : T.term -> bool := hered tsyn_node.

(** The position of a declaration, from the oldest. *)
Fixpoint ilev (Σ : E.global_declarations) (kn : kername) : nat :=
  match Σ with
  | [] => 0
  | (n, _) :: Σ' => if eqb n kn then S #|Σ'| else ilev Σ' kn
  end.

Lemma ilev_le Σ kn : ilev Σ kn <= #|Σ|.
Proof. induction Σ as [|[n d] Σ IH]; cbn; [lia|]. destruct (eqb n kn); lia. Qed.

Definition has_body (Σ : E.global_declarations) (c : kername) : bool :=
  match lz_lookup Σ c with Some (E.ConstantDecl cb) => is_somet cb.(E.cst_body) | _ => false end.

Definition is_declared_ind (Σ : E.global_declarations) (ind : inductive) : bool := is_somet (tred_inductive Σ ind).

(** Every transparent constant and every match on a declared inductive is
    below [n]. *)
Definition below_node (Σ : E.global_declarations) (n : nat) (t : T.term) : bool :=
  match t with
  | T.tConst c _ => if has_body Σ c then Nat.ltb (ilev Σ c) n else true
  | T.tCase ci _ _ _ => if is_declared_ind Σ ci.(ci_ind) then Nat.ltb (ilev Σ (inductive_mind ci.(ci_ind))) n else true
  | _ => true
  end.

Definition below (Σ : E.global_declarations) (n : nat) : T.term -> bool := hered (below_node Σ n).

Lemma below_mono Σ n m t : n <= m -> below Σ n t = true -> below Σ m t = true.
Proof.
  intros Hnm. apply hered_impl. intros u. destruct u; cbn; auto.
  all: intros h; repeat match goal with h : context [if ?b then _ else _] |- _ => destruct b end; auto.
  all: try (apply Nat.ltb_lt; apply Nat.ltb_lt in h; lia).
Qed.

Lemma below_top Σ0 t : below Σ0 (S #|Σ0|) t = true.
Proof.
  assert (H : forall u, hered (fun _ => true) u = true) by (apply hered_all; reflexivity).
  eapply hered_impl; [|apply H]. intros u _. destruct u; cbn; auto.
  - destruct (has_body _ _); [|reflexivity]. apply Nat.leb_le. pose proof (ilev_le Σ0 c). lia.
  - destruct (is_declared_ind _ _); [|reflexivity]. apply Nat.leb_le. pose proof (ilev_le Σ0 (inductive_mind (ci_ind ci))). lia.
Qed.

Record env_ok (Σ : E.global_declarations) : Prop := {
  eo_const : forall c cb b u, lz_lookup Σ c = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some b ->
    tsyn (subst_instance u b) = true /\ T.closedn 0 (subst_instance u b) = true /\ below Σ (ilev Σ c) (subst_instance u b) = true;
  eo_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    tsyn b = true /\ T.closedn (#|post| + (#|p.(T.pparams)| + #|case_indices p|)) b = true /\
    below Σ (ilev Σ (inductive_mind ci.(ci_ind))) b = true
}.

Definition ctx_ok (Γ : E.context) : Prop :=
  forall j d b, nth_error Γ j = Some d -> d.(B.decl_body) = Some b -> tsyn b = true.

(** ** 2. Clean leaves and fixpoints *)

Lemma ctx_leaves_forall (f : nat -> T.term -> list leaf) np (Q : leaf -> Prop) : forall ctx,
  (forall pre na b post, ctx = pre ++ (na, Some b) :: post -> Forall Q (f (#|post| + np) b)) -> Forall Q (ctx_leaves f np ctx).
Proof.
  induction ctx as [|[na ob] ctx IH]; intros H; [constructor|].
  rewrite ctx_leaves_cons. rewrite List.Forall_app. split.
  - destruct ob as [b|]; [|constructor]. apply (H [] na b ctx eq_refl).
  - apply IH. intros pre na' b post E. apply (H ((na, ob) :: pre) na' b post). rewrite E. reflexivity.
Qed.

Lemma ctx_forallb_forall (g : T.term -> bool) : forall ctx : list (aname * option T.term),
  (forall pre na b post, ctx = pre ++ (na, Some b) :: post -> g b = true) ->
  forallb (fun x => match snd x with Some b => g b | None => true end) ctx = true.
Proof.
  induction ctx as [|[na ob] ctx IH]; intros H; [reflexivity|]. cbn.
  rewrite IH; [|intros pre na' b post E; apply (H ((na, ob) :: pre) na' b post); rewrite E; reflexivity].
  destruct ob as [b|]; [rewrite (H [] na b ctx eq_refl)|]; reflexivity.
Qed.

Lemma case_view_declared Σ ci p brs ctxs : case_view Σ ci p brs = Some ctxs -> is_declared_ind Σ ci.(ci_ind) = true.
Proof.
  unfold case_view, is_declared_ind, lz_inductive. destruct (tred_inductive Σ (ci_ind ci)); [reflexivity|discriminate].
Qed.

Section Clean.
Variable Σ : E.global_declarations.
Hypothesis HE : env_ok Σ.

Ltac bsplit := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Local Ltac atomcase k := split; [repeat constructor; discriminate|destruct k; reflexivity].

Theorem syn_clean : forall k t d, tsyn t = true -> below Σ k t = true ->
  Forall (fun l => l <> Lbad) (leaves_at k Σ d t) /\ fixok_at k Σ t = true.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d Hs Hb;
    unfold tsyn, below in Hs, Hb; cbn [hered tsyn_node below_node andb] in Hs, Hb; try discriminate.
  - rewrite lv_rel. destruct (Nat.ltb n d); [split; [constructor|destruct k; reflexivity]|atomcase k].
  - rewrite lv_sort. atomcase k.
  - apply andb_true_iff in Hs as [S1 S2]. apply andb_true_iff in Hb as [B1 B2].
    destruct (IHt1 d S1 B1) as [L1 F1]. destruct (IHt2 (S d) S2 B2) as [L2 F2].
    rewrite lv_prod, fo_prod, List.Forall_app, F1, F2. auto.
  - apply andb_true_iff in Hs as [S1 S2]. apply andb_true_iff in Hb as [B1 B2].
    destruct (IHt1 d S1 B1) as [L1 F1]. destruct (IHt2 (S d) S2 B2) as [L2 F2].
    rewrite lv_lambda, fo_lambda, List.Forall_app, F1, F2. auto.
  - apply andb_true_iff in Hs as [[S1 S2]%andb_true_iff S3]. apply andb_true_iff in Hb as [[B1 B2]%andb_true_iff B3].
    destruct (IHt1 d S1 B1) as [L1 F1]. destruct (IHt2 d S2 B2) as [L2 F2]. destruct (IHt3 (S d) S3 B3) as [L3 F3].
    rewrite lv_letin, fo_letin, !List.Forall_app, F1, F2, F3. auto.
  - apply andb_true_iff in Hs as [S1 S2]. apply andb_true_iff in Hb as [B1 B2].
    destruct (IHt d S1 B1) as [L1 F1]. rewrite lv_app, fo_app, List.Forall_app, F1. cbn.
    rewrite forallb_forall in S2, B2. split; [split; [exact L1|]|].
    + apply Forall_concat_map. intros a Ha. destruct (All_In _ _ _ Ha X) as [Xa]. apply (Xa d (S2 a Ha) (B2 a Ha)).
    + apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha X) as [Xa]. apply (Xa d (S2 a Ha) (B2 a Ha)).
  - rewrite lv_const. atomcase k.
  - rewrite lv_ind. atomcase k.
  - rewrite lv_construct. atomcase k.
  - (* case *)
    change (hered tsyn_node) with tsyn in Hs. change (hered (below_node Σ k)) with (below Σ k) in Hb.
    apply andb_true_iff in Hs as [[[[Sp Si]%andb_true_iff Sr]%andb_true_iff Sc]%andb_true_iff Sb].
    apply andb_true_iff in Hb as [Bd [[[[Bp Bi]%andb_true_iff Br]%andb_true_iff Bc]%andb_true_iff Bb]%andb_true_iff].
    destruct X as (Xp & Xr & Xi).
    rewrite forallb_forall in Sp, Bp, Sb, Bb.
    destruct (Xr (#|T.pcontext p0| + d) Sr Br) as [Lr Fr]. destruct (IHt d Sc Bc) as [Lc Fc].
    assert (Hctx : forall ctxs, case_view Σ ci p0 l = Some ctxs ->
      match k with 0 => False | S k' =>
        (forall ctx, In ctx ctxs -> Forall (fun l => l <> Lbad) (ctx_leaves (leaves_at k' Σ) (#|T.pparams p0| + #|case_indices p0|) ctx)) /\
        forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at k' Σ b | None => true end) ctx) ctxs = true end).
    { intros ctxs Ecv. pose proof (case_view_declared _ _ _ _ _ Ecv) as Hd. rewrite Hd in Bd. apply Nat.ltb_lt in Bd.
      destruct k as [|k']; [lia|].
      assert (Hb' : forall ctx, In ctx ctxs -> forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
        Forall (fun l => l <> Lbad) (leaves_at k' Σ (#|post| + (#|T.pparams p0| + #|case_indices p0|)) b) /\ fixok_at k' Σ b = true).
      { intros ctx Hctx pre na b post E. destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (T1 & _ & T3).
        apply IHk; [lia|exact T1|]. apply (below_mono Σ (ilev Σ (inductive_mind (ci_ind ci))) k' b ltac:(lia) T3). }
      split.
      - intros ctx Hctx. apply ctx_leaves_forall. intros pre na b post E. apply (Hb' ctx Hctx pre na b post E).
      - apply forallb_forall. intros ctx Hctx. apply ctx_forallb_forall. intros pre na b post E. apply (Hb' ctx Hctx pre na b post E). }
    rewrite lv_case_full, fo_case. split.
    + constructor; [discriminate|]. constructor; [discriminate|]. rewrite !List.Forall_app. repeat split.
      * apply Forall_concat_map. intros a Ha. destruct (All_In _ _ _ Ha Xp) as [Xa]. apply (Xa d (Sp a Ha) (Bp a Ha)).
      * destruct (T.pinvert p0) as [inds|]; [|constructor]. cbn in Xi. rewrite forallb_forall in Si, Bi.
        apply Forall_concat_map. intros a Ha. destruct (All_In _ _ _ Ha Xi) as [Xa]. apply (Xa d (Si a Ha) (Bi a Ha)).
      * exact Lr.
      * exact Lc.
      * apply Forall_concat_map. intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Xb]. apply (Xb _ (Sb br Hbr) (Bb br Hbr)).
      * destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv; [|constructor].
        specialize (Hctx ctxs eq_refl). destruct k as [|k']; [destruct Hctx|]. apply Forall_concat_map, Hctx.
    + assert (FP : forallb (fixok_at k Σ) (T.pparams p0) = true).
      { apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha Xp) as [Xa]. apply (Xa d (Sp a Ha) (Bp a Ha)). }
      assert (FI : match T.pinvert p0 with Some l => forallb (fixok_at k Σ) l | None => true end = true).
      { destruct (T.pinvert p0) as [inds|]; [|reflexivity]. cbn in Xi. rewrite forallb_forall in Si, Bi.
        apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha Xi) as [Xa]. apply (Xa d (Si a Ha) (Bi a Ha)). }
      assert (FB : forallb (fun br => fixok_at k Σ br.(T.bbody)) l = true).
      { apply forallb_forall. intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Xb]. apply (Xb 0 (Sb br Hbr) (Bb br Hbr)). }
      assert (FX : match case_view Σ ci p0 l with
                   | Some ctxs => match k with 0 => true | S l0 =>
                       forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at l0 Σ b | None => true end) ctx) ctxs end
                   | None => true end = true).
      { destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv; [|reflexivity].
        specialize (Hctx ctxs eq_refl). destruct k as [|k']; [destruct Hctx|]. apply Hctx. }
      rewrite FP, FI, Fr, Fc, FB, FX. reflexivity.
  - destruct (IHt d Hs Hb) as [L1 F1]. rewrite lv_proj, fo_proj, F1. split; [|reflexivity].
    constructor; [discriminate|]. constructor; [discriminate|exact L1].
  - (* fix *)
    apply andb_true_iff in Hs as [[Hi Ht]%andb_true_iff Hm]. rewrite forallb_forall in Ht, Hm, Hb.
    assert (Hd : forall df, In df m -> forall d', (Forall (fun l => l <> Lbad) (leaves_at k Σ d' df.(B.dtype)) /\ fixok_at k Σ df.(B.dtype) = true) /\
       (Forall (fun l => l <> Lbad) (leaves_at k Σ d' df.(B.dbody)) /\ fixok_at k Σ df.(B.dbody) = true)).
    { intros df Hdf d'. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
      apply Hm in Hdf as Hm'. apply andb_true_iff in Hm' as [S1 S2]. apply Hb in Hdf as Hb'. apply andb_true_iff in Hb' as [B1 B2].
      split; [apply Xt|apply Xb]; assumption. }
    rewrite lv_fix, fo_fix, Hi. cbn. split.
    + apply Forall_concat_map. intros df Hdf. rewrite List.Forall_app. split; [apply (Hd df Hdf d)|apply (Hd df Hdf (#|m| + d))].
    + apply forallb_forall. intros df Hdf. rewrite (Ht df Hdf), (proj2 (proj1 (Hd df Hdf 0))), (proj2 (proj2 (Hd df Hdf 0))). reflexivity.
  - (* cofix *)
    rewrite forallb_forall in Hs, Hb.
    assert (Hd : forall df, In df m -> forall d', (Forall (fun l => l <> Lbad) (leaves_at k Σ d' df.(B.dtype)) /\ fixok_at k Σ df.(B.dtype) = true) /\
       (Forall (fun l => l <> Lbad) (leaves_at k Σ d' df.(B.dbody)) /\ fixok_at k Σ df.(B.dbody) = true)).
    { intros df Hdf d'. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
      apply Hs in Hdf as Hm'. apply andb_true_iff in Hm' as [S1 S2]. apply Hb in Hdf as Hb'. apply andb_true_iff in Hb' as [B1 B2].
      split; [apply Xt|apply Xb]; assumption. }
    rewrite lv_cofix, fo_cofix. split.
    + constructor; [discriminate|]. constructor; [discriminate|]. apply List.Forall_app. split.
      { apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (j & <- & _). discriminate. }
      apply Forall_concat_map. intros df Hdf. rewrite List.Forall_app. split; [apply (Hd df Hdf d)|apply (Hd df Hdf (#|m| + d))].
    + apply forallb_forall. intros df Hdf. rewrite (proj2 (proj1 (Hd df Hdf 0))), (proj2 (proj2 (Hd df Hdf 0))). reflexivity.
Qed.

End Clean.

(** ** 3. The atoms of the leaves *)

Lemma in_ctx_leaves (f : nat -> T.term -> list leaf) np l : forall ctx, In l (ctx_leaves f np ctx) ->
  exists pre na b post, ctx = pre ++ (na, Some b) :: post /\ In l (f (#|post| + np) b).
Proof.
  induction ctx as [|[na ob] ctx IH]; intros H; [destruct H|]. rewrite ctx_leaves_cons, in_app_iff in H.
  destruct H as [H|H].
  - destruct ob as [b|]; [|destruct H]. exists [], na, b, ctx. auto.
  - destruct (IH H) as (pre & na' & b & post & E & Hl). exists ((na, ob) :: pre), na', b, post. rewrite E. auto.
Qed.

Lemma in_concat_map {X Y} (f : X -> list Y) l y : In y (concat (map f l)) -> exists x, In x l /\ In y (f x).
Proof. intros H. apply in_concat in H as (ys & Hys & Hy). apply in_map_iff in Hys as (x & <- & Hx). eauto. Qed.

Lemma in_case_leaves Σ k d ci p c brs l : In l (leaves_at k Σ d (T.tCase ci p c brs)) ->
  l = Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) \/ l = Linst p.(T.puinst) (ninv p) \/
  (exists x, In x p.(T.pparams) /\ In l (leaves_at k Σ d x)) \/
  (exists inds x, p.(T.pinvert) = Some inds /\ In x inds /\ In l (leaves_at k Σ d x)) \/
  In l (leaves_at k Σ (#|p.(T.pcontext)| + d) p.(T.preturn)) \/ In l (leaves_at k Σ d c) \/
  (exists br, In br brs /\ In l (leaves_at k Σ (#|br.(T.bcontext)| + d) br.(T.bbody))) \/
  (exists ctxs, case_view Σ ci p brs = Some ctxs /\
     match k with 0 => l = Lbad | S k' => exists ctx, In ctx ctxs /\
       In l (ctx_leaves (leaves_at k' Σ) (#|p.(T.pparams)| + #|case_indices p|) ctx) end).
Proof.
  rewrite lv_case_full. intros [H|[H|H]]; [left; auto|right; left; auto|]. rewrite !in_app_iff in H.
  destruct H as [H|[H|[H|[H|[H|H]]]]].
  - do 2 right. left. apply in_concat_map, H.
  - do 3 right. left. destruct (T.pinvert p) as [inds|]; [|destruct H]. apply in_concat_map in H as (x & Hx & Hl). eauto.
  - do 4 right. left. exact H.
  - do 5 right. left. exact H.
  - do 6 right. left. apply (in_concat_map (fun br => leaves_at k Σ (#|br.(T.bcontext)| + d) br.(T.bbody))), H.
  - do 7 right. destruct (case_view Σ ci p brs) as [ctxs|]; [|destruct H]. exists ctxs. split; [reflexivity|].
    destruct k as [|k']; [destruct H as [<-|[]]; reflexivity|]. apply in_concat_map, H.
Qed.

Section Atoms.
Variable Σ : E.global_declarations.
Hypothesis HE : env_ok Σ.

Lemma lv_cast k d t c t2 : leaves_at k Σ d (T.tCast t c t2) = leaves_at k Σ d t.
Proof. destruct k; reflexivity. Qed.

Local Ltac bs := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Theorem leaves_const : forall k t d nb, below Σ nb t = true -> forall c u, In (Latom (AConst c u)) (leaves_at k Σ d t) ->
  has_body Σ c = true -> ilev Σ c < nb.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d nb Hb c0 u0 Hl Hc;
    unfold below in Hb; cbn [hered below_node andb] in Hb; change (hered (below_node Σ nb)) with (below Σ nb) in Hb.
  all: try solve [destruct k; cbn in Hl; repeat (destruct Hl as [Hl|Hl]; try discriminate); contradiction].
  - rewrite lv_rel in Hl. destruct (Nat.ltb n d); [destruct Hl|destruct Hl as [Hl|[]]; discriminate].
  - rewrite lv_cast in Hl. bs. eapply IHt1; eauto.
  - rewrite lv_prod, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_lambda, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_letin, !in_app_iff in Hl. bs. destruct Hl as [Hl|[Hl|Hl]]; [eapply IHt1|eapply IHt2|eapply IHt3]; eauto.
  - rewrite lv_app, in_app_iff in Hl. bs. destruct Hl as [Hl|Hl]; [eapply IHt; eauto|].
    apply in_concat_map in Hl as (a & Ha & Hl). rewrite forallb_forall in H0.
    destruct (All_In _ _ _ Ha X) as [Xa]. eapply Xa; eauto.
  - rewrite lv_const in Hl. destruct Hl as [[= -> ->]|[]]. rewrite Hc, andb_true_r in Hb. apply Nat.ltb_lt, Hb.
  - (* case *)
    bs. destruct X as (Xp & Xr & Xi).
    apply in_case_leaves in Hl as [Hl|[Hl|[Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]]]; try discriminate.
    + destruct Hl as (x & Hx & Hl). rewrite forallb_forall in H0. destruct (All_In _ _ _ Hx Xp) as [Xa]. eapply Xa; eauto.
    + destruct Hl as (inds & x & Ei & Hx & Hl). rewrite Ei in H4, Xi. cbn in Xi. rewrite forallb_forall in H4.
      destruct (All_In _ _ _ Hx Xi) as [Xa]. eapply Xa; eauto.
    + eapply Xr; eauto.
    + eapply IHt; eauto.
    + destruct Hl as (br & Hbr & Hl). rewrite forallb_forall in H1. destruct (All_In _ _ _ Hbr X0) as [Xb]. eapply Xb; eauto.
    + destruct Hl as (ctxs & Ecv & Hl). pose proof (case_view_declared _ _ _ _ _ Ecv) as Hd. rewrite Hd in H.
      apply Nat.ltb_lt in H. destruct k as [|k']; [discriminate|]. destruct Hl as (ctx & Hctx & Hl).
      apply in_ctx_leaves in Hl as (pre & na & b & post & E & Hl).
      destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & _ & Bb).
      enough (ilev Σ c0 < ilev Σ (inductive_mind (ci_ind ci))) by lia.
      eapply (IHk k' ltac:(lia)); eauto.
  - rewrite lv_proj in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate. eapply IHt; eauto.
  - rewrite lv_fix in Hl. apply in_concat_map in Hl as (df & Hdf & Hl). rewrite forallb_forall in Hb.
    apply Hb in Hdf as Hb'. bs. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
  - rewrite lv_cofix in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate.
    apply in_app_iff in Hl as [Hl|Hl]; [apply in_map_iff in Hl as (? & Hl & _); discriminate|].
    apply in_concat_map in Hl as (df & Hdf & Hl). rewrite forallb_forall in Hb.
    apply Hb in Hdf as Hb'. bs. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
Qed.

Theorem leaves_closed : forall k t d, T.closedn d t = true -> forall j, ~ In (Latom (AHyp j)) (leaves_at k Σ d t).
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d Hc j0 Hl; cbn [T.closedn] in Hc.
  all: try solve [destruct k; cbn in Hl; repeat (destruct Hl as [Hl|Hl]; try discriminate); contradiction].
  - rewrite lv_rel in Hl. apply Nat.ltb_lt in Hc. destruct (Nat.ltb_spec n d); [destruct Hl|lia].
  - rewrite lv_cast in Hl. bs. eapply IHt1; eauto.
  - rewrite lv_prod, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_lambda, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_letin, !in_app_iff in Hl. bs. destruct Hl as [Hl|[Hl|Hl]]; [eapply IHt1|eapply IHt2|eapply IHt3]; eauto.
  - rewrite lv_app, in_app_iff in Hl. bs. destruct Hl as [Hl|Hl]; [eapply IHt; eauto|].
    apply in_concat_map in Hl as (a & Ha & Hl). rewrite forallb_forall in H0.
    destruct (All_In _ _ _ Ha X) as [Xa]. eapply Xa; eauto.
  - (* case *)
    unfold test_predicate in Hc. bs. destruct X as (Xp & Xr & Xi).
    apply in_case_leaves in Hl as [Hl|[Hl|[Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]]]; try discriminate.
    + destruct Hl as (x & Hx & Hl). match goal with h : forallb (T.closedn d) (T.pparams p0) = true |- _ => rewrite forallb_forall in h; specialize (h x Hx) end.
      destruct (All_In _ _ _ Hx Xp) as [Xa]. eapply Xa; eauto.
    + destruct Hl as (inds & x & Ei & Hx & Hl). rewrite Ei in Xi. cbn in Xi.
      match goal with h : option_default _ (T.pinvert p0) true = true |- _ => rewrite Ei in h; cbn in h; rewrite forallb_forall in h; specialize (h x Hx) end.
      destruct (All_In _ _ _ Hx Xi) as [Xa]. eapply Xa; eauto.
    + eapply Xr; eauto.
    + eapply IHt; eauto.
    + destruct Hl as (br & Hbr & Hl).
      match goal with h : forallb _ l = true |- _ => rewrite forallb_forall in h; specialize (h br Hbr) end.
      destruct (All_In _ _ _ Hbr X0) as [Xb]. eapply Xb; eauto.
    + destruct Hl as (ctxs & Ecv & Hl). destruct k as [|k']; [discriminate|]. destruct Hl as (ctx & Hctx & Hl).
      apply in_ctx_leaves in Hl as (pre & na & b & post & E & Hl).
      destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & Cb & _).
      eapply (IHk k' ltac:(lia)); eauto.
  - rewrite lv_proj in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate. eapply IHt; eauto.
  - rewrite lv_fix in Hl. apply in_concat_map in Hl as (df & Hdf & Hl). rewrite forallb_forall in Hc.
    apply Hc in Hdf as Hc'. unfold test_def in Hc'. bs. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
  - rewrite lv_cofix in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate.
    apply in_app_iff in Hl as [Hl|Hl]; [apply in_map_iff in Hl as (? & Hl & _); discriminate|].
    apply in_concat_map in Hl as (df & Hdf & Hl). rewrite forallb_forall in Hc.
    apply Hc in Hdf as Hc'. unfold test_def in Hc'. bs. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
Qed.

Theorem leaves_lift : forall k t d n j, In (Latom (AHyp j)) (leaves_at k Σ d (T.lift n d t)) -> n <= j.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d nl j0 Hl; cbn [T.lift] in Hl.
  all: try solve [destruct k; cbn in Hl; repeat (destruct Hl as [Hl|Hl]; try discriminate); contradiction].
  - rewrite lv_rel in Hl. destruct (Nat.leb_spec d n) as [E|E].
    + destruct (Nat.ltb_spec (nl + n) d); [destruct Hl|]. destruct Hl as [[= <-]|[]]. lia.
    + destruct (Nat.ltb_spec n d); [destruct Hl|lia].
  - rewrite lv_cast in Hl. eapply IHt1; eauto.
  - rewrite lv_prod, in_app_iff in Hl. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_lambda, in_app_iff in Hl. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_letin, !in_app_iff in Hl. destruct Hl as [Hl|[Hl|Hl]]; [eapply IHt1|eapply IHt2|eapply IHt3]; eauto.
  - rewrite lv_app, in_app_iff in Hl. destruct Hl as [Hl|Hl]; [eapply IHt; eauto|].
    apply in_concat_map in Hl as (a & Ha & Hl). apply in_map_iff in Ha as (a' & <- & Ha).
    destruct (All_In _ _ _ Ha X) as [Xa]. eapply Xa; eauto.
  - (* case *)
    destruct X as (Xp & Xr & Xi).
    apply in_case_leaves in Hl as [Hl|[Hl|[Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]]]; try discriminate; cbn in Hl.
    + destruct Hl as (x & Hx & Hl). apply in_map_iff in Hx as (x' & <- & Hx).
      destruct (All_In _ _ _ Hx Xp) as [Xa]. eapply Xa; eauto.
    + destruct Hl as (inds & x & Ei & Hx & Hl). destruct (T.pinvert p0) as [inds0|] eqn:E0; cbn in Ei; [|discriminate].
      injection Ei as <-. apply in_map_iff in Hx as (x' & <- & Hx). cbn in Xi.
      destruct (All_In _ _ _ Hx Xi) as [Xa]. eapply Xa; eauto.
    + eapply Xr; eauto.
    + eapply IHt; eauto.
    + destruct Hl as (br & Hbr & Hl). apply in_map_iff in Hbr as (br' & <- & Hbr).
      cbn in Hl. destruct (All_In _ _ _ Hbr X0) as [Xb]. eapply Xb; eauto.
    + destruct Hl as (ctxs & Ecv & Hl). destruct k as [|k']; [discriminate|]. destruct Hl as (ctx & Hctx & Hl).
      apply in_ctx_leaves in Hl as (pre & na & b & post & E & Hl).
      destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & Cb & _).
      exfalso. eapply (leaves_closed k'); eauto.
  - rewrite lv_proj in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate. eapply IHt; eauto.
  - rewrite lv_fix in Hl. apply in_concat_map in Hl as (df & Hdf & Hl). apply in_map_iff in Hdf as (df' & <- & Hdf).
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. rewrite length_map in Hl. cbn in Hl.
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
  - rewrite lv_cofix in Hl. destruct Hl as [Hl|[Hl|Hl]]; try discriminate.
    apply in_app_iff in Hl as [Hl|Hl]; [apply in_map_iff in Hl as (? & Hl & _); discriminate|].
    apply in_concat_map in Hl as (df & Hdf & Hl). apply in_map_iff in Hdf as (df' & <- & Hdf).
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. rewrite length_map in Hl. cbn in Hl.
    apply in_app_iff in Hl as [Hl|Hl]; [eapply Xt|eapply Xb]; eauto.
Qed.

End Atoms.

(** ** 4. Lifting keeps [tsyn] *)

Lemma tele_lift k n j t : tred_telescope_binder k (T.lift n j t) = tred_telescope_binder k t.
Proof.
  revert k j. induction t; intros k j; cbn; try reflexivity.
  - destruct k; [reflexivity|]. apply IHt2.
  - apply IHt3.
Qed.

Lemma tsyn_lift : forall t n j, tsyn t = true -> tsyn (T.lift n j t) = true.
Proof.
  intros t. induction t using TemplateSyntaxEquality.term_forall_list_rect; intros nl j Hs;
    unfold tsyn in Hs |- *; cbn [hered tsyn_node T.lift andb] in Hs |- *; try discriminate; auto.
  all: change (hered tsyn_node) with tsyn in Hs |- *.
  all: repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
  all: rewrite ?andb_true_iff; repeat split; auto.
  - rewrite forallb_forall in *. intros a Ha. apply in_map_iff in Ha as (a' & <- & Ha).
    destruct (All_In _ _ _ Ha X) as [Xa]. auto.
  - destruct X as (Xp & Xr & Xi). cbn. rewrite forallb_forall in *. intros a Ha. apply in_map_iff in Ha as (a' & <- & Ha).
    destruct (All_In _ _ _ Ha Xp) as [Xa]. auto.
  - destruct X as (Xp & Xr & Xi). cbn. destruct (T.pinvert p0) as [inds|]; cbn in *; [|reflexivity].
    rewrite forallb_forall in *. intros a Ha. apply in_map_iff in Ha as (a' & <- & Ha).
    destruct (All_In _ _ _ Ha Xi) as [Xa]. auto.
  - destruct X as (Xp & Xr & Xi). cbn. auto.
  - rewrite forallb_forall in *. intros br Hbr. apply in_map_iff in Hbr as (br' & <- & Hbr). cbn.
    destruct (All_In _ _ _ Hbr X0) as [Xb]. auto.
  - rewrite length_map. assumption.
  - rewrite forallb_forall in *. intros df Hdf. apply in_map_iff in Hdf as (df' & <- & Hdf). cbn.
    unfold tele_okb. rewrite tele_lift. apply H1, Hdf.
  - rewrite forallb_forall in *. intros df Hdf. apply in_map_iff in Hdf as (df' & <- & Hdf). cbn.
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. specialize (H0 df' Hdf). apply andb_true_iff in H0 as [H2 H3].
    rewrite Xt, Xb; auto.
  - rewrite forallb_forall in *. intros df Hdf. apply in_map_iff in Hdf as (df' & <- & Hdf). cbn.
    destruct (All_In _ _ _ Hdf X) as [[Xt Xb]]. specialize (Hs df' Hdf). apply andb_true_iff in Hs as [H1 H2].
    rewrite Xt, Xb; auto.
Qed.

(** ** 5. The rank and the reachable atoms *)

Lemma leaf_atoms_inv a ls : In a (leaf_atoms ls) -> In (Latom a) ls.
Proof.
  unfold leaf_atoms. intros H. apply in_flat_map in H as (l & Hl & Ha). destruct l; cbn in Ha; try contradiction.
  destruct Ha as [<-|[]]. exact Hl.
Qed.

Section Final.
Variables (Σ : E.global_declarations) (Γ : E.context).
Hypothesis HE : env_ok Σ.
(** Hypothesis bodies, lifted to the goal's context, are [tsyn]. *)
Hypothesis HG : forall j d b, nth_error Γ j = Some d -> d.(B.decl_body) = Some b -> tsyn (T.lift (S j) 0 b) = true.
Local Abbreviation lvl := (front_level Σ).
Local Abbreviation kids a := (kids_of Σ lvl (atom_body Σ Γ a)).

Definition front_rank (a : latom) : nat :=
  match a with
  | AConst c _ => if has_body Σ c then S (ilev Σ c) else 0
  | AHyp j => match nth_error Γ j with
              | Some d => match d.(B.decl_body) with Some _ => S (#|Σ| + (#|Γ| - j)) | None => 0 end
              | None => 0 end
  | _ => 0
  end.

Lemma front_rank_le a : front_rank a <= S (#|Σ| + #|Γ|).
Proof.
  destruct a as [j|s|c u|i u|m i|]; cbn; try lia.
  - destruct (nth_error Γ j) as [d|]; [destruct (B.decl_body d)|]; lia.
  - destruct (has_body Σ c); [pose proof (ilev_le Σ c)|]; lia.
Qed.

Lemma front_rank_kids a c : In c (kids a) -> front_rank c < front_rank a.
Proof.
  unfold kids_of. destruct (atom_body Σ Γ a) as [v|] eqn:Ev; [|intros []]. intros Hc. apply leaf_atoms_inv in Hc.
  destruct a as [j|s|c0 u|i u|meta idx|]; cbn in Ev; try discriminate.
  - destruct (nth_error Γ j) as [d|] eqn:Ej; [|discriminate]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn in Ev; [|discriminate].
    injection Ev as <-. cbn. rewrite Ej, Eb. assert (Hj : j < #|Γ|) by (apply nth_error_Some; congruence).
    destruct c as [j'|s|c' u'|i u'|meta idx|]; cbn; try lia.
    + pose proof (leaves_lift Σ HE lvl b 0 (S j) j' Hc) as Hle.
      destruct (nth_error Γ j') as [d'|]; [destruct (B.decl_body d')|]; try lia.
    + destruct (has_body Σ c'); [pose proof (ilev_le Σ c')|]; lia.
  - unfold lz_lookup in Ev. destruct (tred_lookup Σ c0) as [[cb|]|] eqn:El; cbn in Ev; try discriminate.
    destruct (E.cst_body cb) as [b|] eqn:Eb; cbn in Ev; [|discriminate]. injection Ev as <-.
    destruct (eo_const _ HE c0 cb b u El Eb) as (_ & Hcl & Hbl).
    assert (Hhb : has_body Σ c0 = true) by (unfold has_body, lz_lookup; rewrite El, Eb; reflexivity).
    cbn. rewrite Hhb.
    destruct c as [j'|s|c' u'|i u'|meta idx|]; cbn; try lia.
    + exfalso. exact (leaves_closed Σ HE lvl _ 0 Hcl j' Hc).
    + destruct (has_body Σ c') eqn:Hc'; [|lia]. pose proof (leaves_const Σ HE lvl _ 0 _ Hbl c' u' Hc Hc'). lia.
Qed.

Fixpoint reach (n : nat) (L : list latom) : list latom :=
  match n with 0 => L | S n => L ++ reach n (concat (map (fun a => kids a) L)) end.

Lemma reach_incl n L a : In a L -> In a (reach n L).
Proof. destruct n; cbn; [auto|]. intros H. apply in_app_iff. left. exact H. Qed.

Lemma reach_closed n : forall L, (forall a, In a L -> front_rank a < n) ->
  forall a c, In a (reach n L) -> In c (kids a) -> In c (reach n L).
Proof.
  induction n as [|n IH]; intros L HL a c Ha Hc; cbn in Ha |- *.
  - specialize (HL a Ha). lia.
  - apply in_app_iff. right. apply in_app_iff in Ha as [Ha|Ha].
    + apply reach_incl. apply in_concat. exists (kids a). split; [apply in_map_iff; eauto|exact Hc].
    + refine (IH _ _ a c Ha Hc). intros x Hx. apply (in_concat_map (fun a => kids a)) in Hx as (y & Hy & Hx).
      pose proof (front_rank_kids y x Hx). specialize (HL y Hy). lia.
Qed.

Definition front_reach (t : T.term) : list latom := reach (S (S (#|Σ| + #|Γ|))) (rootkids Σ lvl t).

(** The size condition: the search over the reachable atoms fits the
    front end's step bound at fuel [p] ([p + 1] chunks of
    [closure_bound] steps, WP-V7). *)
Definition front_small (p : nat) (t : T.term) : Prop :=
  closure_cost Σ Γ lvl t (front_reach t) <= Pos.to_nat closure_bound * S p.

Lemma body_tsyn a v : atom_body Σ Γ a = Some v -> tsyn v = true.
Proof.
  destruct a as [j|s|c0 u|i u|meta idx|]; cbn; try discriminate.
  - destruct (nth_error Γ j) as [d|] eqn:Ej; [|discriminate]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn; [|discriminate].
    intros [= <-]. apply (HG j d b Ej Eb).
  - unfold lz_lookup. destruct (tred_lookup Σ c0) as [[cb|]|] eqn:El; cbn; try discriminate.
    destruct (E.cst_body cb) as [b|] eqn:Eb; cbn; [|discriminate]. intros [= <-]. apply (eo_const _ HE c0 cb b u El Eb).
Qed.

Theorem front_input_syn t : tsyn t = true -> front_input Σ Γ t (front_reach t) front_rank.
Proof.
  intros Ht. split.
  - intros c Hc. apply reach_incl, Hc.
  - intros a c Ha Hc. refine (reach_closed _ _ _ a c Ha Hc). intros x _. pose proof (front_rank_le x). lia.
  - intros a c _ Hc. apply front_rank_kids, Hc.
  - intros l Hl. destruct (syn_clean Σ HE lvl t 0 Ht (below_top Σ t)) as [H _]. rewrite Forall_forall in H. apply H, Hl.
  - apply (syn_clean Σ HE lvl t 0 Ht (below_top Σ t)).
  - intros a v l _ Hv Hl. destruct (syn_clean Σ HE lvl v 0 (body_tsyn a v Hv) (below_top Σ v)) as [H _].
    rewrite Forall_forall in H. apply H, Hl.
  - intros a v _ Hv. apply (syn_clean Σ HE lvl v 0 (body_tsyn a v Hv) (below_top Σ v)).
Qed.

(** The front end answers [Some], with its interface. *)
Theorem lazy_front_total_syn p t : tsyn t = true -> front_small p t ->
  exists P, lazy_front p Σ Γ t = Some P /\ front_facts Σ Γ t P.
Proof. intros Ht Hs. eapply lazy_front_some; [apply front_input_syn, Ht|exact Hs]. Qed.

End Final.
