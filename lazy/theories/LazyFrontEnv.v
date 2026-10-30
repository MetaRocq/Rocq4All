(* Distributed under the terms of the MIT license. *)
(** * LazyFrontEnv.v — the front end answers on good input (WP-D2, part 3; E1)

    The front end's sweep declines only an untyped leaf or a reference it
    has passed.  Here neither happens, from conditions on the inputs
    themselves, each true of a typed goal in a well-formed environment:

    - the goal and every hypothesis body of [Γ] are [tsyn]: no [tVar],
      [tEvar], cast, primitive, array; every fixpoint index in range and
      every recursive binder on the type's syntactic telescope;
    - the environment is [env_ok]: a transparent constant's body (at any
      instance) is [tsyn], closed, and [below] the constant's position
      (it mentions only OLDER transparent constants and matches only on
      older inductives), and the let bodies of a branch context the front
      end builds ([case_view]) are [tsyn], closed in their context, and
      below the inductive's position; every declared term (types and
      bodies) mentions only older declarations, a block's terms its own
      block too ([refs], WP-FFix).

    Positions: [ilev Σ kn] is the declaration's position counted from the
    oldest ([1] for the oldest, [#|Σ|] for the newest, [0] if undeclared).
    The rank ([front_rank]) decreases along the children of an atom with a
    δ body and does not increase along an inductive's (its block's
    inductives, [sibs]).  E1 (section 6): the walk's key ([wkey]) orders
    the walk; a child of a δ body has a smaller key, so it is never
    behind the walk ([TOK], [lazy_front_some_syn]); the [wf Σ] facts are
    [LazyFrontWf]'s ([env_raw]). *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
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
  | T.tVar _ | T.tEvar _ _ | T.tCast _ _ _ => false
  | T.tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => tele_okb d.(B.rarg) d.(B.dtype)) mfix
  | _ => true
  end.

Definition tsyn : T.term -> bool := hered tsyn_node.

(** The input the front end answers on: [tsyn] without cofixpoints (their
    leaf is [Lbad]: the value engines decline them, W-PLAN §14). *)
Definition csyn_node (t : T.term) : bool :=
  match t with
  | T.tCoFix _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => false
  | _ => tsyn_node t
  end.

Definition csyn : T.term -> bool := hered csyn_node.

Lemma csyn_tsyn t : csyn t = true -> tsyn t = true.
Proof. apply hered_impl. intros u. destruct u; cbn; try discriminate; auto. Qed.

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

(** Every global reference is older than a position (WP-FFix): a constant
    below [nc], an inductive (by its block: [tInd], [tConstruct],
    [tCase], [tProj]) below [ni].  A constant's terms are [refs] at its
    own position for both; an inductive block's at [ilev] of the block for
    the constants and one more for the inductives (a block mentions
    itself).  The search's rank ([front_rank]) decreases along these
    references. *)
Definition refs_node (Σ : E.global_declarations) (nc ni : nat) (t : T.term) : bool :=
  match t with
  | T.tConst c _ => Nat.ltb (ilev Σ c) nc
  | T.tInd i _ | T.tConstruct i _ _ => Nat.ltb (ilev Σ (inductive_mind i)) ni
  | T.tCase ci _ _ _ => Nat.ltb (ilev Σ (inductive_mind ci.(ci_ind))) ni
  | T.tProj p _ => Nat.ltb (ilev Σ (inductive_mind p.(proj_ind))) ni
  | _ => true
  end.

Definition refs (Σ : E.global_declarations) (nc ni : nat) : T.term -> bool := hered (refs_node Σ nc ni).

Lemma refs_mono Σ nc ni nc' ni' t : nc <= nc' -> ni <= ni' -> refs Σ nc ni t = true -> refs Σ nc' ni' t = true.
Proof.
  intros H1 H2. apply hered_impl. intros u. destruct u; cbn; auto.
  all: intros h; apply Nat.ltb_lt; apply Nat.ltb_lt in h; lia.
Qed.

Record env_ok (Σ : E.global_declarations) : Prop := {
  eo_const : forall c cb b u, lz_lookup Σ c = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some b ->
    tsyn (subst_instance u b) = true /\ T.closedn 0 (subst_instance u b) = true /\ below Σ (ilev Σ c) (subst_instance u b) = true;
  eo_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    tsyn b = true /\ T.closedn (#|post| + (#|p.(T.pparams)| + #|case_indices p|)) b = true /\
    below Σ (ilev Σ (inductive_mind ci.(ci_ind))) b = true;
  (** the references of the declared terms (WP-FFix) *)
  eo_crefs : forall c cb u, lz_lookup Σ c = Some (E.ConstantDecl cb) ->
    refs Σ (ilev Σ c) (ilev Σ c) (subst_instance u cb.(E.cst_type)) = true /\
    forall b, cb.(E.cst_body) = Some b -> refs Σ (ilev Σ c) (ilev Σ c) (subst_instance u b) = true;
  eo_irefs : forall i md id u, lz_inductive Σ i = Some (md, id) -> forall d t, In (d, t) (ind_dterms md id) ->
    refs Σ (ilev Σ (inductive_mind i)) (S (ilev Σ (inductive_mind i))) (subst_instance u t) = true;
  eo_vrefs : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    refs Σ (ilev Σ (inductive_mind ci.(ci_ind))) (S (ilev Σ (inductive_mind ci.(ci_ind)))) b = true
}.

(** The declarations the front end may reach are [csyn] (no cofixpoint):
    the hypothesis of the front end's totality only. *)
Record env_csyn (Σ : E.global_declarations) : Prop := {
  ec_const : forall c cb b u, lz_lookup Σ c = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some b ->
    csyn (subst_instance u b) = true;
  ec_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post -> csyn b = true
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

Theorem syn_fixok : forall k t, tsyn t = true -> below Σ k t = true -> fixok_at k Σ t = true.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros Hs Hb;
    unfold tsyn, below in Hs, Hb; cbn [hered tsyn_node below_node andb] in Hs, Hb; try discriminate;
    try (destruct k; reflexivity).
  - bsplit. rewrite fo_prod, IHt1, IHt2 by assumption. reflexivity.
  - bsplit. rewrite fo_lambda, IHt1, IHt2 by assumption. reflexivity.
  - bsplit. rewrite fo_letin, IHt1, IHt2, IHt3 by assumption. reflexivity.
  - bsplit. rewrite fo_app, IHt by assumption. cbn.
    apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha X) as [Xa]. apply Xa; eapply forallb_forall; eassumption.
  - (* case *)
    change (hered tsyn_node) with tsyn in Hs. change (hered (below_node Σ k)) with (below Σ k) in Hb.
    apply andb_true_iff in Hs as [[[[Sp Si]%andb_true_iff Sr]%andb_true_iff Sc]%andb_true_iff Sb].
    apply andb_true_iff in Hb as [Bd [[[[Bp Bi]%andb_true_iff Br]%andb_true_iff Bc]%andb_true_iff Bb]%andb_true_iff].
    destruct X as (Xp & Xr & Xi).
    rewrite forallb_forall in Sp, Bp, Sb, Bb.
    assert (FP : forallb (fixok_at k Σ) (T.pparams p0) = true).
    { apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha Xp) as [Xa]. auto. }
    assert (FI : match T.pinvert p0 with Some l => forallb (fixok_at k Σ) l | None => true end = true).
    { destruct (T.pinvert p0) as [inds|]; [|reflexivity]. cbn in Xi. rewrite forallb_forall in Si, Bi.
      apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha Xi) as [Xa]. auto. }
    assert (FB : forallb (fun br => fixok_at k Σ br.(T.bbody)) l = true).
    { apply forallb_forall. intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Xb]. auto. }
    assert (FX : match case_view Σ ci p0 l with
                 | Some ctxs => match k with 0 => true | S l0 =>
                     forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at l0 Σ b | None => true end) ctx) ctxs end
                 | None => true end = true).
    { destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv; [|reflexivity].
      pose proof (case_view_declared _ _ _ _ _ Ecv) as Hd. rewrite Hd in Bd. apply Nat.ltb_lt in Bd.
      destruct k as [|k']; [lia|].
      apply forallb_forall. intros ctx Hctx. apply ctx_forallb_forall. intros pre na b post E.
      destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (T1 & _ & T3).
      apply IHk; [lia|exact T1|]. apply (below_mono Σ (ilev Σ (inductive_mind (ci_ind ci))) k' b ltac:(lia) T3). }
    rewrite fo_case, FP, FI, Xr, IHt, FB, FX by assumption. reflexivity.
  - rewrite fo_proj. auto.
  - (* fix *)
    apply andb_true_iff in Hs as [[Hi Ht]%andb_true_iff Hm]. rewrite forallb_forall in Ht, Hm, Hb.
    rewrite fo_fix, Hi. cbn. apply forallb_forall. intros df Hdf. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
    apply Hm in Hdf as Hm'. apply andb_true_iff in Hm' as [S1 S2]. apply Hb in Hdf as Hb'. apply andb_true_iff in Hb' as [B1 B2].
    rewrite (Ht df Hdf), Xt, Xb by assumption. reflexivity.
Qed.

Theorem syn_clean : env_csyn Σ -> forall k t d, csyn t = true -> below Σ k t = true ->
  Forall (fun l => l <> Lbad) (leaves_at k Σ d t) /\ fixok_at k Σ t = true.
Proof.
  intros HC k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d Hs Hb;
    unfold csyn, below in Hs, Hb; cbn [hered csyn_node tsyn_node below_node andb] in Hs, Hb; try discriminate.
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
    change (hered csyn_node) with csyn in Hs. change (hered (below_node Σ k)) with (below Σ k) in Hb.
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
      { intros ctx Hctx pre na b post E. destruct (eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & _ & T3). pose proof (ec_view _ HC _ _ _ _ Ecv ctx Hctx pre na b post E) as T1.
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
Qed.

(** The references of a leaf (WP-FFix). *)
Definition lref (nc ni : nat) (l : leaf) : Prop :=
  match l with
  | Latom (AConst c _) => ilev Σ c < nc
  | Latom (AInd i _) | Lctor i _ _ | Lind i _ => ilev Σ (inductive_mind i) < ni
  | Lproj p => ilev Σ (inductive_mind p.(proj_ind)) < ni
  | _ => True
  end.

Lemma lref_mono nc ni nc' ni' l : nc <= nc' -> ni <= ni' -> lref nc ni l -> lref nc' ni' l.
Proof. destruct l as [[]| | | | |]; cbn; auto; lia. Qed.

Theorem leaves_refs : forall k t d nc ni, ni <= S nc -> refs Σ nc ni t = true ->
  forall l, In l (leaves_at k Σ d t) -> lref nc ni l.
Proof.
  intros k. induction k as [k IHk] using lt_wf_ind. intros t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d nc ni Hni Hb l0 Hl;
    unfold refs in Hb; cbn [hered refs_node andb] in Hb; change (hered (refs_node Σ nc ni)) with (refs Σ nc ni) in Hb.
  all: try solve [destruct k; cbn in Hl; repeat (destruct Hl as [Hl|Hl]; [subst; cbn; auto|]); contradiction].
  - rewrite lv_rel in Hl. destruct (Nat.ltb n d); [destruct Hl|destruct Hl as [<-|[]]; cbn; auto].
  - rewrite lv_cast in Hl. bs. eapply IHt1; eauto.
  - rewrite lv_prod, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_lambda, in_app_iff in Hl. bs. destruct Hl; [eapply IHt1|eapply IHt2]; eauto.
  - rewrite lv_letin, !in_app_iff in Hl. bs. destruct Hl as [Hl|[Hl|Hl]]; [eapply IHt1|eapply IHt2|eapply IHt3]; eauto.
  - rewrite lv_app, in_app_iff in Hl. bs. destruct Hl as [Hl|Hl]; [eapply IHt; eauto|].
    apply in_concat_map in Hl as (a & Ha & Hl). rewrite forallb_forall in H0.
    destruct (All_In _ _ _ Ha X) as [Xa]. eapply Xa; eauto.
  - rewrite lv_const in Hl. destruct Hl as [<-|[]]. cbn. rewrite andb_true_r in Hb. apply Nat.ltb_lt, Hb.
  - rewrite lv_ind in Hl. destruct Hl as [<-|[]]. cbn. rewrite andb_true_r in Hb. apply Nat.ltb_lt, Hb.
  - rewrite lv_construct in Hl. rewrite andb_true_r in Hb. apply Nat.ltb_lt in Hb.
    destruct Hl as [<-|[<-|[]]]; cbn; exact Hb.
  - (* case *)
    bs. destruct X as (Xp & Xr & Xi). apply Nat.ltb_lt in H.
    apply in_case_leaves in Hl as [Hl|[Hl|[Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]]].
    + subst. cbn. exact H.
    + subst. cbn. exact I.
    + destruct Hl as (x & Hx & Hl). rewrite forallb_forall in H0. destruct (All_In _ _ _ Hx Xp) as [Xa]. eapply Xa; eauto.
    + destruct Hl as (inds & x & Ei & Hx & Hl). rewrite Ei in H4, Xi. cbn in Xi. rewrite forallb_forall in H4.
      destruct (All_In _ _ _ Hx Xi) as [Xa]. eapply Xa; eauto.
    + eapply Xr; eauto.
    + eapply IHt; eauto.
    + destruct Hl as (br & Hbr & Hl). rewrite forallb_forall in H1. destruct (All_In _ _ _ Hbr X0) as [Xb]. eapply Xb; eauto.
    + destruct Hl as (ctxs & Ecv & Hl). destruct k as [|k']; [subst; cbn; exact I|]. destruct Hl as (ctx & Hctx & Hl).
      apply in_ctx_leaves in Hl as (pre & na & b & post & E & Hl).
      pose proof (eo_vrefs _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as Bb.
      set (m := ilev Σ (inductive_mind (ci_ind ci))) in *.
      refine (lref_mono m (S m) _ _ _ _ _ (IHk k' ltac:(lia) b _ m (S m) (le_n _) Bb _ Hl)); lia.
  - rewrite lv_proj in Hl. bs. apply Nat.ltb_lt in H.
    destruct Hl as [<-|[<-|Hl]]; [cbn; exact H|cbn; exact H|]. eapply IHt; eauto.
  - rewrite lv_fix in Hl. apply in_concat_map in Hl as (df & Hdf & Hl). rewrite forallb_forall in Hb.
    apply Hb in Hdf as Hb'. bs. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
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
  - rewrite forallb_forall in *. intros a Ha. apply in_map_iff in Ha as (a' & <- & Ha).
    destruct (All_In _ _ _ Ha X) as [Xa]. auto.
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
(** No reachable cofixpoint (W-PLAN §14): declared bodies and hypothesis
    bodies, lifted to the goal's context, are [csyn]. *)
Hypothesis HC : env_csyn Σ.
Hypothesis HG : forall j d b, nth_error Γ j = Some d -> d.(B.decl_body) = Some b -> csyn (T.lift (S j) 0 b) = true.
Local Abbreviation lvl := (front_level Σ).
Local Abbreviation kids a := (akids Σ Γ lvl a).

(** The rank of the search: a constant's or an inductive's position, a
    let-bound hypothesis above every declaration.  It does not increase
    along the children, and decreases below an atom with a δ body; an
    inductive's children of equal rank are its block's inductives
    ([sibs], [front_rank_kids]). *)
Definition front_rank (a : latom) : nat :=
  match a with
  | AConst c _ => S (ilev Σ c)
  | AInd i _ => S (ilev Σ (inductive_mind i))
  | AHyp j => match nth_error Γ j with
              | Some d => match d.(B.decl_body) with Some _ => S (#|Σ| + (#|Γ| - j)) | None => 0 end
              | None => 0 end
  | _ => 0
  end.

Lemma front_rank_le a : front_rank a <= S (#|Σ| + #|Γ|).
Proof.
  destruct a as [j|s|c u|i u]; cbn; try lia.
  - destruct (nth_error Γ j) as [d|]; [destruct (B.decl_body d)|]; lia.
  - pose proof (ilev_le Σ c). lia.
  - pose proof (ilev_le Σ (inductive_mind i)). lia.
Qed.

Lemma front_rank_glob a : (forall j, a <> AHyp j) -> front_rank a <= S #|Σ|.
Proof.
  intros H. destruct a as [j|s|c u|i u]; cbn; try lia.
  - exfalso. exact (H j eq_refl).
  - pose proof (ilev_le Σ c). lia.
  - pose proof (ilev_le Σ (inductive_mind i)). lia.
Qed.

(** An inductive's block, at its instance. *)
Definition sibs (a : latom) : list latom :=
  match a with
  | AInd i u => match lz_inductive Σ i with Some (md, _) => sib_atoms md i u | None => [] end
  | _ => []
  end.

Lemma sibs_ind a c : In c (sibs a) ->
  exists i u md id k, a = AInd i u /\ lz_inductive Σ i = Some (md, id) /\ k < #|md.(E.ind_bodies)| /\
    c = AInd (mkInd i.(inductive_mind) k) u.
Proof.
  destruct a as [| | |i u]; cbn; try contradiction.
  destruct (lz_inductive Σ i) as [[md id]|] eqn:E; [|contradiction]. unfold sib_atoms.
  intros (k & <- & Hk)%in_map_iff. apply in_seq in Hk. exists i, u, md, id, k. repeat split; auto. lia.
Qed.

Lemma lz_inductive_sib i md id k : lz_inductive Σ i = Some (md, id) -> k < #|md.(E.ind_bodies)| ->
  exists id', lz_inductive Σ (mkInd i.(inductive_mind) k) = Some (md, id').
Proof.
  unfold lz_inductive, TemplateRed.tred_inductive. cbn [inductive_mind inductive_ind].
  destruct (TemplateRed.tred_lookup Σ (inductive_mind i)) as [[|md0]|]; try discriminate.
  intros E Hk. destruct (nth_error (E.ind_bodies md0) (inductive_ind i)); cbn in E; [|discriminate].
  injection E as <- _. destruct (nth_error (E.ind_bodies md0) k) as [id'|] eqn:Ek; [eexists; reflexivity|].
  apply nth_error_None in Ek. lia.
Qed.

Lemma sibs_sibs a c : In c (sibs a) -> sibs c = sibs a /\ front_rank c = front_rank a.
Proof.
  intros H. destruct (sibs_ind a c H) as (i & u & md & id & k & -> & E & Hk & ->).
  destruct (lz_inductive_sib i md id k E Hk) as [id' E']. cbn. rewrite E, E'. split; [|reflexivity].
  reflexivity.
Qed.

Lemma ilev_pos x d : lz_lookup Σ x = Some d -> 0 < ilev Σ x.
Proof.
  unfold lz_lookup. clear. induction Σ as [|[n d0] Σ' IH]; cbn; [discriminate|].
  destruct (eqb n x); [lia|exact IH].
Qed.

Lemma ilev_inj x y : 0 < ilev Σ x -> ilev Σ x = ilev Σ y -> x = y.
Proof.
  clear. induction Σ as [|[n d0] Σ' IH]; cbn; [lia|].
  destruct (eqb_spec n x) as [<-|_], (eqb_spec n y) as [<-|_]; auto.
  - intros _ E. pose proof (ilev_le Σ' y). lia.
  - intros _ E. pose proof (ilev_le Σ' x). lia.
Qed.

Definition leaf_ind (l : leaf) : option inductive :=
  match l with Lctor i _ _ | Lind i _ => Some i | Lproj p => Some p.(proj_ind) | _ => None end.

Lemma in_leaf_inds c : forall ls, In c (leaf_inds ls) -> exists i u l, c = AInd i u /\ In l ls /\ leaf_ind l = Some i.
Proof.
  intros ls. induction ls as [ls IH] using (induction_ltof1 _ (@length _)). unfold ltof in IH.
  destruct ls as [|l ls]; [intros []|].
  assert (IH1 : In c (leaf_inds ls) -> exists i u l', c = AInd i u /\ In l' (l :: ls) /\ leaf_ind l' = Some i).
  { intros H. destruct (IH ls ltac:(cbn; lia) H) as (i & u & l' & E & Hl & Hi). exists i, u, l'. split; [exact E|split; [right; exact Hl|exact Hi]]. }
  destruct l as [a|i k u|i b|u o|p|]; cbn; try exact IH1.
  - intros [<-|H]; [exists i, u, (Lctor i k u); split; [reflexivity|split; [left; reflexivity|reflexivity]]|exact (IH1 H)].
  - destruct ls as [|[a|i' k u|i' b'|u o|p|] ls]; try exact IH1.
    intros [<-|H]; [exists i, u, (Lind i b); split; [reflexivity|split; [left; reflexivity|reflexivity]]|].
    destruct (IH ls ltac:(cbn; lia) H) as (i0 & u0 & l' & E & Hl & Hi). exists i0, u0, l'. split; [exact E|]. split; [right; right; exact Hl|exact Hi].
  - intros [<-|H]; [exists (proj_ind p), [], (Lproj p); split; [reflexivity|split; [left; reflexivity|reflexivity]]|exact (IH1 H)].
Qed.

Lemma in_leaf_kids c ls : In c (leaf_kids ls) ->
  In (Latom c) ls \/ exists i u l, c = AInd i u /\ In l ls /\ leaf_ind l = Some i.
Proof.
  unfold leaf_kids. rewrite in_app_iff. intros [H|H]; [left; apply leaf_atoms_inv, H|right; apply in_leaf_inds, H].
Qed.

(** What the leaves' references give a child: a constant older than [nc],
    an inductive than [ni]. *)
Definition kref (nc ni : nat) (c : latom) : Prop :=
  match c with
  | AConst c _ => ilev Σ c < nc
  | AInd i _ => ilev Σ (inductive_mind i) < ni
  | AHyp _ => False
  | _ => True
  end.

Lemma kids_kref nc ni ls : (forall l, In l ls -> lref Σ nc ni l) -> (forall j, ~ In (Latom (AHyp j)) ls) ->
  forall c, In c (leaf_kids ls) -> kref nc ni c.
Proof.
  intros HL HH c Hc. apply in_leaf_kids in Hc as [Hc|(i & u & l & -> & Hl & Hi)].
  - specialize (HL _ Hc). destruct c as [j|s|c u|i u]; cbn in HL |- *; auto. exact (HH j Hc).
  - specialize (HL _ Hl). destruct l; cbn in Hi; try discriminate; injection Hi as <-; exact HL.
Qed.

Lemma type_leaves_lref a l : In l (atom_type_leaves (leaves_at lvl Σ) Σ a) ->
  match a with
  | AConst c _ => lref Σ (ilev Σ c) (ilev Σ c) l
  | AInd i _ => lref Σ (ilev Σ (inductive_mind i)) (S (ilev Σ (inductive_mind i))) l
  | _ => False
  end.
Proof.
  unfold atom_type_leaves. intros H. apply filter_In in H as [H _]. apply in_app_iff in H as [H|H].
  - destruct a as [| | |i u]; cbn in H; try contradiction.
    destruct (lz_inductive Σ i) as [[md id]|]; [|destruct H]. unfold ind_marks in H.
    destruct H as [<-|[<-|[<-|[<-|H]]]]; cbn; try lia; auto. apply in_app_iff in H as [H|H].
    + apply in_concat in H as (x & Hx & H). apply In_nth_error in Hx as (k & Hk). rewrite nth_error_mapi in Hk.
      destruct (nth_error _ k); cbn in Hk; [|discriminate]. injection Hk as <-. destruct H as [<-|[<-|[]]]; cbn; lia.
    + apply in_concat in H as (x & Hx & H). apply In_nth_error in Hx as (k & Hk). rewrite nth_error_mapi in Hk.
      destruct (nth_error _ k); cbn in Hk; [|discriminate]. injection Hk as <-. destruct H as [<-|[<-|[]]]; cbn; lia.
  - apply in_concat_map in H as ([d t] & Hx & H). cbn in H.
    destruct a as [|s|c u|i u]; unfold atom_dterms in Hx; try contradiction.
    + destruct (lz_lookup Σ c) as [[cb|]|] eqn:El; try contradiction. destruct Hx as [[= <- <-]|[]].
      destruct (eo_crefs _ HE c cb u El) as [Ht _]. exact (leaves_refs Σ HE lvl _ _ _ _ (le_S _ _ (le_n _)) Ht l H).
    + destruct (lz_inductive Σ i) as [[md id]|] eqn:Ei; [|contradiction].
      apply in_map_iff in Hx as ([d0 t0] & [= <- <-] & Hx).
      exact (leaves_refs Σ HE lvl _ _ _ _ (le_n _) (eo_irefs _ HE i md id u Ei d0 t0 Hx) l H).
Qed.

Lemma type_leaves_none a : match a with AConst _ _ | AInd _ _ => False | _ => True end ->
  atom_type_leaves (leaves_at lvl Σ) Σ a = [].
Proof. destruct a; cbn; tauto. Qed.

Theorem front_rank_kids a c : In c (kids a) ->
  front_rank c < front_rank a \/ (In c (sibs a) /\ atom_body Σ Γ a = None).
Proof.
  unfold akids, aleaves. destruct a as [j|s|c0 u|i u].
  - (* a let-bound hypothesis: its body's atoms are later hypotheses or declarations *)
    rewrite type_leaves_none, app_nil_r by exact I. cbn [atom_kids atom_body].
    destruct (nth_error Γ j) as [d|] eqn:Ej; [|intros []]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn; [|intros []].
    intros Hc. left. rewrite Ej, Eb. assert (Hj : j < #|Γ|) by (apply nth_error_Some; congruence).
    apply in_leaf_kids in Hc as [Hc|(i & u & l & -> & _ & _)].
    + destruct c as [j'|s|c' u'|i u']; [|cbn; lia|pose proof (front_rank_glob (AConst c' u') ltac:(discriminate)); lia
        |pose proof (front_rank_glob (AInd i u') ltac:(discriminate)); lia].
      pose proof (leaves_lift Σ HE lvl b 0 (S j) j' Hc) as Hle. cbn.
      destruct (nth_error Γ j') as [d'|]; [destruct (B.decl_body d')|]; lia.
    + pose proof (front_rank_glob (AInd i u) ltac:(discriminate)). lia.
  - rewrite type_leaves_none by exact I. cbn. intros [].
  - (* a constant: every child is older *)
    intros Hc. left. cbn [atom_kids] in Hc. apply (kids_kref (ilev Σ c0) (ilev Σ c0)) in Hc.
    + destruct c as [j'|s|c' u'|i u']; cbn in Hc |- *; lia.
    + intros l Hl. apply in_app_iff in Hl as [Hl|Hl]; [|exact (type_leaves_lref (AConst c0 u) l Hl)].
      destruct (atom_body Σ Γ (AConst c0 u)) as [v|] eqn:Ev; [|destruct Hl]. cbn in Ev.
      destruct (lz_lookup Σ c0) as [[cb|]|] eqn:El; try discriminate.
      destruct (E.cst_body cb) as [b|] eqn:Eb; cbn in Ev; [|discriminate]. injection Ev as <-.
      destruct (eo_crefs _ HE c0 cb u El) as [_ Hb]. exact (leaves_refs Σ HE lvl _ _ _ _ (le_S _ _ (le_n _)) (Hb b Eb) l Hl).
    + intros j' Hl. apply in_app_iff in Hl as [Hl|Hl]; [|exact (type_leaves_nohyp _ _ _ _ Hl)].
      destruct (atom_body Σ Γ (AConst c0 u)) as [v|] eqn:Ev; [|destruct Hl]. cbn in Ev.
      destruct (lz_lookup Σ c0) as [[cb|]|] eqn:El; try discriminate.
      destruct (E.cst_body cb) as [b|] eqn:Eb; cbn in Ev; [|discriminate]. injection Ev as <-.
      destruct (eo_const _ HE c0 cb b u El Eb) as (_ & Hcl & _). exact (leaves_closed Σ HE lvl _ 0 Hcl j' Hl).
  - (* an inductive: its block, or older *)
    cbn [atom_kids atom_body app]. unfold sibs.
    destruct (lz_inductive Σ i) as [[md id]|] eqn:Ei.
    2:{ unfold atom_type_leaves. cbn. rewrite Ei. cbn. intros []. }
    intros Hc. apply in_app_iff in Hc as [Hc|Hc]; [right; split; [exact Hc|reflexivity]|left].
    apply filter_In in Hc as [Hc Hm]. apply (kids_kref (ilev Σ (inductive_mind i)) (S (ilev Σ (inductive_mind i)))) in Hc.
    + assert (Hpos : 0 < ilev Σ (inductive_mind i)).
      { unfold lz_inductive, TemplateRed.tred_inductive in Ei.
        destruct (TemplateRed.tred_lookup Σ (inductive_mind i)) as [d|] eqn:El; [|discriminate]. exact (ilev_pos _ d El). }
      destruct c as [j'|s|c' u'|i' u']; cbn in Hc, Hm |- *; try lia.
      destruct (eqb_spec (inductive_mind i') (inductive_mind i)) as [E|NE]; [discriminate|].
      assert (ilev Σ (inductive_mind i') <> ilev Σ (inductive_mind i)) by (intros E; apply NE, eq_sym, (ilev_inj _ _ Hpos), eq_sym, E).
      lia.
    + intros l Hl. exact (type_leaves_lref (AInd i u) l Hl).
    + intros j' Hl. exact (type_leaves_nohyp _ _ _ _ Hl).
Qed.

Lemma front_rank_kids_le a c : In c (kids a) -> front_rank c <= front_rank a.
Proof.
  intros H. destruct (front_rank_kids a c H) as [H'|[H' _]]; [lia|]. rewrite (proj2 (sibs_sibs a c H')). lia.
Qed.

Lemma front_rank_kids_lt a v c : atom_body Σ Γ a = Some v -> In c (kids a) -> front_rank c < front_rank a.
Proof. intros Hv H. destruct (front_rank_kids a c H) as [H'|[_ H']]; [exact H'|congruence]. Qed.

Lemma body_csyn a v : atom_body Σ Γ a = Some v -> csyn v = true.
Proof.
  destruct a as [j|s|c0 u|i u]; cbn; try discriminate.
  - destruct (nth_error Γ j) as [d|] eqn:Ej; [|discriminate]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn; [|discriminate].
    intros [= <-]. apply (HG j d b Ej Eb).
  - unfold lz_lookup. destruct (tred_lookup Σ c0) as [[cb|]|] eqn:El; cbn; try discriminate.
    destruct (E.cst_body cb) as [b|] eqn:Eb; cbn; [|discriminate]. intros [= <-]. apply (ec_const _ HC c0 cb b u El Eb).
Qed.

Lemma body_tsyn a v : atom_body Σ Γ a = Some v -> tsyn v = true.
Proof. intros H. apply csyn_tsyn, (body_csyn a v H). Qed.

(** ** 6. The sweep never declines on good input (E1)

    The walk's key of an atom ([wkey]): where the walk resolves it — a
    hypothesis [j] of [Γ] above every declaration ([S (#|Σ| + (#|Γ| - j))],
    the walk meets [Γ] first, from [j = 0]), a constant or an inductive
    at its declaration's position ([ilev]), [0] for an atom no walk
    position resolves (an unbound hypothesis, an undeclared name, a sort).  The walk visits the keys downwards; a
    child of a δ body has a smaller key (so it is still pending when met,
    never behind the walk: the sweep's [kid_add] never declines), a child
    of a bodyless atom a key no larger (an inductive's block: equal, its
    [sibs], resolved in the same declaration's second round). *)

Definition wkey (a : latom) : nat :=
  match a with
  | AHyp j => if Nat.ltb j #|Γ| then S (#|Σ| + (#|Γ| - j)) else 0
  | AConst c _ => ilev Σ c
  | AInd i _ => ilev Σ (inductive_mind i)
  | _ => 0
  end.

Lemma wkey_glob a : (forall j, a <> AHyp j) -> wkey a <= #|Σ|.
Proof.
  unfold wkey. destruct a as [j| |c u|i u]; intros H; try lia; [exfalso; exact (H j eq_refl)|apply ilev_le|apply ilev_le].
Qed.

Lemma wkey_le a : wkey a <= S (#|Σ| + #|Γ|).
Proof.
  unfold wkey. destruct a as [j| |c u|i u]; try lia.
  - destruct (Nat.ltb_spec j #|Γ|); lia.
  - pose proof (ilev_le Σ c). lia.
  - pose proof (ilev_le Σ (inductive_mind i)). lia.
Qed.

(** A child that is a hypothesis is a later hypothesis of a let-bound
    hypothesis: declarations' terms are closed, their types' leaves keep
    no hypothesis, an inductive's children are inductives. *)
Lemma kids_hyp a j' : In (AHyp j') (kids a) ->
  exists j d b, a = AHyp j /\ nth_error Γ j = Some d /\ d.(B.decl_body) = Some b /\ j < j'.
Proof.
  unfold akids, aleaves. destruct a as [j|s|c0 u|i u].
  - rewrite type_leaves_none, app_nil_r by exact I. cbn [atom_kids atom_body].
    destruct (nth_error Γ j) as [d|] eqn:Ej; [|intros []]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn; [|intros []].
    intros Hc. exists j, d, b. split; [reflexivity|split; [exact Ej|split; [exact Eb|]]].
    apply in_leaf_kids in Hc as [Hc|(i & u & l & [=] & _ & _)].
    pose proof (leaves_lift Σ HE lvl b 0 (S j) j' Hc). lia.
  - rewrite type_leaves_none by exact I. cbn. intros [].
  - intros Hc. exfalso. cbn [atom_kids] in Hc. apply (kids_kref (ilev Σ c0) (ilev Σ c0)) in Hc; [exact Hc| |].
    + intros l Hl. apply in_app_iff in Hl as [Hl|Hl]; [|exact (type_leaves_lref (AConst c0 u) l Hl)].
      destruct (atom_body Σ Γ (AConst c0 u)) as [v|] eqn:Ev; [|destruct Hl]. cbn in Ev.
      destruct (lz_lookup Σ c0) as [[cb|]|] eqn:El; try discriminate.
      destruct (E.cst_body cb) as [b|] eqn:Eb; cbn in Ev; [|discriminate]. injection Ev as <-.
      destruct (eo_crefs _ HE c0 cb u El) as [_ Hb]. exact (leaves_refs Σ HE lvl _ _ _ _ (le_S _ _ (le_n _)) (Hb b Eb) l Hl).
    + intros j Hl. apply in_app_iff in Hl as [Hl|Hl]; [|exact (type_leaves_nohyp _ _ _ _ Hl)].
      destruct (atom_body Σ Γ (AConst c0 u)) as [v|] eqn:Ev; [|destruct Hl]. cbn in Ev.
      destruct (lz_lookup Σ c0) as [[cb|]|] eqn:El; try discriminate.
      destruct (E.cst_body cb) as [b|] eqn:Eb; cbn in Ev; [|discriminate]. injection Ev as <-.
      destruct (eo_const _ HE c0 cb b u El Eb) as (_ & Hcl & _). exact (leaves_closed Σ HE lvl _ 0 Hcl j Hl).
  - cbn [atom_kids atom_body app]. intros Hc. exfalso.
    assert (Hk : In (AHyp j') (leaf_kids (atom_type_leaves (leaves_at lvl Σ) Σ (AInd i u)))).
    { destruct (lz_inductive Σ i) as [[md id]|]; [|exact Hc]. apply in_app_iff in Hc as [Hc|Hc].
      - unfold sib_atoms in Hc. apply in_map_iff in Hc as (k & [=] & _).
      - apply filter_In in Hc as [Hc _]. exact Hc. }
    apply in_leaf_kids in Hk as [Hk|(i' & u' & l & [=] & _ & _)]. exact (type_leaves_nohyp _ _ _ _ Hk).
Qed.

(** Keys along the children. *)
Theorem wkey_kids a c : In c (kids a) -> low_kind c = false ->
  wkey c < wkey a \/ (In c (sibs a) /\ atom_body Σ Γ a = None).
Proof.
  intros Hc Hl. destruct c as [j'|s|c' u'|i' u']; cbn in Hl; try discriminate.
  - destruct (kids_hyp a j' Hc) as (j & d & b & -> & Ej & Eb & Hlt). left. cbn -[Nat.ltb].
    assert (Hj : j < #|Γ|) by (apply nth_error_Some; congruence).
    rewrite (proj2 (Nat.ltb_lt j #|Γ|) Hj). destruct (Nat.ltb_spec j' #|Γ|); lia.
  - destruct (front_rank_kids a _ Hc) as [H|H]; [left|right; exact H].
    destruct a as [j|s|c0 u|i u]; cbn -[Nat.ltb] in H |- *; try lia.
    destruct (nth_error Γ j) as [d|] eqn:Ej; [|lia]. destruct (B.decl_body d); [|lia].
    assert (Hj : j < #|Γ|) by (apply nth_error_Some; congruence). rewrite (proj2 (Nat.ltb_lt j #|Γ|) Hj).
    pose proof (ilev_le Σ c'). lia.
  - destruct (front_rank_kids a _ Hc) as [H|H]; [left|right; exact H].
    destruct a as [j|s|c0 u|i u]; cbn -[Nat.ltb] in H |- *; try lia.
    destruct (nth_error Γ j) as [d|] eqn:Ej; [|lia]. destruct (B.decl_body d); [|lia].
    assert (Hj : j < #|Γ|) by (apply nth_error_Some; congruence). rewrite (proj2 (Nat.ltb_lt j #|Γ|) Hj).
    pose proof (ilev_le Σ (inductive_mind i')). lia.
Qed.

Lemma wkey_kids_body a v c : atom_body Σ Γ a = Some v -> In c (kids a) -> low_kind c = false -> wkey c < wkey a.
Proof. intros Hv Hc Hl. destruct (wkey_kids a c Hc Hl) as [H|[_ H]]; [exact H|congruence]. Qed.

Lemma sibs_wkey a c : In c (sibs a) -> wkey c = wkey a.
Proof. intros H. destruct (sibs_ind a c H) as (i & u & md & id & k & -> & _ & _ & ->). reflexivity. Qed.

Lemma ilev_zero_lookup x : ilev Σ x = 0 -> lz_lookup Σ x = None.
Proof. intros H. destruct (lz_lookup Σ x) as [d|] eqn:E; [|reflexivity]. pose proof (ilev_pos x d E). lia. Qed.

(** An atom of key [0] is inert: no δ body, no leaves. *)
Lemma wkey_zero_inert a : low_kind a = false -> wkey a = 0 -> inert Σ Γ lvl a = true.
Proof.
  unfold inert, atom_leaves. destruct a as [j| |c u|i u]; cbn -[Nat.ltb]; try discriminate; intros _ H.
  - destruct (Nat.ltb_spec j #|Γ|) as [Hj|Hj]; [discriminate|]. rewrite (proj2 (nth_error_None Γ j) Hj). reflexivity.
  - rewrite (ilev_zero_lookup _ H). reflexivity.
  - unfold lz_inductive, TemplateRed.tred_inductive. fold (lz_lookup Σ (inductive_mind i)). rewrite (ilev_zero_lookup _ H). reflexivity.
Qed.

(** *** The walk on good input: nothing pending is behind it, nothing done is ahead *)

Record TOK (W : nat) (todo : list (latom * option T.term)) (s : sstate) : Prop := {
  to_sc : SC Σ Γ lvl todo s;
  to_bad : st_bad (ss_st s) = false;
  to_pend : forall c, pendb s c = true -> wkey c <= W;
  to_out : forall c, In c (map fst (ss_out s)) -> W <= wkey c
}.

Lemma leaves_nobad a l : In l (aleaves Σ Γ lvl a) -> l <> Lbad.
Proof.
  unfold aleaves. intros H. apply in_app_iff in H as [H|H]; [|intros ->; exact (type_leaves_nobad _ _ _ H)].
  destruct (atom_body Σ Γ a) as [v|] eqn:Ev; [|destruct H].
  destruct (syn_clean Σ HE HC lvl v 0 (body_csyn a v Ev) (below_top Σ v)) as [Hc _].
  rewrite Forall_forall in Hc. apply Hc, H.
Qed.

Lemma pend_lowk todo s c : SC Σ Γ lvl todo s -> pendb s c = true -> low_kind c = false.
Proof. intros H Hp. apply (sc_pendk _ _ _ _ _ H), (sc_pend _ _ _ _ _ H), Hp. Qed.

Lemma kid_add_tok W todo hb s c : TOK W todo s ->
  (low_kind c = false -> wkey c <= W) -> (hb = true -> low_kind c = false -> wkey c < W) ->
  TOK W todo (kid_add Σ hb s c).
Proof.
  intros [H1 H2 H3 H4] Hle Hlt. destruct (kid_add_spec Σ Γ lvl todo hb s c H1) as (S1 & _ & _ & O1 & _).
  split; [exact S1| | |].
  - unfold kid_add. destruct (sm_find (ss_map s) c) as [[[|] n]|] eqn:Ec; [exact H2| |destruct (low_kind c); exact H2].
    destruct (low_kind c || negb hb) eqn:Eh; [exact H2|]. exfalso.
    apply orb_false_iff in Eh as [El Ehb]. apply negb_false_iff in Ehb.
    destruct (proj1 (sc_done _ _ _ _ _ H1 c) (ex_intro _ n Ec)) as [Hl|Ho].
    + pose proof (sc_lowk _ _ _ _ _ H1 c Hl). congruence.
    + pose proof (H4 c Ho). pose proof (Hlt Ehb El). lia.
  - intros x Hx. destruct (kid_add_new Σ hb s c x Hx) as [h|[-> h]]; [exact (H3 x h)|].
    apply Hle. exact (pend_lowk _ _ c S1 Hx).
  - intros x Hx. rewrite O1 in Hx. exact (H4 x Hx).
Qed.

Lemma kids_tok W todo hb cs : forall s, TOK W todo s ->
  (forall c, In c cs -> low_kind c = false -> wkey c <= W) -> (hb = true -> forall c, In c cs -> low_kind c = false -> wkey c < W) ->
  TOK W todo (fold_left (kid_add Σ hb) cs s).
Proof.
  induction cs as [|c cs IH]; intros s H Hle Hlt; cbn; [exact H|].
  apply IH; [apply kid_add_tok; [exact H|apply Hle; left; reflexivity|intros h; apply Hlt; [exact h|left; reflexivity]]| |].
  - intros x Hx. apply Hle. right. exact Hx.
  - intros h x Hx. apply Hlt; [exact h|right; exact Hx].
Qed.

Lemma sproc_tok W todo s a b : TOK W ((a, b) :: todo) s -> wkey a = W -> TOK W todo (sproc Σ lvl s (a, b)).
Proof.
  intros HT Ha. pose proof HT as [H1 H2 H3 H4].
  assert (Hab : In (a, b) (ss_out s)) by (apply (sc_todo _ _ _ _ _ H1); left; reflexivity).
  assert (Eb : b = atom_body Σ Γ a) by exact (sc_body _ _ _ _ _ H1 a b Hab). subst b.
  destruct (sproc_spec Σ Γ lvl todo s a _ H1) as (S1 & M1 & O1 & _).
  assert (HK : TOK W ((a, atom_body Σ Γ a) :: todo) (fold_left (kid_add Σ (is_somet (atom_body Σ Γ a))) (akids Σ Γ lvl a) s)).
  { apply kids_tok; [exact HT| |].
    - intros c Hc Hl. destruct (wkey_kids a c Hc Hl) as [h|[h _]]; [lia|]. rewrite (sibs_wkey a c h). lia.
    - intros Hb c Hc Hl. destruct (atom_body Σ Γ a) as [v|] eqn:Ev; [|discriminate]. rewrite <- Ha. exact (wkey_kids_body a v c Ev Hc Hl). }
  destruct HK as [K1 K2 K3 K4].
  split; [exact S1| | |].
  - unfold sproc. cbn [fst snd ss_setst ss_st]. rewrite atom_leaves_eq. fold (akids Σ Γ lvl a).
    rewrite lpass_bad by (intros l Hl; apply (leaves_nobad a l Hl)). exact K2.
  - intros x Hx. apply K3. unfold sproc in Hx. cbn [fst snd] in Hx. rewrite atom_leaves_eq in Hx. exact Hx.
  - intros x Hx. rewrite O1 in Hx. exact (H4 x Hx).
Qed.

Lemma sproc_fold_tok W todo : forall s, TOK W todo s -> (forall x, In x todo -> wkey (fst x) = W) ->
  TOK W [] (fold_left (sproc Σ lvl) todo s).
Proof.
  induction todo as [|[a b] todo IH]; intros s H Hw; cbn; [exact H|].
  apply IH; [apply sproc_tok; [exact H|apply (Hw (a, b)); left; reflexivity]|intros x Hx; apply Hw; right; exact Hx].
Qed.

(** One round at key [W]: its group (all of key [W]) is emitted and processed. *)
Lemma sround_tok W P k s s' : TOK W [] s -> sround Σ Γ lvl P k s = Some s' ->
  (forall a, pendb s a = true -> snd (akey a) = k -> P a = true -> wkey a = W) -> TOK W [] s'.
Proof.
  intros HT E Hg. pose proof HT as [H1 H2 H3 H4]. unfold sround in E.
  destruct (bres P (am_bucket (ss_map s) k)) as [g nb] eqn:Eb.
  assert (Hs' : s' = fold_left (sproc Σ lvl) (map (fun a => (a, atom_body Σ Γ a)) g)
     (mksstate (am_put (ss_map s) k nb) (ss_pend s) (ss_npend s - #|g|) (ss_low s)
               (map (fun a => (a, atom_body Σ Γ a)) g ++ ss_out s) (ss_st s)))
    by (destruct g as [|a0 g']; [discriminate|]; injection E as <-; reflexivity).
  subst s'. clear E.
  assert (G := fun a => bres_group_iff Σ Γ lvl [] s P k g nb a H1 Eb).
  destruct (emit_spec Σ Γ lvl P k s g nb H1 Eb) as [S1 M1].
  apply sproc_fold_tok.
  - split; [exact S1|exact H2| |].
    + intros x Hx. apply H3. apply pendb_true in Hx as (n & Hx). apply pendb_true.
      unfold sfind in Hx. cbn [ss_map] in Hx. assert (Enb : nb = snd (bres P (am_bucket (ss_map s) k))) by (rewrite Eb; reflexivity).
      rewrite Enb, (sm_find_bres _ _ _ _ (sc_mwf _ _ _ _ _ H1)) in Hx.
      fold (sfind s x) in Hx. destruct (sfind s x) as [[p n']|]; [|discriminate]. injection Hx as Ep _.
      destruct (eqb (snd (akey x)) k); [apply andb_true_iff in Ep as [-> _]|subst p]; eauto.
    + intros x Hx. cbn [ss_out] in Hx. rewrite map_app, in_app_iff in Hx. destruct Hx as [Hx|Hx]; [|apply H4, Hx].
      rewrite map_map in Hx. cbn in Hx. rewrite map_id in Hx. apply G in Hx as (Hp & Ek & HP). rewrite (Hg x Hp Ek HP). lia.
  - intros [a b] Hx. apply in_map_iff in Hx as (a' & [= <- <-] & Ha). apply G in Ha as (Hp & Ek & HP). exact (Hg a' Hp Ek HP).
Qed.

(** *** The context's walk *)

Definition gw (j : nat) : nat := S (#|Σ| + (#|Γ| - j)).

Lemma wkey_hyp_eq j c : j < #|Γ| -> wkey c = gw j -> c = AHyp j.
Proof.
  intros Hj. unfold gw, wkey. destruct c as [j'| |c u|i u]; try lia.
  - destruct (Nat.ltb_spec j' #|Γ|); [|lia]. intros E. f_equal. lia.
  - pose proof (ilev_le Σ c). lia.
  - pose proof (ilev_le Σ (inductive_mind i)). lia.
Qed.

Lemma sround_hit P k s s' : SC Σ Γ lvl [] s -> sround Σ Γ lvl P k s = Some s' ->
  exists a, pendb s a = true /\ snd (akey a) = k /\ P a = true /\ In a (map fst (ss_out s')).
Proof.
  intros H E. destruct (sround_some Σ Γ lvl P k s s' E) as (g & nb & Eb & Hg & ->).
  destruct g as [|a g']; [congruence|]. exists a.
  destruct (proj1 (bres_group_iff Σ Γ lvl [] s P k (a :: g') nb a H Eb) (or_introl eq_refl)) as (Hp & Hk & HP).
  split; [exact Hp|split; [exact Hk|split; [exact HP|]]]. rewrite sproc_fold_out. cbn. left. reflexivity.
Qed.

Lemma shyps_tok Γr : forall j s, j + #|Γr| = #|Γ| -> TOK (gw j) [] s -> TOK (gw #|Γ|) [] (shyps Σ Γ lvl j Γr s).
Proof.
  induction Γr as [|d Γr IH]; intros j s Ej HT; cbn [shyps].
  - cbn in Ej. rewrite Nat.add_0_r in Ej. subst j. exact HT.
  - cbn [length] in Ej. assert (Hj : j < #|Γ|) by lia. apply IH; [lia|].
    assert (Hk : forall a, eqb_latom (AHyp j) a = true -> wkey a = gw j).
    { intros a Ea. apply eqb_latom_iff in Ea. subst a. unfold gw, wkey. rewrite (proj2 (Nat.ltb_lt j #|Γ|) Hj). reflexivity. }
    destruct (sround Σ Γ lvl (eqb_latom (AHyp j)) (snd (akey (AHyp j))) s) as [s1|] eqn:E1.
    + pose proof (sround_tok (gw j) _ _ s s1 HT E1 (fun a _ _ Ea => Hk a Ea)) as [T1 T2 T3 T4].
      destruct (sround_hit _ _ s s1 (to_sc _ _ _ HT) E1) as (a & _ & _ & Ea & Ho). apply eqb_latom_iff in Ea. subst a.
      split; [exact T1|exact T2| |].
      * intros c Hc. pose proof (T3 c Hc) as Hle. destruct (Nat.eq_dec (wkey c) (gw j)) as [Eq|Ne]; [|unfold gw in *; lia].
        rewrite (wkey_hyp_eq j c Hj Eq) in Hc. rewrite (pend_not_out _ _ _ _ _ _ T1 Ho) in Hc. discriminate.
      * intros c Hc. pose proof (T4 c Hc). unfold gw in *. lia.
    + destruct HT as [T1 T2 T3 T4]. split; [exact T1|exact T2| |].
      * intros c Hc. pose proof (T3 c Hc) as Hle. destruct (Nat.eq_dec (wkey c) (gw j)) as [Eq|Ne]; [|unfold gw in *; lia].
        pose proof (wkey_hyp_eq j c Hj Eq) as ->. exfalso.
        apply (sround_none Σ Γ lvl _ _ s T1 E1 (AHyp j) Hc eq_refl (proj2 (eqb_latom_iff _ _) eq_refl)).
      * intros c Hc. pose proof (T4 c Hc). unfold gw in *. lia.
Qed.

(** *** The environment's walk *)

Lemma ilev_head' : forall pre kn d rest, S #|rest| <= ilev (pre ++ (kn, d) :: rest) kn.
Proof.
  induction pre as [|[n d'] pre IH]; intros kn d rest; cbn.
  - rewrite eqb_refl. lia.
  - destruct (eqb n kn); [rewrite length_app; cbn; lia|apply IH].
Qed.

Lemma ilev_at' : forall pre kn d rest x, ilev (pre ++ (kn, d) :: rest) x = S #|rest| -> x = kn.
Proof.
  induction pre as [|[n d'] pre IH]; intros kn d rest x; cbn.
  - destruct (eqb_spec kn x) as [->|Ne]; [reflexivity|]. intros E. pose proof (ilev_le rest x). lia.
  - destruct (eqb_spec n x) as [->|Ne]; [rewrite length_app; cbn; lia|apply IH].
Qed.

Definition SK (s : sstate) (c : latom) : Prop := exists a, In c (sibs a) /\ forall x, In x (sibs a) -> known s x.

Lemma sibs_kids a c : In c (sibs a) -> forall x, In x (sibs a) -> In x (kids a).
Proof.
  intros Hc x Hx. unfold akids. destruct a as [| | |i u]; cbn in Hc, Hx |- *; try contradiction.
  destruct (lz_inductive Σ i) as [[md id]|]; [|contradiction]. apply in_app_iff. left. exact Hx.
Qed.

Section Decl.
Variables (pre : E.global_declarations) (kn : kername) (d : E.global_decl) (rest : E.global_declarations).
Hypothesis HΣ : Σ = pre ++ (kn, d) :: rest.
Local Abbreviation W := (S #|rest|).

(** At the declaration [kn], the atoms of key [W] are its atoms. *)
Lemma key_named c : low_kind c = false -> wkey c = W -> snd (akey c) = snd kn /\ gnamed kn c = true.
Proof.
  intros Hl E. destruct c as [j| |c u|i u]; cbn -[Nat.ltb] in Hl, E |- *; try discriminate.
  - destruct (Nat.ltb_spec j #|Γ|); [|lia]. pose proof (f_equal (@length _) HΣ) as EL. rewrite length_app in EL. cbn in EL. lia.
  - rewrite HΣ in E. pose proof (ilev_at' pre kn d rest c E) as ->. split; [reflexivity|apply eqb_kn_iff; reflexivity].
  - rewrite HΣ in E. pose proof (ilev_at' pre kn d rest _ E) as Ek. rewrite Ek. split; [reflexivity|apply eqb_kn_iff; reflexivity].
Qed.

Lemma named_key s c : TOK W [] s -> pendb s c = true -> gnamed kn c = true -> wkey c = W.
Proof.
  intros HT Hp Hn. pose proof (to_pend _ _ _ HT c Hp) as Hle.
  destruct c as [| |c u|i u]; cbn in Hn, Hle |- *; try discriminate; apply eqb_kn_iff in Hn; rewrite Hn in Hle |- *.
  - pose proof (ilev_head' pre kn d rest) as H. rewrite <- HΣ in H. lia.
  - pose proof (ilev_head' pre kn d rest) as H. rewrite <- HΣ in H. lia.
Qed.

Lemma lower_tok s : TOK W [] s -> (forall c, pendb s c = true -> wkey c <> W) -> TOK #|rest| [] s.
Proof.
  intros [T1 T2 T3 T4] H. split; [exact T1|exact T2| |].
  - intros c Hc. pose proof (T3 c Hc). pose proof (H c Hc). lia.
  - intros c Hc. pose proof (T4 c Hc). lia.
Qed.

Lemma round1 s s1 : TOK W [] s -> sround Σ Γ lvl (gnamed kn) (snd kn) s = Some s1 ->
  TOK W [] s1 /\ forall c, pendb s1 c = true -> wkey c = W -> SK s1 c.
Proof.
  intros HT E1. split; [apply (sround_tok W _ _ s s1 HT E1); intros a Ha _ Hn; exact (named_key s a HT Ha Hn)|].
  pose proof (sround_tok W _ _ s s1 HT E1 (fun a Ha _ Hn => named_key s a HT Ha Hn)) as T1.
  intros c Hc Ec. destruct (sround_some Σ Γ lvl _ _ s s1 E1) as (g & nb & Eb & _ & Es1).
  assert (Hc' := Hc). rewrite Es1 in Hc'. apply sproc_fold_new in Hc' as [Hc'|[(a & b & Hab & Hk) _]].
  - exfalso. apply (emit_pendb Σ Γ lvl s _ _ g nb _ _ _ _ _ c (to_sc _ _ _ HT) Eb) in Hc' as [Hp Ng]. apply Ng.
    apply (bres_group_iff Σ Γ lvl [] s _ _ g nb c (to_sc _ _ _ HT) Eb). split; [exact Hp|].
    apply key_named; [exact (pend_lowk _ s c (to_sc _ _ _ HT) Hp)|exact Ec].
  - apply in_map_iff in Hab as (a' & [= <- <-] & Ha). rewrite atom_leaves_eq in Hk. fold (akids Σ Γ lvl a') in Hk.
    destruct (proj1 (bres_group_iff Σ Γ lvl [] s _ _ g nb a' (to_sc _ _ _ HT) Eb) Ha) as (Hp & _ & Hn).
    pose proof (named_key s a' HT Hp Hn) as Ea'.
    destruct (wkey_kids a' c Hk (pend_lowk _ s1 c (to_sc _ _ _ T1) Hc)) as [h|[Hs _]]; [lia|].
    exists a'. split; [exact Hs|]. intros x Hx. apply (sc_kids _ _ _ _ _ (to_sc _ _ _ T1) a' (atom_body Σ Γ a')).
    + rewrite Es1, sproc_fold_out. cbn. apply in_app_iff. left. apply in_map_iff. exists a'. auto.
    + intros [].
    + exact (sibs_kids a' c Hs x Hx).
Qed.

Lemma round2 s1 s2 : TOK W [] s1 -> (forall c, pendb s1 c = true -> wkey c = W -> SK s1 c) ->
  sround Σ Γ lvl (gnamed kn) (snd kn) s1 = Some s2 -> TOK #|rest| [] s2.
Proof.
  intros HT HS E2. pose proof (sround_tok W _ _ s1 s2 HT E2 (fun a Ha _ Hn => named_key s1 a HT Ha Hn)) as T2.
  apply lower_tok; [exact T2|]. intros c Hc Ec.
  destruct (sround_some Σ Γ lvl _ _ s1 s2 E2) as (g & nb & Eb & _ & Es2).
  assert (Hc' := Hc). rewrite Es2 in Hc'. apply sproc_fold_new in Hc' as [Hc'|[(b & b' & Hab & Hk) Hnone]].
  - apply (emit_pendb Σ Γ lvl s1 _ _ g nb _ _ _ _ _ c (to_sc _ _ _ HT) Eb) in Hc' as [Hp Ng]. apply Ng.
    apply (bres_group_iff Σ Γ lvl [] s1 _ _ g nb c (to_sc _ _ _ HT) Eb). split; [exact Hp|].
    apply key_named; [exact (pend_lowk _ s1 c (to_sc _ _ _ HT) Hp)|exact Ec].
  - apply in_map_iff in Hab as (b0 & [= <- <-] & Hb). rewrite atom_leaves_eq in Hk. fold (akids Σ Γ lvl b0) in Hk.
    destruct (proj1 (bres_group_iff Σ Γ lvl [] s1 _ _ g nb b0 (to_sc _ _ _ HT) Eb) Hb) as (Hp & _ & Hn).
    pose proof (named_key s1 b0 HT Hp Hn) as Eb0.
    destruct (wkey_kids b0 c Hk (pend_lowk _ s2 c (to_sc _ _ _ T2) Hc)) as [h|[Hs _]]; [lia|].
    destruct (HS b0 Hp Eb0) as (a & Hba & Hk2). rewrite (proj1 (sibs_sibs a b0 Hba)) in Hs.
    apply (emit_none s1 _ _ g nb _ _ _ _ _ c (sc_mwf _ _ _ _ _ (to_sc _ _ _ HT)) Eb) in Hnone.
    exact (Hk2 c Hs Hnone).
Qed.

Lemma sround2_tok s : TOK W [] s -> TOK #|rest| [] (sround2 Σ Γ lvl kn s).
Proof.
  intros HT. unfold sround2. destruct (sround Σ Γ lvl (gnamed kn) (snd kn) s) as [s1|] eqn:E1.
  - destruct (round1 s s1 HT E1) as [T1 S1].
    destruct (sround Σ Γ lvl (gnamed kn) (snd kn) s1) as [s2|] eqn:E2; [exact (round2 s1 s2 T1 S1 E2)|].
    apply lower_tok; [exact T1|]. intros c Hc Ec.
    destruct (key_named c (pend_lowk _ s1 c (to_sc _ _ _ T1) Hc) Ec) as [Hk Hn].
    exact (sround_none Σ Γ lvl _ _ s1 (to_sc _ _ _ T1) E2 c Hc Hk Hn).
  - apply lower_tok; [exact HT|]. intros c Hc Ec.
    destruct (key_named c (pend_lowk _ s c (to_sc _ _ _ HT) Hc) Ec) as [Hk Hn].
    exact (sround_none Σ Γ lvl _ _ s (to_sc _ _ _ HT) E1 c Hc Hk Hn).
Qed.

End Decl.

Lemma npend_zero todo s c : SC Σ Γ lvl todo s -> ss_npend s = 0 -> pendb s c = false.
Proof.
  intros H E. destruct (pendb s c) eqn:Ec; [|reflexivity]. exfalso. rewrite (sc_npend _ _ _ _ _ H) in E.
  apply length_zero_iff_nil in E. assert (Hin : In c (filter (pendb s) (ss_pend s))).
  { apply filter_In. split; [apply (sc_pend _ _ _ _ _ H), Ec|exact Ec]. }
  rewrite E in Hin. destruct Hin.
Qed.

Lemma sdecls_tok Σr : forall pre s, Σ = pre ++ Σr -> TOK #|Σr| [] s ->
  TOK 0 [] (sdecls Σ Γ lvl Σr s) \/ (SC Σ Γ lvl [] (sdecls Σ Γ lvl Σr s) /\ st_bad (ss_st (sdecls Σ Γ lvl Σr s)) = false /\ ss_npend (sdecls Σ Γ lvl Σr s) = 0).
Proof.
  induction Σr as [|[kn d] rest IH]; intros pre s HΣ HT; cbn [sdecls].
  - destruct (ss_npend s); left; exact HT.
  - destruct (ss_npend s) eqn:En; [right; split; [exact (to_sc _ _ _ HT)|split; [exact (to_bad _ _ _ HT)|exact En]]|].
    apply (IH (pre ++ [(kn, d)])); [rewrite <- app_assoc; exact HΣ|]. apply (sround2_tok pre kn d rest HΣ), HT.
Qed.

(** *** The front end answers [Some] on good input *)

Lemma s0_tok W : TOK W [] s0.
Proof. split; [apply SC_s0|reflexivity|intros c Hc; unfold pendb, sfind in Hc; cbn in Hc; discriminate|intros c []]. Qed.

Lemma sroot_tok ls : (forall l, In l ls -> l <> Lbad) -> TOK (gw 0) [] (sroot Σ ls).
Proof.
  intros Hb. destruct (sroot_spec Σ Γ lvl ls) as [S1 _].
  assert (HK : TOK (gw 0) [] (fold_left (kid_add Σ false) (leaf_kids ls) s0)).
  { apply kids_tok; [apply s0_tok| |discriminate]. intros c _ _. pose proof (wkey_le c). unfold gw. lia. }
  destruct HK as [K1 K2 K3 K4]. split; [exact S1| | |].
  - unfold sroot. fold s0. cbn [ss_setst ss_st]. rewrite lpass_bad by exact Hb. exact K2.
  - intros c Hc. exact (K3 c Hc).
  - intros c Hc. exact (K4 c Hc).
Qed.

Theorem sweep_tok t : csyn t = true ->
  let s := sweep Σ Γ lvl (leaves_at lvl Σ 0 t) in
  SC Σ Γ lvl [] s /\ st_bad (ss_st s) = false /\ forall c, pendb s c = true -> wkey c = 0.
Proof.
  intros Ht. cbv zeta. destruct (syn_clean Σ HE HC lvl t 0 Ht (below_top Σ t)) as [Hc _].
  assert (T0 := sroot_tok (leaves_at lvl Σ 0 t) ltac:(rewrite Forall_forall in Hc; exact Hc)).
  pose proof (shyps_tok Γ 0 _ eq_refl T0) as T1.
  assert (T2 : TOK #|Σ| [] (shyps Σ Γ lvl 0 Γ (sroot Σ (leaves_at lvl Σ 0 t)))).
  { destruct T1 as [A B C D]. split; [exact A|exact B| |].
    - intros c Hp. pose proof (C c Hp) as h. unfold gw in h. rewrite Nat.sub_diag, Nat.add_0_r in h.
      destruct (Nat.eq_dec (wkey c) (S #|Σ|)) as [E|NE]; [|lia]. exfalso.
      unfold wkey in E. destruct c as [j| |c u|i u]; try lia.
      + destruct (Nat.ltb_spec j #|Γ|); lia.
      + pose proof (ilev_le Σ c). lia.
      + pose proof (ilev_le Σ (inductive_mind i)). lia.
    - intros c Ho. pose proof (D c Ho) as h. unfold gw in h. lia. }
  unfold sweep. destruct (sdecls_tok Σ [] _ eq_refl T2) as [[A B C _]|(A & B & C)].
  - split; [exact A|split; [exact B|]]. intros c Hp. pose proof (C c Hp). lia.
  - split; [exact A|split; [exact B|]]. intros c Hp. rewrite (npend_zero _ _ c A C) in Hp. discriminate.
Qed.

Lemma lok_member P0 (A : list latom) v :
  (forall a, In (Latom a) (leaves_at lvl Σ 0 v) -> In a A) ->
  (forall a, In a A -> gidx_to_nat (tb_atom (lp_tb P0) a) < lp_ng P0) ->
  (forall l, In l (leaves_at lvl Σ 0 v) -> l <> Lbad) ->
  Forall (LOK (lp_tb P0) (fun g => gidx_to_nat g < lp_ng P0)) (leaves_at lvl Σ 0 v).
Proof.
  intros Hm Hlt Hb. apply Forall_forall. intros l Hl. destruct l; cbn; auto; try (apply Hlt, Hm, Hl); exact (Hb _ Hl eq_refl).
Qed.

Lemma scoped_of P0 v d : CG (fun g => gidx_to_nat g < lp_ng P0) d (trans_at Σ (lp_tb P0) lvl lazy_policy d v) ->
  iscoped (gidx_of_nat (lp_ng P0)) d (trans_at Σ (lp_tb P0) lvl lazy_policy d v) = true.
Proof.
  intros (A1 & A2 & A3). unfold iscoped. rewrite A1, A2. cbn.
  apply forallb_forall. intros g Hg. rewrite gidx_ltb_of_nat. apply Nat.ltb_lt, A3, Hg.
Qed.

(** E1: the front end answers on good input (no size condition: the
    sweep is a structural walk). *)
Theorem lazy_front_some_syn p t : csyn t = true -> exists P, lazy_front p Σ Γ t = Some P /\ front_facts Σ Γ t P.
Proof.
  intros Ht. rewrite lazy_front_eq. cbv zeta.
  destruct (sweep_tok t Ht) as (HS & Hb & Hp). destruct (sweep_spec Σ Γ lvl (leaves_at lvl Σ 0 t)) as [_ HR].
  set (s := sweep Σ Γ lvl (leaves_at lvl Σ 0 t)) in *.
  set (P0 := prog_of_sweep s Σ Γ lazy_policy t).
  assert (Hmem : forall a, known s a -> gidx_to_nat (tb_atom (lp_tb P0) a) < lp_ng P0).
  { intros a Ha. apply (po_atom_lt Σ Γ t s). apply (po_known Σ Γ t s HS). exact Ha. }
  assert (Hok : lp_ok P0 = true).
  { change (lp_ok P0) with (lazy_checks (st_bad (ss_st s) || negb (forallb (inert Σ Γ lvl) (sunres s)))
      (gidx_of_nat (lp_ng P0)) (trans_at Σ (lp_tb P0) lvl lazy_policy 0 t)
      (forallb (fun x => match snd x with Some v => fixok_at lvl Σ v | None => true end)
         (map (fun a => (a, @None T.term)) (sunres s ++ ss_low s) ++ ss_out s))).
    rewrite lazy_checks_eq. rewrite Hb. cbn [orb].
    assert (Hu : forallb (inert Σ Γ lvl) (sunres s) = true).
    { apply forallb_forall. intros a Ha. rewrite (po_unres Σ Γ s HS), filter_In in Ha. destruct Ha as [Hpa Hpb].
      apply wkey_zero_inert; [exact (pend_lowk _ s a HS Hpb)|exact (Hp a Hpb)]. }
    rewrite Hu. cbn [negb andb].
    destruct (syn_clean Σ HE HC lvl t 0 Ht (below_top Σ t)) as [Hct Hft].
    rewrite (scoped_of P0 t 0).
    2:{ apply (code_ok Σ (lp_tb P0) _ lvl lazy_policy t 0); [|exact Hft].
        apply (lok_member P0 (rootkids Σ lvl t)).
        - intros a Ha. apply leaf_kids_in, Ha.
        - intros a Ha. apply Hmem. apply (proj1 HR), Ha.
        - rewrite Forall_forall in Hct. exact Hct. }
    cbn [andb]. apply forallb_forall. intros [a b] Hab. cbn [snd].
    destruct b as [v|]; [|reflexivity].
    apply in_app_iff in Hab as [Hab|Hab]; [apply in_map_iff in Hab as (? & [=] & _)|].
    pose proof (sc_body _ _ _ _ _ HS a (Some v) Hab) as Ev. symmetry in Ev.
    exact (proj2 (syn_clean Σ HE HC lvl v 0 (body_csyn a v Ev) (below_top Σ v))). }
  rewrite Hok. eexists. split; [reflexivity|]. apply prog_of_sweep_facts; [exact HS|exact HR|exact Hok].
Qed.

End Final.
