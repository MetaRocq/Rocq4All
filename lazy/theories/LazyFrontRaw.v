(* Distributed under the terms of the MIT license. *)
(** * LazyFrontRaw.v — [env_front] from facts on the raw declarations (WP-D2 run 2)

    [env_front] (LazyFrontOk.v) speaks of what the front end computes:
    instantiated constant bodies, lifted hypothesis bodies, and the let
    bodies of the branch contexts [case_view] builds.  Here it follows
    from [env_raw], facts on the declarations as they stand (each body in
    the fragment, closed in its context, and below its declaration's
    position), through the stability of the fragment ([pfrag]), of
    closedness and of [below] under lifting, substitution and universe
    instantiation.  [env_raw] of a translated well-formed environment is
    [LazyFrontWf.v]. *)

From Stdlib Require Import List Arith Lia PArith Bool Btauto.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect.
From MetaRocq.Lazy Require Import LazyReadbackTrans LazyFrontFacts LazyFrontTotal LazyFrontEnv LazyFrontOk.
From MetaRocq.Lazy Require EngineSpec.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Hereditary node tests under lifting, substitution, instantiation *)

Definition hkids (P : T.term -> bool) (t : T.term) : bool :=
  match t with
  | tEvar _ args => forallb (htest P) args
  | tCast t _ v => htest P t && htest P v
  | tProd _ A B | tLambda _ A B => htest P A && htest P B
  | tLetIn _ b A t => htest P b && htest P A && htest P t
  | tApp f args => htest P f && forallb (htest P) args
  | tCase _ p c brs =>
      forallb (htest P) p.(pparams) && htest P p.(preturn) &&
      option_default (forallb (htest P)) p.(pinvert) true &&
      htest P c && forallb (fun br => htest P br.(bbody)) brs
  | tProj _ c => htest P c
  | tFix mfix _ | tCoFix mfix _ => forallb (fun d => htest P d.(dtype) && htest P d.(dbody)) mfix
  | tArray _ arr d ty => forallb (htest P) arr && htest P d && htest P ty
  | _ => true
  end.

Lemma htest_eq P t : htest P t = P t && hkids P t.
Proof. destruct t; reflexivity. Qed.

Lemma forallb_map_eqF {X} (f g : X -> bool) (h : X -> X) l :
  Forall (fun x => g (h x) = f x) l -> forallb g (map h l) = forallb f l.
Proof. induction 1; cbn; [reflexivity|]. congruence. Qed.

Lemma forallb_map_implF {X} (f g : X -> bool) (h : X -> X) l :
  Forall (fun x => f x = true -> g (h x) = true) l -> forallb f l = true -> forallb g (map h l) = true.
Proof. induction 1; cbn; [reflexivity|]. intros [H1 H2]%andb_true_iff. rewrite H, IHForall; auto. Qed.

Section Generic.
Variable P : T.term -> bool.

Hypothesis HPlift : forall t n k, P (lift n k t) = P t.

Theorem htest_lift : forall t n k, htest P (lift n k t) = htest P t.
Proof.
  induction t using ast_ind; intros n0 k0; rewrite !(htest_eq P), HPlift; f_equal; cbn [lift hkids];
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros x Hx. apply Hx.
  - f_equal. apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros x Hx. apply Hx.
  - cbn. rewrite ?IHt, ?IHt0. rewrite (forallb_map_eqF (htest P) (htest P) _ (T.pparams p)) by (eapply Forall_impl; [exact H|]; intros x Hx; apply Hx).
    rewrite (forallb_map_eqF (fun br => htest P br.(bbody)) (fun br => htest P br.(bbody)) _ brs)
      by (eapply Forall_impl; [exact H1|]; intros x Hx; destruct x; cbn; apply Hx).
    destruct (T.pinvert p) as [l|] eqn:E; cbn; [|reflexivity].
    rewrite (forallb_map_eqF (htest P) (htest P) _ l) by (eapply Forall_impl; [exact (H0 l eq_refl)|]; intros x Hx; apply Hx).
    reflexivity.
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2]. cbn. rewrite Hx1, Hx2. reflexivity.
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2]. cbn. rewrite Hx1, Hx2. reflexivity.
  - rewrite (forallb_map_eqF (htest P) (htest P)) by (eapply Forall_impl; [exact H|]; intros x Hx; apply Hx). reflexivity.
Qed.

Hypothesis HPsi : forall u t, P (subst_instance u t) = P t.

Theorem htest_subst_instance : forall u t, htest P (subst_instance u t) = htest P t.
Proof.
  intros u. induction t using ast_ind; rewrite !(htest_eq P), HPsi; f_equal; cbn [subst_instance subst_instance_constr hkids];
    fold (@subst_instance T.term _) in *; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros x Hx. apply Hx.
  - f_equal. apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros x Hx. apply Hx.
  - cbn. rewrite ?IHt, ?IHt0. rewrite (forallb_map_eqF (htest P) (htest P) _ (T.pparams p)) by (eapply Forall_impl; [exact H|]; intros x Hx; apply Hx).
    rewrite (forallb_map_eqF (fun br => htest P br.(bbody)) (fun br => htest P br.(bbody)) _ brs)
      by (eapply Forall_impl; [exact H1|]; intros x Hx; destruct x; cbn; apply Hx).
    destruct (T.pinvert p) as [l|] eqn:E; cbn; [|reflexivity].
    rewrite (forallb_map_eqF (htest P) (htest P) _ l) by (eapply Forall_impl; [exact (H0 l eq_refl)|]; intros x Hx; apply Hx).
    reflexivity.
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2]. cbn [map_def B.dtype B.dbody] in *. exact (f_equal2 andb Hx1 Hx2).
  - apply forallb_map_eqF. eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2]. cbn [map_def B.dtype B.dbody] in *. exact (f_equal2 andb Hx1 Hx2).
  - rewrite (forallb_map_eqF (htest P) (htest P)) by (eapply Forall_impl; [exact H|]; intros x Hx; apply Hx). reflexivity.
Qed.

Hypothesis HPapp : forall f args, P (tApp f args) = true.
Hypothesis HPrel : forall n, P (tRel n) = true.
Hypothesis HPsubst : forall t s k, (forall n, t <> tRel n) -> (forall f args, t <> tApp f args) ->
  P t = true -> P (subst s k t) = true.

Lemma htest_mkApps f args : htest P f = true -> forallb (htest P) args = true -> htest P (mkApps f args) = true.
Proof.
  intros Hf Ha. destruct args as [|a args]; [exact Hf|]. destruct (isApp f) eqn:Ea.
  - destruct f; try discriminate. cbn [mkApps]. rewrite htest_eq in Hf |- *. rewrite HPapp. cbn [hkids andb] in Hf |- *.
    apply andb_true_iff in Hf as [_ Hf]. apply andb_true_iff in Hf as [H1 H2]. rewrite H1, forallb_app, H2. exact Ha.
  - rewrite mkApps_tApp_normal by (auto; discriminate). rewrite htest_eq, HPapp. cbn [hkids andb]. rewrite Hf. exact Ha.
Qed.

Ltac kids := rewrite htest_eq in *; repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Lemma htest_kids t : htest P t = true -> hkids P t = true.
Proof. rewrite htest_eq. intros H. apply andb_true_iff in H as [_ H]. exact H. Qed.

Ltac node := rewrite htest_eq; apply andb_true_intro; split;
  [apply HPsubst; [intros ? [=]|intros ? ? [=]|rewrite htest_eq in *; repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; assumption]|];
  match goal with h : htest P _ = true |- _ => apply htest_kids in h; cbn [hkids] in h end; cbn [subst hkids];
  repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; rewrite ?andb_true_iff; repeat split.

Lemma forallb_map_sub (f : T.term -> T.term) l :
  Forall (fun x => htest P x = true -> htest P (f x) = true) l -> forallb (htest P) l = true -> forallb (htest P) (map f l) = true.
Proof. apply forallb_map_implF. Qed.

Theorem htest_subst : forall t s k, forallb (htest P) s = true -> htest P t = true -> htest P (subst s k t) = true.
Proof.
  induction t using ast_ind; intros s0 k0 Hs Ht.
  1:{ cbn. destruct (Nat.leb k0 n); [|exact Ht]. destruct (nth_error s0 (n - k0)) eqn:E.
      + rewrite htest_lift. eapply forallb_forall in Hs; [exact Hs|eapply nth_error_In; eauto].
      + rewrite htest_eq, HPrel. reflexivity. }
  8:{ cbn [subst]. apply htest_mkApps.
      + apply htest_kids in Ht. cbn [hkids] in Ht. apply andb_true_iff in Ht as [H1 _]. apply IHt; auto.
      + apply htest_kids in Ht. cbn [hkids] in Ht. apply andb_true_iff in Ht as [_ H2].
        apply forallb_map_sub; [|exact H2]. eapply Forall_impl; [exact H|]. intros x Hx Hx'. apply Hx; auto. }
  all: node; auto.
  all: try (apply forallb_map_sub; [|eassumption]; eapply Forall_impl; [eassumption|]; intros x Hx Hx'; apply Hx; auto).
  - cbn. apply IHt; auto.
  - cbn. destruct (T.pinvert p) as [l|] eqn:E; cbn in *; [|reflexivity].
    apply forallb_map_sub; [|assumption]. eapply Forall_impl; [exact (H0 l eq_refl)|]. intros x Hx Hx'. apply Hx; auto.
  - apply (forallb_map_implF (fun br => htest P br.(bbody))); [|assumption].
    eapply Forall_impl; [exact H1|]. intros x Hx Hx'. destruct x; cbn in *. apply Hx; auto.
  - apply (forallb_map_implF (fun d => htest P d.(dtype) && htest P d.(dbody))); [|assumption].
    eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2] Hx'. cbn in *. apply andb_true_iff in Hx' as [h1 h2].
    rewrite Hx1, Hx2; auto.
  - apply (forallb_map_implF (fun d => htest P d.(dtype) && htest P d.(dbody))); [|assumption].
    eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2] Hx'. cbn in *. apply andb_true_iff in Hx' as [h1 h2].
    rewrite Hx1, Hx2; auto.
Qed.

End Generic.

(** ** 2. The fragment, [below], instances *)

Definition xnode (t : T.term) : bool :=
  match t with
  | T.tCoFix [] _ => false
  | T.tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => is_some (tred_telescope_binder d.(B.rarg) d.(B.dtype))) mfix
  | _ => true
  end.

Lemma htest_and_intro (P Q : T.term -> bool) : forall t, htest P t = true -> htest Q t = true -> htest (fun u => P u && Q u) t = true.
Proof.
  assert (Hl : forall l : list T.term, Forall (fun x => htest P x = true -> htest Q x = true -> htest (fun u => P u && Q u) x = true) l ->
            forallb (htest P) l = true -> forallb (htest Q) l = true -> forallb (htest (fun u => P u && Q u)) l = true).
  { induction 1 as [|x l Hx _ IH]; cbn; [reflexivity|]. intros [A1 A2]%andb_true_iff [B1 B2]%andb_true_iff. rewrite Hx, IH; auto. }
  induction t using ast_ind; intros HP HQ; rewrite htest_eq in HP, HQ |- *;
    apply andb_true_iff in HP as [HP0 HP]; apply andb_true_iff in HQ as [HQ0 HQ]; rewrite HP0, HQ0; cbn [andb hkids] in *;
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; rewrite ?andb_true_iff; repeat split; auto.
  - destruct (pinvert p) as [l|] eqn:E; cbn in *; [|reflexivity].
    apply Hl; [exact (H0 l eq_refl)|assumption|assumption].
  - match goal with A : forallb (fun br => htest P br.(bbody)) brs = true, B : forallb (fun br => htest Q br.(bbody)) brs = true |- _ =>
      clear -H1 A B; induction H1 as [|x l Hx _ IH]; cbn in *; [reflexivity|];
      apply andb_true_iff in A as [A1 A2]; apply andb_true_iff in B as [B1 B2]; rewrite Hx, IH; auto end.
  - clear -H HP HQ. induction H as [|x l [Hx1 Hx2] _ IH]; cbn in *; [reflexivity|].
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end. rewrite Hx1, Hx2, IH; auto.
  - clear -H HP HQ. induction H as [|x l [Hx1 Hx2] _ IH]; cbn in *; [reflexivity|].
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end. rewrite Hx1, Hx2, IH; auto.
Qed.

Lemma pfrag_intro Σ t : rfrag Σ t = true -> htest xnode t = true -> pfrag Σ t = true.
Proof. intros H1 H2. exact (htest_and_intro (rnode Σ) xnode t H1 H2). Qed.

Lemma pfrag_xfrag Σ t : pfrag Σ t = true -> htest xnode t = true.
Proof. apply htest_impl. intros u H. apply andb_true_iff in H as [_ H]. exact H. Qed.

Lemma tele_si k u t : tred_telescope_binder k (subst_instance u t) = tred_telescope_binder k t.
Proof.
  revert k. induction t; intros k; cbn; try reflexivity; fold (@subst_instance T.term _) in *.
  all: try (destruct k; [reflexivity|apply IHt2]).
  all: apply IHt3.
Qed.

Lemma tele_subst k s j t na : tred_telescope_binder k t = Some na -> tred_telescope_binder k (subst s j t) = Some na.
Proof.
  revert k j. induction t; intros k j; cbn; try discriminate.
  all: try (destruct k; [auto|apply IHt2]).
  all: apply IHt3.
Qed.

Lemma xnode_lift t n k : xnode (lift n k t) = xnode t.
Proof.
  destruct t; cbn; try reflexivity.
  - rewrite length_map. f_equal. rewrite forallb_map. apply forallb_ext. intros d. cbn. rewrite tele_lift. reflexivity.
  - destruct mfix; reflexivity.
Qed.

Lemma xnode_si u t : xnode (subst_instance u t) = xnode t.
Proof.
  destruct t; cbn; try reflexivity.
  - rewrite length_map. f_equal. rewrite forallb_map. apply forallb_ext. intros d. cbn. fold (@subst_instance T.term _). rewrite tele_si. reflexivity.
  - destruct mfix; reflexivity.
Qed.

Lemma xnode_subst t s k : (forall n, t <> tRel n) -> (forall f args, t <> tApp f args) -> xnode t = true -> xnode (subst s k t) = true.
Proof.
  intros Hr Ha. destruct t; cbn; auto; try (exfalso; eapply Hr; reflexivity); try (exfalso; eapply Ha; reflexivity).
  - rewrite length_map. intros [H1 H2]%andb_true_iff. rewrite H1. cbn. rewrite forallb_map. rewrite forallb_forall in *.
    intros d Hd. specialize (H2 d Hd). cbn. destruct (tred_telescope_binder _ (dtype d)) eqn:E; [|discriminate].
    rewrite (tele_subst _ _ _ _ _ E). reflexivity.
  - destruct mfix; [discriminate|reflexivity].
Qed.

Definition xfrag : T.term -> bool := htest xnode.

Lemma xfrag_lift t n k : xfrag (lift n k t) = xfrag t.
Proof. apply htest_lift, xnode_lift. Qed.
Lemma xfrag_si u t : xfrag (subst_instance u t) = xfrag t.
Proof. exact (htest_subst_instance xnode xnode_si u t). Qed.
Lemma xfrag_subst t s k : forallb xfrag s = true -> xfrag t = true -> xfrag (subst s k t) = true.
Proof. exact (htest_subst xnode xnode_lift (fun _ _ => eq_refl) (fun _ => eq_refl) xnode_subst t s k). Qed.

Lemma pfrag_lift Σ t n k : pfrag Σ (lift n k t) = pfrag Σ t.
Proof.
  destruct (pfrag Σ t) eqn:E.
  - apply pfrag_intro; [rewrite rfrag_lift; apply pfrag_rfrag, E|unfold xfrag in *; rewrite htest_lift by exact xnode_lift; apply (pfrag_xfrag Σ), E].
  - destruct (pfrag Σ (lift n k t)) eqn:E'; [|reflexivity]. rewrite <- E. symmetry. apply pfrag_intro.
    + rewrite <- (rfrag_lift Σ t n k). apply pfrag_rfrag, E'.
    + rewrite <- (htest_lift xnode xnode_lift t n k). apply (pfrag_xfrag Σ), E'.
Qed.

Lemma pfrag_si Σ u t : pfrag Σ (subst_instance u t) = pfrag Σ t.
Proof.
  destruct (pfrag Σ t) eqn:E.
  - apply pfrag_intro; [rewrite rfrag_subst_instance; apply pfrag_rfrag, E|rewrite (htest_subst_instance xnode xnode_si); apply (pfrag_xfrag Σ), E].
  - destruct (pfrag Σ (subst_instance u t)) eqn:E'; [|reflexivity]. rewrite <- E. symmetry. apply pfrag_intro.
    + rewrite <- (rfrag_subst_instance Σ u t). apply pfrag_rfrag, E'.
    + rewrite <- (htest_subst_instance xnode xnode_si u t). apply (pfrag_xfrag Σ), E'.
Qed.

Lemma pfrag_subst Σ t s k : forallb (pfrag Σ) s = true -> pfrag Σ t = true -> pfrag Σ (subst s k t) = true.
Proof.
  intros Hs Ht. apply pfrag_intro.
  - apply rfrag_subst; [|apply pfrag_rfrag, Ht]. rewrite forallb_forall in *. intros x Hx. apply pfrag_rfrag, Hs, Hx.
  - apply (xfrag_subst t s k); [|apply (pfrag_xfrag Σ), Ht]. rewrite forallb_forall in *. intros x Hx. apply (pfrag_xfrag Σ), Hs, Hx.
Qed.

(** [below] *)

Lemma below_htest Σ n t : below Σ n t = htest (below_node Σ n) t.
Proof. unfold below. apply hered_htest. Qed.

Lemma below_node_lift Σ m t n k : below_node Σ m (lift n k t) = below_node Σ m t.
Proof. destruct t; reflexivity. Qed.
Lemma below_node_si Σ m u t : below_node Σ m (subst_instance u t) = below_node Σ m t.
Proof. destruct t; reflexivity. Qed.
Lemma below_node_subst Σ m t s k : (forall n, t <> tRel n) -> (forall f args, t <> tApp f args) ->
  below_node Σ m t = true -> below_node Σ m (subst s k t) = true.
Proof. intros Hr Ha. destruct t; cbn; auto; exfalso; [eapply Hr|eapply Ha]; reflexivity. Qed.

Lemma below_lift Σ m t n k : below Σ m (lift n k t) = below Σ m t.
Proof. rewrite !below_htest. apply htest_lift, below_node_lift. Qed.
Lemma below_si Σ m u t : below Σ m (subst_instance u t) = below Σ m t.
Proof. rewrite !below_htest. apply (htest_subst_instance _ (below_node_si Σ m)). Qed.
Lemma below_subst Σ m t s k : forallb (below Σ m) s = true -> below Σ m t = true -> below Σ m (subst s k t) = true.
Proof.
  rewrite !below_htest. intros Hs. apply (htest_subst _ (below_node_lift Σ m) (fun _ _ => eq_refl) (fun _ => eq_refl)
    (below_node_subst Σ m)).
  rewrite forallb_forall in *. intros x Hx. rewrite <- below_htest. apply Hs, Hx.
Qed.

(** [refs] (WP-FFix) *)

Lemma refs_htest Σ nc ni t : refs Σ nc ni t = htest (refs_node Σ nc ni) t.
Proof. unfold refs. apply hered_htest. Qed.

Lemma refs_node_lift Σ nc ni t n k : refs_node Σ nc ni (lift n k t) = refs_node Σ nc ni t.
Proof. destruct t; reflexivity. Qed.
Lemma refs_node_si Σ nc ni u t : refs_node Σ nc ni (subst_instance u t) = refs_node Σ nc ni t.
Proof. destruct t; reflexivity. Qed.
Lemma refs_node_subst Σ nc ni t s k : (forall n, t <> tRel n) -> (forall f args, t <> tApp f args) ->
  refs_node Σ nc ni t = true -> refs_node Σ nc ni (subst s k t) = true.
Proof. intros Hr Ha. destruct t; cbn; auto; exfalso; [eapply Hr|eapply Ha]; reflexivity. Qed.

Lemma refs_lift Σ nc ni t n k : refs Σ nc ni (lift n k t) = refs Σ nc ni t.
Proof. rewrite !refs_htest. apply htest_lift, refs_node_lift. Qed.
Lemma refs_si Σ nc ni u t : refs Σ nc ni (subst_instance u t) = refs Σ nc ni t.
Proof. rewrite !refs_htest. apply (htest_subst_instance _ (refs_node_si Σ nc ni)). Qed.
Lemma refs_subst Σ nc ni t s k : forallb (refs Σ nc ni) s = true -> refs Σ nc ni t = true -> refs Σ nc ni (subst s k t) = true.
Proof.
  rewrite !refs_htest. intros Hs. apply (htest_subst _ (refs_node_lift Σ nc ni) (fun _ _ => eq_refl) (fun _ => eq_refl)
    (refs_node_subst Σ nc ni)).
  rewrite forallb_forall in *. intros x Hx. rewrite <- refs_htest. apply Hs, Hx.
Qed.

(** The positions of a context's terms in [ctx_dterms]. *)
Lemma ctx_dterms_pos np : forall (ctx : E.context) pre d post,
  ctx = pre ++ d :: post ->
  In ((#|post| + np)%nat, d.(B.decl_type)) (ctx_dterms np ctx) /\
  forall b, d.(B.decl_body) = Some b -> In ((#|post| + np)%nat, b) (ctx_dterms np ctx).
Proof.
  induction ctx as [|d0 ctx IH]; intros pre d post E; [destruct pre; discriminate|].
  destruct pre as [|x pre]; cbn in E; injection E as E1 E2.
  - subst d0 ctx. cbn. split.
    + apply in_app_iff. right. left. reflexivity.
    + intros b Hb. rewrite Hb. apply in_app_iff. left. left. reflexivity.
  - destruct (IH pre d post E2) as [A B]. cbn. split.
    + apply in_app_iff. right. right. exact A.
    + intros b Hb. apply in_app_iff. right. right. exact (B b Hb).
Qed.

(** ** 3. The raw conditions and [env_front] *)

Record env_raw (Σ : E.global_declarations) : Prop := {
  er_const : forall c cb b, lz_lookup Σ c = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some b ->
    pfrag Σ b = true /\ T.closedn 0 b = true /\ below Σ (ilev Σ c) b = true;
  er_params : forall ind md id, tred_inductive Σ ind = Some (md, id) ->
    forall pre d post b, md.(E.ind_params) = pre ++ d :: post -> d.(B.decl_body) = Some b ->
    pfrag Σ b = true /\ T.closedn #|post| b = true /\ below Σ (ilev Σ (inductive_mind ind)) b = true;
  er_args : forall ind md id cd, tred_inductive Σ ind = Some (md, id) -> In cd id.(E.ind_ctors) ->
    forall pre d post b, cd.(E.cstr_args) = pre ++ d :: post -> d.(B.decl_body) = Some b ->
    pfrag Σ b = true /\ T.closedn (#|post| + #|md.(E.ind_params)| + #|md.(E.ind_bodies)|) b = true /\
    below Σ (ilev Σ (inductive_mind ind)) b = true;
  (** the references of the declared terms (WP-FFix) *)
  er_crefs : forall c cb, lz_lookup Σ c = Some (E.ConstantDecl cb) ->
    refs Σ (ilev Σ c) (ilev Σ c) cb.(E.cst_type) = true /\
    forall b, cb.(E.cst_body) = Some b -> refs Σ (ilev Σ c) (ilev Σ c) b = true;
  er_irefs : forall ind md id, tred_inductive Σ ind = Some (md, id) -> forall d t, In (d, t) (ind_dterms md id) ->
    refs Σ (ilev Σ (inductive_mind ind)) (S (ilev Σ (inductive_mind ind))) t = true
}.

Definition ctx_raw (Σ : E.global_declarations) (Γ : E.context) : Prop :=
  forall j d b, nth_error Γ j = Some d -> d.(B.decl_body) = Some b -> pfrag Σ b = true.

Lemma tsc_pos s k : forall (ctx : E.context) pre' d' post', tred_subst_context s k ctx = pre' ++ d' :: post' ->
  exists pre d post, ctx = pre ++ d :: post /\ #|post| = #|post'| /\
    d'.(B.decl_body) = option_map (subst s (#|post| + k)) d.(B.decl_body).
Proof.
  induction ctx as [|d0 ctx IH]; intros pre' d' post' E; cbn in E; [destruct pre'; discriminate|].
  destruct pre' as [|x pre']; cbn in E; injection E as E1 E2.
  - subst d' post'. exists [], d0, ctx. rewrite length_tred_subst_context. auto.
  - destruct (IH _ _ _ E2) as (pre & d & post & -> & Hl & Hb). exists (d0 :: pre), d, post. auto.
Qed.

Lemma map_context_pos (f : T.term -> T.term) : forall (ctx : E.context) pre' d' post', B.map_context f ctx = pre' ++ d' :: post' ->
  exists pre d post, ctx = pre ++ d :: post /\ #|post| = #|post'| /\ d'.(B.decl_body) = option_map f d.(B.decl_body).
Proof.
  induction ctx as [|d0 ctx IH]; intros pre' d' post' E; cbn in E; [destruct pre'; discriminate|].
  destruct pre' as [|x pre']; cbn in E; injection E as E1 E2.
  - subst d' post'. exists [], d0, ctx. unfold B.map_context in *. rewrite length_map. destruct d0; auto.
  - destruct (IH _ _ _ E2) as (pre & d & post & -> & Hl & Hb). exists (d0 :: pre), d, post. auto.
Qed.

Lemma names_pos : forall names (ctx Δ : E.context) pre' d' post', tred_context_names names ctx = Some Δ -> Δ = pre' ++ d' :: post' ->
  exists pre d post, ctx = pre ++ d :: post /\ #|post| = #|post'| /\ d'.(B.decl_body) = d.(B.decl_body).
Proof.
  induction names as [|na names IH]; intros [|d0 ctx] Δ pre' d' post' H E; cbn in H; try discriminate.
  - injection H as <-. destruct pre'; discriminate.
  - destruct (tred_context_names names ctx) as [Δ'|] eqn:En; cbn in H; [|discriminate]. injection H as <-.
    destruct pre' as [|x pre']; cbn in E; injection E as E1 E2.
    + subst d' post'. exists [], d0, ctx. pose proof (tred_context_names_some names ctx) as Hs. rewrite En in Hs.
      cbn in Hs. symmetry in Hs. apply Nat.eqb_eq in Hs. split; [reflexivity|].
      split; [|reflexivity]. revert Hs En. clear. revert ctx Δ'. induction names as [|n names IH]; intros [|d ctx] Δ' Hs En; cbn in *;
        try discriminate; [injection En as <-; reflexivity|].
      destruct (tred_context_names names ctx) as [Δ''|] eqn:E'; cbn in En; [|discriminate]. injection En as <-. cbn. f_equal. eauto.
    + destruct (IH _ _ _ _ _ En E2) as (pre & d & post & -> & Hl & Hb). exists (d0 :: pre), d, post. auto.
Qed.

Lemma rev_pos {X} (l : list X) i x : nth_error (List.rev l) i = Some x -> exists pre post, l = pre ++ x :: post /\ #|post| = i.
Proof.
  intros H. apply nth_error_split in H as (l1 & l2 & E & Hl). exists (List.rev l2), (List.rev l1).
  rewrite <- (rev_involutive l), E, rev_app_distr. cbn. rewrite <- app_assoc. split; [reflexivity|]. rewrite List.length_rev. exact Hl.
Qed.

Lemma tcvo_inv (Q : T.term -> Prop) : forall (L : E.context) (vals0 args vals rest : list T.term),
  (forall v, In v vals0 -> Q v) -> (forall a, In a args -> Q a) ->
  (forall i (d : E.context_decl) b vs, nth_error L i = Some d -> d.(B.decl_body) = Some b -> #|vs| = #|vals0| + i -> (forall v, In v vs -> Q v) -> Q (subst0 vs b)) ->
  tred_context_values_outer L vals0 args = Some (vals, rest) -> (forall v, In v vals -> Q v) /\ #|vals| = #|vals0| + #|L|.
Proof.
  induction L as [|d L IH]; intros vals0 args vals rest H0 Ha HL E; cbn in E.
  - injection E as <- <-. split; [exact H0|cbn; lia].
  - destruct (B.decl_body d) as [b|] eqn:Eb.
    + destruct (IH (subst0 vals0 b :: vals0) args vals rest) as [A B]; auto.
      * intros v [<-|Hv]; [apply (HL 0 d b vals0 eq_refl Eb ltac:(lia) H0)|auto].
      * intros i d' b' vs Hi Hb' Hl Hv. apply (HL (S i) d' b' vs Hi Hb'); [cbn in Hl; lia|exact Hv].
      * split; [exact A|cbn in B |- *; lia].
    + destruct args as [|a args]; [discriminate|].
      destruct (IH (a :: vals0) args vals rest) as [A B]; auto.
      * intros v [<-|Hv]; [apply Ha; left; reflexivity|auto].
      * intros v Hv. apply Ha. right. exact Hv.
      * intros i d' b' vs Hi Hb' Hl Hv. apply (HL (S i) d' b' vs Hi Hb'); [cbn in Hl; lia|exact Hv].
      * split; [exact A|cbn in B |- *; lia].
Qed.

Lemma tcv_inv (Q : T.term -> Prop) (ctx : E.context) (args vals : list T.term) : tred_context_values ctx args = Some vals ->
  (forall a, In a args -> Q a) ->
  (forall pre (d : E.context_decl) post b vs, ctx = pre ++ d :: post -> d.(B.decl_body) = Some b -> #|vs| = #|post| -> (forall v, In v vs -> Q v) ->
     Q (subst0 vs b)) ->
  (forall v, In v vals -> Q v) /\ #|vals| = #|ctx|.
Proof.
  unfold tred_context_values. destruct (tred_context_values_outer (List.rev ctx) [] args) as [[v r]|] eqn:E; [|discriminate].
  destruct r; [|discriminate]. intros [= <-] Ha HC.
  destruct (tcvo_inv Q (List.rev ctx) [] args v [] ltac:(intros ? []) Ha) as [A B]; [|exact E|].
  - intros i d b vs Hi Hb Hl Hv. destruct (rev_pos ctx i d Hi) as (pre & post & Ec & Hp).
    apply (HC pre d post b vs Ec Hb ltac:(cbn in Hl; lia) Hv).
  - split; [exact A|rewrite B, List.length_rev; reflexivity].
Qed.

Lemma view_go_in ind u md id pars : forall brs k ctxs ctx, view_go ind u md id pars k brs = Some ctxs -> In ctx ctxs ->
  exists k' cd br fields, nth_error id.(E.ind_ctors) k' = Some cd /\ In br brs /\
    lz_fields_context ind u md cd pars br.(T.bcontext) = Some fields /\
    ctx = map (fun d => (d.(B.decl_name), d.(B.decl_body))) fields.
Proof.
  induction brs as [|br brs IH]; intros k ctxs ctx H Hin; cbn in H.
  - injection H as <-. destruct Hin.
  - destruct (nth_error (E.ind_ctors id) k) as [cd|] eqn:Ec; [|discriminate].
    destruct (lz_fields_context ind u md cd pars (T.bcontext br)) as [fields|] eqn:Ef; [|discriminate].
    destruct (view_go ind u md id pars (S k) brs) as [rest|] eqn:Er; [|discriminate]. injection H as <-.
    destruct Hin as [<-|Hin].
    + exists k, cd, br, fields. split; [exact Ec|split; [left; reflexivity|split; [exact Ef|reflexivity]]].
    + destruct (IH _ _ _ Er Hin) as (k' & cd' & br' & f' & A & B & C & D). exists k', cd', br', f'. split; [exact A|split; [right; exact B|split; [exact C|exact D]]].
Qed.

Lemma pair_pos (fields : E.context) pre na b post :
  map (fun d => (d.(B.decl_name), d.(B.decl_body))) fields = pre ++ (na, Some b) :: post ->
  exists pre' d post', fields = pre' ++ d :: post' /\ #|post'| = #|post| /\ d.(B.decl_body) = Some b.
Proof.
  revert pre. induction fields as [|d0 fields IH]; intros pre E; cbn in E; [destruct pre; discriminate|].
  destruct pre as [|x pre]; cbn in E.
  - injection E as _ Eb E2. exists [], d0, fields. rewrite <- E2, length_map. auto.
  - injection E as _ E2. destruct (IH _ E2) as (pre' & d & post' & -> & Hl & Hb). exists (d0 :: pre'), d, post'. auto.
Qed.

Lemma lz_param_rels_ok Σ nI n m : forall v, In v (lz_param_rels n m) ->
  pfrag Σ v = true /\ T.closedn (n + m) v = true /\ below Σ nI v = true.
Proof.
  intros v Hv. unfold lz_param_rels in Hv. apply in_rev in Hv. apply in_map_iff in Hv as (k & <- & Hk). apply in_seq in Hk.
  split; [reflexivity|split; [cbn; apply Nat.ltb_lt; lia|reflexivity]].
Qed.

Lemma block_values_ok Σ nI kn u bodies : forall v, In v (tred_block_values kn u bodies) ->
  pfrag Σ v = true /\ T.closedn 0 v = true /\ below Σ nI v = true.
Proof.
  intros v Hv. unfold tred_block_values in Hv. apply in_rev in Hv. unfold mapi in Hv.
  assert (H : forall (l : list E.one_inductive_body) k, In v (mapi_rec (fun i _ => T.tInd (mkInd kn i) u) l k) ->
    exists i, v = T.tInd (mkInd kn i) u).
  { induction l as [|x l IH]; intros k H; cbn in H; [destruct H|]. destruct H as [<-|H]; eauto. }
  destruct (H _ _ Hv) as [i ->]. repeat split.
Qed.

Lemma length_block_values kn u bodies : #|tred_block_values kn u bodies| = #|bodies|.
Proof. unfold tred_block_values. rewrite List.length_rev, mapi_length. reflexivity. Qed.

Lemma closedn_fields_body (values blk : list T.term) inst b6 np nparams nbodies a6 a4 c :
  forallb (T.closedn np) values = true -> forallb (T.closedn 0) blk = true ->
  #|values| = nparams -> #|blk| = nbodies -> a6 = a4 -> a4 = c ->
  T.closedn (a6 + nparams + nbodies) b6 = true ->
  T.closedn (c + np) (subst values (a4 + 0) (subst_instance inst (subst blk (a6 + nparams) b6))) = true.
Proof.
  intros Hv Hb Lv Lb E1 E2 Hc. subst a6 a4. rewrite Nat.add_0_r.
  apply (closedn_subst_gen _ _ c np); [exact Hv|]. rewrite closedn_subst_instance, Lv.
  pose proof (closedn_subst_gen b6 blk (c + nparams) 0 Hb) as X. rewrite Nat.add_0_r, Lb in X. apply X, Hc.
Qed.

Section Raw.
Variable Σ : E.global_declarations.
Hypothesis HR : env_raw Σ.

Theorem raw_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
  forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
  tsyn b = true /\ T.closedn (#|post| + (#|p.(T.pparams)| + #|case_indices p|)) b = true /\
  below Σ (ilev Σ (inductive_mind ci.(ci_ind))) b = true.
Proof.
  intros ci p brs ctxs Hcv ctx Hctx pre na b post Ectx.
  rewrite case_view_go in Hcv. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|] eqn:Ei; [|discriminate].
  destruct (E.ind_relevance id); [|discriminate].
  destruct (view_go_in _ _ _ _ _ _ _ _ _ Hcv Hctx) as (k & cd & br & fields & Ecd & _ & Ef & ->).
  apply pair_pos in Ectx as (pre1 & d1 & post1 & Efl & Hl1 & Hb1).
  set (np := #|T.pparams p| + #|case_indices p|). set (nI := ilev Σ (inductive_mind (ci_ind ci))).
  set (Q := fun v => pfrag Σ v = true /\ T.closedn np v = true /\ below Σ nI v = true).
  rewrite lz_fields_context_eq in Ef. unfold tred_branch_context, tred_parameter_values in Ef.
  destruct (tred_context_values (B.map_context (subst_instance (T.puinst p)) (E.ind_params md))
              (lz_param_rels #|T.pparams p| #|case_indices p|)) as [values|] eqn:Ev; [|discriminate].
  destruct (tcv_inv Q _ _ _ Ev) as [HV LV].
  { intros a Ha. destruct (lz_param_rels_ok Σ nI _ _ a Ha) as (A & B & C). split; [exact A|split; [|exact C]].
    unfold np. exact B. }
  { intros pre0 d0 post0 b0 vs E0 Hb0 Lvs Hvs. apply map_context_pos in E0 as (pre2 & d2 & post2 & E2 & L2 & B2).
    rewrite Hb0 in B2. destruct (B.decl_body d2) as [b2|] eqn:Eb2; cbn in B2; [|discriminate]. injection B2 as B2. subst b0.
    destruct (er_params _ HR _ _ _ Ei pre2 d2 post2 b2 E2 Eb2) as (P1 & P2 & P3).
    split; [|split].
    - apply pfrag_subst; [apply forallb_forall; intros v Hv; apply Hvs, Hv|rewrite pfrag_si; exact P1].
    - apply (closedn_subst_gen _ _ 0 np); [apply forallb_forall; intros v Hv; apply Hvs, Hv|].
      cbn. rewrite closedn_subst_instance. rewrite (eq_trans L2 (eq_sym Lvs)) in P2. exact P2.
    - apply below_subst; [apply forallb_forall; intros v Hv; apply Hvs, Hv|rewrite below_si; exact P3]. }
  unfold B.map_context in LV. rewrite length_map in LV.
  apply (names_pos _ _ _ _ _ _ Ef Efl) in Ectx || idtac.
  destruct (names_pos _ _ _ pre1 d1 post1 Ef Efl) as (pre3 & d3 & post3 & E3 & L3 & B3).
  destruct (tsc_pos _ _ _ _ _ _ E3) as (pre4 & d4 & post4 & E4 & L4 & B4).
  destruct (map_context_pos _ _ _ _ _ E4) as (pre5 & d5 & post5 & E5 & L5 & B5).
  destruct (tsc_pos _ _ _ _ _ _ E5) as (pre6 & d6 & post6 & E6 & L6 & B6).
  rewrite <- B3, Hb1 in B4. rewrite B5, B6 in B4.
  destruct (B.decl_body d6) as [b6|] eqn:Eb6; cbn in B4; [|discriminate]. injection B4 as ->.
  destruct (er_args _ HR _ _ _ cd Ei (nth_error_In _ _ Ecd) pre6 d6 post6 b6 E6 Eb6) as (A1 & A2 & A3).
  pose proof (eq_trans L4 (eq_trans L3 Hl1)) as H4.
  pose proof (eq_trans L6 L5) as H64.
  assert (HB : forall v, In v (tred_block_values (inductive_mind (ci_ind ci)) (tred_abstract_instance md) (E.ind_bodies md)) ->
    pfrag Σ v = true /\ T.closedn 0 v = true /\ below Σ nI v = true) by apply block_values_ok.
  split; [|split].
  - apply (pfrag_tsyn Σ). apply pfrag_subst; [apply forallb_forall; intros v Hv; apply HV, Hv|].
    rewrite pfrag_si. apply pfrag_subst; [apply forallb_forall; intros v Hv; apply HB, Hv|exact A1].
  - eapply closedn_fields_body; [| |exact LV|exact (length_block_values _ _ _)|exact H64|exact H4|exact A2].
    + apply forallb_forall. intros v Hv. apply HV, Hv.
    + apply forallb_forall. intros v Hv. apply HB, Hv.
  - apply below_subst; [apply forallb_forall; intros v Hv; apply HV, Hv|].
    rewrite below_si. apply below_subst; [apply forallb_forall; intros v Hv; apply HB, Hv|exact A3].
Qed.

(** The view's let bodies keep the references of the declaration's
    (WP-FFix). *)
Theorem raw_view_refs : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
  forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
  refs Σ (ilev Σ (inductive_mind ci.(ci_ind))) (S (ilev Σ (inductive_mind ci.(ci_ind)))) b = true.
Proof.
  intros ci p brs ctxs Hcv ctx Hctx pre na b post Ectx.
  rewrite case_view_go in Hcv. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|] eqn:Ei; [|discriminate].
  destruct (E.ind_relevance id); [|discriminate].
  destruct (view_go_in _ _ _ _ _ _ _ _ _ Hcv Hctx) as (k & cd & br & fields & Ecd & _ & Ef & ->).
  apply pair_pos in Ectx as (pre1 & d1 & post1 & Efl & Hl1 & Hb1).
  set (nI := ilev Σ (inductive_mind (ci_ind ci))).
  set (Q := fun v => refs Σ nI (S nI) v = true).
  rewrite lz_fields_context_eq in Ef. unfold tred_branch_context, tred_parameter_values in Ef.
  destruct (tred_context_values (B.map_context (subst_instance (T.puinst p)) (E.ind_params md))
              (lz_param_rels #|T.pparams p| #|case_indices p|)) as [values|] eqn:Ev; [|discriminate].
  destruct (tcv_inv Q _ _ _ Ev) as [HV LV].
  { intros a Ha. unfold lz_param_rels in Ha. apply in_rev in Ha. apply in_map_iff in Ha as (k' & <- & _). reflexivity. }
  { intros pre0 d0 post0 b0 vs E0 Hb0 Lvs Hvs. apply map_context_pos in E0 as (pre2 & d2 & post2 & E2 & L2 & B2).
    rewrite Hb0 in B2. destruct (B.decl_body d2) as [b2|] eqn:Eb2; cbn in B2; [|discriminate]. injection B2 as B2. subst b0.
    apply refs_subst; [apply forallb_forall; intros v Hv; apply Hvs, Hv|rewrite refs_si].
    refine (er_irefs _ HR _ _ _ Ei _ _ _). unfold ind_dterms. right. apply in_app_iff. left.
    exact (proj2 (ctx_dterms_pos 0 _ _ _ _ E2) b2 Eb2). }
  destruct (names_pos _ _ _ pre1 d1 post1 Ef Efl) as (pre3 & d3 & post3 & E3 & L3 & B3).
  destruct (tsc_pos _ _ _ _ _ _ E3) as (pre4 & d4 & post4 & E4 & L4 & B4).
  destruct (map_context_pos _ _ _ _ _ E4) as (pre5 & d5 & post5 & E5 & L5 & B5).
  destruct (tsc_pos _ _ _ _ _ _ E5) as (pre6 & d6 & post6 & E6 & L6 & B6).
  rewrite <- B3, Hb1 in B4. rewrite B5, B6 in B4.
  destruct (B.decl_body d6) as [b6|] eqn:Eb6; cbn in B4; [|discriminate]. injection B4 as ->.
  assert (A1 : refs Σ nI (S nI) b6 = true).
  { refine (er_irefs _ HR _ _ _ Ei _ _ _). unfold ind_dterms. right. rewrite !in_app_iff. right. right. left.
    apply in_concat. eexists. split; [apply in_map_iff; exists cd; split; [reflexivity|exact (nth_error_In _ _ Ecd)]|].
    right. apply in_app_iff. left. exact (proj2 (ctx_dterms_pos _ _ _ _ _ E6) b6 Eb6). }
  assert (HB : forall v, In v (tred_block_values (inductive_mind (ci_ind ci)) (tred_abstract_instance md) (E.ind_bodies md)) -> Q v).
  { intros v Hv. unfold tred_block_values in Hv. apply in_rev in Hv. unfold mapi in Hv.
    assert (H : forall (l : list E.one_inductive_body) k, In v (mapi_rec (fun i _ => T.tInd (mkInd (inductive_mind (ci_ind ci)) i) (tred_abstract_instance md)) l k) ->
      exists i, v = T.tInd (mkInd (inductive_mind (ci_ind ci)) i) (tred_abstract_instance md)).
    { induction l as [|x l IH]; intros k' H; cbn in H; [destruct H|]. destruct H as [<-|H]; eauto. }
    destruct (H _ _ Hv) as [i ->]. unfold Q, refs. cbn. rewrite andb_true_r. apply Nat.ltb_lt. lia. }
  apply refs_subst; [apply forallb_forall; intros v Hv; apply HV, Hv|].
  rewrite refs_si. apply refs_subst; [apply forallb_forall; intros v Hv; apply HB, Hv|exact A1].
Qed.

End Raw.

Lemma bodies_pos (ctx : E.context) (P : T.term -> Prop) :
  (forall pre d post b, ctx = pre ++ d :: post -> d.(B.decl_body) = Some b -> P b) ->
  forall b, In (Some b) (bodies ctx) -> P b.
Proof.
  intros H b Hb. unfold bodies in Hb. apply in_map_iff in Hb as (d & Eb & Hd). apply in_split in Hd as (pre & post & E).
  exact (H pre d post b E Eb).
Qed.

Lemma bclosed_pos k (ctx : E.context) :
  (forall pre d post b, ctx = pre ++ d :: post -> d.(B.decl_body) = Some b -> T.closedn (#|post| + k) b = true) ->
  bclosed k (bodies ctx) = true.
Proof.
  induction ctx as [|d ctx IH]; intros H; [reflexivity|]. change (bodies (d :: ctx)) with (B.decl_body d :: bodies ctx).
  cbn [bclosed]. rewrite IH.
  - cbn [andb]. destruct (B.decl_body d) as [b|] eqn:Eb; [|reflexivity]. unfold bodies. rewrite length_map. apply (H [] d ctx b eq_refl Eb).
  - intros pre d' post b E Eb. apply (H (d :: pre) d' post b); [rewrite E; reflexivity|exact Eb].
Qed.

Lemma brfrag_pos Σ (ctx : E.context) :
  (forall pre d post b, ctx = pre ++ d :: post -> d.(B.decl_body) = Some b -> pfrag Σ b = true) ->
  brfrag Σ (bodies ctx) = true.
Proof.
  intros H. unfold brfrag. apply forallb_forall. intros [b|] Hb; [|reflexivity].
  apply pfrag_rfrag. apply (bodies_pos ctx (fun b => pfrag Σ b = true) H b Hb).
Qed.

(** The raw conditions give [env_front]. *)
Theorem env_raw_front Σ Γ : env_raw Σ -> ctx_raw Σ Γ -> env_front Σ Γ.
Proof.
  intros HR HG. split.
  - intros c cb b u Hc Hb. destruct (er_const _ HR c cb b Hc Hb) as (A & B & C).
    rewrite pfrag_si, closedn_subst_instance, below_si. auto.
  - intros j d b Ej Eb. rewrite pfrag_lift. apply (HG j d b Ej Eb).
  - apply raw_view, HR.
  - intros ind md id Hi. split; [|split].
    + apply bclosed_pos. intros pre d post b E Eb. rewrite Nat.add_0_r. apply (er_params _ HR ind md id Hi pre d post b E Eb).
    + apply brfrag_pos. intros pre d post b E Eb. apply (er_params _ HR ind md id Hi pre d post b E Eb).
    + intros cd Hcd. split.
      * apply bclosed_pos. intros pre d post b E Eb. rewrite Nat.add_assoc.
        apply (er_args _ HR ind md id cd Hi Hcd pre d post b E Eb).
      * apply brfrag_pos. intros pre d post b E Eb. apply (er_args _ HR ind md id cd Hi Hcd pre d post b E Eb).
  - intros c cb u Hc. destruct (er_crefs _ HR c cb Hc) as [A B]. rewrite !refs_si. split; [exact A|intros b Hb; rewrite refs_si; exact (B b Hb)].
  - intros i md id u Hi d t Ht. rewrite refs_si. exact (er_irefs _ HR i md id Hi d t Ht).
  - apply raw_view_refs, HR.
Qed.

(** ** No cofixpoints (W-PLAN §14)

    The spec's [request_cofree] (no [tCoFix] in the declarations, the
    context and the goal) gives the front end's [csyn] side conditions:
    [env_csyn] for the declarations (constant bodies, and the case views'
    let bodies, built from parameter and constructor-argument bodies by
    substitution), [csyn] for the context's lifted bodies and the goal. *)

Section Cofree.
Local Notation cofree := EngineSpec.cofree.

Lemma cofree_node_lift t n k : EngineSpec.cofree_node (lift n k t) = EngineSpec.cofree_node t.
Proof. destruct t; reflexivity. Qed.
Lemma cofree_node_si u t : EngineSpec.cofree_node (subst_instance u t) = EngineSpec.cofree_node t.
Proof. destruct t; reflexivity. Qed.
Lemma cofree_node_subst t s k : (forall n, t <> tRel n) -> (forall f args, t <> tApp f args) ->
  EngineSpec.cofree_node t = true -> EngineSpec.cofree_node (subst s k t) = true.
Proof. intros Hr Ha. destruct t; cbn; auto; exfalso; [eapply Hr|eapply Ha]; reflexivity. Qed.

Lemma cofree_lift t n k : cofree (lift n k t) = cofree t.
Proof. apply htest_lift, cofree_node_lift. Qed.
Lemma cofree_si u t : cofree (subst_instance u t) = cofree t.
Proof. exact (htest_subst_instance _ cofree_node_si u t). Qed.
Lemma cofree_subst t s k : forallb cofree s = true -> cofree t = true -> cofree (subst s k t) = true.
Proof. exact (htest_subst _ cofree_node_lift (fun _ _ => eq_refl) (fun _ => eq_refl) cofree_node_subst t s k). Qed.

Lemma csyn_intro t : tsyn t = true -> cofree t = true -> csyn t = true.
Proof.
  intros Ht Hc. unfold csyn. rewrite hered_htest. unfold tsyn in Ht. rewrite hered_htest in Ht.
  refine (htest_impl (fun u => tsyn_node u && EngineSpec.cofree_node u) _ _ t (htest_and_intro _ _ t Ht Hc)).
  intros u Hu. destruct u; cbn in Hu |- *; rewrite ?andb_true_r in Hu; exact Hu.
Qed.

Lemma tred_lookup_In Σ kn d : tred_lookup Σ kn = Some d -> In (kn, d) Σ.
Proof.
  induction Σ as [|[name d0] Σ IH]; cbn; [discriminate|].
  destruct (eqb_spec name kn) as [->|_]; [intros [= ->]; left; reflexivity|intros H; right; exact (IH H)].
Qed.

Lemma tred_inductive_cofree Σ ind md id : EngineSpec.decls_cofree Σ -> tred_inductive Σ ind = Some (md, id) ->
  EngineSpec.ctx_cofree md.(E.ind_params) /\
  forall cd, In cd id.(E.ind_ctors) -> EngineSpec.ctx_cofree cd.(E.cstr_args).
Proof.
  intros HC Hi. unfold tred_inductive in Hi. destruct (tred_lookup Σ (inductive_mind ind)) as [[|md']|] eqn:El; try discriminate.
  destruct (nth_error (E.ind_bodies md') (inductive_ind ind)) as [id'|] eqn:Ei; cbn in Hi; [|discriminate].
  injection Hi as <- <-. destruct (HC _ _ (tred_lookup_In _ _ _ El)) as [Hp Ha].
  split; [exact Hp|]. intros cd Hcd. exact (Ha id' cd (nth_error_In _ _ Ei) Hcd).
Qed.

Variable Σ : E.global_declarations.
Hypothesis HR : env_raw Σ.
Hypothesis HC : EngineSpec.decls_cofree Σ.

Theorem cofree_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
  forall pre na b post, ctx = pre ++ (na, Some b) :: post -> cofree b = true.
Proof.
  intros ci p brs ctxs Hcv ctx Hctx pre na b post Ectx.
  rewrite case_view_go in Hcv. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|] eqn:Ei; [|discriminate].
  destruct (tred_inductive_cofree _ _ _ _ HC Ei) as [Cp Ca].
  destruct (E.ind_relevance id); [|discriminate].
  destruct (view_go_in _ _ _ _ _ _ _ _ _ Hcv Hctx) as (k & cd & br & fields & Ecd & _ & Ef & ->).
  apply pair_pos in Ectx as (pre1 & d1 & post1 & Efl & Hl1 & Hb1).
  set (Q := fun v => cofree v = true).
  rewrite lz_fields_context_eq in Ef. unfold tred_branch_context, tred_parameter_values in Ef.
  destruct (tred_context_values (B.map_context (subst_instance (T.puinst p)) (E.ind_params md))
              (lz_param_rels #|T.pparams p| #|case_indices p|)) as [values|] eqn:Ev; [|discriminate].
  destruct (tcv_inv Q _ _ _ Ev) as [HV LV].
  { intros a Ha. unfold lz_param_rels in Ha. apply in_rev in Ha. apply in_map_iff in Ha as (j & <- & _). reflexivity. }
  { intros pre0 d0 post0 b0 vs E0 Hb0 Lvs Hvs. apply map_context_pos in E0 as (pre2 & d2 & post2 & E2 & L2 & B2).
    rewrite Hb0 in B2. destruct (B.decl_body d2) as [b2|] eqn:Eb2; cbn in B2; [|discriminate]. injection B2 as B2. subst b0.
    apply cofree_subst; [apply forallb_forall; intros v Hv; apply Hvs, Hv|rewrite cofree_si].
    apply (Cp d2 b2); [rewrite E2; apply in_elt|exact Eb2]. }
  destruct (names_pos _ _ _ pre1 d1 post1 Ef Efl) as (pre3 & d3 & post3 & E3 & L3 & B3).
  destruct (tsc_pos _ _ _ _ _ _ E3) as (pre4 & d4 & post4 & E4 & L4 & B4).
  destruct (map_context_pos _ _ _ _ _ E4) as (pre5 & d5 & post5 & E5 & L5 & B5).
  destruct (tsc_pos _ _ _ _ _ _ E5) as (pre6 & d6 & post6 & E6 & L6 & B6).
  rewrite <- B3, Hb1 in B4. rewrite B5, B6 in B4.
  destruct (B.decl_body d6) as [b6|] eqn:Eb6; cbn in B4; [|discriminate]. injection B4 as ->.
  assert (A1 : cofree b6 = true) by (apply (Ca cd (nth_error_In _ _ Ecd) d6 b6); [rewrite E6; apply in_elt|exact Eb6]).
  assert (HB : forall v, In v (tred_block_values (inductive_mind (ci_ind ci)) (tred_abstract_instance md) (E.ind_bodies md)) ->
    cofree v = true).
  { intros v Hv. unfold tred_block_values in Hv. apply in_rev in Hv. unfold mapi in Hv.
    assert (H : forall (l : list E.one_inductive_body) k, In v (mapi_rec (fun i _ => T.tInd (mkInd (inductive_mind (ci_ind ci)) i) (tred_abstract_instance md)) l k) ->
      exists i, v = T.tInd (mkInd (inductive_mind (ci_ind ci)) i) (tred_abstract_instance md)).
    { induction l as [|x l IH]; intros k' H; cbn in H; [destruct H|]. destruct H as [<-|H]; eauto. }
    destruct (H _ _ Hv) as [i ->]. reflexivity. }
  apply cofree_subst; [apply forallb_forall; intros v Hv; apply HV, Hv|].
  rewrite cofree_si. apply cofree_subst; [apply forallb_forall; intros v Hv; apply HB, Hv|exact A1].
Qed.

(** The declarations' side condition of the front end. *)
Theorem env_csyn_cofree : env_csyn Σ.
Proof.
  split.
  - intros c cb b u Hc Hb. apply csyn_intro.
    + apply (pfrag_tsyn Σ). rewrite pfrag_si. exact (proj1 (er_const _ HR c cb b Hc Hb)).
    + rewrite cofree_si. exact (HC _ _ (tred_lookup_In _ _ _ Hc) b Hb).
  - intros ci p brs ctxs Hcv ctx Hctx pre na b post E. apply csyn_intro.
    + exact (proj1 (raw_view Σ HR ci p brs ctxs Hcv ctx Hctx pre na b post E)).
    + exact (cofree_view ci p brs ctxs Hcv ctx Hctx pre na b post E).
Qed.

End Cofree.

(** A cofix-free request on a raw environment meets the front end's
    [front_cofree] (the totality premise, W-PLAN §14). *)
Lemma front_cofree_of Σ Γ t : env_raw Σ -> env_front Σ Γ -> pfrag Σ t = true ->
  EngineSpec.request_cofree Σ Γ [t] -> front_cofree Σ Γ t.
Proof.
  intros HR HE Ht (HD & HG & Hc). cbn in Hc. rewrite andb_true_r in Hc.
  split; [exact (env_csyn_cofree Σ HR HD)|split].
  - intros j d b Ej Eb. apply csyn_intro.
    + apply (pfrag_tsyn Σ), (ef_hyp _ _ HE j d b Ej Eb).
    + rewrite cofree_lift. exact (HG d b (nth_error_In _ _ Ej) Eb).
  - apply csyn_intro; [apply (pfrag_tsyn Σ), Ht|exact Hc].
Qed.

(** The engines' goal (the request's terms under a sort head) is
    cofix-free when the terms are. *)
Lemma request_cofree_goal Σ Γ s ts : EngineSpec.request_cofree Σ Γ ts ->
  EngineSpec.request_cofree Σ Γ
    [match ts with [] => Ast.tSort s | _ => Ast.tApp (Ast.tSort s) ts end].
Proof.
  intros (HD & HG & Hc). split; [exact HD|split; [exact HG|]].
  cbn. rewrite andb_true_r. destruct ts as [|t ts]; [reflexivity|]. cbn in Hc |- *. exact Hc.
Qed.
