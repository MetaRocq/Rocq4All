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
From MetaRocq.Common Require Import BasicAst Universes Kernames EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect.
From MetaRocq.Lazy Require Import LazyReadbackTrans LazyFrontFacts LazyFrontTotal LazyFrontEnv LazyFrontOk.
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
