(* Distributed under the terms of the MIT license. *)
(** * LazyFrontWf.v — [env_front] of a translated well-formed environment (WP-D2 run 2, R2)

    [env_front decls (trans_local Γ)] from [wf Σ], [wf_local Σ Γ] and
    [trans_global_decls Σ.1.(declarations) = Some decls], through
    [LazyFrontRaw.env_raw_front].  The fragment of the translated bodies
    is WP-D4's typing-side lemma (R1); it enters here as the hypothesis
    [HR1] (its statement, for every universe context: the bodies of
    declarations are typed at the declaration's own universes).

    Done: the context half ([ctx_raw_trans]).  Remaining (see the packet):
    [env_raw decls], i.e. the constant and inductive halves. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic LazyFront LazyAstLemmas LazyReflect LazyFrontEnv LazyFrontOk LazyFrontRaw.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Module T := Ast.

(** ** 1. The block abstraction keeps the fragment, [below], and closes the block's references *)

Section Abs.
Variables (kn : kername) (ninds : nat) (u : Instance.t).
Local Abbreviation abs k := (abstract_inductive_block kn ninds k u).

Lemma htest_abs (P : T.term -> bool) (HPrel : forall n, P (T.tRel n) = true)
  (HPmk : forall f args, htest P f = true -> forallb (htest P) args = true -> htest P (T.mkApps f args) = true)
  (HPn : forall t k, (forall f a, t <> T.tApp f a) -> P t = true -> P (abs k t) = true) :
  forall t k, htest P t = true -> htest P (abs k t) = true.
Proof.
  induction t using ast_ind; intros k0 Ht.
  9:{ cbn [abstract_inductive_block]. apply HPmk.
      + apply htest_kids in Ht. cbn [hkids] in Ht. apply andb_true_iff in Ht as [H1 _]. apply IHt, H1.
      + apply htest_kids in Ht. cbn [hkids] in Ht. apply andb_true_iff in Ht as [_ H2].
        apply forallb_map_implF with (f := htest P); [|exact H2]. eapply Forall_impl; [exact H|]. intros x Hx Hx'. apply Hx, Hx'. }
  all: rewrite htest_eq; apply andb_true_intro; split;
    [apply HPn; [intros ? ? [=]|rewrite htest_eq in Ht; apply andb_true_iff in Ht as [Ht _]; exact Ht]|].
  all: apply htest_kids in Ht; cbn [hkids] in Ht |- *; cbn [abstract_inductive_block hkids].
  all: repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; rewrite ?andb_true_iff; repeat split; auto.
  - apply forallb_map_implF with (f := htest P); [|assumption]. eapply Forall_impl; [exact H|]. intros x Hx Hx'. apply Hx, Hx'.
  - destruct (_ && _ && _); reflexivity.
  - cbn. apply forallb_map_implF with (f := htest P); [|assumption]. eapply Forall_impl; [exact H|]. intros x Hx Hx'. apply Hx, Hx'.
  - cbn. apply IHt; assumption.
  - cbn. destruct (T.pinvert p) as [l|] eqn:E; cbn in *; [|reflexivity].
    apply forallb_map_implF with (f := htest P); [|assumption]. eapply Forall_impl; [exact (H0 l eq_refl)|]. intros x Hx Hx'. apply Hx, Hx'.
  - apply (forallb_map_implF (fun br => htest P br.(T.bbody))); [|assumption].
    eapply Forall_impl; [exact H1|]. intros x Hx Hx'. cbn. apply Hx, Hx'.
  - apply (forallb_map_implF (fun d => htest P d.(TemplateBasicAst.dtype) && htest P d.(TemplateBasicAst.dbody))); [|assumption].
    eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2] Hx'. cbn in *. apply andb_true_iff in Hx' as [h1 h2]. rewrite Hx1, Hx2; auto.
  - apply (forallb_map_implF (fun d => htest P d.(TemplateBasicAst.dtype) && htest P d.(TemplateBasicAst.dbody))); [|assumption].
    eapply Forall_impl; [exact H|]. intros [] [Hx1 Hx2] Hx'. cbn in *. apply andb_true_iff in Hx' as [h1 h2]. rewrite Hx1, Hx2; auto.
  - apply forallb_map_implF with (f := htest P); [|assumption]. eapply Forall_impl; [exact H|]. intros x Hx Hx'. apply Hx, Hx'.
Qed.

Lemma tele_abs r k t na : tred_telescope_binder r t = Some na -> tred_telescope_binder r (abs k t) = Some na.
Proof.
  revert r k. induction t; intros r k; cbn; try discriminate.
  all: try (destruct r; [auto|apply IHt2]).
  all: apply IHt3.
Qed.

Lemma rnode_abs Σ t k : (forall f a, t <> T.tApp f a) -> rnode Σ t = true -> rnode Σ (abs k t) = true.
Proof.
  intros Ha. destruct t; cbn; auto; try discriminate; try (exfalso; eapply Ha; reflexivity).
  - match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  - intros H. rewrite <- H. apply case_ready_ext; cbn; rewrite ?length_map; auto.
    rewrite map_map. cbn. reflexivity.
Qed.

Lemma xnode_abs t k : (forall f a, t <> T.tApp f a) -> xnode t = true -> xnode (abs k t) = true.
Proof.
  intros Ha. destruct t; cbn; auto; try (exfalso; eapply Ha; reflexivity).
  - match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  - rewrite length_map. intros [H1 H2]%andb_true_iff. rewrite H1. cbn. rewrite forallb_map. rewrite forallb_forall in *.
    intros d Hd. specialize (H2 d Hd). cbn. destruct (tred_telescope_binder _ (TemplateBasicAst.dtype d)) eqn:E; [|discriminate].
    rewrite (tele_abs _ _ _ _ E). reflexivity.
  - destruct mfix; [discriminate|reflexivity].
Qed.

Lemma below_node_abs Σ m t k : (forall f a, t <> T.tApp f a) -> below_node Σ m t = true -> below_node Σ m (abs k t) = true.
Proof.
  intros Ha. destruct t; cbn; auto; try (exfalso; eapply Ha; reflexivity).
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma pfrag_abs Σ t k : pfrag Σ t = true -> pfrag Σ (abs k t) = true.
Proof.
  intros H. apply pfrag_intro.
  - unfold rfrag. apply (htest_abs (rnode Σ) (fun _ => eq_refl) (rfrag_mkApps Σ) (rnode_abs Σ)). apply pfrag_rfrag, H.
  - apply (htest_abs xnode (fun _ => eq_refl) (htest_mkApps xnode (fun _ _ => eq_refl)) xnode_abs). apply (pfrag_xfrag Σ), H.
Qed.

Lemma below_abs Σ m t k : below Σ m t = true -> below Σ m (abs k t) = true.
Proof.
  rewrite !below_htest. apply (htest_abs _ (fun _ => eq_refl) (htest_mkApps _ (fun _ _ => eq_refl)) (below_node_abs Σ m)).
Qed.

Lemma closedn_abs t : forall k, T.closedn k t = true -> T.closedn (k + ninds) (abs k t) = true.
Proof.
  induction t using ast_ind; intros k0 Hc; cbn [abstract_inductive_block T.closedn] in Hc |- *; bsplit'.
  all: try (rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; cbn; try reflexivity; fail).
  - apply Nat.ltb_lt in Hc. destruct (Nat.leb_spec k0 n); [lia|]. cbn. apply Nat.ltb_lt. lia.
  - fall. apply forallb_Forall_iff. apply Forall_map. fmp2. apply Hx; auto.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt1; auto. replace (S (k0 + ninds))%nat with (S k0 + ninds)%nat by lia. rewrite IHt2; auto.
  - rewrite IHt1; auto. replace (S (k0 + ninds))%nat with (S k0 + ninds)%nat by lia. rewrite IHt2; auto.
  - rewrite IHt1, IHt2; auto. replace (S (k0 + ninds))%nat with (S k0 + ninds)%nat by lia. rewrite IHt3; auto.
  - rewrite closedn_mkApps, IHt by auto. cbn. fall. apply forallb_Forall_iff. apply Forall_map. fmp2. apply Hx; auto.
  - match goal with |- context [if ?b then _ else _] => destruct b eqn:E end; [|reflexivity].
    apply andb_true_iff in E as [[_ E]%andb_true_iff _]. apply Nat.ltb_lt in E. cbn. apply Nat.ltb_lt. lia.
  - unfold T.test_predicate in *. cbn [T.puinst T.pparams T.pcontext T.preturn T.pinvert] in *. bsplit'. fall.
    rewrite !andb_true_iff. repeat split; auto.
    + apply forallb_Forall_iff. apply Forall_map. fmp2. apply Hx; auto.
    + replace (#|T.pcontext p| + (k0 + ninds))%nat with (#|T.pcontext p| + k0 + ninds)%nat by lia. apply IHt; auto.
    + destruct (T.pinvert p) as [l|] eqn:E; cbn in *; [|reflexivity]. fall.
      apply forallb_Forall_iff. apply Forall_map. specialize (H0 l eq_refl). fmp2. apply Hx; auto.
    + apply forallb_Forall_iff. apply Forall_map. fmp2. destruct x; cbn in *. unfold T.test_branch in *. cbn in *.
      replace (#|bcontext| + (k0 + ninds))%nat with (#|bcontext| + k0 + ninds)%nat by lia.
      apply Hx; auto.
  - apply IHt; auto.
  - fall. apply forallb_Forall_iff. apply Forall_map. fmp2. destruct x, Hx as [Hy1 Hy2]. unfold TemplateBasicAst.test_def in *. cbn in *. bsplit.
    rewrite length_map. replace (#|mfix| + (k0 + ninds))%nat with (#|mfix| + k0 + ninds)%nat by lia. rewrite Hy1, Hy2; auto.
  - fall. apply forallb_Forall_iff. apply Forall_map. fmp2. destruct x, Hx as [Hy1 Hy2]. unfold TemplateBasicAst.test_def in *. cbn in *. bsplit.
    rewrite length_map. replace (#|mfix| + (k0 + ninds))%nat with (#|mfix| + k0 + ninds)%nat by lia. rewrite Hy1, Hy2; auto.
  - fall. rewrite IHt1, IHt2 by auto. rewrite !andb_true_r. apply forallb_Forall_iff. apply Forall_map. fmp2. apply Hx; auto.
Qed.

End Abs.

(** ** 2. Closedness through [trans] *)

Lemma All_closedn_trans (l : list term) k : All (fun t => forall k, closedn k t = true -> T.closedn k (trans t) = true) l ->
  forallb (closedn k) l = true -> forallb (T.closedn k) (map trans l) = true.
Proof. induction 1; cbn; [reflexivity|]. intros [H1 H2]%andb_true_iff. rewrite p, IHX; auto. Qed.

Lemma closedn_trans : forall t k, closedn k t = true -> T.closedn k (trans t) = true.
Proof.
  induction t using PCUICInduction.term_forall_list_ind; intros k Hc; cbn [closedn] in Hc; cbn [trans T.closedn];
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
  all: try reflexivity; try assumption.
  - apply All_closedn_trans; assumption.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt1, IHt3; auto.
  - rewrite IHt1, IHt2, IHt3; auto.
  - rewrite closedn_mkApps, IHt3 by auto. cbn. rewrite IHt4; auto.
  - rewrite closedn_mkApps. cbn. apply All_closedn_trans; assumption.
  - rewrite closedn_mkApps. cbn. apply All_closedn_trans; assumption.
  - destruct X as (Xp & Xi & _ & Xr). unfold test_predicate_k in *. cbn in *.
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
    unfold T.test_predicate. cbn. rewrite !andb_true_iff. repeat split.
    + apply All_closedn_trans; assumption.
    + rewrite length_map. apply Xr; assumption.
    + apply All_closedn_trans; assumption.
    + apply IHt; assumption.
    + rewrite forallb_map. apply forallb_forall. intros br Hbr. cbn. unfold T.test_branch. cbn. rewrite length_map.
      match goal with h : forallb (test_branch_k _ _ _) _ = true |- _ => rewrite forallb_forall in h; specialize (h br Hbr) end.
      unfold test_branch_k in *. apply andb_true_iff in H as [_ Hb] || idtac.
      destruct (All_In _ _ _ Hbr X0) as [[_ Xb]]. apply Xb.
      match goal with h : _ && closedn _ (bbody br) = true |- _ => apply andb_true_iff in h as [_ h]; exact h end.
  - apply IHt; assumption.
  - rewrite forallb_map. apply forallb_forall. intros d Hd. rewrite forallb_forall in Hc. specialize (Hc d Hd).
    unfold test_def in Hc. apply andb_true_iff in Hc as [H1 H2]. destruct (All_In _ _ _ Hd X) as [[Xt Xb]].
    unfold TemplateBasicAst.test_def. cbn. rewrite length_map. rewrite Xt, Xb; auto.
  - rewrite forallb_map. apply forallb_forall. intros d Hd. rewrite forallb_forall in Hc. specialize (Hc d Hd).
    unfold test_def in Hc. apply andb_true_iff in Hc as [H1 H2]. destruct (All_In _ _ _ Hd X) as [[Xt Xb]].
    unfold TemplateBasicAst.test_def. cbn. rewrite length_map. rewrite Xt, Xb; auto.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as (Xt & Xd & Xv).
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
    rewrite Xt, Xd by auto. rewrite !andb_true_r. apply All_closedn_trans; assumption.
Qed.

Section Wf.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(declarations) = Some decls).

(** R1, WP-D4's: the translation of a typed term is in the fragment. *)
Hypothesis HR1 : forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true.

(** ** Hypotheses *)

Theorem ctx_raw_trans Γ : wf_local Σ Γ -> ctx_raw decls (trans_local Γ).
Proof.
  intros wfΓ j d' b' Ej Eb. unfold trans_local in Ej. rewrite nth_error_map in Ej.
  destruct (nth_error Γ j) as [d|] eqn:Ed; cbn in Ej; [|discriminate]. injection Ej as <-.
  cbn in Eb. destruct (decl_body d) as [b|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  pose proof (All_local_env_nth_error wfΓ Ed) as H. destruct H as [Hb _]. rewrite Ebd in Hb. cbn in Hb.
  destruct Σ as [Σ1 φ]. exact (HR1 φ _ _ _ Hb).
Qed.

End Wf.
