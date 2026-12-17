(* Distributed under the terms of the MIT license. *)
(** * LazyNb.v — the body-stripped environment, Ast side (WP-V2 §15, R1)

    δ-free reduction is reduction in the environment whose constants and
    context variables have no bodies ([nb_t], [nbc_t]).  Kernel:
    [conversion.ml] at [RedFlags] without δ never consults a body.  The
    reflection ([LazyReflect.ired_trans]) is generic in the environment;
    it is instantiated here at the stripped one with the machine's
    δ-off flags ([ired_trans_nb]). *)

From Stdlib Require Import List Arith Lia Bool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect LazyNbDefs.
Import ListNotations.

Set Default Goal Selector "!".

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** ** Lemmas *)

(** *** Lookups *)

Lemma tred_lookup_nb Σ kn : tred_lookup (nb_t Σ) kn = option_map nb_gd (tred_lookup Σ kn).
Proof. induction Σ as [|[n d] Σ IH]; cbn; [reflexivity|]. destruct (eqb n kn); auto. Qed.

Lemma lz_lookup_nb Σ kn : lz_lookup (nb_t Σ) kn = option_map nb_gd (lz_lookup Σ kn).
Proof. apply tred_lookup_nb. Qed.

Lemma tred_constant_nb Σ kn : tred_constant (nb_t Σ) kn = option_map nb_cb (tred_constant Σ kn).
Proof. unfold tred_constant. rewrite tred_lookup_nb. destruct (tred_lookup Σ kn) as [[]|]; reflexivity. Qed.

Lemma tred_inductive_nb Σ ind : tred_inductive (nb_t Σ) ind = tred_inductive Σ ind.
Proof. unfold tred_inductive. rewrite tred_lookup_nb. destruct (tred_lookup Σ _) as [[]|]; reflexivity. Qed.

Lemma lz_inductive_nb Σ ind : lz_inductive (nb_t Σ) ind = lz_inductive Σ ind.
Proof. apply tred_inductive_nb. Qed.

Lemma case_view_nb Σ ci p brs : case_view (nb_t Σ) ci p brs = case_view Σ ci p brs.
Proof. unfold case_view. rewrite lz_inductive_nb. reflexivity. Qed.

Lemma case_ready_nb Σ ci p brs : case_ready (nb_t Σ) ci p brs = case_ready Σ ci p brs.
Proof. unfold case_ready. rewrite tred_inductive_nb. reflexivity. Qed.

Lemma rnode_nb Σ t : rnode (nb_t Σ) t = rnode Σ t.
Proof. destruct t; cbn; try reflexivity. apply case_ready_nb. Qed.

(** *** The translation, the leaves and the fragment do not read constant bodies *)

Lemma forallb_ext_Forall {X} (f g : X -> bool) l : Forall (fun x => f x = g x) l -> forallb f l = forallb g l.
Proof. induction 1; cbn; congruence. Qed.

Lemma htest_ext (P Q : T.term -> bool) : (forall t, P t = Q t) -> forall t, htest P t = htest Q t.
Proof.
  intros HPQ t. induction t using ast_ind; cbn [htest]; rewrite HPQ; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try (rewrite (forallb_ext_Forall _ _ _ H); reflexivity).
  - rewrite (forallb_ext_Forall _ _ _ H), (forallb_ext_Forall _ _ _ H1), IHt0.
    destruct (T.pinvert p); cbn; [rewrite (forallb_ext_Forall _ _ _ (H0 _ eq_refl))|]; reflexivity.
  - apply forallb_ext_Forall. eapply Forall_impl; [exact H|]. intros d [h1 h2]. now rewrite h1, h2.
  - apply forallb_ext_Forall. eapply Forall_impl; [exact H|]. intros d [h1 h2]. now rewrite h1, h2.
Qed.

Lemma rfrag_nb Σ t : rfrag (nb_t Σ) t = rfrag Σ t.
Proof. apply htest_ext, rnode_nb. Qed.

Lemma brfrag_nb Σ bs : brfrag (nb_t Σ) bs = brfrag Σ bs.
Proof. unfold brfrag. apply forallb_ext. intros [b|]; [apply rfrag_nb|reflexivity]. Qed.

Lemma ctx_trans_ext f g np ctx : (forall n t, f n t = g n t) -> ctx_trans f np ctx = ctx_trans g np ctx.
Proof.
  intros H. induction ctx as [|[na b] ctx IH]; [reflexivity|].
  change (ctx_trans f np ((na, b) :: ctx)) with ((na, option_map (f (#|ctx| + np)) b) :: ctx_trans f np ctx).
  change (ctx_trans g np ((na, b) :: ctx)) with ((na, option_map (g (#|ctx| + np)) b) :: ctx_trans g np ctx).
  rewrite IH. destruct b; cbn; rewrite ?H; reflexivity.
Qed.

Lemma ctx_leaves_ext f g np ctx : (forall n t, f n t = g n t) -> ctx_leaves f np ctx = ctx_leaves g np ctx.
Proof.
  intros H. induction ctx as [|[na [b|]] ctx IH]; [reflexivity| |exact IH].
  change (ctx_leaves f np ((na, Some b) :: ctx)) with (f (#|ctx| + np) b ++ ctx_leaves f np ctx).
  change (ctx_leaves g np ((na, Some b) :: ctx)) with (g (#|ctx| + np) b ++ ctx_leaves g np ctx).
  rewrite IH, H. reflexivity.
Qed.

Lemma trans_at_nb Σ tb : forall lvl π t d, trans_at (nb_t Σ) tb lvl π d t = trans_at Σ tb lvl π d t.
Proof.
  induction lvl as [|l IHl]; intros π t; induction t using ast_ind; intros d; autorewrite with tr;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try (f_equal; apply map_ext_Forall; fmp; now rewrite Hx).
  all: try (destruct (Nat.ltb n d); reflexivity).
  all: try (f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: try (f_equal; f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: rewrite case_view_nb, ?IHt0; f_equal; try reflexivity;
    [unfold case_pars; f_equal; [apply map_ext_Forall; fmp; now rewrite Hx|];
     destruct (T.pinvert p); [|reflexivity]; apply map_ext_Forall; specialize (H0 _ eq_refl); fmp; now rewrite Hx
    |f_equal; [|apply map_ext_Forall; fmp; now rewrite Hx]].
  all: unfold case_ctxs; rewrite case_view_nb; destruct (case_view Σ ci p brs); try reflexivity.
  apply map_ext. intros ctx. apply ctx_trans_ext. intros. apply IHl.
Qed.

Lemma leaves_at_nb Σ : forall lvl t d, leaves_at lvl (nb_t Σ) d t = leaves_at lvl Σ d t.
Proof.
  induction lvl as [|l IHl]; intros t; induction t using ast_ind; intros d; autorewrite with lv;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try (f_equal; f_equal; apply map_ext_Forall; fmp; now rewrite Hx).
  all: try (f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: try (do 2 f_equal; f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: try (do 4 f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: match goal with |- context [leaves_at ?L (nb_t ?S0)] =>
    assert (Hm : forall l0 dd, Forall (fun x => forall d, leaves_at L (nb_t S0) d x = leaves_at L S0 d x) l0 ->
      map (leaves_at L (nb_t S0) dd) l0 = map (leaves_at L S0 dd) l0) by (intros; apply map_ext_Forall; fmp; apply Hx);
    rewrite case_view_nb, IHt0, (Hm _ _ H);
    rewrite (@map_ext_Forall _ _ (fun br => leaves_at L (nb_t S0) (#|T.bcontext br| + d) (T.bbody br))
                                (fun br => leaves_at L S0 (#|T.bcontext br| + d) (T.bbody br)) brs) by (fmp; apply Hx)
  end.
  all: destruct (T.pinvert p) as [l0|] eqn:Ei; [rewrite (Hm l0) by (apply H0; reflexivity)|].
  all: unfold case_leaves; rewrite case_view_nb; destruct (case_view Σ ci p brs); try reflexivity.
  all: do 2 f_equal; repeat (apply f_equal2; [reflexivity|]); f_equal; apply map_ext; intros ctx; apply ctx_leaves_ext; intros; apply IHl.
Qed.

(** *** No atom has a body in the stripped environment *)

Lemma nbc_t_nth_body Γ j x : nth_error (nbc_t Γ) j = Some x -> B.decl_body x = None.
Proof. revert j; induction Γ as [|y Γ IH]; intros [|j]; cbn; try discriminate; [now intros [= <-]|apply IH]. Qed.

Lemma atom_body_nb Σ Γ a : atom_body (nb_t Σ) (nbc_t Γ) a = None.
Proof.
  destruct a; cbn; try reflexivity.
  - destruct (nth_error (nbc_t Γ) j) as [x|] eqn:Ej; [|reflexivity].
    rewrite (nbc_t_nth_body _ _ _ Ej). reflexivity.
  - rewrite lz_lookup_nb. destruct (lz_lookup Σ _) as [[]|]; reflexivity.
Qed.

(** *** The front-end hypotheses transfer *)

Definition nd_flags (F : flags) : flags :=
  mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).

Lemma front_hyps_nb Σ Γ lvl tb rd glob F L :
  front_hyps Σ Γ lvl tb rd glob F L -> front_hyps (nb_t Σ) (nbc_t Γ) lvl tb rd glob (nd_flags F) L.
Proof.
  intros FH. constructor.
  - exact (fh_nobad _ _ _ _ _ _ _ _ FH).
  - intros a _. rewrite atom_body_nb. reflexivity.
  - exact (fh_ind_inj _ _ _ _ _ _ _ _ FH).
  - exact (fh_ctor _ _ _ _ _ _ _ _ FH).
  - exact (fh_proj _ _ _ _ _ _ _ _ FH).
  - intros a v _. rewrite atom_body_nb. discriminate.
  - intros c u v _. rewrite atom_body_nb. discriminate.
  - intros a v _. rewrite atom_body_nb. discriminate.
  - intros ind md id Hl Hi. rewrite tred_inductive_nb in Hi.
    setoid_rewrite brfrag_nb. exact (fh_decl _ _ _ _ _ _ _ _ FH ind md id Hl Hi).
Qed.

(** ** The reflection at δ off: [ired] at [nodelta] flags is reduction in the stripped environment *)

Theorem ired_trans_nb (Σ : E.global_declarations) (Γ : E.context) lvl tb rd glob F L π t v :
  front_hyps Σ Γ lvl tb rd glob F L ->
  rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  ired rd glob (mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F)) (strip (trans_at Σ tb lvl π 0 t)) v ->
  exists u, redt (nb_t Σ) (nbc_t Γ) t u /\ v = strip (trans_at Σ tb lvl π 0 u) /\ rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof.
  intros FH Hf HL Hr. rewrite <- rfrag_nb in Hf. rewrite <- leaves_at_nb in HL. rewrite <- trans_at_nb in Hr.
  destruct (ired_trans (nb_t Σ) (nbc_t Γ) lvl tb rd glob (nd_flags F) L (front_hyps_nb _ _ _ _ _ _ _ _ FH) π t v Hf HL Hr)
    as (u & R & E & Hu & Lu).
  exists u. rewrite trans_at_nb, rfrag_nb, leaves_at_nb in *. auto.
Qed.
