(* Distributed under the terms of the MIT license. *)
(** * LazyAstLemmas.v — lifting and substitution on [Ast.term] (WP-D1)

    Rocq4All's [template-rocq] has no lifting/substitution theory for
    [Ast.term] (MetaRocq's [LiftSubst.v] is not part of the fork), and the
    reflection of the IL calculus into [red1t] ([LazyReflect.v]) needs a
    few of its lemmas: an induction principle through the nested lists,
    [lift]/[subst] of [mkApps], [simpl_lift], [commut_lift_subst],
    [simpl_subst], [subst_app_simpl], [distr_subst] under a closedness
    premise, and [lift]/[subst] of closed terms.  Statements follow
    MetaRocq's [PCUICLiftSubst] names; the proofs are by the induction
    principle below. *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Induction through the nested lists *)

Section AstInd.
Variable P : term -> Prop.
Hypotheses
  (Hrel : forall n, P (tRel n))
  (Hvar : forall id, P (tVar id))
  (Hevar : forall ev args, Forall P args -> P (tEvar ev args))
  (Hsort : forall s, P (tSort s))
  (Hcast : forall t k v, P t -> P v -> P (tCast t k v))
  (Hprod : forall na A B, P A -> P B -> P (tProd na A B))
  (Hlam : forall na A b, P A -> P b -> P (tLambda na A b))
  (Hlet : forall na b A t, P b -> P A -> P t -> P (tLetIn na b A t))
  (Happ : forall f args, P f -> Forall P args -> P (tApp f args))
  (Hconst : forall c u, P (tConst c u))
  (Hind : forall i u, P (tInd i u))
  (Hctor : forall i k u, P (tConstruct i k u))
  (Hcase : forall ci p c brs, Forall P p.(pparams) -> P p.(preturn) ->
     (forall l, p.(pinvert) = Some l -> Forall P l) -> P c -> Forall (fun br => P br.(bbody)) brs ->
     P (tCase ci p c brs))
  (Hproj : forall p c, P c -> P (tProj p c))
  (Hfix : forall mfix i, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tFix mfix i))
  (Hcofix : forall mfix i, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tCoFix mfix i))
  (Hint : forall i, P (tInt i))
  (Hfloat : forall f, P (tFloat f))
  (Hstring : forall s, P (tString s))
  (Harray : forall u arr def ty, Forall P arr -> P def -> P ty -> P (tArray u arr def ty)).

Fixpoint ast_ind (t : term) : P t.
Proof.
  destruct t.
  - apply Hrel.
  - apply Hvar.
  - apply Hevar. induction args as [|a l IH]; constructor; [apply ast_ind|exact IH].
  - apply Hsort.
  - apply Hcast; apply ast_ind.
  - apply Hprod; apply ast_ind.
  - apply Hlam; apply ast_ind.
  - apply Hlet; apply ast_ind.
  - apply Happ; [apply ast_ind|]. induction args as [|a l IH]; constructor; [apply ast_ind|exact IH].
  - apply Hconst.
  - apply Hind.
  - apply Hctor.
  - destruct type_info as [u ps ctx r inv]. apply Hcase; cbn.
    + induction ps as [|a l IH]; constructor; [apply ast_ind|exact IH].
    + apply ast_ind.
    + intros l E. destruct inv as [l0|]; [|discriminate]. injection E; intros <-; clear E.
      induction l0 as [|a l0 IH]; constructor; [apply ast_ind|exact IH].
    + apply ast_ind.
    + induction branches as [|[nm b] l IH]; constructor; [apply ast_ind|exact IH].
  - apply Hproj; apply ast_ind.
  - apply Hfix. induction mfix as [|d l IH]; constructor; [split; apply ast_ind|exact IH].
  - apply Hcofix. induction mfix as [|d l IH]; constructor; [split; apply ast_ind|exact IH].
  - apply Hint.
  - apply Hfloat.
  - apply Hstring.
  - apply Harray; [|apply ast_ind|apply ast_ind]. induction arr as [|a l IH]; constructor; [apply ast_ind|exact IH].
Defined.
End AstInd.

(** ** List helpers *)

Lemma map_ext_Forall {A B} (f g : A -> B) l : Forall (fun x => f x = g x) l -> map f l = map g l.
Proof. induction 1; cbn; congruence. Qed.

Lemma map_id_Forall {A} (f : A -> A) l : Forall (fun x => f x = x) l -> map f l = l.
Proof. induction 1; cbn; congruence. Qed.

Lemma Forall_and_forallb {A} (P : A -> Prop) (q : A -> bool) (R : A -> Prop) l :
  Forall P l -> forallb q l = true -> (forall x, P x -> q x = true -> R x) -> Forall R l.
Proof.
  intros H Hq HR. induction H; cbn in *; constructor.
  - apply andb_prop in Hq as [H1 _]. auto.
  - apply andb_prop in Hq as [_ H2]. auto.
Qed.

Lemma Forall_mp {A} (P R : A -> Prop) l : Forall P l -> (forall x, P x -> R x) -> Forall R l.
Proof. intros H HR. induction H; constructor; auto. Qed.

(** ** [mkApps] *)

Lemma lift_mkApps n k f args : lift n k (mkApps f args) = mkApps (lift n k f) (map (lift n k) args).
Proof. destruct args; [reflexivity|]. destruct f; cbn; try reflexivity. now rewrite map_app. Qed.

Lemma subst_mkApps σ k f args : subst σ k (mkApps f args) = mkApps (subst σ k f) (map (subst σ k) args).
Proof.
  destruct args as [|a args]; [reflexivity|]. destruct f; try reflexivity.
  change (mkApps (tApp f args0) (a :: args)) with (tApp f (args0 ++ a :: args)).
  change (subst σ k (tApp f (args0 ++ a :: args))) with (mkApps (subst σ k f) (map (subst σ k) (args0 ++ a :: args))).
  change (subst σ k (tApp f args0)) with (mkApps (subst σ k f) (map (subst σ k) args0)).
  now rewrite map_app, AstUtils.mkApps_app.
Qed.

(** ** Structural cases, once *)

Lemma pred_comp (f1 f2 g1 g2 h1 h2 : term -> term) (p : predicate term) :
  Forall (fun x => f1 (g1 x) = h1 x) (pparams p) -> f2 (g2 (preturn p)) = h2 (preturn p) ->
  (forall l, pinvert p = Some l -> Forall (fun x => f1 (g1 x) = h1 x) l) ->
  map_predicate id f1 f2 (map_predicate id g1 g2 p) = map_predicate id h1 h2 p.
Proof.
  destruct p as [u ps ctx r inv]; cbn; intros Hp Hr Hi. unfold map_predicate; cbn. f_equal.
  - rewrite map_map. now apply map_ext_Forall.
  - exact Hr.
  - destruct inv as [l|]; cbn; [|reflexivity]. rewrite map_map. f_equal. now apply map_ext_Forall, Hi.
Qed.

Lemma pred_comp2 (f1 f2 g1 g2 h1 h2 k1 k2 : term -> term) (p : predicate term) :
  Forall (fun x => f1 (g1 x) = h1 (k1 x)) (pparams p) -> f2 (g2 (preturn p)) = h2 (k2 (preturn p)) ->
  (forall l, pinvert p = Some l -> Forall (fun x => f1 (g1 x) = h1 (k1 x)) l) ->
  map_predicate id f1 f2 (map_predicate id g1 g2 p) = map_predicate id h1 h2 (map_predicate id k1 k2 p).
Proof.
  destruct p as [u ps ctx r inv]; cbn; intros Hp Hr Hi. unfold map_predicate; cbn. f_equal.
  - rewrite !map_map. now apply map_ext_Forall.
  - exact Hr.
  - destruct inv as [l|]; cbn; [|reflexivity]. rewrite !map_map. f_equal. now apply map_ext_Forall, Hi.
Qed.

Lemma pred_single (f1 f2 h1 h2 : term -> term) (p : predicate term) :
  Forall (fun x => f1 x = h1 x) (pparams p) -> f2 (preturn p) = h2 (preturn p) ->
  (forall l, pinvert p = Some l -> Forall (fun x => f1 x = h1 x) l) ->
  map_predicate id f1 f2 p = map_predicate id h1 h2 p.
Proof.
  destruct p as [u ps ctx r inv]; cbn; intros Hp Hr Hi. unfold map_predicate; cbn. f_equal.
  - now apply map_ext_Forall.
  - exact Hr.
  - destruct inv as [l|]; cbn; [|reflexivity]. f_equal. now apply map_ext_Forall, Hi.
Qed.

Lemma pred_id (f1 f2 : term -> term) (p : predicate term) :
  Forall (fun x => f1 x = x) (pparams p) -> f2 (preturn p) = preturn p ->
  (forall l, pinvert p = Some l -> Forall (fun x => f1 x = x) l) ->
  map_predicate id f1 f2 p = p.
Proof.
  destruct p as [u ps ctx r inv]; cbn; intros Hp Hr Hi. unfold map_predicate; cbn. f_equal.
  - now apply map_id_Forall.
  - exact Hr.
  - destruct inv as [l|]; cbn; [|reflexivity]. f_equal. now apply map_id_Forall, Hi.
Qed.

Lemma brs_comp (F G H : nat -> term -> term) k1 k2 k3 (brs : list (branch term)) :
  Forall (fun br => F (#|bcontext br| + k1) (G (#|bcontext br| + k2) (bbody br)) = H (#|bcontext br| + k3) (bbody br)) brs ->
  map_branches_k F k1 (map_branches_k G k2 brs) = map_branches_k H k3 brs.
Proof.
  intros Hb. rewrite map_map. apply map_ext_Forall. eapply Forall_mp; [exact Hb|].
  intros [nm b]; cbn; intros E. unfold map_branch; cbn. now rewrite E.
Qed.

Lemma brs_comp2 (F G H K : nat -> term -> term) k1 k2 k3 k4 (brs : list (branch term)) :
  Forall (fun br => F (#|bcontext br| + k1) (G (#|bcontext br| + k2) (bbody br)) =
                    H (#|bcontext br| + k3) (K (#|bcontext br| + k4) (bbody br))) brs ->
  map_branches_k F k1 (map_branches_k G k2 brs) = map_branches_k H k3 (map_branches_k K k4 brs).
Proof.
  intros Hb. rewrite !map_map. apply map_ext_Forall. eapply Forall_mp; [exact Hb|].
  intros [nm b]; cbn; intros E. unfold map_branch; cbn. now rewrite E.
Qed.

Lemma brs_single (F H : nat -> term -> term) k1 k3 (brs : list (branch term)) :
  Forall (fun br => F (#|bcontext br| + k1) (bbody br) = H (#|bcontext br| + k3) (bbody br)) brs ->
  map_branches_k F k1 brs = map_branches_k H k3 brs.
Proof.
  intros Hb. apply map_ext_Forall. eapply Forall_mp; [exact Hb|].
  intros [nm b]; cbn; intros E. unfold map_branch; cbn. now rewrite E.
Qed.

Lemma brs_id (F : nat -> term -> term) k (brs : list (branch term)) :
  Forall (fun br => F (#|bcontext br| + k) (bbody br) = bbody br) brs ->
  map_branches_k F k brs = brs.
Proof.
  intros Hb. apply map_id_Forall. eapply Forall_mp; [exact Hb|].
  intros [nm b]; cbn; intros E. unfold map_branch; cbn. now rewrite E.
Qed.

Ltac case_pred p := destruct p as [?u ?ps ?ctx ?r [?inv|]].

Ltac ih_lia := match goal with H : forall _, _ |- _ => solve [eapply H; lia] end.

(** Map a list hypothesis [Forall IH l] onto a [map] equation. *)
Ltac fmp := eapply Forall_mp; [eassumption|]; intros x Hx; cbn beta in Hx |- *.
Ltac map_ih := rewrite ?map_map; apply map_ext_Forall; fmp.

(** [simpl_lift] *)
Lemma simpl_lift : forall t n p i k, i <= k -> k <= p + i -> lift n k (lift p i t) = lift (n + p) i t.
Proof.
  induction t using ast_ind; intros n0 p0 i0 k0 Hle1 Hle2; cbn.
  all: try solve [f_equal; ih_lia].
  - destruct (Nat.leb_spec i0 n); cbn.
    + destruct (Nat.leb_spec k0 (p0 + n)); [f_equal; lia|lia].
    + destruct (Nat.leb_spec k0 n); [lia|reflexivity].
  - f_equal. map_ih. match goal with H : forall _, _ |- _ => apply H; lia end.
  - f_equal; [ih_lia|]. map_ih. match goal with H : forall _, _ |- _ => apply H; lia end.
  - f_equal; [apply pred_comp|ih_lia|apply brs_comp]; cbn.
    + fmp. ih_lia.
    + ih_lia.
    + intros l E. eapply Forall_mp; [eauto|]. intros x Hx; cbn beta in Hx |- *. ih_lia.
    + fmp. ih_lia.
  - f_equal. map_ih. destruct x; cbn in *. unfold map_def; cbn. rewrite length_map.
    destruct Hx as [Ht Hb]. f_equal; [apply Ht|apply Hb]; lia.
  - f_equal. map_ih. destruct x; cbn in *. unfold map_def; cbn. rewrite length_map.
    destruct Hx as [Ht Hb]. f_equal; [apply Ht|apply Hb]; lia.
  - f_equal; try ih_lia. map_ih. match goal with H : forall _, _ |- _ => apply H; lia end.
Qed.

Ltac fix_case := f_equal; map_ih;
  match goal with d : def term |- _ => destruct d end; cbn in *; unfold map_def; cbn; rewrite ?length_map;
  match goal with H : _ /\ _ |- _ => destruct H as [?Ht ?Hb] end; f_equal.

Lemma lift0 : forall t k, lift 0 k t = t.
Proof.
  induction t using ast_ind; intros k0; cbn.
  all: try solve [f_equal; auto].
  - destruct (Nat.leb k0 n); reflexivity.
  - f_equal. apply map_id_Forall. fmp. auto.
  - f_equal; auto. apply map_id_Forall. fmp. auto.
  - f_equal; [apply pred_id|auto|apply brs_id]; cbn.
    + fmp. auto.
    + auto.
    + intros l E. eapply Forall_mp; [eauto|]. intros x Hx; cbn beta in Hx |- *. auto.
    + fmp. auto.
  - f_equal. apply map_id_Forall. fmp. destruct x; cbn in *.
    destruct Hx as [Ht Hb]. unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal. apply map_id_Forall. fmp. destruct x; cbn in *.
    destruct Hx as [Ht Hb]. unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal; auto. apply map_id_Forall. fmp. auto.
Qed.

(** [commut_lift_subst_rec] *)
Lemma commut_lift_subst : forall t s n p k, k <= p ->
  lift n k (subst s p t) = subst s (p + n) (lift n k t).
Proof.
  induction t using ast_ind; intros s0 n0 p0 k0 Hle; cbn.
  all: try solve [f_equal; ih_lia].
  - destruct (Nat.leb_spec p0 n).
    + destruct (Nat.leb_spec k0 n); [|lia]. cbn.
      destruct (Nat.leb_spec (p0 + n0) (n0 + n)); [|lia].
      replace (n0 + n - (p0 + n0)) with (n - p0) by lia.
      destruct (nth_error s0 (n - p0)) eqn:E.
      * rewrite simpl_lift by lia. f_equal. lia.
      * cbn. destruct (Nat.leb_spec k0 (n - #|s0|)).
        -- f_equal. apply nth_error_None in E. lia.
        -- apply nth_error_None in E. lia.
    + cbn. destruct (Nat.leb_spec k0 n); cbn.
      * destruct (Nat.leb_spec (p0 + n0) (n0 + n)); [lia|reflexivity].
      * destruct (Nat.leb_spec (p0 + n0) n); [lia|reflexivity].
  - f_equal. map_ih. ih_lia.
  - rewrite lift_mkApps. f_equal; [ih_lia|]. map_ih. ih_lia.
  - f_equal; [apply pred_comp2|ih_lia|apply brs_comp2]; cbn.
    + fmp. ih_lia.
    + replace (#|pcontext p| + (p0 + n0)) with ((#|pcontext p| + p0) + n0) by lia. ih_lia.
    + intros l E. eapply Forall_mp; [eauto|]. intros x Hx; cbn beta in Hx |- *. ih_lia.
    + fmp. replace (#|bcontext x| + (p0 + n0)) with ((#|bcontext x| + p0) + n0) by lia. ih_lia.
  - fix_case; [ih_lia|]. replace (#|mfix| + (p0 + n0)) with ((#|mfix| + p0) + n0) by lia. ih_lia.
  - fix_case; [ih_lia|]. replace (#|mfix| + (p0 + n0)) with ((#|mfix| + p0) + n0) by lia. ih_lia.
  - f_equal; try ih_lia. map_ih. ih_lia.
Qed.

(** ** Hereditary node tests; application normality *)

Fixpoint htest (P : term -> bool) (t : term) : bool :=
  P t &&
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

Definition napp_node (t : term) : bool :=
  match t with
  | tApp f args => negb (isApp f) && match args with [] => false | _ => true end
  | _ => true
  end.

Definition napp := htest napp_node.

Lemma isApp_lift n k t : isApp (lift n k t) = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma mkApps_tApp_normal f args : isApp f = false -> args <> [] -> mkApps f args = tApp f args.
Proof. intros H1 H2. destruct args; [congruence|]. destruct f; try discriminate; reflexivity. Qed.

Ltac bsplit := repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  end.

Lemma forallb_Forall_iff {A} (p : A -> bool) l : forallb p l = true <-> Forall (fun x => p x = true) l.
Proof. rewrite forallb_forall, Forall_forall. reflexivity. Qed.

Ltac fall := repeat match goal with H : forallb _ _ = true |- _ => apply forallb_Forall_iff in H end.

Lemma Forall_mp2 {A} (P Q R : A -> Prop) l : Forall P l -> Forall Q l -> (forall x, P x -> Q x -> R x) -> Forall R l.
Proof. intros H1 H2 HR. induction H1; inversion H2; subst; constructor; auto. Qed.

Ltac fmp2 := match goal with
  | H1 : Forall (fun _ => forall _, _) ?l, H2 : Forall (fun _ => _ = true) ?l |- Forall _ ?l =>
      eapply (Forall_mp2 _ _ _ l H1 H2); intros x Hx Hx'; cbn beta in Hx, Hx' |- *
  | H1 : Forall (fun _ => _ /\ _) ?l, H2 : Forall (fun _ => _ = true) ?l |- Forall _ ?l =>
      eapply (Forall_mp2 _ _ _ l H1 H2); intros x Hx Hx'; cbn beta in Hx, Hx' |- *
  end.
Ltac map_ih2 := rewrite ?map_map; apply map_ext_Forall; fmp2.
Ltac ih_lia2 := match goal with H : forall _, _ |- _ => solve [eapply H; eauto; lia] end.

(** [simpl_subst_rec], on application-normal terms. *)
Lemma simpl_subst : forall t N n p k, napp t = true -> p <= n + k -> k <= p ->
  subst N p (lift (#|N| + n) k t) = lift n k t.
Proof.
  induction t using ast_ind; intros N n0 p0 k0 Hn Hle1 Hle2; cbn in Hn |- *; fold napp in *; bsplit; fall.
  all: try solve [f_equal; ih_lia2].
  - destruct (Nat.leb_spec k0 n); cbn.
    + destruct (Nat.leb_spec p0 (#|N| + n0 + n)); [|lia].
      rewrite (proj2 (nth_error_None _ _)) by lia. f_equal; lia.
    + destruct (Nat.leb_spec p0 n); [lia|reflexivity].
  - f_equal. map_ih2. ih_lia2.
  - rewrite (IHt N n0 p0 k0) by (auto; lia). rewrite mkApps_tApp_normal.
    + f_equal. map_ih2. ih_lia2.
    + rewrite isApp_lift. destruct (isApp t); [discriminate|reflexivity].
    + destruct args; [discriminate|]. discriminate.
  - f_equal; [apply pred_comp|ih_lia2|apply brs_comp]; cbn.
    + fmp2. ih_lia2.
    + ih_lia2.
    + intros l E. rewrite E in *. cbn in *. fall. specialize (H0 l eq_refl).
      eapply Forall_mp2; [exact H0|eassumption|]. intros x Hx Hx'; cbn beta in Hx, Hx' |- *. ih_lia2.
    + fmp2. ih_lia2.
  - f_equal. map_ih2. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. bsplit. f_equal; [ih_lia2|].
    replace (#|mfix| + p0) with (#|mfix| + p0) by reflexivity. eapply Hb; auto; lia.
  - f_equal. map_ih2. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. bsplit. f_equal; [ih_lia2|]. eapply Hb; auto; lia.
  - f_equal; try ih_lia2. map_ih2. ih_lia2.
Qed.

(** [subst_app_simpl]. *)
Lemma subst_app_simpl : forall t σ1 σ2 k, forallb napp σ2 = true ->
  subst σ1 k (subst σ2 (#|σ1| + k) t) = subst (σ1 ++ σ2) k t.
Proof.
  induction t using ast_ind; intros σ1 σ2 k0 Hs; cbn; rewrite <- ?Nat.add_succ_r.
  all: try solve [f_equal; auto].
  - destruct (Nat.leb_spec (#|σ1| + k0) n).
    + destruct (nth_error σ2 (n - (#|σ1| + k0))) eqn:E.
      * replace k0 with (0 + k0) at 1 by reflexivity.
        rewrite simpl_subst; [|apply forallb_Forall_iff in Hs; eapply Forall_forall in Hs; [exact Hs|eapply nth_error_In; eauto]|lia|lia].
        destruct (Nat.leb_spec k0 n); [|lia]. rewrite nth_error_app2 by lia.
        replace (n - k0 - #|σ1|) with (n - (#|σ1| + k0)) by lia. now rewrite E.
      * cbn. apply nth_error_None in E.
        destruct (Nat.leb_spec k0 (n - #|σ2|)); [|lia]. destruct (Nat.leb_spec k0 n); [|lia].
        rewrite (proj2 (nth_error_None _ _)) by lia. rewrite (proj2 (nth_error_None _ _)) by (rewrite length_app; lia).
        rewrite length_app. f_equal. lia.
    + cbn. destruct (Nat.leb_spec k0 n); [|reflexivity].
      rewrite nth_error_app1 by lia. destruct (nth_error σ1 (n - k0)) eqn:E; [reflexivity|].
      apply nth_error_None in E. lia.
  - f_equal. map_ih. auto.
  - rewrite subst_mkApps. f_equal; [auto|]. map_ih. auto.
  - f_equal; [apply pred_comp|auto|apply brs_comp]; cbn.
    + fmp. replace (#|σ1| + k0) with (#|σ1| + k0) by reflexivity. auto.
    + rewrite Nat.add_assoc, (Nat.add_comm #|pcontext p| #|σ1|), <- Nat.add_assoc. auto.
    + intros l E. eapply Forall_mp; [eauto|]. intros x Hx; cbn beta in Hx |- *. auto.
    + fmp. rewrite Nat.add_assoc, (Nat.add_comm #|bcontext x| #|σ1|), <- Nat.add_assoc. auto.
  - f_equal. map_ih. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. f_equal; [auto|]. rewrite Nat.add_assoc, (Nat.add_comm #|mfix| #|σ1|), <- Nat.add_assoc. auto.
  - f_equal. map_ih. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. f_equal; [auto|]. rewrite Nat.add_assoc, (Nat.add_comm #|mfix| #|σ1|), <- Nat.add_assoc. auto.
  - f_equal; auto. map_ih. auto.
Qed.

Ltac bsplit' := repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : test_def _ _ _ = true |- _ => unfold test_def in H
  | H : test_branch _ _ = true |- _ => unfold test_branch in H
  | H : test_predicate _ _ _ _ = true |- _ => unfold test_predicate in H
  end.

Ltac inv_some := match goal with
  | E : pinvert ?p = Some ?l, H : option_default _ (pinvert ?p) _ = true |- _ => rewrite E in H; cbn in H
  end.

Ltac inv_ih := match goal with
  E : pinvert ?p = Some ?l, HI : forall l, pinvert ?p = Some l -> _ |- _ => specialize (HI _ E)
  end; repeat inv_some; fall.

Lemma lift_closed : forall t n k, closedn k t = true -> lift n k t = t.
Proof.
  induction t using ast_ind; intros n0 k0 Hc; cbn in Hc |- *; bsplit'; fall.
  all: try solve [f_equal; auto].
  - destruct (Nat.leb_spec k0 n); [apply Nat.ltb_lt in Hc; lia|reflexivity].
  - f_equal. apply map_id_Forall. fmp2. auto.
  - f_equal; [auto|]. apply map_id_Forall. fmp2. auto.
  - f_equal; [apply pred_id|auto|apply brs_id]; cbn.
    + fmp2. auto.
    + auto.
    + intros l E. inv_ih. fmp2. auto.
    + fmp2. auto.
  - f_equal. apply map_id_Forall. fmp2. destruct x; cbn in *. bsplit'. destruct Hx as [Ht Hb].
    unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal. apply map_id_Forall. fmp2. destruct x; cbn in *. bsplit'. destruct Hx as [Ht Hb].
    unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal; auto. apply map_id_Forall. fmp2. auto.
Qed.

Lemma Forall_andb {A} (f g : A -> bool) l :
  Forall (fun x => f x = true) l -> Forall (fun x => g x = true) l -> Forall (fun x => (f x && g x) = true) l.
Proof. intros H1 H2. induction H1; inversion H2; subst; constructor; [now apply andb_true_intro|auto]. Qed.

Ltac fcomb := repeat match goal with
  | H1 : Forall (fun _ => _ = true) ?l, H2 : Forall (fun _ => _ = true) ?l |- _ =>
      let H := fresh "Hc" in pose proof (Forall_andb _ _ _ H1 H2) as H; clear H1 H2; cbn beta in H
  end.

Ltac fmp3 := fcomb; fmp2; bsplit'.

Lemma subst_closed : forall t s k, napp t = true -> closedn k t = true -> subst s k t = t.
Proof.
  induction t using ast_ind; intros s0 k0 Hn Hc; cbn in Hn, Hc |- *; fold napp in *; bsplit'; fall.
  all: try solve [f_equal; auto].
  - destruct (Nat.leb_spec k0 n); [apply Nat.ltb_lt in Hc; lia|reflexivity].
  - f_equal. apply map_id_Forall. fmp3. auto.
  - rewrite IHt by auto. rewrite mkApps_tApp_normal.
    + f_equal. apply map_id_Forall. fmp3. auto.
    + destruct (isApp t); [discriminate|reflexivity].
    + destruct args; [discriminate|]. discriminate.
  - f_equal; [apply pred_id|auto|apply brs_id]; cbn.
    + fmp3. auto.
    + auto.
    + intros l E. inv_ih. fmp3. auto.
    + fmp3. auto.
  - f_equal. apply map_id_Forall. fmp3. destruct x; cbn in *. bsplit'. destruct Hx as [Ht Hb].
    unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal. apply map_id_Forall. fmp3. destruct x; cbn in *. bsplit'. destruct Hx as [Ht Hb].
    unfold map_def; cbn. now rewrite Ht, Hb.
  - f_equal; auto. apply map_id_Forall. fmp3. auto.
Qed.

(** [distr_subst] on a term with no free variable beyond the substituted ones. *)
Lemma distr_subst_closed : forall t σ s k, closedn (k + #|s|) t = true ->
  subst σ k (subst s k t) = subst (map (subst σ 0) s) k t.
Proof.
  induction t using ast_ind; intros σ s0 k0 Hc; cbn in Hc |- *; rewrite <- ?Nat.add_succ_l in *; bsplit'; fall.
  all: try solve [f_equal; auto].
  - apply Nat.ltb_lt in Hc. destruct (Nat.leb_spec k0 n).
    + destruct (nth_error s0 (n - k0)) eqn:E; [|apply nth_error_None in E; lia].
      rewrite nth_error_map, E. cbn.
      replace k0 with (0 + k0) at 1 by reflexivity. rewrite <- commut_lift_subst by lia. reflexivity.
    + cbn. destruct (Nat.leb_spec k0 n); [lia|reflexivity].
  - f_equal. map_ih2. auto.
  - rewrite subst_mkApps. f_equal; [auto|]. map_ih2. auto.
  - f_equal; [apply pred_comp|auto|apply brs_comp]; cbn.
    + fmp2. auto.
    + rewrite Nat.add_assoc in *. auto.
    + intros l E. inv_ih. fmp2. auto.
    + fmp2. rewrite Nat.add_assoc in *. auto.
  - f_equal. map_ih2. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. bsplit'. rewrite Nat.add_assoc in *. f_equal; auto.
  - f_equal. map_ih2. destruct x; cbn in *. unfold map_def; cbn. rewrite !length_map.
    destruct Hx as [Ht Hb]. bsplit'. rewrite Nat.add_assoc in *. f_equal; auto.
  - f_equal; auto. map_ih2. auto.
Qed.

(** ** Closedness under [subst_instance], [lift], [subst] *)

Lemma forallb_map_ext_Forall {A B} (p : B -> bool) (f : A -> B) (q : A -> bool) l :
  Forall (fun x => p (f x) = q x) l -> forallb p (map f l) = forallb q l.
Proof. induction 1; cbn; congruence. Qed.

Lemma closedn_subst_instance : forall t k u, closedn k (subst_instance u t) = closedn k t.
Proof.
  induction t using ast_ind; intros k0 u0; cbn; auto.
  all: try (rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity).
  - apply forallb_map_ext_Forall. fmp. auto.
  - rewrite IHt. f_equal. apply forallb_map_ext_Forall. fmp. auto.
  - destruct p as [pu ps pc pr [pi|]]; cbn in *; unfold test_predicate; cbn.
    + rewrite IHt0, IHt, (forallb_map_ext_Forall _ _ (closedn k0)) by (fmp; auto).
      rewrite (forallb_map_ext_Forall _ _ (closedn k0)) by (specialize (H0 _ eq_refl); fmp; auto).
      f_equal. apply forallb_map_ext_Forall. fmp. destruct x; unfold test_branch, map_branch; cbn in *. auto.
    + rewrite IHt0, IHt, (forallb_map_ext_Forall _ _ (closedn k0)) by (fmp; auto).
      f_equal. apply forallb_map_ext_Forall. fmp. destruct x; unfold test_branch, map_branch; cbn in *. auto.
  - rewrite length_map. apply forallb_map_ext_Forall. fmp. destruct x, Hx; unfold test_def, map_def; cbn in *. congruence.
  - rewrite length_map. apply forallb_map_ext_Forall. fmp. destruct x, Hx; unfold test_def, map_def; cbn in *. congruence.
  - rewrite IHt1, IHt2. f_equal. f_equal. apply forallb_map_ext_Forall. fmp. auto.
Qed.

Lemma closedn_mkApps k f l : closedn k (mkApps f l) = closedn k f && forallb (closedn k) l.
Proof.
  destruct l as [|a l]; cbn; [now rewrite andb_true_r|]. destruct f; try reflexivity.
  cbn. rewrite forallb_app. cbn. rewrite andb_assoc. reflexivity.
Qed.

Ltac bintro := repeat (apply andb_true_intro; split).

Lemma closedn_lift : forall t n k i, i <= k -> closedn k t = true -> closedn (n + k) (lift n i t) = true.
Proof.
  induction t using ast_ind; intros n0 k0 i0 Hle Hc; cbn in Hc |- *; bsplit'; fall; bintro; auto.
  all: try (rewrite <- Nat.add_succ_r; apply IHt2 || apply IHt3; auto; lia).
  all: try (rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto; fail).
  - apply Nat.ltb_lt in Hc. apply Nat.ltb_lt. destruct (Nat.leb_spec i0 n); lia.
  - cbn. rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto.
  - cbn. match goal with |- closedn ?a _ = _ => replace a with (n0 + (#|pcontext p| + k0)) by lia end. apply IHt; [lia|auto].
  - cbn. destruct (pinvert p) eqn:E; cbn in *; [|reflexivity]. specialize (H0 _ eq_refl). fall.
    rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto.
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x; unfold test_branch, map_branch in *; cbn in *.
    match goal with |- closedn ?a _ = _ => replace a with (n0 + (#|bcontext| + k0)) by lia end. apply Hx; [lia|auto].
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x, Hx; unfold test_def, map_def in *; cbn in *. bsplit'.
    rewrite length_map. bintro; auto. match goal with |- closedn ?a _ = _ => replace a with (n0 + (#|mfix| + k0)) by lia end. apply H1; [lia|auto].
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x, Hx; unfold test_def, map_def in *; cbn in *. bsplit'.
    rewrite length_map. bintro; auto. match goal with |- closedn ?a _ = _ => replace a with (n0 + (#|mfix| + k0)) by lia end. apply H1; [lia|auto].
Qed.

Lemma closedn_subst_gen : forall t s k k', forallb (closedn k') s = true -> closedn (k + #|s|) t = true -> closedn (k + k') (subst s k t) = true.
Proof.
  induction t using ast_ind; intros s0 k0 k' Hs Hc; cbn in Hc |- *; bsplit'; fall;
    apply (proj2 (forallb_Forall_iff (closedn k') s0)) in Hs; bintro; auto.
  all: try (rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto; fail).
  all: try (change (S (k0 + k')) with (S k0 + k'); match goal with H : forall _, _ |- _ => solve [eapply H; eauto] end).
  - apply Nat.ltb_lt in Hc. destruct (Nat.leb_spec k0 n).
    + destruct (nth_error s0 (n - k0)) eqn:E; [|apply nth_error_None in E; lia].
      apply closedn_lift; [lia|].
      apply forallb_Forall_iff in Hs. eapply Forall_forall in Hs; [exact Hs|eapply nth_error_In; eauto].
    + cbn. apply Nat.ltb_lt. lia.
  - rewrite closedn_mkApps. bintro; auto. rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto.
  - cbn. rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto.
  - cbn. replace (#|pcontext p| + (k0 + k')) with ((#|pcontext p| + k0) + k') by lia.
    apply IHt; auto. rewrite <- Nat.add_assoc. auto.
  - cbn. destruct (pinvert p) eqn:E; cbn in *; [|reflexivity]. specialize (H0 _ eq_refl). fall.
    apply (proj2 (forallb_Forall_iff (closedn k') s0)) in Hs.
    rewrite forallb_map; apply forallb_Forall_iff; fmp2; eauto.
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x; unfold test_branch, map_branch in *; cbn in *.
    replace (#|bcontext| + (k0 + k')) with ((#|bcontext| + k0) + k') by lia.
    apply Hx; auto. rewrite <- Nat.add_assoc. auto.
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x, Hx; unfold test_def, map_def in *; cbn in *. bsplit'.
    rewrite length_map. bintro; eauto. replace (#|mfix| + (k0 + k')) with ((#|mfix| + k0) + k') by lia.
    apply H1; auto. rewrite <- Nat.add_assoc. auto.
  - rewrite forallb_map; apply forallb_Forall_iff. fmp2. destruct x, Hx; unfold test_def, map_def in *; cbn in *. bsplit'.
    rewrite length_map. bintro; eauto. replace (#|mfix| + (k0 + k')) with ((#|mfix| + k0) + k') by lia.
    apply H1; auto. rewrite <- Nat.add_assoc. auto.
Qed.

Lemma closedn_subst t s k : forallb (closedn 0) s = true -> closedn (k + #|s|) t = true -> closedn k (subst s k t) = true.
Proof. intros. pose proof (closedn_subst_gen t s k 0) as Hg. rewrite Nat.add_0_r in Hg. auto. Qed.
