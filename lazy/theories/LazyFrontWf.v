(* Distributed under the terms of the MIT license. *)
(** * LazyFrontWf.v — [env_front] of a translated well-formed environment (WP-D2 run 2, R2)

    [env_front decls (trans_local Γ)] from [wf Σ], [wf_local Σ Γ] and
    [trans_global_decls Σ.1.(declarations) = Some decls], through
    [LazyFrontRaw.env_raw_front].  The fragment of the translated bodies
    is WP-D4's typing-side lemma (R1); it enters here as the hypothesis
    [HR1] (its statement, for every universe context: the bodies of
    declarations are typed at the declaration's own universes).

    [env_front_trans] (R2) from [env_raw_trans] (the constants, the
    parameters, the constructor fields) and [ctx_raw_trans] (the
    hypotheses).  A constructor's fields are typed in [arities_env], so
    their fragment is the separate hypothesis [HR1a]; a match on the
    block itself cannot occur there (the arities have no eliminations,
    [ind_kelim = None], and [type_Case] asks for an allowed one), which
    [typing_mentions] records. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp PCUICClosedTyp.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic LazyFront LazyAstLemmas LazyReflect LazyFrontEnv LazyFrontOk LazyFrontRaw.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFoundationsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Module TCF := TemplateConversionFoundations.TemplateConversionTranslation.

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

(** ** 3. Positions *)

Fixpoint ilevn (ns : list kername) (x : kername) : nat :=
  match ns with [] => 0 | n :: ns' => if eqb n x then S #|ns'| else ilevn ns' x end.

Lemma ilev_names (Σ0 : Ast.Env.global_declarations) x : ilev Σ0 x = ilevn (map fst Σ0) x.
Proof. induction Σ0 as [|[n d] Σ0 IH]; cbn; [reflexivity|]. rewrite length_map, IH. reflexivity. Qed.

Lemma ilevn_le ns x : ilevn ns x <= #|ns|.
Proof. induction ns as [|n ns IH]; cbn; [lia|]. destruct (eqb n x); lia. Qed.

Lemma ilevn_hit l kn ns : ~ In kn l -> ilevn (l ++ kn :: ns) kn = S #|ns|.
Proof.
  induction l as [|n l IH]; intros H; cbn; [rewrite eqb_refl; reflexivity|].
  destruct (eqb_spec n kn) as [->|_]; [exfalso; apply H; left; reflexivity|]. apply IH. intros h; apply H; right; exact h.
Qed.

Lemma ilevn_miss l kn ns x : ~ In x l -> x <> kn -> ilevn (l ++ kn :: ns) x = ilevn ns x.
Proof.
  induction l as [|n l IH]; intros H1 H2; cbn.
  - destruct (eqb_spec kn x); [congruence|reflexivity].
  - destruct (eqb_spec n x) as [->|_]; [exfalso; apply H1; left; reflexivity|]. apply IH; [intros h; apply H1; right; exact h|exact H2].
Qed.

Lemma trans_decls_names ds ds' : trans_global_decls ds = Some ds' -> map fst ds' = map fst ds.
Proof.
  unfold trans_global_decls. revert ds'. induction ds as [|[kn d] ds IH]; intros ds' H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (trans_global_decl kn d) as [g|]; cbn in H; [|discriminate].
    destruct (map_option_out _) as [tl|] eqn:E; [|discriminate]. injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

(** The declaration of [kn] splits the environment: newer declarations
    (fresh names), [kn], older declarations (where [kn]'s declaration is
    checked). *)
Lemma split_decl {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {univs retro} : forall ds kn d,
  on_global_decls (lift_typing typing) univs retro ds -> In (kn, d) ds ->
  ∑ l ds'', (ds = l ++ (kn, d) :: ds'') × ~ In kn (map fst l) ×
    (forall x, In x (map fst ds'') -> ~ In x (map fst l) /\ x <> kn) ×
    on_global_decls (lift_typing typing) univs retro ds'' × on_global_decls_data (lift_typing typing) univs retro ds'' kn d.
Proof.
  intros ds kn d H. induction H as [|ds kn0 d0 H IH data]; intros Hin; [exfalso; destruct Hin|].
  pose proof (kn_fresh _ _ _ _ _ _ data) as Hf. rewrite fresh_global_iff_not_In in Hf.
  assert (Hne : forall y, In y (map fst ds) -> y <> kn0) by (intros y Hy ->; contradiction).
  destruct (eqb_specT kn0 kn) as [<-|Hk].
  - assert (Ed : d0 = d).
    { cbn in Hin. destruct Hin as [[= ->]|Hin]; [reflexivity|]. exfalso. apply (Hne kn0); [|reflexivity].
      apply in_map_iff. exists (kn0, d). auto. }
    subst d0. exists [], ds. split; [reflexivity|]. split; [intros []|]. split; [|split; assumption].
    intros x Hx. split; [intros []|]. intros ->. contradiction.
  - assert (Hin' : In (kn, d) ds) by (cbn in Hin; destruct Hin as [[= -> _]|Hin]; [congruence|exact Hin]).
    destruct (IH Hin') as (l & ds'' & E & Hkn & Hx & H'' & D). exists ((kn0, d0) :: l), ds''.
    split; [rewrite E; reflexivity|]. split.
    + cbn. intros [Heq|Hl]; [congruence|contradiction].
    + split; [|split; assumption]. intros x Hxx. destruct (Hx x Hxx) as [A B]. split; [|exact B].
      cbn. intros [Heq|Hl]; [|contradiction]. apply (Hne x); [|symmetry; exact Heq].
      rewrite E, map_app. apply in_app_iff. right. right. exact Hxx.
Qed.

(** ** 4. A typed term mentions only declared constants and eliminable inductives *)

Definition is_const_decl (d : global_decl) : bool := match d with ConstantDecl _ => true | _ => false end.
Definition has_elim (i : nat) (d : global_decl) : bool :=
  match d with
  | InductiveDecl md => match nth_error md.(ind_bodies) i with Some id => is_some id.(ind_kelim) | None => false end
  | _ => false
  end.

Definition is_ind_decl (d : global_decl) : bool := match d with InductiveDecl _ => true | _ => false end.

Definition mnode (ds : global_declarations) (t : T.term) : bool :=
  match t with
  | T.tConst c _ => existsb (fun x => eqb x.1 c && is_const_decl x.2) ds
  | T.tInd i _ | T.tConstruct i _ _ => existsb (fun x => eqb x.1 (inductive_mind i) && is_ind_decl x.2) ds
  | T.tProj p _ => existsb (fun x => eqb x.1 (inductive_mind p.(proj_ind)) && is_ind_decl x.2) ds
  | T.tCase ci _ _ _ => existsb (fun x => eqb x.1 (inductive_mind ci.(ci_ind)) && has_elim (inductive_ind ci.(ci_ind)) x.2) ds
  | _ => true
  end.

Lemma All_mentions (ds : global_declarations) (l : list term) :
  All (fun t => htest (mnode ds) (trans t) = true) l -> forallb (htest (mnode ds)) (map trans l) = true.
Proof. induction 1 as [|x l h _ IH]; cbn; [reflexivity|]. rewrite h, IH. reflexivity. Qed.

Lemma ctx_inst_mentions {P : context -> term -> term -> Type} {Q : term -> Type} {Γ args Δ} :
  ctx_inst (fun Γ t T => P Γ t T × Q t) Γ args Δ -> All Q args.
Proof.
  induction 1 as [|na s t i inst Δ h _ IH|na s b t inst Δ _ IH];
    [constructor|constructor; [exact h.2|exact IH]|exact IH].
Qed.

Lemma All2i_right_impl {A B} {R : nat -> A -> B -> Type} (Q : B -> Type) {n l l'} :
  All2i R n l l' -> (forall i a b, R i a b -> Q b) -> All Q l'.
Proof. induction 1 as [|i a b l l' h _ IH]; intros F; constructor; [exact (F _ _ _ h)|exact (IH F)]. Qed.

Lemma in_existsb_pair {X} (f : kername * X -> bool) l x : In x l -> f x = true -> existsb f l = true.
Proof. intros H Hf. apply existsb_exists. eauto. Qed.

Theorem typing_mentions {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ.1) Γ t A :
  typing Σ Γ t A -> htest (mnode Σ.1.(declarations)) (trans t) = true.
Proof.
  intro h.
  set (P := fun (Σ : global_env_ext) (Γ : context) (t T : term) => htest (mnode Σ.1.(declarations)) (trans t) = true).
  set (Pj := fun (Σ : global_env_ext) (Γ : context) (j : judgment) =>
    option_default (fun t => htest (mnode Σ.1.(declarations)) (trans t) = true) (j_term j) True ×
    htest (mnode Σ.1.(declarations)) (trans (j_typ j)) = true).
  change (P Σ Γ t A). revert Σ wfΣ Γ t A h.
  apply (typing_ind_env P Pj (fun _ _ => unit)); subst P Pj; cbn beta; intros.
  1:{ destruct X as [htm [s [[_ hs] _]]]. split; [|exact hs].
      destruct (j_term j); cbn in *; [exact htm.2|exact I]. }
  1: exact tt.
  all: cbn [trans].
  all: repeat match goal with h : _ × (htest _ _ = true) |- _ =>
         let a := fresh "pj" in let b := fresh "pj" in destruct h as [a b]; cbn in a, b end.
  - (* rel *) reflexivity.
  - (* sort *) reflexivity.
  - (* prod *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite ?andb_true_iff; repeat split; assumption.
  - (* lambda *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite ?andb_true_iff; repeat split; assumption.
  - (* letin *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite ?andb_true_iff; repeat split; assumption.
  - (* app *) apply (htest_mkApps _ (fun _ _ => eq_refl)); [assumption|]. cbn. rewrite andb_true_r. assumption.
  - (* const *) rewrite htest_eq. cbn [mnode hkids]. rewrite andb_true_r.
    apply (in_existsb_pair _ _ (cst, ConstantDecl decl) H0). cbn. rewrite eqb_refl. reflexivity.
  - (* ind *) apply (htest_mkApps _ (fun _ _ => eq_refl)).
    + rewrite htest_eq. cbn [mnode hkids]. rewrite andb_true_r.
      match goal with h : declared_inductive _ _ _ _ |- _ => destruct h as [hm _] end.
      apply (in_existsb_pair _ _ _ hm). cbn. rewrite eqb_refl. reflexivity.
    + apply All_mentions. match goal with h : ctx_inst _ _ _ _ |- _ => exact (ctx_inst_mentions h) end.
  - (* construct *) apply (htest_mkApps _ (fun _ _ => eq_refl)).
    + rewrite htest_eq. cbn [mnode hkids]. rewrite andb_true_r.
      match goal with h : declared_constructor _ _ _ _ _ |- _ => destruct h as [[hm _] _] end.
      apply (in_existsb_pair _ _ _ hm). cbn. rewrite eqb_refl. reflexivity.
    + apply All_mentions. match goal with h : ctx_inst _ _ _ _ |- _ => exact (ctx_inst_mentions h) end.
  - (* case *)
    match goal with h : ctx_inst _ _ _ _ |- _ => pose proof (ctx_inst_mentions h) as Hargs end.
    apply All_app in Hargs as [Hpars Hinds]. subst indices.
    rewrite htest_eq. apply andb_true_iff. split.
    + cbn [mnode]. destruct isdecl as [Hm Hi]. apply (in_existsb_pair _ _ (inductive_mind (ci_ind ci), InductiveDecl mdecl) Hm).
      cbn. rewrite eqb_refl, Hi. cbn. destruct (ind_kelim idecl); [reflexivity|discriminate].
    + cbn [hkids T.pparams T.preturn T.pinvert option_default]. rewrite !andb_true_iff. repeat split.
      * apply All_mentions, Hpars.
      * assumption.
      * apply All_mentions, Hinds.
      * assumption.
      * rewrite forallb_map. apply forallb_forall. intros br Hbr. cbn.
        match goal with h : All2i _ _ _ brs |- _ =>
          pose proof (All2i_right_impl (fun br => htest (mnode (declarations Σ.1)) (trans (bbody br)) = true) h
            (fun i cd b x => snd (fst (snd (snd x))))) as Hb end.
        destruct (All_In _ _ _ Hbr Hb) as [Hbb]. exact Hbb.
  - (* proj *) rewrite htest_eq. cbn [mnode hkids]. apply andb_true_iff. split; [|assumption].
    match goal with h : declared_projection _ _ _ _ _ _ |- _ => destruct h as [[[hm _] _] _] end.
    apply (in_existsb_pair _ _ _ hm). cbn. rewrite eqb_refl. reflexivity.
  - (* fix *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite forallb_map. apply forallb_forall. intros d Hd. cbn.
    match goal with h : All (on_def_type (fun _ _ => _ × _) _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[_ Ht]] end.
    match goal with h : All (on_def_body (fun _ _ => _ × _) _ _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[Hb _]] end.
    cbn in Ht, Hb. rewrite Ht, Hb. reflexivity.
  - (* cofix *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite forallb_map. apply forallb_forall. intros d Hd. cbn.
    match goal with h : All (on_def_type (fun _ _ => _ × _) _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[_ Ht]] end.
    match goal with h : All (on_def_body (fun _ _ => _ × _) _ _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[Hb _]] end.
    cbn in Ht, Hb. rewrite Ht, Hb. reflexivity.
  - (* prim: a literal mentions nothing; an array's components by induction *)
    match goal with h : primitive_typing_hyps ?T _ _ _ |- _ =>
      tryif unify T (@typing cf gc) then fail else destruct h end;
      cbn [trans trans_prim projT2]; try reflexivity.
    rewrite htest_eq. cbn [mnode hkids andb]. rewrite !andb_true_iff. repeat split; try assumption.
    apply All_mentions. assumption.
  - assumption.
Qed.

Lemma existsb_pair_in {X} (f : kername * X -> bool) l : existsb f l = true -> exists x, In x l /\ f x = true.
Proof. intros H. apply existsb_exists in H. exact H. Qed.

(** What a prefix-typed term mentions is below the declaration. *)
Lemma mentions_below (decls : Ast.Env.global_declarations) (ds l ds'' E : global_declarations) kn d :
  map fst decls = map fst ds -> ds = l ++ (kn, d) :: ds'' -> ~ In kn (map fst l) ->
  (forall x, In x (map fst ds'') -> ~ In x (map fst l) /\ x <> kn) ->
  (forall x y, In (x, y) E -> (is_const_decl y = true \/ exists i, has_elim i y = true) -> In x (map fst ds'')) ->
  forall u, htest (mnode E) u = true -> below decls (ilev decls kn) u = true.
Proof.
  intros Hn Hs Hl Hx HE u Hu. rewrite below_htest. revert Hu. apply htest_impl.
  assert (Hk : ilev decls kn = S #|ds''|).
  { rewrite ilev_names, Hn, Hs, map_app. cbn. rewrite ilevn_hit by exact Hl. rewrite length_map. reflexivity. }
  assert (Hy : forall y, In y (map fst ds'') -> ilev decls y < S #|ds''|).
  { intros y Hy. destruct (Hx y Hy) as [A B]. rewrite ilev_names, Hn, Hs, map_app. cbn. rewrite ilevn_miss by assumption.
    pose proof (ilevn_le (map fst ds'') y). rewrite length_map in H. lia. }
  intros t Ht. destruct t as [| | | | | | | | |c0 u0| | | | | | | | | |]; cbn in Ht |- *; auto.
  - apply existsb_pair_in in Ht as ([x y] & Hin & Hf). apply andb_true_iff in Hf as [Ex Hc]. cbn in Ex, Hc.
    apply eqb_eq in Ex. subst x. destruct (has_body decls c0); [|reflexivity]. rewrite Hk. apply Nat.ltb_lt, Hy.
    apply (HE c0 y Hin). left. exact Hc.
  - apply existsb_pair_in in Ht as ([x y] & Hin & Hf). apply andb_true_iff in Hf as [Ex Hc]. cbn in Ex, Hc.
    apply eqb_eq in Ex. subst x. destruct (is_declared_ind decls _); [|reflexivity]. rewrite Hk. apply Nat.ltb_lt, Hy.
    apply (HE _ y Hin). right. eexists. exact Hc.
Qed.

(** What a prefix-typed term mentions is older than the declaration
    (WP-FFix's [refs]): a constant of the prefix, an inductive of the
    prefix or (in the arities environment of a block) the block itself. *)
Lemma mentions_refs (decls : Ast.Env.global_declarations) (ds l ds'' E : global_declarations) kn d ni :
  map fst decls = map fst ds -> ds = l ++ (kn, d) :: ds'' -> ~ In kn (map fst l) ->
  (forall x, In x (map fst ds'') -> ~ In x (map fst l) /\ x <> kn) ->
  ilev decls kn <= ni ->
  (forall x y, In (x, y) E -> is_const_decl y = true -> In x (map fst ds'')) ->
  (forall x y, In (x, y) E -> is_ind_decl y = true -> In x (map fst ds'') \/ (x = kn /\ ilev decls kn < ni)) ->
  forall u, htest (mnode E) u = true -> refs decls (ilev decls kn) ni u = true.
Proof.
  intros Hn Hs Hl Hx Hni HEc HEi u Hu. rewrite refs_htest. revert Hu. apply htest_impl.
  assert (Hk : ilev decls kn = S #|ds''|).
  { rewrite ilev_names, Hn, Hs, map_app. cbn. rewrite ilevn_hit by exact Hl. rewrite length_map. reflexivity. }
  assert (Hy : forall y, In y (map fst ds'') -> ilev decls y < S #|ds''|).
  { intros y Hy. destruct (Hx y Hy) as [A B]. rewrite ilev_names, Hn, Hs, map_app. cbn. rewrite ilevn_miss by assumption.
    pose proof (ilevn_le (map fst ds'') y). rewrite length_map in H. lia. }
  assert (Hind : forall x, existsb (fun z => eqb z.1 x && is_ind_decl z.2) E = true -> ilev decls x < ni).
  { intros x Hex. apply existsb_pair_in in Hex as ([x' y] & Hin & Hf). apply andb_true_iff in Hf as [Ex Hc]. cbn in Ex, Hc.
    apply eqb_eq in Ex. subst x'. destruct (HEi x y Hin Hc) as [H|[-> H]]; [|exact H]. specialize (Hy x H). lia. }
  intros t Ht. destruct t as [| | | | | | | | |c0 u0|i u0|i k u0|ci p c brs|p c| | | | | |]; cbn in Ht |- *; auto.
  - apply existsb_pair_in in Ht as ([x y] & Hin & Hf). apply andb_true_iff in Hf as [Ex Hc]. cbn in Ex, Hc.
    apply eqb_eq in Ex. subst x. rewrite Hk. apply Nat.ltb_lt, Hy, (HEc c0 y Hin Hc).
  - apply Nat.ltb_lt, Hind, Ht.
  - apply Nat.ltb_lt, Hind, Ht.
  - apply Nat.ltb_lt, Hind. apply existsb_pair_in in Ht as ([x y] & Hin & Hf). apply andb_true_iff in Hf as [Ex Hc].
    apply (in_existsb_pair _ _ _ Hin). cbn in *. rewrite Ex. cbn. destruct y; [discriminate|reflexivity].
  - apply Nat.ltb_lt, Hind, Ht.
Qed.

Lemma lift_mentions {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ.1) Γ j :
  lift_typing typing Σ Γ j ->
  htest (mnode Σ.1.(declarations)) (trans (j_typ j)) = true /\
  option_default (fun t => htest (mnode Σ.1.(declarations)) (trans t) = true) (j_term j) True.
Proof.
  intros [ht [s [hs _]]]. split; [exact (typing_mentions wfΣ _ _ _ hs)|].
  destruct (j_term j); cbn in *; [exact (typing_mentions wfΣ _ _ _ ht)|exact I].
Qed.

Lemma htest_mkApps_inv P f args : htest P (T.mkApps f args) = true -> forallb (htest P) args = true.
Proof.
  destruct args as [|a args]; [reflexivity|]. destruct f; cbn [T.mkApps]; intros H; apply htest_kids in H; cbn [hkids] in H;
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; auto.
  rewrite forallb_app in H0. repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end. auto.
Qed.

Lemma it_mkProd_cons d l s t : it_mkProd_or_LetIn (d :: l) s t = it_mkProd_or_LetIn l (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t).
Proof. reflexivity. Qed.

(** The declarations of a product telescope are its subterms. *)
Lemma htest_it_mkProd P : forall l s t, htest P (trans (it_mkProd_or_LetIn l s t)) = true ->
  htest P (trans t) = true /\ forall d, In d l -> htest P (trans (decl_type d)) = true /\
    option_default (fun b => htest P (trans b) = true) (decl_body d) True.
Proof.
  induction l as [|d l IH]; intros s t H; [split; [exact H|intros ? []]|].
  rewrite it_mkProd_cons in H. destruct (IH _ _ H) as [H1 H2].
  assert (Hd : htest P (trans t) = true /\ htest P (trans (decl_type d)) = true /\
    option_default (fun b => htest P (trans b) = true) (decl_body d) True).
  { unfold mkProd_or_LetIn in H1. destruct (decl_body d) as [b|]; cbn [trans] in H1; apply htest_kids in H1; cbn [hkids] in H1;
      repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; cbn; auto. }
  destruct Hd as (A & B & C). split; [exact A|]. intros d' [<-|Hd']; [auto|exact (H2 d' Hd')].
Qed.

Lemma refs_node_abs Σ nc ni kn ninds u t k : (forall f a, t <> T.tApp f a) -> refs_node Σ nc ni t = true ->
  refs_node Σ nc ni (abstract_inductive_block kn ninds k u t) = true.
Proof.
  intros Ha. destruct t; cbn; auto; try (exfalso; eapply Ha; reflexivity).
  match goal with |- context [if ?b then _ else _] => destruct b end; auto.
Qed.

Lemma refs_abs Σ nc ni kn ninds u t k : refs Σ nc ni t = true -> refs Σ nc ni (abstract_inductive_block kn ninds k u t) = true.
Proof.
  rewrite !refs_htest. apply (htest_abs kn ninds u _ (fun _ => eq_refl) (htest_mkApps _ (fun _ _ => eq_refl))
    (fun t k => refs_node_abs Σ nc ni kn ninds u t k)).
Qed.

Lemma in_ctx_dterms np (ctx : Ast.Env.context) d t : In (d, t) (ctx_dterms np ctx) ->
  exists x, In x ctx /\ (t = x.(TemplateBasicAst.decl_type) \/ x.(TemplateBasicAst.decl_body) = Some t).
Proof.
  induction ctx as [|x ctx IH]; cbn; [intros []|]. rewrite in_app_iff. intros [H|[H|H]].
  - destruct (TemplateBasicAst.decl_body x) as [b|] eqn:Eb; [|destruct H]. destruct H as [[= _ <-]|[]]. exists x. auto.
  - injection H as _ <-. exists x. auto.
  - destruct (IH H) as (y & Hy & E). exists y. auto.
Qed.

(** A smashed context keeps a property of its terms closed under
    substitution. *)
Lemma smash_context_terms (Q : term -> Prop) (HQ : forall s k t, Forall Q s -> Q t -> Q (subst s k t)) :
  forall Δ Γ, (forall d, In d Γ -> Q (decl_type d) /\ option_default Q (decl_body d) True) ->
  (forall d, In d Δ -> Q (decl_type d) /\ option_default Q (decl_body d) True) ->
  forall d, In d (smash_context Γ Δ) -> Q (decl_type d) /\ option_default Q (decl_body d) True.
Proof.
  induction Δ as [|d0 Δ IH]; intros Γ HΓ HΔ d Hd; cbn in Hd; [exact (HΓ d Hd)|].
  destruct d0 as [na [b|] ty srt]; cbn in Hd.
  - refine (IH _ _ _ d Hd); [|intros x Hx; apply HΔ; right; exact Hx].
    destruct (HΔ _ (or_introl eq_refl)) as [_ Hb]. cbn in Hb.
    intros x Hx. unfold subst_context in Hx. rewrite fold_context_k_alt in Hx.
    apply In_nth_error in Hx as (k & Hk). rewrite nth_error_mapi in Hk.
    destruct (nth_error Γ k) as [y|] eqn:Ey; cbn in Hk; [|discriminate]. injection Hk as <-.
    destruct (HΓ y (nth_error_In _ _ Ey)) as [H1 H2]. cbn. split; [apply HQ; [constructor; [exact Hb|constructor]|exact H1]|].
    destruct (decl_body y); cbn in *; [apply HQ; [constructor; [exact Hb|constructor]|exact H2]|exact I].
  - refine (IH _ _ _ d Hd); [|intros x Hx; apply HΔ; right; exact Hx].
    intros x Hx. apply in_app_iff in Hx as [Hx|[<-|[]]]; [exact (HΓ x Hx)|exact (HΔ _ (or_introl eq_refl))].
Qed.

Lemma in_projs ind npars u params sorts y : forall k, In y (projs ind npars u params sorts k) ->
  exists k' s, y = tProj (mkProjection ind npars k') u params s (tRel 0).
Proof. induction k as [|k IH]; cbn; [intros []|]. intros [<-|H]; [eauto|exact (IH H)]. Qed.

(** ** 5. Lists and contexts *)

Lemma map_split {A B} (f : A -> B) : forall l pre x post, map f l = pre ++ x :: post ->
  exists pre0 x0 post0, l = pre0 ++ x0 :: post0 /\ #|pre0| = #|pre| /\ #|post0| = #|post| /\ f x0 = x.
Proof.
  induction l as [|y l IH]; intros pre x post E; [destruct pre; discriminate|].
  destruct pre as [|z pre]; cbn in E; injection E as E1 E2.
  - exists [], y, l. subst. rewrite length_map. repeat split.
  - destruct (IH _ _ _ E2) as (pre0 & x0 & post0 & -> & L1 & L2 & Fx). exists (y :: pre0), x0, post0.
    repeat split; cbn; try lia; auto.
Qed.

Lemma mapi_split {A B} (f : nat -> A -> B) l pre x post : mapi f l = pre ++ x :: post ->
  exists x0, nth_error l #|pre| = Some x0 /\ x = f #|pre| x0 /\ #|l| = (#|pre| + S #|post|)%nat.
Proof.
  intros E. pose proof (f_equal (fun l => nth_error l #|pre|) E) as N. cbn in N.
  rewrite nth_error_mapi, nth_error_app2, Nat.sub_diag in N by lia. cbn in N.
  destruct (nth_error l #|pre|) as [x0|] eqn:Ex; cbn in N; [|discriminate]. injection N as <-.
  exists x0. split; [reflexivity|split; [reflexivity|]]. rewrite <- (mapi_length f l), E, length_app. cbn. lia.
Qed.

Lemma sorts_local_ctx_body {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} Σ0 Γ0 : forall Δ us pre d post b,
  sorts_local_ctx (lift_typing typing) Σ0 Γ0 Δ us -> Δ = pre ++ d :: post -> decl_body d = Some b ->
  typing Σ0 (Γ0 ,,, post) b (decl_type d).
Proof.
  intros Δ. induction Δ as [|d0 Δ IH]; intros us pre d post b H E Eb; [destruct pre; discriminate|].
  destruct d0 as [na [b0|] ty s0].
  - destruct pre as [|x pre]; cbn in E; injection E as E1 E2.
    + subst d post. cbn in H. destruct H as [_ H]. destruct H as [Hb _]. cbn in Hb, Eb. injection Eb as <-. exact Hb.
    + subst. cbn in H. destruct H as [H _]. exact (IH us pre d post b H eq_refl Eb).
  - destruct us as [|u0 us]; cbn in H; [destruct H|]. destruct pre as [|x pre]; cbn in E; injection E as E1 E2.
    + subst d. cbn in Eb. discriminate.
    + subst. destruct H as [H _]. exact (IH us pre d post b H eq_refl Eb).
Qed.

Section CtxRaw.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {decls : Ast.Env.global_declarations}.
(** R1, WP-D4's: the translation of a typed term is in the fragment. *)
Hypothesis HR1 : forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true.

Theorem ctx_raw_trans Γ : wf_local Σ Γ -> ctx_raw decls (trans_local Γ).
Proof.
  intros wfΓ j d' b' Ej Eb. unfold trans_local in Ej. rewrite nth_error_map in Ej.
  destruct (nth_error Γ j) as [d|] eqn:Ed; cbn in Ej; [|discriminate]. injection Ej as <-.
  cbn in Eb. destruct (decl_body d) as [b|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  pose proof (All_local_env_nth_error wfΓ Ed) as H. destruct H as [Hb _]. rewrite Ebd in Hb. cbn in Hb.
  destruct Σ as [Σ1 φ]. exact (HR1 φ _ _ _ Hb).
Qed.

End CtxRaw.

Section Wf.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(declarations) = Some decls).

(** R1, WP-D4's: the translation of a typed term is in the fragment. *)
Hypothesis HR1 : forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true.

(** R1 for the constructors' field let-bodies (typed in [arities_env],
    not in [Σ]), also WP-D4's. *)
Hypothesis HR1a : forall ind md id cd pre d post b, declared_inductive Σ.1 ind md id -> In cd id.(ind_ctors) ->
  cstr_args cd = pre ++ d :: post -> decl_body d = Some b -> pfrag decls (trans b) = true.

(** ** The declarations *)

Lemma wf_prefix univs retro ds'' : on_global_univs univs -> on_global_decls (lift_typing typing) univs retro ds'' ->
  wf (mk_global_env univs ds'' retro).
Proof. intros H1 H2. split; [exact H1|exact H2]. Qed.

Theorem er_const_trans : forall c cb' b', lz_lookup decls c = Some (Ast.Env.ConstantDecl cb') -> cb'.(Ast.Env.cst_body) = Some b' ->
  pfrag decls b' = true /\ T.closedn 0 b' = true /\ below decls (ilev decls c) b' = true.
Proof.
  intros c cb' b' Hl Hb'.
  assert (Hc : tred_constant decls c = Some cb') by (unfold tred_constant; unfold lz_lookup in Hl; rewrite Hl; reflexivity).
  destruct (tred_constant_trans (StagedAgree.agree_trans translated) Hc) as [cb [Hdecl Ecb]]. subst cb'. cbn in Hb'.
  destruct (cst_body cb) as [b|] eqn:Ebody; cbn in Hb'; [|discriminate]. injection Hb' as <-.
  split; [|split].
  - pose proof (on_declared_constant wfΣ Hdecl) as H. unfold on_constant_decl in H. destruct H as [[Ht _] _].
    cbn in Ht. rewrite Ebody in Ht. cbn in Ht. exact (HR1 _ _ _ _ Ht).
  - apply closedn_trans. exact (declared_constant_closed_body Σ.1 c cb b wfΣ Hdecl Ebody).
  - destruct wfΣ as [Hu Hd].
    destruct (split_decl _ _ _ Hd Hdecl) as (l & ds'' & Es & Hkn & Hx & Hpre & data).
    pose proof (on_global_decl_d _ _ _ _ _ _ data) as Hon. cbn in Hon. unfold on_constant_decl in Hon.
    destruct Hon as [[Ht _] _]. cbn in Ht. rewrite Ebody in Ht. cbn in Ht.
    pose proof (@typing_mentions cf _ _ (mk_global_env _ ds'' _, cst_universes cb) (wf_prefix _ _ _ Hu Hpre) _ _ _ Ht) as Hm. cbn in Hm.
    eapply (mentions_below decls (declarations Σ.1) l ds'' ds'' c); eauto.
    + exact (trans_decls_names _ _ translated).
    + intros x y Hin _. apply in_map_iff. exists (x, y). auto.
Qed.

Lemma params_body {Σ0 : global_env_ext} (params : context) pre d post b :
  All_local_env (lift_typing typing Σ0) params -> params = pre ++ d :: post -> decl_body d = Some b ->
  typing Σ0 post b (decl_type d).
Proof.
  intros H E Eb. assert (Hn : nth_error params #|pre| = Some d) by (rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  pose proof (All_local_env_nth_error H Hn) as Hd. destruct Hd as [Hb _]. rewrite Eb in Hb. cbn in Hb.
  replace (skipn (S #|pre|) params) with post in Hb; [exact Hb|].
  rewrite E. clear. induction pre as [|x pre IH]; cbn; [reflexivity|exact IH].
Qed.

Theorem er_params_trans : forall ind md' id', tred_inductive decls ind = Some (md', id') ->
  forall pre d' post b', md'.(Ast.Env.ind_params) = pre ++ d' :: post -> d'.(TemplateBasicAst.decl_body) = Some b' ->
  pfrag decls b' = true /\ T.closedn #|post| b' = true /\ below decls (ilev decls (inductive_mind ind)) b' = true.
Proof.
  intros ind md' id' Hi pre d' post b' Ep Eb.
  destruct (tred_inductive_trans (StagedAgree.agree_trans translated) Hi) as [md [id [[Hdm Hdi] [Hmb Hib]]]].
  destruct (tred_translated_block _ _ _ Hmb) as [Epar _]. rewrite Epar in Ep. unfold trans_local in Ep.
  destruct (map_split _ _ _ _ _ Ep) as (pre0 & d & post0 & Ep0 & L1 & L2 & <-). cbn in Eb.
  destruct (decl_body d) as [b|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  pose proof (onParams (on_declared_minductive wfΣ Hdm)) as HP.
  pose proof (params_body _ _ _ _ _ HP Ep0 Ebd) as Ht.
  split; [|split].
  - exact (HR1 _ _ _ _ Ht).
  - rewrite <- L2. apply closedn_trans. exact (@subject_closed _ _ _ (Σ.1, ind_universes md) wfΣ _ _ _ Ht).
  - destruct wfΣ as [Hu Hd].
    destruct (split_decl _ _ _ Hd Hdm) as (l & ds'' & Es & Hkn & Hx & Hpre & data).
    pose proof (on_global_decl_d _ _ _ _ _ _ data) as Hon. cbn in Hon.
    pose proof (params_body _ _ _ _ _ (onParams Hon) Ep0 Ebd) as Ht'.
    pose proof (@typing_mentions cf _ _ (mk_global_env _ ds'' _, _) (wf_prefix _ _ _ Hu Hpre) _ _ _ Ht') as Hm. cbn in Hm.
    eapply (mentions_below decls (declarations Σ.1) l ds'' ds'' (inductive_mind ind)); eauto.
    + exact (trans_decls_names _ _ translated).
    + intros x y Hin _. apply in_map_iff. exists (x, y). auto.
Qed.

Theorem er_args_trans : forall ind md' id' cd', tred_inductive decls ind = Some (md', id') -> In cd' id'.(Ast.Env.ind_ctors) ->
  forall pre d' post b', cd'.(Ast.Env.cstr_args) = pre ++ d' :: post -> d'.(TemplateBasicAst.decl_body) = Some b' ->
  pfrag decls b' = true /\
  T.closedn (#|post| + #|md'.(Ast.Env.ind_params)| + #|md'.(Ast.Env.ind_bodies)|) b' = true /\
  below decls (ilev decls (inductive_mind ind)) b' = true.
Proof.
  intros ind md' id' cd' Hi Hcd pre d' post b' Ec Eb.
  destruct (tred_inductive_trans (StagedAgree.agree_trans translated) Hi) as [md [id [[Hdm Hdi] [Hmb Hib]]]].
  destruct (tred_translated_block _ _ _ Hmb) as [Epar [_ Elen]].
  destruct (tred_translated_body _ _ _ _ _ _ Hib) as [Ectors _].
  rewrite Ectors in Hcd. apply in_map_iff in Hcd as (cd & <- & Hcd0).
  cbn [trans_constructor_body Ast.Env.cstr_args] in Ec. unfold abstract_block_context in Ec.
  destruct (mapi_split _ _ _ _ _ Ec) as (x0 & Hx0 & -> & Hlen).
  unfold trans_local in Hx0, Hlen. rewrite nth_error_map in Hx0. rewrite length_map in Hlen.
  destruct (nth_error (cstr_args cd) #|pre|) as [d|] eqn:Ed; cbn in Hx0; [|discriminate]. injection Hx0 as <-.
  destruct (nth_error_split _ _ Ed) as (pre0 & post0 & Eargs & Lpre).
  assert (Lpost : #|post0| = #|post|) by (rewrite Eargs, length_app in Hlen; cbn in Hlen; lia).
  cbn in Eb. destruct (decl_body d) as [b|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  assert (Hk : (#|ind_params md| + (Nat.pred #|trans_local (cstr_args cd)| - #|pre|))%nat = (#|ind_params md| + #|post|)%nat)
    by (unfold trans_local; rewrite length_map; lia).
  rewrite Hk. set (ninds := #|ind_bodies md|).
  (* the prefix and the constructor's typing in the arities environment *)
  pose proof wfΣ as wfΣ'. destruct wfΣ' as [Hu Hd].
  destruct (split_decl _ _ _ Hd Hdm) as (l & ds'' & Es & Hkn & Hx & Hpre & data).
  pose proof (on_global_decl_d _ _ _ _ _ _ data) as Hon. cbn in Hon.
  pose proof (nth_error_alli Hdi (onInductives Hon)) as Hib0. cbn in Hib0.
  destruct (All2_In _ _ _ _ Hcd0 (onConstructors Hib0)) as [[cs Hcs]].
  pose proof (sorts_local_ctx_body _ _ _ _ _ _ _ _ (on_cargs Hcs) Eargs Ebd) as Ht.
  pose proof (wf_arities_env Hu Hpre (kn_fresh _ _ _ _ _ _ data) (on_udecl_udecl _ _ _ _ _ _ data) Hon) as wfA.
  split; [|split].
  - apply pfrag_abs. exact (HR1a ind md id cd pre0 d post0 b (conj Hdm Hdi) Hcd0 Eargs Ebd).
  - pose proof (@subject_closed _ _ _ _ wfA _ _ _ Ht) as Hc. rewrite app_context_length in Hc.
    apply closedn_trans in Hc. rewrite Nat.add_comm in Hc. rewrite Lpost in Hc.
    pose proof (closedn_abs (inductive_mind ind) ninds (abstract_instance (ind_universes md)) _ _ Hc) as Hc'.
    rewrite Epar. unfold trans_local. rewrite length_map, Elen. unfold ninds in Hc'.
    replace (#|post| + #|ind_params md| + #|ind_bodies md|)%nat with (#|ind_params md| + #|post| + #|ind_bodies md|)%nat by lia.
    exact Hc'.
  - apply below_abs.
    pose proof (@typing_mentions cf _ _ (arities_env (mk_global_env _ ds'' _, ind_universes md) (inductive_mind ind) md) wfA _ _ _ Ht) as Hm.
    cbn in Hm.
    eapply (mentions_below decls (declarations Σ.1) l ds'' _ (inductive_mind ind)); eauto.
    + exact (trans_decls_names _ _ translated).
    + intros x y [Exy|Hin] Hy.
      * injection Exy as <- <-. exfalso. destruct Hy as [Hy|[i Hy]]; [discriminate|]. cbn in Hy.
        rewrite nth_error_map in Hy. destruct (nth_error (ind_bodies md) i); discriminate.
      * apply in_map_iff. exists (x, y). auto.
Qed.

(** ** The references of the declared terms (WP-FFix)

    A constant's type and body are typed in the prefix that precedes it;
    an inductive's arity there too, and its parameters and indices are
    the arity's telescope ([ind_arity_eq]); a constructor's type is typed
    in the block's arities environment, and its fields and indices are
    that type's telescope and conclusion ([cstr_eq]).  What a typed term
    mentions is declared there ([typing_mentions]), hence older
    ([mentions_refs]); the block abstraction keeps it ([refs_abs]). *)

Theorem er_crefs_trans : forall c cb', lz_lookup decls c = Some (Ast.Env.ConstantDecl cb') ->
  refs decls (ilev decls c) (ilev decls c) cb'.(Ast.Env.cst_type) = true /\
  forall b', cb'.(Ast.Env.cst_body) = Some b' -> refs decls (ilev decls c) (ilev decls c) b' = true.
Proof.
  intros c cb' Hl.
  assert (Hc : tred_constant decls c = Some cb') by (unfold tred_constant; unfold lz_lookup in Hl; rewrite Hl; reflexivity).
  destruct (tred_constant_trans (StagedAgree.agree_trans translated) Hc) as [cb [Hdecl Ecb]]. subst cb'.
  pose proof wfΣ as wfΣ'. destruct wfΣ' as [Hu Hd].
  destruct (split_decl _ _ _ Hd Hdecl) as (l & ds'' & Es & Hkn & Hx & Hpre & data).
  pose proof (on_global_decl_d _ _ _ _ _ _ data) as Hon. cbn in Hon. unfold on_constant_decl in Hon.
  destruct (@lift_mentions cf _ _ (mk_global_env _ ds'' _, cst_universes cb) (wf_prefix _ _ _ Hu Hpre) _ _ Hon.1) as [Ht Hb].
  cbn in Ht, Hb.
  assert (R : forall u, htest (mnode ds'') u = true -> refs decls (ilev decls c) (ilev decls c) u = true).
  { intros u Hu'. eapply (mentions_refs decls (declarations Σ.1) l ds'' ds'' c); eauto.
    - exact (trans_decls_names _ _ translated).
    - intros x y Hin _. apply in_map_iff. exists (x, y). auto.
    - intros x y Hin _. left. apply in_map_iff. exists (x, y). auto. }
  split; [exact (R _ Ht)|]. intros b' Hb'. cbn in Hb'. destruct (cst_body cb) as [b|]; cbn in Hb, Hb'; [|discriminate].
  injection Hb' as <-. exact (R _ Hb).
Qed.

Theorem er_irefs_trans : forall ind md' id', tred_inductive decls ind = Some (md', id') -> forall d t, In (d, t) (LazyFront.ind_dterms md' id') ->
  refs decls (ilev decls (inductive_mind ind)) (S (ilev decls (inductive_mind ind))) t = true.
Proof.
  intros ind md' id' Hi d t Ht.
  destruct (tred_inductive_trans (StagedAgree.agree_trans translated) Hi) as [md [id [[Hdm Hdi] [Hmb Hib]]]].
  destruct (tred_translated_block _ _ _ Hmb) as [Epar [_ Elen]].
  destruct (tred_translated_body _ _ _ _ _ _ Hib) as [Ectors [_ Eind]].
  assert (Etype : Ast.Env.ind_type id' = trans (ind_type id)).
  { unfold trans_one_ind_body in Hib. destruct (ind_kelim id); [|discriminate]. injection Hib as <-. reflexivity. }
  assert (Eprojs : Ast.Env.ind_projs id' = map trans_projection_body (ind_projs id)).
  { unfold trans_one_ind_body in Hib. destruct (ind_kelim id); [|discriminate]. injection Hib as <-. reflexivity. }
  set (kn := inductive_mind ind) in *. set (nI := ilev decls kn).
  pose proof wfΣ as wfΣ'. destruct wfΣ' as [Hu Hd].
  destruct (split_decl _ _ _ Hd Hdm) as (l & ds'' & Es & Hkn & Hx & Hpre & data).
  pose proof (on_global_decl_d _ _ _ _ _ _ data) as Hon. cbn in Hon.
  pose proof (nth_error_alli Hdi (onInductives Hon)) as Hib0. cbn in Hib0.
  assert (Hnames := trans_decls_names _ _ translated).
  assert (Rpre : forall u, htest (mnode ds'') u = true -> refs decls nI (S nI) u = true).
  { intros u Hu'. eapply (mentions_refs decls (declarations Σ.1) l ds'' ds'' kn); eauto.
    - intros x y Hin _. apply in_map_iff. exists (x, y). auto.
    - intros x y Hin _. left. apply in_map_iff. exists (x, y). auto. }
  assert (Rar : forall u, htest (mnode ((kn, InductiveDecl (arities_decl md)) :: ds'')) u = true -> refs decls nI (S nI) u = true).
  { intros u Hu'. eapply (mentions_refs decls (declarations Σ.1) l ds'' _ kn); eauto.
    - intros x y [Exy|Hin] Hy; [injection Exy as <- <-; discriminate|]. apply in_map_iff. exists (x, y). auto.
    - intros x y [Exy|Hin] Hy; [injection Exy as <- <-; right; split; [reflexivity|unfold nI; lia]|].
      left. apply in_map_iff. exists (x, y). auto. }
  (* the arity and its telescope *)
  destruct (@lift_mentions cf _ _ (mk_global_env _ ds'' _, ind_universes md) (wf_prefix _ _ _ Hu Hpre) _ _ (onArity Hib0)) as [HA _].
  cbn in HA. pose proof HA as HA'. rewrite (ind_arity_eq Hib0) in HA'.
  destruct (htest_it_mkProd _ _ _ _ HA') as [HA2 Hpars]. destruct (htest_it_mkProd _ _ _ _ HA2) as [_ Hinds].
  assert (Hctx : forall (Γ0 : context), (forall x, In x Γ0 -> htest (mnode ds'') (trans (decl_type x)) = true /\
      option_default (fun b => htest (mnode ds'') (trans b) = true) (decl_body x) True) ->
    forall np d0 t0, In (d0, t0) (LazyFront.ctx_dterms np (trans_local Γ0)) -> refs decls nI (S nI) t0 = true).
  { intros Γ0 HΓ np d0 t0 H. apply in_ctx_dterms in H as (x & Hxc & E). unfold trans_local in Hxc.
    apply in_map_iff in Hxc as (y & <- & Hy). destruct (HΓ y Hy) as [H1 H2]. cbn in E. destruct E as [->|E]; [exact (Rpre _ H1)|].
    destruct (decl_body y) as [b|]; cbn in E, H2; [injection E as <-; exact (Rpre _ H2)|discriminate]. }
  unfold LazyFront.ind_dterms in Ht. cbn [In] in Ht. rewrite !in_app_iff in Ht.
  pose proof (wf_arities_env Hu Hpre (kn_fresh _ _ _ _ _ _ data) (on_udecl_udecl _ _ _ _ _ _ data) Hon) as wfA.
  (* a constructor's type, its fields and indices *)
  assert (Hcstr : forall cd, In cd (ind_ctors id) ->
    htest (mnode ((kn, InductiveDecl (arities_decl md)) :: ds'')) (trans (cstr_type cd)) = true /\
    (forall x, In x (cstr_args cd) -> htest (mnode ((kn, InductiveDecl (arities_decl md)) :: ds'')) (trans (decl_type x)) = true /\
      option_default (fun b => htest (mnode ((kn, InductiveDecl (arities_decl md)) :: ds'')) (trans b) = true) (decl_body x) True) /\
    (forall x, In x (cstr_indices cd) -> htest (mnode ((kn, InductiveDecl (arities_decl md)) :: ds'')) (trans x) = true)).
  { intros cd Hcd. destruct (All2_In _ _ _ _ Hcd (onConstructors Hib0)) as [[cs Hcs]].
    destruct (@lift_mentions cf _ _ _ wfA _ _ (on_ctype Hcs)) as [HC _]. cbn in HC.
    pose proof HC as HC'. rewrite (cstr_eq Hcs) in HC'.
    destruct (htest_it_mkProd _ _ _ _ HC') as [HC2 _]. destruct (htest_it_mkProd _ _ _ _ HC2) as [Hcc Hargs].
    unfold cstr_concl in Hcc. cbn [trans] in Hcc. apply htest_mkApps_inv in Hcc. rewrite forallb_map, forallb_app in Hcc.
    apply andb_true_iff in Hcc as [_ Hcidx]. rewrite forallb_forall in Hcidx. auto. }
  destruct Ht as [[= _ <-]|[Ht|[Ht|[Ht|Ht]]]].
  - rewrite Etype. exact (Rpre _ HA).
  - rewrite Epar in Ht. exact (Hctx _ Hpars _ _ _ Ht).
  - rewrite Eind in Ht. exact (Hctx _ Hinds _ _ _ Ht).
  - (* a constructor *)
    apply in_concat in Ht as (ts & Hts & Ht). apply in_map_iff in Hts as (cd' & <- & Hcd').
    rewrite Ectors in Hcd'. apply in_map_iff in Hcd' as (cd & <- & Hcd).
    destruct (Hcstr cd Hcd) as (HC & Hargs & Hcidx).
    cbn [trans_constructor_body Ast.Env.cstr_type Ast.Env.cstr_args Ast.Env.cstr_indices] in Ht.
    destruct Ht as [[= _ <-]|Ht]; [apply refs_abs, Rar, HC|]. apply in_app_iff in Ht as [Ht|Ht].
    + apply in_ctx_dterms in Ht as (x & Hxc & E). unfold abstract_block_context, mapi in Hxc.
      assert (Hm : forall (L : list Ast.Env.context_decl) k0, In x (mapi_rec (fun i d0 => TemplateBasicAst.map_decl
          (abstract_inductive_block kn #|ind_bodies md| (#|ind_params md| + (Nat.pred #|trans_local (cstr_args cd)| - i))
             (Instance.of_level_instance (abstract_instance (ind_universes md)))) d0) L k0) ->
        exists k1 y, In y L /\ x = TemplateBasicAst.map_decl (abstract_inductive_block kn #|ind_bodies md|
          (#|ind_params md| + (Nat.pred #|trans_local (cstr_args cd)| - k1)) (Instance.of_level_instance (abstract_instance (ind_universes md)))) y).
      { induction L as [|y L IH]; intros k0 H; cbn in H; [destruct H|]. destruct H as [<-|H]; [exists k0, y; split; [left; reflexivity|reflexivity]|].
        destruct (IH _ H) as (k1 & y' & H1 & H2). exists k1, y'. split; [right; exact H1|exact H2]. }
      destruct (Hm _ _ Hxc) as (k1 & y & Hy & ->). unfold trans_local in Hy. apply in_map_iff in Hy as (z & <- & Hz).
      destruct (Hargs z Hz) as [H1 H2]. cbn in E. destruct E as [->|E]; [apply refs_abs, Rar, H1|].
      destruct (decl_body z) as [b|]; cbn in E, H2; [injection E as <-; apply refs_abs, Rar, H2|discriminate].
    + apply in_map_iff in Ht as (t1 & [= _ <-] & Ht). apply in_map_iff in Ht as (t2 & <- & Ht).
      apply refs_abs, Rar. apply Hcidx, Ht.
  - (* a projection: [on_proj_type], over the record's smashed fields and parameters *)
    apply in_map_iff in Ht as (pd' & [= _ <-] & Hpd'). rewrite Eprojs in Hpd'. apply in_map_iff in Hpd' as (pd & <- & Hpd).
    cbn [trans_projection_body Ast.Env.proj_type]. apply In_nth_error in Hpd as (k & Hk).
    pose proof (onProjections Hib0) as HP. revert HP Hk.
    destruct (ind_projs id) as [|p0 ps] eqn:Ep; [intros _ Hk; destruct k; discriminate|].
    destruct (ind_ctors id) as [|o [|o' os]] eqn:Ec; intros HP Hk; try contradiction.
    rewrite <- Ep in Hk. pose proof (nth_error_alli Hk (on_projs _ _ _ _ _ _ HP)) as Hpk. unfold on_projection in Hpk.
    destruct (nth_error (smash_context [] (cstr_args o ++ ind_params md)) _) as [dcl|] eqn:En; [|contradiction].
    pose proof (on_proj_type _ _ _ _ _ _ _ Hpk) as Ept. cbn zeta in Ept. rewrite Ept.
    rewrite TCF.trans_subst, TCF.trans_lift. apply refs_subst.
    + apply forallb_forall. intros x Hxp. apply in_map_iff in Hxp as (y & <- & Hy).
      destruct (in_projs _ _ _ _ _ _ _ Hy) as (k' & s' & ->). unfold refs. cbn. rewrite andb_true_r. apply Nat.ltb_lt. unfold nI. lia.
    + rewrite refs_lift.
      refine (proj1 (smash_context_terms (fun t => refs decls nI (S nI) (trans t)) _ _ [] _ _ dcl (nth_error_In _ _ En))).
      * intros s0 k0 t0 Hs Ht0. rewrite TCF.trans_subst. apply refs_subst; [|exact Ht0].
        apply forallb_forall. intros x Hxp. apply in_map_iff in Hxp as (y & <- & Hy). rewrite Forall_forall in Hs. exact (Hs y Hy).
      * intros ? [].
      * intros x Hxp. apply in_app_iff in Hxp as [Hxp|Hxp].
        -- destruct (Hcstr o (or_introl eq_refl)) as (_ & Hargs & _). destruct (Hargs x Hxp) as [H1 H2].
          split; [exact (Rar _ H1)|]. destruct (decl_body x); cbn in *; [exact (Rar _ H2)|exact I].
        -- destruct (Hpars x Hxp) as [H1 H2].
          split; [exact (Rpre _ H1)|]. destruct (decl_body x); cbn in *; [exact (Rpre _ H2)|exact I].
Qed.

(** ** R2 *)

Theorem env_raw_trans : env_raw decls.
Proof. split; [exact er_const_trans|exact er_params_trans|exact er_args_trans|exact er_crefs_trans|exact er_irefs_trans]. Qed.

Theorem env_front_trans Γ : wf_local Σ Γ -> env_front decls (trans_local Γ).
Proof. intros wfΓ. exact (env_raw_front _ _ env_raw_trans (ctx_raw_trans HR1 Γ wfΓ)). Qed.

End Wf.
