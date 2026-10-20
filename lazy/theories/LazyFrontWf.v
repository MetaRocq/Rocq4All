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
Lemma split_decl {cf : checker_flags} {univs retro} : forall ds kn d,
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

Definition mnode (ds : global_declarations) (t : T.term) : bool :=
  match t with
  | T.tConst c _ => existsb (fun x => eqb x.1 c && is_const_decl x.2) ds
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

Theorem typing_mentions {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ.1) Γ t A :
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
  - (* ind *) apply (htest_mkApps _ (fun _ _ => eq_refl)); [reflexivity|].
    apply All_mentions. match goal with h : ctx_inst _ _ _ _ |- _ => exact (ctx_inst_mentions h) end.
  - (* construct *) apply (htest_mkApps _ (fun _ _ => eq_refl)); [reflexivity|].
    apply All_mentions. match goal with h : ctx_inst _ _ _ _ |- _ => exact (ctx_inst_mentions h) end.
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
  - (* proj *) rewrite htest_eq. cbn [mnode hkids andb]. assumption.
  - (* fix *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite forallb_map. apply forallb_forall. intros d Hd. cbn.
    match goal with h : All (on_def_type (fun _ _ => _ × _) _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[_ Ht]] end.
    match goal with h : All (on_def_body (fun _ _ => _ × _) _ _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[Hb _]] end.
    cbn in Ht, Hb. rewrite Ht, Hb. reflexivity.
  - (* cofix *) rewrite htest_eq. cbn [mnode hkids andb]. rewrite forallb_map. apply forallb_forall. intros d Hd. cbn.
    match goal with h : All (on_def_type (fun _ _ => _ × _) _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[_ Ht]] end.
    match goal with h : All (on_def_body (fun _ _ => _ × _) _ _) mfix |- _ => destruct (All_In _ _ _ Hd h) as [[Hb _]] end.
    cbn in Ht, Hb. rewrite Ht, Hb. reflexivity.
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
