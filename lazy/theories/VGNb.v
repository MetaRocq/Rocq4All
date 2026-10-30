(* Distributed under the terms of the MIT license. *)
(** * VGNb.v — the body-stripped environment, PCUIC side (WP-V2 §15, R1)

    [nb Σ]: every constant's body removed; [nbc Γ]: every context body
    removed.  An annotated step in [(nb Σ, nbc Γ)] is a δ-free step of
    [(Σ, Γ)] ([red1a_nb_incl]).  [renv P]: the environment the witness
    chain of a held value is read in (δ on: the program's; δ off: the
    stripped one). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICOnOne PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCaseComplete PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec ValueRep OriginReady LazyNbDefs VGNbDefs VGDeclInj.
From MetaRocq.Lazy Require OriginTyped OriginSyntactic ValueOrigin ValueWhnf VGFlex StagedAgree.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Lemmas *)

(** *** 1. Declarations *)

Section Declared.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}.

Lemma in_nb_env (Σ : global_env) kn d :
  In (kn, d) (nb_env Σ).(declarations) -> exists d0, In (kn, d0) Σ.(declarations) /\ d = nb_gd d0.
Proof.
  cbn. intros H. apply in_map_iff in H as [[k d0] [E H]]. cbn in E. injection E as <- <-.
  exists d0. split; [exact H|reflexivity].
Qed.

Lemma in_nb_env_inv (Σ : global_env) kn d0 :
  In (kn, d0) Σ.(declarations) -> In (kn, nb_gd d0) (nb_env Σ).(declarations).
Proof. intros H. cbn. exact (in_map (fun kd => (fst kd, nb_gd (snd kd))) _ _ H). Qed.

Lemma declared_minductive_nb (Σ : global_env_ext) mind mdecl :
  declared_minductive (nb Σ) mind mdecl <-> declared_minductive Σ mind mdecl.
Proof.
  unfold declared_minductive. split.
  - intros H. destruct (in_nb_env _ _ _ H) as [[cb|md] [H' E]]; cbn in E; [discriminate|].
    injection E as ->. exact H'.
  - intros H. exact (in_nb_env_inv _ _ _ H).
Qed.

Lemma declared_inductive_nb (Σ : global_env_ext) ind mdecl idecl :
  declared_inductive (nb Σ) ind mdecl idecl <-> declared_inductive Σ ind mdecl idecl.
Proof.
  unfold declared_inductive. rewrite declared_minductive_nb. reflexivity.
Qed.

Lemma declared_constructor_nb (Σ : global_env_ext) cstr mdecl idecl cdecl :
  declared_constructor (nb Σ) cstr mdecl idecl cdecl <-> declared_constructor Σ cstr mdecl idecl cdecl.
Proof.
  unfold declared_constructor. rewrite declared_inductive_nb. reflexivity.
Qed.

Lemma declared_projection_nb (Σ : global_env_ext) p mdecl idecl cdecl pdecl :
  declared_projection (nb Σ) p mdecl idecl cdecl pdecl <-> declared_projection Σ p mdecl idecl cdecl pdecl.
Proof.
  unfold declared_projection. rewrite declared_constructor_nb. reflexivity.
Qed.

Lemma declared_constant_nb (Σ : global_env_ext) c d :
  declared_constant (nb Σ) c d -> exists d0, declared_constant Σ c d0 /\ d = nb_cb d0.
Proof.
  unfold declared_constant. intros H. destruct (in_nb_env _ _ _ H) as [[cb|md] [H' E]]; cbn in E; [|discriminate].
  injection E as ->. exists cb. split; [exact H'|reflexivity].
Qed.

Lemma declared_constant_nb_body (Σ : global_env_ext) c d :
  declared_constant (nb Σ) c d -> d.(cst_body) = None.
Proof. intros H. destruct (declared_constant_nb _ _ _ H) as [d0 [_ ->]]. reflexivity. Qed.

Lemma declared_constant_to_nb (Σ : global_env_ext) c d :
  declared_constant Σ c d -> declared_constant (nb Σ) c (nb_cb d).
Proof. intros H. exact (in_nb_env_inv _ _ (ConstantDecl d) H). Qed.

Lemma decl_inj_nb (Σ : global_env_ext) : decl_inj Σ -> decl_inj (nb Σ).
Proof.
  intros [hi hc]. split.
  - intros ind m i m' i' D1 D2. apply (proj1 (declared_inductive_nb Σ _ _ _)) in D1, D2. exact (hi _ _ _ _ _ D1 D2).
  - intros c d d' D1 D2.
    destruct (declared_constant_nb _ _ _ D1) as [d0 [D1' ->]].
    destruct (declared_constant_nb _ _ _ D2) as [d0' [D2' ->]].
    rewrite (hc _ _ _ D1' D2'). reflexivity.
Qed.

End Declared.

(** *** 2. Context bodies: [sub_bodies Γ' Γ], every body of [Γ'] is [Γ]'s *)

Definition sub_bodies (Γ' Γ : context) : Prop :=
  Forall2 (fun d' d => decl_body d' = None \/ decl_body d' = decl_body d) Γ' Γ.

Lemma sub_bodies_refl Γ : sub_bodies Γ Γ.
Proof. induction Γ; constructor; [right; reflexivity|exact IHΓ]. Qed.

Lemma sub_bodies_nbc Γ : sub_bodies (nbc Γ) Γ.
Proof. induction Γ; constructor; [left; reflexivity|exact IHΓ]. Qed.

Lemma sub_bodies_snoc {Γ' Γ} d : sub_bodies Γ' Γ -> sub_bodies (Γ' ,, d) (Γ ,, d).
Proof. intros h. constructor; [right; reflexivity|exact h]. Qed.

Lemma sub_bodies_app {Γ' Γ} Δ : sub_bodies Γ' Γ -> sub_bodies (Γ' ,,, Δ) (Γ ,,, Δ).
Proof. intros h. unfold app_context. apply Forall2_app; [apply sub_bodies_refl|exact h]. Qed.

Lemma sub_bodies_nth {Γ' Γ} i d' b : sub_bodies Γ' Γ -> nth_error Γ' i = Some d' -> decl_body d' = Some b ->
  exists d, nth_error Γ i = Some d /\ decl_body d = Some b.
Proof.
  intros h. induction h as [|x y l l' hxy h IH] in i |- *; intros E Eb; destruct i as [|i]; try discriminate.
  - cbn in E. injection E as <-. exists y. split; [reflexivity|].
    destruct hxy as [e|e]; rewrite e in Eb; [discriminate|exact Eb].
  - exact (IH i E Eb).
Qed.

(** *** 3. A step in the stripped environment is a step in the original *)

Section Incl.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Definition Pnb (Γ' : context) (t u : term) : Type := forall Γ, sub_bodies Γ' Γ -> red1a Σ Γ t u.

Lemma onone_nb {Γ' Γ l l'} : sub_bodies Γ' Γ ->
  OnOne2 (fun x y => red1a (nb Σ) Γ' x y × Pnb Γ' x y) l l' -> OnOne2 (red1a Σ Γ) l l'.
Proof.
  intros h o. induction o as [x x' tl [_ ih]|x tl tl' o IH].
  - constructor. exact (ih _ h).
  - constructor. exact IH.
Qed.

Lemma onty_nb {Γ' Γ l l'} : sub_bodies Γ' Γ ->
  OnOne2 (OriginTyped.fixdef_step (fun Γ x y => red1a (nb Σ) Γ x y × Pnb Γ x y) Γ') l l' ->
  OnOne2 (fun d d' => red1a Σ Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))) l l'.
Proof.
  intros h o. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - constructor. split; [exact (ih _ h)|exact e].
  - constructor. exact IH.
Qed.

Lemma onbody_nb {Γ' Γ} m {l l'} : sub_bodies Γ' Γ ->
  OnOne2 (OriginTyped.fixbody_step (fun Γ x y => red1a (nb Σ) Γ x y × Pnb Γ x y) Γ' m) l l' ->
  OnOne2 (fun d d' => red1a Σ (Γ ,,, fix_context m) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))) l l'.
Proof.
  intros h o. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - constructor. split; [exact (ih _ (sub_bodies_app _ h))|exact e].
  - constructor. exact IH.
Qed.

Ltac pb h := match goal with IH : Pnb _ _ _ |- _ => apply IH;
  first [exact h | apply sub_bodies_snoc; exact h | apply sub_bodies_app; exact h] end.

Theorem red1a_nb_incl {Γ' Γ t u} : sub_bodies Γ' Γ -> red1a (nb Σ) Γ' t u -> red1a Σ Γ t u.
Proof.
  intros hs r. revert Γ hs.
  refine (OriginTyped.red1a_rect_nested (nb Σ) Pnb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ' t u r);
    clear Γ' t u r; intros; intros Γ0 h.
  - apply EngineSpec.ra_beta.
  - apply EngineSpec.ra_zeta.
  - pose proof (sub_bodies_nth _ _ _ h H H0) as hn.
    destruct (nth_error Γ0 i) as [d|] eqn:E.
    + assert (Eb : decl_body d = Some body) by (destruct hn as [d0 [E0 Eb]]; congruence).
      exact (EngineSpec.ra_rel _ _ _ _ _ E Eb).
    + exfalso. destruct hn as [d0 [E0 _]]. congruence.
  - rewrite (declared_constant_nb_body _ _ _ H) in H0. discriminate.
  - apply (proj1 (declared_inductive_nb Σ _ _ _)) in H. eapply EngineSpec.ra_iota; eassumption.
  - eapply EngineSpec.ra_fix; eassumption.
  - eapply EngineSpec.ra_cofix_proj; eassumption.
  - eapply EngineSpec.ra_proj; eassumption.
  - apply EngineSpec.ra_prod_l. pb h.
  - apply EngineSpec.ra_prod_r. pb h.
  - apply EngineSpec.ra_lam_l. pb h.
  - apply EngineSpec.ra_lam_r. pb h.
  - apply EngineSpec.ra_let_d. pb h.
  - apply EngineSpec.ra_let_ty. pb h.
  - apply EngineSpec.ra_let_b. pb h.
  - apply EngineSpec.ra_app_l. pb h.
  - apply EngineSpec.ra_app_r. pb h.
  - apply EngineSpec.ra_ind_arg. exact (onone_nb h X).
  - apply EngineSpec.ra_construct_arg. exact (onone_nb h X).
  - apply EngineSpec.ra_case_par. exact (onone_nb h X).
  - apply EngineSpec.ra_case_ind. exact (onone_nb h X).
  - apply (proj1 (declared_inductive_nb Σ _ _ _)) in H. eapply EngineSpec.ra_case_ret; [eassumption|]. pb h.
  - apply EngineSpec.ra_case_scr. pb h.
  - apply (proj1 (declared_inductive_nb Σ _ _ _)) in H.
    eapply EngineSpec.ra_case_br; [eassumption|eassumption|eassumption|]. pb h.
  - apply EngineSpec.ra_proj_c. pb h.
  - apply EngineSpec.ra_fix_ty. exact (onty_nb h X).
  - apply EngineSpec.ra_fix_body. exact (onbody_nb _ h X).
  - apply EngineSpec.ra_cofix_ty. exact (onty_nb h X).
  - apply EngineSpec.ra_cofix_body. exact (onbody_nb _ h X).
Qed.

Lemma reds_nb_incl_gen {Γ' Γ t u} : sub_bodies Γ' Γ -> reds_a (nb Σ) Γ' t u -> reds_a Σ Γ t u.
Proof.
  intros h rs. induction rs as [t|t u w r _ IH]; [apply rs_refl|].
  eapply rs_step; [exact (red1a_nb_incl h r)|exact IH].
Qed.

Corollary red1a_nb_nbc {Γ t u} : red1a (nb Σ) (nbc Γ) t u -> red1a Σ Γ t u.
Proof. exact (red1a_nb_incl (sub_bodies_nbc Γ)). Qed.

Corollary reds_nb_incl {Γ t u} : reds_a (nb Σ) (nbc Γ) t u -> reds_a Σ Γ t u.
Proof. exact (reds_nb_incl_gen (sub_bodies_nbc Γ)). Qed.

Corollary reds_nb_incl_app {Γ Δ t u} : reds_a (nb Σ) (nbc Γ ,,, Δ) t u -> reds_a Σ (Γ ,,, Δ) t u.
Proof. exact (reds_nb_incl_gen (sub_bodies_app Δ (sub_bodies_nbc Γ))). Qed.

End Incl.

(** *** 4. The translation ignores constant bodies except through [nb] *)

Lemma trans_global_decls_cons k d ds :
  trans_global_decls ((k, d) :: ds) =
  match option_map (fun d => (k, d)) (trans_global_decl k d), trans_global_decls ds with
  | Some h, Some tl => Some (h :: tl)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma translated_nb_decls ds out :
  trans_global_decls ds = Some out ->
  trans_global_decls (map (fun kd => (fst kd, nb_gd (snd kd))) ds) = Some (LazyNbDefs.nb_t out).
Proof.
  induction ds as [|[k d] ds IH] in out |- *; intros H.
  - cbn in H. injection H as <-. reflexivity.
  - rewrite trans_global_decls_cons in H. cbn [map fst snd]. rewrite trans_global_decls_cons.
    destruct (trans_global_decl k d) as [g|] eqn:Eg; cbn in H; [|discriminate].
    destruct (trans_global_decls ds) as [tl|] eqn:Et; [|discriminate]. injection H as <-.
    rewrite (IH _ eq_refl).
    destruct d as [cb|md]; cbn in Eg |- *.
    + injection Eg as <-. reflexivity.
    + destruct (trans_minductive_body k md) as [m|]; cbn in Eg |- *; [|discriminate].
      injection Eg as <-. reflexivity.
Qed.

Lemma translated_nb {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) decls :
  StagedAgree.env_agree Σ.1.(declarations) decls ->
  StagedAgree.env_agree (nb Σ).1.(declarations) (LazyNbDefs.nb_t decls).
Proof.
  intros [translated|(kn & md & rest & e & translated)].
  - left. exact (translated_nb_decls _ _ translated).
  - right. exists kn, md, (map (fun kd => (fst kd, nb_gd (snd kd))) rest). cbn. rewrite e. cbn.
    split; [reflexivity|exact (translated_nb_decls _ _ translated)].
Qed.

Lemma trans_local_nbc Γ : trans_local (nbc Γ) = LazyNbDefs.nbc_t (trans_local Γ).
Proof.
  unfold trans_local, nbc, LazyNbDefs.nbc_t. rewrite !map_map. apply map_ext. intros d. reflexivity.
Qed.

(** *** 5. Readiness: only [case_shape_ready] reads the environment *)

Section Ready.
Import OriginSyntactic.
Context (Σ Σ' : global_env) (hcs : forall ci brs, case_shape_ready Σ ci brs -> case_shape_ready Σ' ci brs).

Fixpoint origin_ready_env t (h : origin_ready Σ t) {struct h} : origin_ready Σ' t.
Proof.
  pose (allr := fix aux l (a : All (origin_ready Σ) l) {struct a} : All (origin_ready Σ') l :=
    match a with All_nil => All_nil | All_cons _ _ hx a' => All_cons (origin_ready_env _ hx) (aux _ a') end).
  destruct h.
  - apply ready_rel.
  - apply ready_var.
  - apply ready_evar.
  - apply ready_sort.
  - apply ready_prod; apply origin_ready_env; assumption.
  - apply ready_lambda; apply origin_ready_env; assumption.
  - apply ready_letin; apply origin_ready_env; assumption.
  - apply ready_app; [assumption|assumption|apply origin_ready_env; assumption|apply origin_ready_env; assumption].
  - apply ready_const.
  - apply ready_ind. exact (allr _ a).
  - apply ready_construct. exact (allr _ a).
  - apply ready_case; [exact (hcs _ _ c0)|exact (allr _ a)|exact (allr _ a0)
      |apply origin_ready_env; assumption|apply origin_ready_env; assumption|].
    exact ((fix aux l (a : All (fun br => origin_ready Σ br.(bbody)) l) {struct a}
              : All (fun br => origin_ready Σ' br.(bbody)) l :=
      match a with All_nil => All_nil | All_cons _ _ hx a' => All_cons (origin_ready_env _ hx) (aux _ a') end) _ a1).
  - apply ready_proj. apply origin_ready_env; assumption.
  - apply ready_fix.
    exact ((fix aux l (a : All (fun d => origin_ready Σ d.(dtype) × origin_ready Σ d.(dbody)) l) {struct a}
              : All (fun d => origin_ready Σ' d.(dtype) × origin_ready Σ' d.(dbody)) l :=
      match a with All_nil => All_nil
      | All_cons _ _ (hx, hy) a' => All_cons (origin_ready_env _ hx, origin_ready_env _ hy) (aux _ a') end) _ a).
  - apply ready_cofix.
    exact ((fix aux l (a : All (fun d => origin_ready Σ d.(dtype) × origin_ready Σ d.(dbody)) l) {struct a}
              : All (fun d => origin_ready Σ' d.(dtype) × origin_ready Σ' d.(dbody)) l :=
      match a with All_nil => All_nil
      | All_cons _ _ (hx, hy) a' => All_cons (origin_ready_env _ hx, origin_ready_env _ hy) (aux _ a') end) _ a).
  - apply ready_prim.
Defined.

End Ready.

Section ReadyNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Lemma case_shape_ready_nb ci brs :
  OriginSyntactic.case_shape_ready Σ.1 ci brs -> OriginSyntactic.case_shape_ready (nb Σ).1 ci brs.
Proof.
  unfold OriginSyntactic.case_shape_ready. intros h mdecl idecl D.
  exact (h mdecl idecl (proj1 (declared_inductive_nb Σ _ _ _) D)).
Qed.

Lemma case_shape_ready_of_nb ci brs :
  OriginSyntactic.case_shape_ready (nb Σ).1 ci brs -> OriginSyntactic.case_shape_ready Σ.1 ci brs.
Proof.
  unfold OriginSyntactic.case_shape_ready. intros h mdecl idecl D.
  exact (h mdecl idecl (proj2 (declared_inductive_nb Σ _ _ _) D)).
Qed.

Lemma origin_ready_nb t : OriginSyntactic.origin_ready Σ.1 t -> OriginSyntactic.origin_ready (nb Σ).1 t.
Proof. apply origin_ready_env. exact case_shape_ready_nb. Qed.

Lemma origin_ready_of_nb t : OriginSyntactic.origin_ready (nb Σ).1 t -> OriginSyntactic.origin_ready Σ.1 t.
Proof. apply origin_ready_env. exact case_shape_ready_of_nb. Qed.

End ReadyNb.

(** *** 6. Neutrals *)

Lemma isFixApp_tApp na sA sB A B f a : isFixApp (tApp na sA sB A B f a) = isFixApp f.
Proof.
  change (tApp na sA sB A B f a) with (mkApp (mk_app_annot na sA sB A B a) f).
  unfold isFixApp. rewrite head_tapp. reflexivity.
Qed.

Lemma mkApps_fix_neq_app m i args : args <> [] -> forall t, (forall na sA sB A B f a, t <> tApp na sA sB A B f a) ->
  mkApps (tFix m i) args <> t.
Proof.
  intros ne t nt E. destruct args as [|x args] using rev_ind; [exact (ne eq_refl)|].
  rewrite mkApps_app in E. cbn in E. exact (nt _ _ _ _ _ _ _ (eq_sym E)).
Qed.

Lemma mkApps_fix_eq_app m i args na sA sB A B f a :
  mkApps (tFix m i) args = tApp na sA sB A B f a ->
  ∑ args', (args = args' ++ [mk_app_annot na sA sB A B a]) × (f = mkApps (tFix m i) args').
Proof.
  intros E. destruct args as [|x args'] using rev_ind; [discriminate|]. clear IHargs'.
  rewrite mkApps_app in E. cbn in E. injection E as E1 E2 E3 E4 E5 <- E7. exists args'.
  split; [|reflexivity]. subst. destruct x; reflexivity.
Qed.

Lemma nth_error_app_some {X} (l l' : list X) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof.
  intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. rewrite E. discriminate.
Qed.

Lemma whne_ext_nb {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) Γ h : whne_s Σ Γ h -> isFixApp h = false -> forall l, whne_s Σ Γ (mkApps h l).
Proof.
  intros Hh Hf l. induction l as [|x l IH] using rev_ind; [exact Hh|].
  rewrite mkApps_app. cbn. unfold mkApp. apply ws_app; [exact IH|].
  rewrite VGFlex.isFixApp_mkApps. exact Hf.
Qed.

Section Neutral.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Theorem whne_s_nb Γ t : whne_s Σ Γ t -> whne_s (nb Σ) (nbc Γ) t.
Proof.
  induction 1.
  - apply ws_rel. unfold nbc. rewrite nth_error_map. destruct (nth_error Γ i); cbn in *; [reflexivity|discriminate].
  - eapply ws_const; [exact (declared_constant_to_nb _ _ _ d)|reflexivity].
  - apply ws_app; assumption.
  - eapply ws_case; [exact (proj2 (declared_inductive_nb Σ _ _ _) d)|eassumption|assumption].
  - eapply ws_case_irrel; [exact (proj2 (declared_inductive_nb Σ _ _ _) d)|eassumption].
  - apply ws_proj; assumption.
  - apply ws_proj_cofix.
  - apply ws_fix_undef; assumption.
  - eapply ws_fix_short; eassumption.
  - eapply ws_fix_stuck; eassumption.
  - eapply ws_fix_irrel; eassumption.
Qed.

(** A typed [vflex_head] is neutral in the stripped environment (its δ redex is
    rigid there), under any further spine.  Typing is needed for the case:
    [vfh_case] asks nothing of the inductive, [ws_case]/[ws_case_irrel] ask it
    declared. *)
Lemma vflex_whne_nb_gen (wfΣ : wf Σ) Γ w : ValueOrigin.vflex_head Σ Γ w -> forall B, typing Σ Γ w B ->
  forall l, whne_s (nb Σ) (nbc Γ) (mkApps w l).
Proof.
  induction 1 as [c u decl body Hd Eb|i decl body Ei Eb|na sA sB A B f a Hf IH|ci p c brs Hc IH
    |p u pars s c Hc IH|mfix idx args narg fn a Eu Ea Ha IH]; intros T h.
  - apply whne_ext_nb; [|reflexivity]. eapply ws_const; [exact (declared_constant_to_nb _ _ _ Hd)|reflexivity].
  - apply whne_ext_nb; [|reflexivity]. apply ws_rel. unfold nbc. rewrite nth_error_map, Ei. reflexivity.
  - intros l.
    exact (IH _ (annotated_app_head h) ({| aa_name := na; aa_sdom := sA; aa_scod := sB; aa_dom := A; aa_cod := B; aa_arg := a |} :: l)).
  - destruct (inversion_tCase (wfΣ := wfΣ) h) as [md [id [indices [ps [hd _]]]]].
    apply whne_ext_nb; [|reflexivity].
    destruct (ind_relevance id) eqn:Er.
    + exact (ws_case _ _ _ _ _ _ _ _ (proj2 (declared_inductive_nb Σ _ _ _) hd) Er (IH _ (typing_case_scrutinee h) [])).
    + exact (ws_case_irrel _ _ _ _ _ _ _ _ (proj2 (declared_inductive_nb Σ _ _ _) hd) Er).
  - destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    apply whne_ext_nb; [|reflexivity]. exact (ws_proj _ _ _ _ _ _ _ (IH _ hc [])).
  - rewrite nth_error_map in Ea. destruct (nth_error args narg) as [arg|] eqn:Earg; cbn in Ea; [|discriminate].
    injection Ea as <-. intros l. rewrite <- mkApps_app.
    apply (ws_fix_stuck _ _ _ _ _ _ _ (aa_arg arg) Eu); [|exact (IH _ (fst (spine_argument_typing h Earg)) [])].
    rewrite map_app. apply nth_error_app_some. rewrite nth_error_map, Earg. reflexivity.
Qed.

Theorem vflex_whne_nb (wfΣ : wf Σ) Γ t B : typing Σ Γ t B -> ValueOrigin.vflex_head Σ Γ t ->
  whne_s (nb Σ) (nbc Γ) t.
Proof. intros h Hf. exact (vflex_whne_nb_gen wfΣ Γ t Hf B h []). Qed.

End Neutral.

(** *** 7. Cofixpoint heads *)

Section Cofix.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}.

Lemma vcofix_env (Σ Σ' : global_env_ext) Γ Γ'
  (hd : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> declared_inductive Σ' ind mdecl idecl) t :
  ValueWhnf.vcofix_head Σ Γ t -> ValueWhnf.vcofix_head Σ' Γ' t.
Proof.
  induction 1.
  - apply ValueWhnf.vch_proj_cofix.
  - apply ValueWhnf.vch_app; assumption.
  - eapply ValueWhnf.vch_case; [exact (hd _ _ _ d)|eassumption|assumption].
  - apply ValueWhnf.vch_proj; assumption.
  - eapply ValueWhnf.vch_fix; eassumption.
Qed.

Lemma vcofix_nb (Σ : global_env_ext) Γ Γ' t :
  ValueWhnf.vcofix_head (nb Σ) Γ' t -> ValueWhnf.vcofix_head Σ Γ t.
Proof. apply vcofix_env. intros ind m i. exact (proj1 (declared_inductive_nb Σ _ _ _)). Qed.

Lemma vcofix_to_nb (Σ : global_env_ext) Γ Γ' t :
  ValueWhnf.vcofix_head Σ Γ t -> ValueWhnf.vcofix_head (nb Σ) Γ' t.
Proof. apply vcofix_env. intros ind m i. exact (proj2 (declared_inductive_nb Σ _ _ _)). Qed.

Lemma vcofix_fix_inv Σ Γ t : ValueWhnf.vcofix_head Σ Γ t -> forall m i args, t = mkApps (tFix m i) args ->
  ∑ narg fn arg, (unfold_fix m i = Some (narg, fn)) × (nth_error args narg = Some arg) ×
    ValueWhnf.vcofix_head Σ Γ arg.(aa_arg).
Proof.
  induction 1 as [p u pars s mfix idx args|na sA sB A B f a Hf IH|ci p c brs mdecl idecl _ _ Hc _
    |p u pars s c Hc _|mfix idx args narg fn arg Eu Ea Er Ha _]; intros m i l E.
  - exfalso. destruct l as [|x l] using rev_ind; [discriminate|]. rewrite mkApps_app in E. discriminate.
  - destruct (mkApps_fix_eq_app _ _ _ _ _ _ _ _ _ _ (eq_sym E)) as [l' [-> ->]].
    destruct (IH _ _ _ eq_refl) as [narg [fn [arg [Eu [Ea Ha]]]]].
    exists narg, fn, arg. split; [exact Eu|]. split; [exact (nth_error_app_some _ _ _ _ Ea)|exact Ha].
  - exfalso. destruct l as [|x l] using rev_ind; [discriminate|]. rewrite mkApps_app in E. discriminate.
  - exfalso. destruct l as [|x l] using rev_ind; [discriminate|]. rewrite mkApps_app in E. discriminate.
  - destruct (mkApps_eq_inj E eq_refl eq_refl) as [E1 ->]. injection E1 as -> ->.
    exists narg, fn, arg. auto.
Qed.

Lemma vcofix_nonfix Σ Γ h l : isFixApp h = false -> ValueWhnf.vcofix_head Σ Γ (mkApps h l) ->
  ValueWhnf.vcofix_head Σ Γ h.
Proof.
  intros Hf. induction l as [|x l IH] using rev_ind; intros H; [exact H|].
  apply IH. rewrite mkApps_app in H. cbn in H. unfold mkApp in H.
  remember (tApp _ _ _ _ _ (mkApps h l) _) as t eqn:E. destruct H; try discriminate.
  - injection E as _ _ _ _ _ -> _. exact H.
  - exfalso. apply (f_equal isFixApp) in E.
    rewrite VGFlex.isFixApp_mkApps, isFixApp_tApp, VGFlex.isFixApp_mkApps, Hf in E. discriminate.
Qed.

Lemma vflex_mkApps_cofix Σ Γ t : ValueOrigin.vflex_head Σ Γ t -> forall m i l, t = mkApps (tCoFix m i) l -> False.
Proof.
  induction 1 as [c u decl body Hd Eb|i decl body Ei Eb|na sA sB A B f a Hf IH|ci p c brs Hc IH
    |p u pars s c Hc IH|mfix idx args narg fn a Eu Ea Ha IH]; intros m j l E;
    try (destruct l as [|x l] using rev_ind; [discriminate|]; rewrite mkApps_app in E; discriminate).
  - destruct l as [|x l] using rev_ind; [discriminate|]. rewrite mkApps_app in E. cbn in E.
    injection E as _ _ _ _ _ E _. exact (IH _ _ _ E).
  - destruct (mkApps_eq_inj E eq_refl eq_refl) as [E1 _]. discriminate.
Qed.

Ltac nofix := match goal with E : mkApps (tFix ?m ?i) ?l = _ |- _ =>
  exfalso; destruct l as [|? ?] using rev_ind; [discriminate|]; rewrite mkApps_app in E; discriminate end.

Theorem vflex_no_cofix Σ Γ t : ValueOrigin.vflex_head Σ Γ t -> forall Σ' Γ', ValueWhnf.vcofix_head Σ' Γ' t -> False.
Proof.
  intros Hf Σ' Γ'. enough (G : forall l, ValueWhnf.vcofix_head Σ' Γ' (mkApps t l) -> False)
    by (intros H; exact (G [] H)).
  induction Hf as [c u decl body Hd Eb|i decl body Ei Eb|na sA sB A B f a Hf IH|ci p c brs Hc IH
    |p u pars s c Hc IH|mfix idx args narg fn a Eu Ea Ha IH]; intros l H.
  - apply vcofix_nonfix in H; [|reflexivity]. remember (tConst c u) as t eqn:E.
    destruct H; try discriminate. nofix.
  - apply vcofix_nonfix in H; [|reflexivity]. remember (tRel i) as t eqn:E.
    destruct H; try discriminate. nofix.
  - exact (IH ({| aa_name := na; aa_sdom := sA; aa_scod := sB; aa_dom := A; aa_cod := B; aa_arg := a |} :: l) H).
  - apply vcofix_nonfix in H; [|reflexivity]. remember (tCase ci p c brs) as t eqn:E.
    destruct H; try discriminate; [|nofix]. injection E as _ _ -> _. exact (IH [] H).
  - apply vcofix_nonfix in H; [|reflexivity]. remember (tProj p u pars s c) as t eqn:E.
    destruct H; try discriminate; [| |nofix].
    + injection E as _ _ _ _ E. exact (vflex_mkApps_cofix _ _ _ Hc _ _ _ (eq_sym E)).
    + injection E as _ _ _ _ ->. exact (IH [] H).
  - rewrite <- mkApps_app in H.
    destruct (vcofix_fix_inv _ _ _ H _ _ _ eq_refl) as [narg' [fn' [arg [Eu' [Earg Harg]]]]].
    rewrite Eu in Eu'. injection Eu' as <- <-.
    rewrite nth_error_map in Ea. destruct (nth_error args narg) as [arg0|] eqn:E0; cbn in Ea; [|discriminate].
    injection Ea as <-. rewrite (nth_error_app_some _ _ _ _ E0) in Earg. injection Earg as <-.
    exact (IH [] Harg).
Qed.

End Cofix.
