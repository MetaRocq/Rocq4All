(* Distributed under the terms of the MIT license. *)
(** * VGSpine.v — copy of [Red1aSpine] with [wf Σ] replaced by
    [VGDeclInj.decl_inj Σ] (WP-V2 §15, N-C), so that it instantiates at the
    body-stripped [nb Σ], which is not well formed in general.  Names and
    statements are as in [Red1aSpine]; the section [WfAgree] at the end
    relates the two for a well-formed [Σ].

    Original header: [red1a] on a frozen weak-head spine (WP-V3, [view_holds] (a))

    The witness [r] of a held weak-head value has a frozen spine: no
    bodied head, relevant cases and recursive arguments neutral, no
    projected cofixpoint at the bottom.  This file proves, on terms only:

    - [red1a_bodies]: a step depends on its context only through the let
      bodies (so a body may be reduced under a binder whose type was
      reduced meanwhile);
    - Lemma A/B ([frozen_step]): a [red1a] step from a term with
      [whne_s] and no [cofix_head] is a congruence step and keeps both;
    - the componentwise reductions of each spine node ([reds_*_inv]):
      along a reduction of a frozen node, the node keeps its shape and the
      components reduce, each in its own (body-equal) context. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICOnOne PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped ValueRep.
From MetaRocq.Lazy Require ValueWhnf ValueOrigin VGDeclInj Red1aSpine.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Abbreviation red1a := EngineSpec.red1a.

(** ** 1. A step reads its context's let bodies only *)

Definition same_bodies (Γ Γ' : context) : Prop :=
  forall i, option_map decl_body (nth_error Γ i) = option_map decl_body (nth_error Γ' i).

Lemma same_bodies_refl Γ : same_bodies Γ Γ.
Proof. intros i. reflexivity. Qed.

Lemma same_bodies_sym {Γ Γ'} : same_bodies Γ Γ' -> same_bodies Γ' Γ.
Proof. intros h i. symmetry. exact (h i). Qed.

Lemma same_bodies_trans {Γ Γ' Γ''} : same_bodies Γ Γ' -> same_bodies Γ' Γ'' -> same_bodies Γ Γ''.
Proof. intros h h' i. rewrite h. exact (h' i). Qed.

Lemma same_bodies_app {Γ Γ'} Δ : same_bodies Γ Γ' -> same_bodies (Γ ,,, Δ) (Γ' ,,, Δ).
Proof.
  intros h i. unfold app_context. destruct (Nat.ltb_spec i #|Δ|) as [Hi|Hi].
  - rewrite !nth_error_app1 by exact Hi. reflexivity.
  - rewrite !nth_error_app2 by exact Hi. exact (h _).
Qed.

Lemma same_bodies_app_r Γ {Δ Δ'} : same_bodies Δ Δ' -> #|Δ| = #|Δ'| -> same_bodies (Γ ,,, Δ) (Γ ,,, Δ').
Proof.
  intros h e i. unfold app_context. destruct (Nat.ltb_spec i #|Δ|) as [Hi|Hi].
  - rewrite !nth_error_app1 by lia. exact (h i).
  - rewrite !nth_error_app2 by lia. rewrite e. reflexivity.
Qed.

Lemma same_bodies_vass {Γ Γ'} na s A A' : same_bodies Γ Γ' -> same_bodies (Γ ,, vass na s A) (Γ' ,, vass na s A').
Proof. intros h [|i]; [reflexivity|exact (h i)]. Qed.

Lemma same_bodies_vdef {Γ Γ'} na s a A : same_bodies Γ Γ' -> same_bodies (Γ ,, vdef na s a A) (Γ' ,, vdef na s a A).
Proof. intros h [|i]; [reflexivity|exact (h i)]. Qed.

(** Two let-free contexts of one length have the same bodies. *)
Lemma same_bodies_assumptions {Δ Δ'} : ValueOrigin.assumptions Δ -> ValueOrigin.assumptions Δ' -> #|Δ| = #|Δ'| ->
  same_bodies Δ Δ'.
Proof.
  intros h. induction h as [|d Δ hd h IH] in Δ' |- *; intros h' e.
  - destruct Δ'; [|discriminate]. apply same_bodies_refl.
  - destruct h' as [|d' Δ' hd' h']; [discriminate|]. cbn in e.
    intros [|i]; [cbn; rewrite hd, hd'; reflexivity|exact (IH Δ' h' ltac:(lia) i)].
Qed.

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Definition Pbod (Γ : context) (t u : term) : Type := forall Γ', same_bodies Γ Γ' -> red1a Σ Γ' t u.

Lemma onone_bod {Γ Γ' l l'} : same_bodies Γ Γ' -> OnOne2 (fun x y => red1a Σ Γ x y × Pbod Γ x y) l l' ->
  OnOne2 (red1a Σ Γ') l l'.
Proof.
  intros h o. induction o as [x x' tl [_ ih]|x tl tl' o IH].
  - constructor. exact (ih _ h).
  - constructor. exact IH.
Qed.

Lemma onbody_bod {Γ Γ'} m {l l'} : same_bodies Γ Γ' -> OnOne2 (fixbody_step (fun Γ x y => red1a Σ Γ x y × Pbod Γ x y) Γ m) l l' ->
  OnOne2 (fun d d' => red1a Σ (Γ' ,,, fix_context m) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))) l l'.
Proof.
  intros h o. induction o as [d d' tl [[_ ih] e]|d tl tl' o IH].
  - constructor. split; [exact (ih _ (same_bodies_app _ h))|exact e].
  - constructor. exact IH.
Qed.

Ltac pb h := match goal with IH : Pbod _ _ _ |- _ => apply IH;
  first [exact h | apply same_bodies_vass; exact h | apply same_bodies_vdef; exact h | apply same_bodies_app; exact h] end.

Theorem red1a_bodies {Γ t u} : red1a Σ Γ t u -> Pbod Γ t u.
Proof.
  intros r. refine (red1a_rect_nested Σ Pbod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ t u r);
    clear Γ t u r; intros; intros Γ' h.
  - apply EngineSpec.ra_beta.
  - apply EngineSpec.ra_zeta.
  - pose proof (h i) as e. rewrite H in e. cbn in e.
    destruct (nth_error Γ' i) as [d'|] eqn:E'; [|discriminate]. cbn in e.
    injection e as e. eapply EngineSpec.ra_rel; [exact E'|]. rewrite <- e. exact H0.
  - eapply EngineSpec.ra_delta; eassumption.
  - eapply EngineSpec.ra_iota; eassumption.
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
  - apply EngineSpec.ra_ind_arg. exact (onone_bod h X).
  - apply EngineSpec.ra_construct_arg. exact (onone_bod h X).
  - apply EngineSpec.ra_case_par. exact (onone_bod h X).
  - apply EngineSpec.ra_case_ind. exact (onone_bod h X).
  - eapply EngineSpec.ra_case_ret; [eassumption|]. pb h.
  - apply EngineSpec.ra_case_scr. pb h.
  - eapply EngineSpec.ra_case_br; [eassumption|eassumption|eassumption|]. pb h.
  - apply EngineSpec.ra_proj_c. pb h.
  - apply EngineSpec.ra_fix_ty. induction X as [d d' tl [[_ ih] e]|d tl tl' o IH].
    + constructor. split; [exact (ih _ h)|exact e].
    + constructor. exact IH.
  - apply EngineSpec.ra_fix_body. exact (onbody_bod _ h X).
  - apply EngineSpec.ra_cofix_ty. induction X as [d d' tl [[_ ih] e]|d tl tl' o IH].
    + constructor. split; [exact (ih _ h)|exact e].
    + constructor. exact IH.
  - apply EngineSpec.ra_cofix_body. exact (onbody_bod _ h X).
Qed.

Lemma reds_bodies {Γ Γ' t u} : same_bodies Γ Γ' -> reds_a Σ Γ t u -> reds_a Σ Γ' t u.
Proof.
  intros h rs. induction rs as [t|t u w r _ IH]; [exact (rs_refl _)|].
  exact (rs_step _ _ _ (red1a_bodies r _ h) IH).
Qed.

End Bodies.

(** ** 2. Shapes *)

Section Shapes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Lemma mkApps_head_neq h l x : isApp h = false -> isApp x = false -> h <> x -> mkApps h l <> x.
Proof.
  intros Hh Hx Hn E. destruct l as [|a l] using rev_ind; [cbn in E; exact (Hn E)|].
  rewrite mkApps_app in E. cbn in E. subst x. discriminate.
Qed.

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma mkApps_fix_app m i args na sA sB A B f a :
  mkApps (tFix m i) args = tApp na sA sB A B f a ->
  ∑ args' x, (args = args' ++ [x]) × (f = mkApps (tFix m i) args') ×
    (x = mk_app_annot na sA sB A B a).
Proof.
  intros E. destruct args as [|x args'] using rev_ind; [discriminate|]. clear IHargs'.
  rewrite mkApps_app in E. cbn in E. injection E as E1 E2 E3 E4 E5 <- E7. exists args', x.
  split; [reflexivity|]. split; [reflexivity|]. subst. destruct x; reflexivity.
Qed.

Lemma mkApps_fix_inj {m i l m' i' l'} : mkApps (tFix m i) l = mkApps (tFix m' i') l' -> m = m' /\ i = i' /\ l = l'.
Proof. intros E. destruct (mkApps_eq_inj E eq_refl eq_refl) as [E1 E2]. injection E1 as -> ->. auto. Qed.

(** [hkind]: the constructor at the bottom of the spine. *)
Definition hkind (t : term) : nat :=
  match head t with
  | tRel _ => 0 | tConst _ _ => 1 | tCase _ _ _ _ => 2 | tProj _ _ _ _ _ => 3 | tFix _ _ => 4 | _ => 5
  end.

Lemma hkind_app na sA sB A B f a : hkind (tApp na sA sB A B f a) = hkind f.
Proof. unfold hkind. change (tApp na sA sB A B f a) with (mkApp (mk_app_annot na sA sB A B a) f). rewrite head_tapp. reflexivity. Qed.

Lemma hkind_fix m i l : hkind (mkApps (tFix m i) l) = 4.
Proof. unfold hkind. rewrite head_mkApps. reflexivity. Qed.

Lemma isFixApp_hkind t : isFixApp t = Nat.eqb (hkind t) 4.
Proof. unfold isFixApp, hkind. destruct (head t); reflexivity. Qed.

Lemma whne_hkind Γ t : EngineSpec.whne_s Σ Γ t -> hkind t < 5.
Proof.
  induction 1; try (unfold hkind; cbn; lia); try (rewrite hkind_fix; lia).
  rewrite hkind_app. exact IHX.
Qed.

Lemma hkind_cofix m i l : hkind (mkApps (tCoFix m i) l) = 5.
Proof. unfold hkind. rewrite head_mkApps. reflexivity. Qed.

Lemma whne_not_cofix Γ m i l : EngineSpec.whne_s Σ Γ (mkApps (tCoFix m i) l) -> False.
Proof. intros H. pose proof (whne_hkind _ _ H) as E. rewrite hkind_cofix in E. lia. Qed.

Lemma whne_not_construct Γ i k u l : EngineSpec.whne_s Σ Γ (tConstruct i k u l) -> False.
Proof. intros H. pose proof (whne_hkind _ _ H) as E. unfold hkind in E. cbn in E. lia. Qed.

Lemma whne_not_lambda Γ na sA sB A B b : EngineSpec.whne_s Σ Γ (tLambda na sA sB A B b) -> False.
Proof. intros H. pose proof (whne_hkind _ _ H) as E. unfold hkind in E. cbn in E. lia. Qed.

Lemma isConstruct_whne Γ a : EngineSpec.whne_s Σ Γ a -> isConstruct_app a = false.
Proof. intros H. destruct a; try reflexivity. exfalso. exact (whne_not_construct _ _ _ _ _ H). Qed.

(** A projected cofixpoint under a fixpoint is at its recursive argument. *)
Lemma vcofix_fix_inv Γ m i args : ValueWhnf.vcofix_head Σ Γ (mkApps (tFix m i) args) ->
  ∑ narg fn arg, (unfold_fix m i = Some (narg, fn)) × (nth_error args narg = Some arg) ×
    (isSortRel arg.(aa_sdom) Relevant) × ValueWhnf.vcofix_head Σ Γ arg.(aa_arg).
Proof.
  intros H. remember (mkApps (tFix m i) args) as x eqn:Ex. induction H in args, Ex |- *.
  - mkneq.
  - symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & -> & -> & _).
    destruct (IHvcofix_head args' eq_refl) as (narg & fn & arg & U & N & R & C).
    exists narg, fn, arg. split; [exact U|]. split; [|split; assumption].
    rewrite nth_error_app1; [exact N|]. apply nth_error_Some_length in N. exact N.
  - mkneq.
  - mkneq.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). exists narg, fn, arg. auto.
Qed.

(** The fixpoint application whose recursive argument is not a relevant
    constructor: no prefix is a fix redex. *)
Definition fix_nf (m : mfixpoint) (i : nat) (args : list app_annot) : Prop :=
  forall narg fn arg, unfold_fix m i = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant -> isConstruct_app arg.(aa_arg) = false.

Lemma fix_nf_prefix m i l x : fix_nf m i (l ++ [x]) -> fix_nf m i l.
Proof.
  intros H narg fn arg U N R. apply (H narg fn arg U); [|exact R].
  rewrite nth_error_app1; [exact N|]. apply nth_error_Some_length in N. exact N.
Qed.

Definition with_arg (a : app_annot) (y : term) : app_annot :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) y.

(** A step of a blocked fixpoint application: in the block, or in one argument. *)
Lemma fix_spine_step Γ m i : forall args u, fix_nf m i args -> red1a Σ Γ (mkApps (tFix m i) args) u ->
  (∑ m', (u = mkApps (tFix m' i) args) × red1a Σ Γ (tFix m i) (tFix m' i)) +
  (∑ pre x post y, (args = pre ++ x :: post) × (u = mkApps (tFix m i) (pre ++ with_arg x y :: post)) ×
     red1a Σ Γ x.(aa_arg) y).
Proof.
  intros args. induction args as [|x l IH] using rev_ind; intros u Hnf r.
  - cbn in r. left. remember (tFix m i) as t0 eqn:Et. revert Et; destruct r; intros Et; try discriminate; try mkneq.
    + destruct (mkApps_fix_inj (l' := []) Et) as (-> & -> & ->). cbn in e0. destruct narg; discriminate.
    + (try injection Et as -> ->). eexists. split; [reflexivity|]. apply EngineSpec.ra_fix_ty. eassumption.
    + (try injection Et as -> ->). eexists. split; [reflexivity|]. apply EngineSpec.ra_fix_body. eassumption.
  - remember (mkApps (tFix m i) (l ++ [x])) as t0 eqn:Et.
    revert Et; destruct r; intros Et; rewrite mkApps_app in Et; cbn in Et; try discriminate;
      try (injection Et; intros; subst; match goal with E : tLambda _ _ _ _ _ _ = mkApps _ _ |- _ => mkneq end).
    + match goal with
      | Et : mkApps (tFix ?mf ?ix) ?ar = _ |- _ =>
          assert (Et' : mkApps (tFix mf ix) ar = mkApps (tFix m i) (l ++ [x])) by (rewrite mkApps_app; cbn; exact Et)
      | Et : _ = mkApps (tFix ?mf ?ix) ?ar |- _ =>
          assert (Et' : mkApps (tFix mf ix) ar = mkApps (tFix m i) (l ++ [x])) by (rewrite mkApps_app; cbn; symmetry; exact Et)
      end.
      destruct (mkApps_fix_inj Et') as (-> & -> & ->). exfalso.
      unfold is_constructor in e0. rewrite nth_error_map, e1 in e0. cbn [option_map] in e0.
      pose proof (Hnf narg fn arg e e1 e2). congruence.
    + injection Et as -> -> -> -> -> -> ->.
      destruct (IH f' (fix_nf_prefix _ _ _ _ Hnf) r) as [(m' & -> & r')|(pre & y & post & z & -> & -> & r')].
      * left. exists m'. split; [|exact r']. rewrite mkApps_app. reflexivity.
      * right. exists pre, y, (post ++ [x]), z. rewrite <- !app_assoc. cbn [app].
        split; [reflexivity|]. split; [|exact r'].
        replace (pre ++ with_arg y z :: post ++ [x]) with ((pre ++ with_arg y z :: post) ++ [x]) by (rewrite <- app_assoc; reflexivity).
        rewrite (mkApps_app (tFix m i) _ [x]). reflexivity.
    + injection Et as -> -> -> -> -> -> ->. right. exists l, x, [], a'.
      split; [reflexivity|]. split; [|exact r]. rewrite mkApps_app. reflexivity.
Qed.

End Shapes.

(** ** 3. Lemma A/B: a step of a frozen term *)

Section Frozen.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (dinj : VGDeclInj.decl_inj Σ).

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma OnOne2_nth {A} {R : A -> A -> Type} {l l'} : OnOne2 R l l' -> forall k d, nth_error l k = Some d ->
  ∑ d', (nth_error l' k = Some d') × ((d = d') + R d d').
Proof.
  induction 1 as [x x' tl r|x tl tl' o IH]; intros [|k] d E; cbn in E |- *.
  - injection E as <-. exists x'. split; [reflexivity|right; exact r].
  - exists d. split; [exact E|left; reflexivity].
  - injection E as <-. exists x. split; [reflexivity|left; reflexivity].
  - exact (IH k d E).
Qed.

Lemma OnOne2_nth_none {A} {R : A -> A -> Type} {l l'} : OnOne2 R l l' -> forall k, nth_error l k = None -> nth_error l' k = None.
Proof.
  intros o k E. apply nth_error_None in E. apply nth_error_None. rewrite <- (OnOne2_length o). exact E.
Qed.

(** A step of a fixpoint block keeps the recursive arguments. *)
Lemma unfold_fix_step Γ m m' i : red1a Σ Γ (tFix m i) (tFix m' i) ->
  (forall narg fn, unfold_fix m i = Some (narg, fn) -> ∑ fn', unfold_fix m' i = Some (narg, fn')) ×
  (unfold_fix m i = None -> unfold_fix m' i = None).
Proof.
  intros r. remember (tFix m i) as x eqn:Ex. remember (tFix m' i) as y eqn:Ey. revert Ex Ey.
  destruct r; intros Ex Ey; try discriminate; try mkneq.
  - destruct (mkApps_fix_inj (l' := []) Ex) as (-> & -> & ->). cbn in e0. destruct narg; discriminate.
  - injection Ex as -> ->. injection Ey as ->. unfold unfold_fix. split.
    + intros narg fn E. destruct (nth_error m i) as [d|] eqn:Ed; [|discriminate]. injection E as <- _.
      destruct (OnOne2_nth o i d Ed) as (d' & Ed' & [<-|[_ e]]); rewrite Ed'; [eexists; reflexivity|].
      injection e as _ _ _ <-. eexists; reflexivity.
    + intros E. destruct (nth_error m i) eqn:Ed; [discriminate|]. rewrite (OnOne2_nth_none o i Ed). reflexivity.
  - injection Ex as -> ->. injection Ey as ->. unfold unfold_fix. split.
    + intros narg fn E. destruct (nth_error m i) as [d|] eqn:Ed; [|discriminate]. injection E as <- _.
      destruct (OnOne2_nth o i d Ed) as (d' & Ed' & [<-|[_ e]]); rewrite Ed'; [eexists; reflexivity|].
      injection e as _ _ _ <-. eexists; reflexivity.
    + intros E. destruct (nth_error m i) eqn:Ed; [discriminate|]. rewrite (OnOne2_nth_none o i Ed). reflexivity.
Qed.

Lemma vcofix_app_inv Γ na sA sB A B f a : ValueWhnf.vcofix_head Σ Γ (tApp na sA sB A B f a) -> isFixApp f = false ->
  ValueWhnf.vcofix_head Σ Γ f.
Proof.
  intros H Hf. remember (tApp na sA sB A B f a) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate.
  - injection Ex as _ _ _ _ _ <- _. exact H.
  - destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & _ & -> & _).
    unfold isFixApp in Hf. rewrite head_mkApps in Hf. discriminate.
Qed.

Lemma vcofix_case_inv Γ ci p c brs : ValueWhnf.vcofix_head Σ Γ (tCase ci p c brs) ->
  ∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl × (idecl.(ind_relevance) = Relevant) ×
    ValueWhnf.vcofix_head Σ Γ c.
Proof.
  intros H. remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate; try mkneq.
  injection Ex as -> -> -> ->. exists mdecl, idecl. auto.
Qed.

Lemma vcofix_proj_inv Γ p u pars s c : ValueWhnf.vcofix_head Σ Γ (tProj p u pars s c) ->
  (∑ mfix idx args, c = mkApps (tCoFix mfix idx) args) + ValueWhnf.vcofix_head Σ Γ c.
Proof.
  intros H. remember (tProj p u pars s c) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate; try mkneq.
  - injection Ex as _ _ _ _ <-. left. eauto.
  - injection Ex as _ _ _ _ <-. right. exact H.
Qed.

Lemma nth_error_mid_eq {X} (pre post : list X) x : nth_error (pre ++ x :: post) #|pre| = Some x.
Proof. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

Lemma nth_error_mid_neq {X} (pre post : list X) x x' k : k <> #|pre| ->
  nth_error (pre ++ x' :: post) k = nth_error (pre ++ x :: post) k.
Proof.
  intros Hk. destruct (Nat.ltb_spec k #|pre|) as [H|H].
  - rewrite !nth_error_app1 by exact H. reflexivity.
  - rewrite !nth_error_app2 by exact H. destruct (k - #|pre|) eqn:E; [lia|reflexivity].
Qed.

Lemma decl_ind_rel {ind mdecl idecl mdecl' idecl'} :
  declared_inductive Σ ind mdecl idecl -> declared_inductive Σ ind mdecl' idecl' ->
  idecl.(ind_relevance) = idecl'.(ind_relevance).
Proof.
  intros D1 D2. destruct (VGDeclInj.di_ind _ dinj _ _ _ _ _ D1 D2) as [_ ->]. reflexivity.
Qed.

Definition frozen (Γ : context) (t : term) : Type :=
  EngineSpec.whne_s Σ Γ t × (ValueWhnf.vcofix_head Σ Γ t -> False).

(** The relevance of a sort is one of two. *)
Lemma rel_cases (s : sort) : (isSortRel s Relevant) + (isSortRel s Irrelevant).
Proof. destruct (relevance_of_sort s); [left|right]; reflexivity. Qed.

(** **Lemma A/B.**  A step from a frozen term is a congruence step (its
    reduct is frozen with the same bottom constructor). *)
Theorem frozen_step Γ t : EngineSpec.whne_s Σ Γ t -> forall u, (ValueWhnf.vcofix_head Σ Γ t -> False) ->
  red1a Σ Γ t u -> frozen Γ u × (hkind u = hkind t).
Proof.
  induction 1 as [i Hi|c u0 decl Hd Hb|na sA sB A B f a Hf IHf Hnf|ci p c brs mdecl idecl Hd Hr Hc IHc
    |ci p c brs mdecl idecl Hd Hr|p u0 pars s c Hc IHc|p u0 pars s mfix idx args|mfix idx Hu
    |mfix idx args narg fn Hu Hn|mfix idx args narg fn a Hu Hn Ha IHa|mfix idx args narg fn a Hu Hn Hr];
    intros u Hco r.
  - (* rel *) remember (tRel i) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
    injection Ex as ->. rewrite e in Hi. cbn in Hi. congruence.
  - (* const *) remember (tConst c u0) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
    injection Ex as -> ->. exfalso.
    assert (decl0 = decl) as -> by exact (VGDeclInj.di_cst _ dinj _ _ _ d Hd). congruence.
  - (* app *) remember (tApp na sA sB A B f a) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate.
    + injection Ex as _ _ _ _ _ <- _. exfalso. exact (whne_not_lambda _ _ _ _ _ _ _ _ Hf).
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & _ & -> & _).
      unfold isFixApp in Hnf. rewrite head_mkApps in Hnf. discriminate.
    + injection Ex as -> -> -> -> -> -> ->.
      destruct (IHf _ (fun h => Hco (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ h)) r) as [[Hf' Hc'] Ek].
      assert (Hnf' : isFixApp f' = false) by (rewrite isFixApp_hkind, Ek, <- isFixApp_hkind; exact Hnf).
      split; [split|rewrite !hkind_app; exact Ek].
      * exact (EngineSpec.ws_app _ _ _ _ _ _ _ _ _ Hf' Hnf').
      * intros h. exact (Hc' (vcofix_app_inv _ _ _ _ _ _ _ _ h Hnf')).
    + injection Ex as -> -> -> -> -> -> ->. split; [split|rewrite !hkind_app; reflexivity].
      * exact (EngineSpec.ws_app _ _ _ _ _ _ _ _ _ Hf Hnf).
      * intros h. exact (Hco (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ (vcofix_app_inv _ _ _ _ _ _ _ _ h Hnf))).
  - (* relevant case *) remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
    all: injection Ex; intros; subst.
    + exfalso. exact (whne_not_construct _ _ _ _ _ _ Hc).
    + split; [split|reflexivity].
      * exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ Hd Hr Hc).
      * intros h. destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & _ & _ & h').
        exact (Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ Hd Hr h')).
    + split; [split|reflexivity].
      * exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ Hd Hr Hc).
      * intros h. destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & _ & _ & h').
        exact (Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ Hd Hr h')).
    + split; [split|reflexivity].
      * exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ Hd Hr Hc).
      * intros h. destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & _ & _ & h').
        exact (Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ Hd Hr h')).
    + destruct (IHc _ (fun h => Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ Hd Hr h)) r) as [[Hc' Hcc'] _].
      split; [split|reflexivity].
      * exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ Hd Hr Hc').
      * intros h. destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & _ & _ & h'). exact (Hcc' h').
    + split; [split|reflexivity].
      * exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ Hd Hr Hc).
      * intros h. destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & _ & _ & h').
        exact (Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ Hd Hr h')).
  - (* irrelevant case *) remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
    all: injection Ex; intros; subst.
    all: try (exfalso; rewrite (decl_ind_rel Hd d) in Hr; congruence).
    all: split; [split; [exact (EngineSpec.ws_case_irrel _ _ _ _ _ _ _ _ Hd Hr)|]|reflexivity].
    all: intros h; destruct (vcofix_case_inv _ _ _ _ _ h) as (? & ? & D & R & _);
      rewrite (decl_ind_rel Hd D) in Hr; congruence.
  - (* proj *) remember (tProj p u0 pars s c) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
    all: injection Ex; intros; subst.
    + exfalso. exact (whne_not_cofix _ _ _ _ _ Hc).
    + exfalso. exact (whne_not_construct _ _ _ _ _ _ Hc).
    + destruct (IHc _ (fun h => Hco (ValueWhnf.vch_proj _ _ _ _ _ _ _ h)) r) as [[Hc' Hcc'] _].
      split; [split|reflexivity].
      * exact (EngineSpec.ws_proj _ _ _ _ _ _ _ Hc').
      * intros h. destruct (vcofix_proj_inv _ _ _ _ _ _ h) as [(m & k & l & ->)|h'];
          [exact (whne_not_cofix _ _ _ _ _ Hc')|exact (Hcc' h')].
  - (* proj of a cofixpoint *) exfalso. exact (Hco (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)).
  - (* undefined fixpoint *)
    destruct (fix_spine_step Σ Γ mfix idx [] u ltac:(intros n0 ? ? _ N; destruct n0; discriminate) r)
      as [(m' & -> & r')|(pre & x & post & y & E & _)]; [|destruct pre; discriminate].
    split; [split|rewrite !(hkind_fix _ _ []); reflexivity].
    + exact (EngineSpec.ws_fix_undef _ _ _ _ (snd (unfold_fix_step _ _ _ _ r') Hu)).
    + intros h. destruct (vcofix_fix_inv _ _ _ _ [] h) as (? & ? & ? & _ & N & _). destruct x; discriminate.
  - (* short *)
    assert (Hnf : fix_nf mfix idx args).
    { intros narg' fn' arg U N _. rewrite Hu in U. injection U as <- _.
      rewrite nth_error_map, N in Hn. discriminate. }
    destruct (fix_spine_step Σ Γ mfix idx args u Hnf r) as [(m' & -> & r')|(pre & x & post & y & -> & -> & r')].
    + destruct (fst (unfold_fix_step _ _ _ _ r') _ _ Hu) as [fn' Hu'].
      split; [split|rewrite !hkind_fix; reflexivity].
      * exact (EngineSpec.ws_fix_short _ _ _ _ _ _ _ Hu' Hn).
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & ? & U & N & _).
        rewrite Hu' in U. injection U as <- _. rewrite nth_error_map, N in Hn. discriminate.
    + assert (Hn' : nth_error (map aa_arg (pre ++ with_arg x y :: post)) narg = None).
      { apply nth_error_None. apply nth_error_None in Hn. rewrite !length_map, !length_app in *. cbn in *. lia. }
      split; [split|rewrite !hkind_fix; reflexivity].
      * exact (EngineSpec.ws_fix_short _ _ _ _ _ _ _ Hu Hn').
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & ? & U & N & _).
        rewrite Hu in U. injection U as <- _. rewrite nth_error_map, N in Hn'. discriminate.
  - (* stuck *)
    rewrite nth_error_map in Hn. destruct (nth_error args narg) as [x0|] eqn:Ex0; [|discriminate].
    cbn in Hn. injection Hn as Ha0. subst a.
    assert (Hnf : fix_nf mfix idx args).
    { intros narg' fn' arg U N _. rewrite Hu in U. injection U as <- _. rewrite Ex0 in N. injection N as <-.
      exact (isConstruct_whne _ _ _ Ha). }
    destruct (fix_spine_step Σ Γ mfix idx args u Hnf r) as [(m' & -> & r')|(pre & x & post & y & -> & -> & r')].
    + destruct (fst (unfold_fix_step _ _ _ _ r') _ _ Hu) as [fn' Hu'].
      split; [split|rewrite !hkind_fix; reflexivity].
      * exact (EngineSpec.ws_fix_stuck _ _ _ _ _ _ _ _ Hu' ltac:(rewrite nth_error_map, Ex0; reflexivity) Ha).
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & arg & U & N & R & C).
        rewrite Hu' in U. injection U as <- _. rewrite Ex0 in N. injection N as <-.
        exact (Hco (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ Hu Ex0 R C)).
    + split; [split|rewrite !hkind_fix; reflexivity].
      * destruct (Nat.eq_dec narg #|pre|) as [->|Hne].
        -- rewrite nth_error_mid_eq in Ex0. injection Ex0 as <-.
           destruct (rel_cases x.(aa_sdom)) as [R|R].
           ++ destruct (IHa _ (fun h => Hco (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ Hu (nth_error_mid_eq _ _ _) R h)) r')
                as [[Hy _] _].
              apply (EngineSpec.ws_fix_stuck _ _ _ _ _ _ _ y Hu); [|exact Hy].
              rewrite nth_error_map, nth_error_mid_eq. reflexivity.
           ++ exact (EngineSpec.ws_fix_irrel _ _ _ _ _ _ _ (with_arg x y) Hu (nth_error_mid_eq _ _ _) R).
        -- apply (EngineSpec.ws_fix_stuck _ _ _ _ _ _ _ (aa_arg x0) Hu); [|exact Ha].
           rewrite nth_error_map, (nth_error_mid_neq _ _ x _ _ Hne), Ex0. reflexivity.
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & arg & U & N & R & C).
        rewrite Hu in U. injection U as <- _.
        destruct (Nat.eq_dec narg #|pre|) as [->|Hne].
        -- rewrite nth_error_mid_eq in N, Ex0. injection N as <-. injection Ex0 as <-.
           destruct (IHa _ (fun h => Hco (ValueWhnf.vch_fix _ _ _ _ _ _ _ x Hu (nth_error_mid_eq pre post x)
             (R : isSortRel (aa_sdom x) Relevant) h)) r')
             as [[_ Hy] _].
           exact (Hy C).
        -- rewrite (nth_error_mid_neq _ _ x _ _ Hne), Ex0 in N. injection N as <-.
           exact (Hco (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ Hu Ex0 R C)).
  - (* irrelevant recursive argument *)
    assert (Hnf : fix_nf mfix idx args).
    { intros narg' fn' arg U N R. rewrite Hu in U. injection U as <- _. rewrite Hn in N. injection N as <-.
      exfalso. congruence. }
    destruct (fix_spine_step Σ Γ mfix idx args u Hnf r) as [(m' & -> & r')|(pre & x & post & y & -> & -> & r')].
    + destruct (fst (unfold_fix_step _ _ _ _ r') _ _ Hu) as [fn' Hu'].
      split; [split|rewrite !hkind_fix; reflexivity].
      * exact (EngineSpec.ws_fix_irrel _ _ _ _ _ _ _ _ Hu' Hn Hr).
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & arg & U & N & R & _).
        rewrite Hu' in U. injection U as <- _. rewrite Hn in N. injection N as <-. congruence.
    + assert (Hn' : ∑ a', (nth_error (pre ++ with_arg x y :: post) narg = Some a') × isSortRel a'.(aa_sdom) Irrelevant).
      { destruct (Nat.eq_dec narg #|pre|) as [->|Hne].
        - rewrite nth_error_mid_eq in Hn. injection Hn as <-. exists (with_arg x y).
          split; [exact (nth_error_mid_eq _ _ _)|exact Hr].
        - exists a. split; [rewrite (nth_error_mid_neq _ _ x _ _ Hne); exact Hn|exact Hr]. }
      destruct Hn' as (a' & Ha' & Ra').
      split; [split|rewrite !hkind_fix; reflexivity].
      * exact (EngineSpec.ws_fix_irrel _ _ _ _ _ _ _ _ Hu Ha' Ra').
      * intros h. destruct (vcofix_fix_inv _ _ _ _ _ h) as (narg' & ? & arg & U & N & R & _).
        rewrite Hu in U. injection U as <- _. rewrite Ha' in N. injection N as <-. congruence.
Qed.

Corollary frozen_red1a {Γ t u} : frozen Γ t -> red1a Σ Γ t u -> frozen Γ u.
Proof. intros [h c] r. exact (fst (frozen_step Γ t h u c r)). Qed.

End Frozen.

(** ** 4. Componentwise reductions of the spine nodes *)

Section Comp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (dinj : VGDeclInj.decl_inj Σ).

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

(** *** Lists *)

Lemma All2_reds_refl Γ l : All2 (reds_a Σ Γ) l l.
Proof. induction l; constructor; [exact (rs_refl _)|exact IHl]. Qed.

Lemma All2_reds_trans {Γ l1 l2 l3} : All2 (reds_a Σ Γ) l1 l2 -> All2 (reds_a Σ Γ) l2 l3 -> All2 (reds_a Σ Γ) l1 l3.
Proof.
  intros h. induction h as [|x y l l' r h IH] in l3 |- *; intros h'; [exact h'|].
  inversion h' as [|? z ? l'' r' h'']; subst. constructor; [exact (reds_trans _ r r')|exact (IH _ h'')].
Qed.

Lemma OnOne2_All2_reds {Γ l l'} : OnOne2 (red1a Σ Γ) l l' -> All2 (reds_a Σ Γ) l l'.
Proof.
  induction 1 as [x x' tl r|x tl tl' o IH].
  - constructor; [exact (rs_step _ _ _ r (rs_refl _))|exact (All2_reds_refl _ _)].
  - constructor; [exact (rs_refl _)|exact IH].
Qed.

(** *** λ and Π *)

Lemma reds_lambda_inv Γ na sA sB A B b t : reds_a Σ Γ (tLambda na sA sB A B b) t ->
  ∑ A' b', (t = tLambda na sA sB A' B b') × reds_a Σ Γ A A' × reds_a Σ (Γ ,, vass na sA A) b b'.
Proof.
  intros rs. remember (tLambda na sA sB A B b) as x eqn:Ex. induction rs as [x|x y z r rs IH] in A, b, Ex |- *.
  - subst. exists A, b. split; [reflexivity|split; exact (rs_refl _)].
  - subst x. revert IH. remember (tLambda na sA sB A B b) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    + injection Ex0 as -> -> -> -> -> ->. destruct (IH A' b eq_refl) as (A2 & b2 & -> & rA & rb).
      exists A2, b2. split; [reflexivity|]. split; [exact (rs_step _ _ _ r rA)|].
      exact (reds_bodies _ (same_bodies_vass _ _ _ _ (same_bodies_refl _)) rb).
    + injection Ex0 as -> -> -> -> -> ->. destruct (IH A t' eq_refl) as (A2 & b2 & -> & rA & rb).
      exists A2, b2. split; [reflexivity|]. split; [exact rA|]. exact (rs_step _ _ _ r rb).
Qed.

Lemma reds_prod_inv Γ na sA sB A B t : reds_a Σ Γ (tProd na sA sB A B) t ->
  ∑ A' B', (t = tProd na sA sB A' B') × reds_a Σ Γ A A' × reds_a Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros rs. remember (tProd na sA sB A B) as x eqn:Ex. induction rs as [x|x y z r rs IH] in A, B, Ex |- *.
  - subst. exists A, B. split; [reflexivity|split; exact (rs_refl _)].
  - subst x. revert IH. remember (tProd na sA sB A B) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    + injection Ex0 as -> -> -> -> ->. destruct (IH A' B eq_refl) as (A2 & B2 & -> & rA & rB).
      exists A2, B2. split; [reflexivity|]. split; [exact (rs_step _ _ _ r rA)|].
      exact (reds_bodies _ (same_bodies_vass _ _ _ _ (same_bodies_refl _)) rB).
    + injection Ex0 as -> -> -> -> ->. destruct (IH A B' eq_refl) as (A2 & B2 & -> & rA & rB).
      exists A2, B2. split; [reflexivity|]. split; [exact rA|]. exact (rs_step _ _ _ r rB).
Qed.

(** *** Inductives and constructors *)

Lemma reds_ind_inv Γ i u args t : reds_a Σ Γ (tInd i u args) t ->
  ∑ args', (t = tInd i u args') × All2 (reds_a Σ Γ) args args'.
Proof.
  intros rs. remember (tInd i u args) as x eqn:Ex. induction rs as [x|x y z r rs IH] in args, Ex |- *.
  - subst. exists args. split; [reflexivity|exact (All2_reds_refl _ _)].
  - subst x. revert IH. remember (tInd i u args) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    injection Ex0 as -> -> ->. destruct (IH args' eq_refl) as (a2 & -> & ra).
    exists a2. split; [reflexivity|]. exact (All2_reds_trans (OnOne2_All2_reds o) ra).
Qed.

Lemma reds_construct_inv Γ i k u args t : reds_a Σ Γ (tConstruct i k u args) t ->
  ∑ args', (t = tConstruct i k u args') × All2 (reds_a Σ Γ) args args'.
Proof.
  intros rs. remember (tConstruct i k u args) as x eqn:Ex. induction rs as [x|x y z r rs IH] in args, Ex |- *.
  - subst. exists args. split; [reflexivity|exact (All2_reds_refl _ _)].
  - subst x. revert IH. remember (tConstruct i k u args) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    injection Ex0 as -> -> -> ->. destruct (IH args' eq_refl) as (a2 & -> & ra).
    exists a2. split; [reflexivity|]. exact (All2_reds_trans (OnOne2_All2_reds o) ra).
Qed.

(** *** Recursive blocks *)

(** The components of a block reduce, the bodies under the block's
    context (let-free, so any block of the same length gives the same
    bodies). *)
Definition fix_comp (Γ : context) (m m' : mfixpoint) : Type :=
  (#|m| = #|m'|) ×
  (forall k d d', nth_error m k = Some d -> nth_error m' k = Some d' ->
     ((d'.(dname), d'.(dsort), d'.(rarg)) = (d.(dname), d.(dsort), d.(rarg))) ×
     reds_a Σ Γ d.(dtype) d'.(dtype) × reds_a Σ (Γ ,,, fix_context m) d.(dbody) d'.(dbody)).

Lemma fix_context_assumptions m : ValueOrigin.assumptions (fix_context m).
Proof.
  unfold fix_context, ValueOrigin.assumptions. apply Forall_rev. unfold mapi.
  assert (H : forall (f : nat -> def sort term -> context_decl) l k, (forall i d, decl_body (f i d) = None) ->
    Forall (fun d => decl_body d = None) (mapi_rec f l k)).
  { intros f l. induction l as [|a l IH]; intros k Hf; cbn; constructor; auto. }
  apply H. intros; reflexivity.
Qed.

Lemma fix_context_bodies Γ m m' : #|m| = #|m'| -> same_bodies (Γ ,,, fix_context m) (Γ ,,, fix_context m').
Proof.
  intros e. apply same_bodies_app_r; [|rewrite !fix_context_length; exact e].
  apply same_bodies_assumptions; [apply fix_context_assumptions|apply fix_context_assumptions|].
  rewrite !fix_context_length; exact e.
Qed.

Lemma fix_comp_refl Γ m : fix_comp Γ m m.
Proof.
  split; [reflexivity|]. intros k d d' E E'. rewrite E in E'. injection E' as <-.
  split; [reflexivity|]. split; exact (rs_refl _).
Qed.

Lemma fix_comp_trans {Γ m1 m2 m3} : fix_comp Γ m1 m2 -> fix_comp Γ m2 m3 -> fix_comp Γ m1 m3.
Proof.
  intros [e1 h1] [e2 h2]. split; [lia|]. intros k d d'' E E''.
  assert (Hk : k < #|m2|) by (apply nth_error_Some_length in E; lia).
  destruct (nth_error m2 k) as [d'|] eqn:E'; [|apply nth_error_None in E'; lia].
  destruct (h1 k d d' E E') as (n1 & t1 & b1). destruct (h2 k d' d'' E' E'') as (n2 & t2 & b2).
  split; [congruence|]. split; [exact (reds_trans _ t1 t2)|].
  exact (reds_trans _ b1 (reds_bodies _ (fix_context_bodies Γ m2 m1 ltac:(lia)) b2)).
Qed.

Lemma fix_comp_ty {Γ m m'} : OnOne2 (fun d d' => red1a Σ Γ d.(dtype) d'.(dtype) ×
    (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))) m m' ->
  fix_comp Γ m m'.
Proof.
  intros o. split; [exact (OnOne2_length o)|]. intros k d d' E E'.
  destruct (OnOne2_nth o k d E) as (d2 & E2 & [<-|[r e]]); rewrite E2 in E'; injection E' as <-.
  - split; [reflexivity|]. split; exact (rs_refl _).
  - injection e as e1 e2 e3 e4. split; [rewrite e1, e2, e4; reflexivity|].
    split; [exact (rs_step _ _ _ r (rs_refl _))|]. rewrite e3. exact (rs_refl _).
Qed.

Lemma fix_comp_body {Γ m m'} : OnOne2 (fun d d' => red1a Σ (Γ ,,, fix_context m) d.(dbody) d'.(dbody) ×
    (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))) m m' ->
  fix_comp Γ m m'.
Proof.
  intros o. split; [exact (OnOne2_length o)|]. intros k d d' E E'.
  destruct (OnOne2_nth o k d E) as (d2 & E2 & [<-|[r e]]); rewrite E2 in E'; injection E' as <-.
  - split; [reflexivity|]. split; exact (rs_refl _).
  - injection e as e1 e2 e3 e4. split; [rewrite e1, e2, e4; reflexivity|].
    split; [rewrite e3; exact (rs_refl _)|]. exact (rs_step _ _ _ r (rs_refl _)).
Qed.

Lemma reds_fix_inv Γ m i t : reds_a Σ Γ (tFix m i) t -> ∑ m', (t = tFix m' i) × fix_comp Γ m m'.
Proof.
  intros rs. remember (tFix m i) as x eqn:Ex. induction rs as [x|x y z r rs IH] in m, Ex |- *.
  - subst. exists m. split; [reflexivity|exact (fix_comp_refl _ _)].
  - subst x. revert IH. remember (tFix m i) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    + destruct (mkApps_fix_inj (l' := []) Ex0) as (-> & -> & ->). cbn in e0. destruct narg; discriminate.
    + injection Ex0 as -> ->. destruct (IH mfix' eq_refl) as (m2 & -> & c).
      exists m2. split; [reflexivity|]. exact (fix_comp_trans (fix_comp_ty o) c).
    + injection Ex0 as -> ->. destruct (IH mfix' eq_refl) as (m2 & -> & c).
      exists m2. split; [reflexivity|]. exact (fix_comp_trans (fix_comp_body o) c).
Qed.

Lemma reds_cofix_inv Γ m i t : reds_a Σ Γ (tCoFix m i) t -> ∑ m', (t = tCoFix m' i) × fix_comp Γ m m'.
Proof.
  intros rs. remember (tCoFix m i) as x eqn:Ex. induction rs as [x|x y z r rs IH] in m, Ex |- *.
  - subst. exists m. split; [reflexivity|exact (fix_comp_refl _ _)].
  - subst x. revert IH. remember (tCoFix m i) as x0 eqn:Ex0. revert Ex0.
    destruct r; intros Ex0 IH; try discriminate; try mkneq.
    + injection Ex0 as -> ->. destruct (IH mfix' eq_refl) as (m2 & -> & c).
      exists m2. split; [reflexivity|]. exact (fix_comp_trans (fix_comp_ty o) c).
    + injection Ex0 as -> ->. destruct (IH mfix' eq_refl) as (m2 & -> & c).
      exists m2. split; [reflexivity|]. exact (fix_comp_trans (fix_comp_body o) c).
Qed.

End Comp.

(** *** Application spines *)

Section Apps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (dinj : VGDeclInj.decl_inj Σ).

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma whne_fix_nf Γ m i args : EngineSpec.whne_s Σ Γ (mkApps (tFix m i) args) -> fix_nf m i args.
Proof.
  intros H. remember (mkApps (tFix m i) args) as x eqn:Ex. revert Ex.
  destruct H; intros Ex; try mkneq.
  - symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & _ & -> & _).
    unfold isFixApp in e. rewrite head_mkApps in e. discriminate.
  - destruct (mkApps_fix_inj (l := []) Ex) as (_ & _ & <-). intros n0 ? ? _ N. destruct n0; discriminate.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). intros narg' fn' arg U N _. rewrite e in U.
    injection U as <- _. rewrite nth_error_map, N in e0. discriminate.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). intros narg' fn' arg U N _. rewrite e in U.
    injection U as <- _. rewrite nth_error_map, N in e0. injection e0 as <-. exact (isConstruct_whne _ _ _ H).
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). intros narg' fn' arg U N R. rewrite e in U.
    injection U as <- _. rewrite e0 in N. injection N as <-. exfalso. congruence.
Qed.

(** A step of a neutral application is a congruence step. *)
Lemma app_step_whne Γ na sA sB A B f a u : EngineSpec.whne_s Σ Γ (tApp na sA sB A B f a) ->
  red1a Σ Γ (tApp na sA sB A B f a) u ->
  (∑ f', (u = tApp na sA sB A B f' a) × red1a Σ Γ f f') + (∑ a', (u = tApp na sA sB A B f a') × red1a Σ Γ a a').
Proof.
  intros H r. remember (tApp na sA sB A B f a) as x eqn:Ex. revert Ex H. destruct r; intros Ex H; try discriminate.
  - injection Ex as -> -> -> -> -> <- ->. exfalso. pose proof (whne_hkind _ _ _ H) as E.
    rewrite hkind_app in E. unfold hkind in E. cbn in E. lia.
  - exfalso. subst. pose proof (whne_fix_nf _ _ _ _ H) as Hnf.
    unfold is_constructor in e0. rewrite nth_error_map, e1 in e0. cbn [option_map] in e0.
    pose proof (Hnf narg fn arg e e1 e2). congruence.
  - injection Ex as -> -> -> -> -> -> ->. left. exists f'. split; [reflexivity|exact r].
  - injection Ex as -> -> -> -> -> -> ->. right. exists a'. split; [reflexivity|exact r].
Qed.

Lemma reds_app_frozen Γ na sA sB A B f a t : frozen (Σ := Σ) Γ (tApp na sA sB A B f a) ->
  reds_a Σ Γ (tApp na sA sB A B f a) t ->
  ∑ f' a', (t = tApp na sA sB A B f' a') × reds_a Σ Γ f f' × reds_a Σ Γ a a'.
Proof.
  intros Hz rs. remember (tApp na sA sB A B f a) as x eqn:Ex. induction rs as [x|x y z r rs IH] in f, a, Ex, Hz |- *.
  - subst. exists f, a. split; [reflexivity|split; exact (rs_refl _)].
  - subst x. pose proof (frozen_red1a dinj Hz r) as Hz'.
    destruct (app_step_whne _ _ _ _ _ _ _ _ _ (fst Hz) r) as [(f1 & -> & r1)|(a1 & -> & r1)].
    + destruct (IH f1 a eq_refl Hz') as (f2 & a2 & -> & rf & ra). exists f2, a2.
      split; [reflexivity|]. split; [exact (rs_step _ _ _ r1 rf)|exact ra].
    + destruct (IH f a1 eq_refl Hz') as (f2 & a2 & -> & rf & ra). exists f2, a2.
      split; [reflexivity|]. split; [exact rf|exact (rs_step _ _ _ r1 ra)].
Qed.

(** Rigid heads (no head rule, whatever their arguments): applications of
    sorts, products, inductives, constructors and cofixpoints. *)
Inductive rigid : term -> Type :=
| rg_sort s : rigid (tSort s)
| rg_prod na sA sB A B : rigid (tProd na sA sB A B)
| rg_ind i u args : rigid (tInd i u args)
| rg_construct i k u args : rigid (tConstruct i k u args)
| rg_cofix m i : rigid (tCoFix m i)
| rg_app na sA sB A B f a : rigid f -> rigid (tApp na sA sB A B f a).

Lemma rigid_hkind f : rigid f -> hkind f = 5.
Proof. induction 1; try reflexivity. rewrite hkind_app. exact IHX. Qed.

Lemma app_step_rigid Γ na sA sB A B f a u : rigid f ->
  red1a Σ Γ (tApp na sA sB A B f a) u ->
  (∑ f', (u = tApp na sA sB A B f' a) × red1a Σ Γ f f') + (∑ a', (u = tApp na sA sB A B f a') × red1a Σ Γ a a').
Proof.
  intros H r. remember (tApp na sA sB A B f a) as x eqn:Ex. revert Ex H. destruct r; intros Ex H; try discriminate.
  - injection Ex as -> -> -> -> -> <- ->. exfalso. inversion H.
  - exfalso. symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ (eq_sym Ex)) as (args' & y & _ & -> & _).
    pose proof (rigid_hkind _ H) as E. rewrite hkind_fix in E. discriminate.
  - injection Ex as -> -> -> -> -> -> ->. left. exists f'. split; [reflexivity|exact r].
  - injection Ex as -> -> -> -> -> -> ->. right. exists a'. split; [reflexivity|exact r].
Qed.

Lemma rigid_red1a Γ f f' : rigid f -> red1a Σ Γ f f' -> rigid f'.
Proof.
  intros H. induction H in f' |- *; intros r.
  - remember (tSort s) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; mkneq.
  - remember (tProd na sA sB A B) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq;
      apply rg_prod.
  - remember (tInd i u args) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq; apply rg_ind.
  - remember (tConstruct i k u args) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq;
      apply rg_construct.
  - remember (tCoFix m i) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq;
      apply rg_cofix.
  - destruct (app_step_rigid _ _ _ _ _ _ _ _ _ H r) as [(f1 & -> & r1)|(a1 & -> & _)].
    + exact (rg_app _ _ _ _ _ _ _ (IHrigid _ r1)).
    + exact (rg_app _ _ _ _ _ _ _ H).
Qed.

Lemma reds_app_rigid Γ na sA sB A B f a t : rigid f -> reds_a Σ Γ (tApp na sA sB A B f a) t ->
  ∑ f' a', (t = tApp na sA sB A B f' a') × reds_a Σ Γ f f' × reds_a Σ Γ a a'.
Proof.
  intros Hz rs. remember (tApp na sA sB A B f a) as x eqn:Ex. induction rs as [x|x y z r rs IH] in f, a, Ex, Hz |- *.
  - subst. exists f, a. split; [reflexivity|split; exact (rs_refl _)].
  - subst x. destruct (app_step_rigid _ _ _ _ _ _ _ _ _ Hz r) as [(f1 & -> & r1)|(a1 & -> & r1)].
    + destruct (IH f1 a (rigid_red1a _ _ _ Hz r1) eq_refl) as (f2 & a2 & -> & rf & ra). exists f2, a2.
      split; [reflexivity|]. split; [exact (rs_step _ _ _ r1 rf)|exact ra].
    + destruct (IH f a1 Hz eq_refl) as (f2 & a2 & -> & rf & ra). exists f2, a2.
      split; [reflexivity|]. split; [exact rf|exact (rs_step _ _ _ r1 ra)].
Qed.

(** *** Projections *)

Lemma proj_step_frozen Γ p u pars s c y : frozen (Σ := Σ) Γ (tProj p u pars s c) ->
  red1a Σ Γ (tProj p u pars s c) y -> ∑ c', (y = tProj p u pars s c') × red1a Σ Γ c c'.
Proof.
  intros [H Hco] r.
  assert (Hc : EngineSpec.whne_s Σ Γ c).
  { remember (tProj p u pars s c) as x eqn:Ex. revert Ex Hco. destruct H; intros Ex Hco; try discriminate; try mkneq.
    - injection Ex as -> -> -> -> ->. exact H.
    - injection Ex as -> -> -> -> <-. exfalso. exact (Hco (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)). }
  remember (tProj p u pars s c) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq.
  - injection Ex as -> -> -> -> <-. exfalso. exact (whne_not_cofix _ _ _ _ _ Hc).
  - injection Ex as -> -> -> -> <-. exfalso. exact (whne_not_construct _ _ _ _ _ _ Hc).
  - injection Ex as -> -> -> -> ->. exists c'. split; [reflexivity|exact r].
Qed.

Lemma reds_proj_frozen Γ p u pars s c t : frozen (Σ := Σ) Γ (tProj p u pars s c) ->
  reds_a Σ Γ (tProj p u pars s c) t -> ∑ c', (t = tProj p u pars s c') × reds_a Σ Γ c c'.
Proof.
  intros Hz rs. remember (tProj p u pars s c) as x eqn:Ex. induction rs as [x|x y z r rs IH] in c, Ex, Hz |- *.
  - subst. exists c. split; [reflexivity|exact (rs_refl _)].
  - subst x. pose proof (frozen_red1a dinj Hz r) as Hz'.
    destruct (proj_step_frozen _ _ _ _ _ _ _ Hz r) as (c1 & -> & r1).
    destruct (IH c1 eq_refl Hz') as (c2 & -> & rc). exists c2. split; [reflexivity|exact (rs_step _ _ _ r1 rc)].
Qed.

End Apps.

(** *** Cases *)

Section Cases.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (dinj : VGDeclInj.decl_inj Σ).

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma nth_error_map2 {A B C} (f : A -> B -> C) : forall l l' i,
  nth_error (map2 f l l') i = match nth_error l i, nth_error l' i with Some a, Some b => Some (f a b) | _, _ => None end.
Proof.
  induction l as [|a l IH]; intros l2 i; destruct l2 as [|b l2], i as [|i]; cbn; try reflexivity.
  - destruct (nth_error l i); reflexivity.
  - apply IH.
Qed.

Lemma assumptions_nth Δ : ValueOrigin.assumptions Δ <-> forall i d, nth_error Δ i = Some d -> decl_body d = None.
Proof.
  unfold ValueOrigin.assumptions. rewrite Forall_forall. split.
  - intros H i d E. exact (H d (nth_error_In _ _ E)).
  - intros H d Hd. destruct (In_nth_error _ _ Hd) as [i E]. exact (H i d E).
Qed.

(** The let pattern of an instantiated case context does not depend on
    the parameters. *)
Lemma inst_ctx_assumptions names l l' u X :
  ValueOrigin.assumptions (map2 set_binder_name names (inst_case_context l u X)) ->
  ValueOrigin.assumptions (map2 set_binder_name names (inst_case_context l' u X)).
Proof.
  rewrite !assumptions_nth. intros H i d E. rewrite nth_error_map2 in E.
  unfold inst_case_context in E. rewrite PCUICSubslet.nth_error_subst_context in E.
  unfold subst_instance, subst_instance_context, map_context_su in E. rewrite nth_error_map in E.
  destruct (nth_error names i) as [n|] eqn:En; [|discriminate].
  destruct (nth_error X i) as [d0|] eqn:Ed0; [|discriminate]. cbn in E. injection E as <-.
  specialize (H i). rewrite nth_error_map2 in H. unfold inst_case_context in H. rewrite PCUICSubslet.nth_error_subst_context in H.
  unfold subst_instance, subst_instance_context, map_context_su in H. rewrite nth_error_map, En, Ed0 in H. cbn in H.
  specialize (H _ eq_refl). cbn in H |- *. destruct d0 as [na [b|] ty s]; cbn in H |- *; [discriminate|reflexivity].
Qed.

Lemma inst_ctx_length names l l' u X :
  #|map2 set_binder_name names (inst_case_context l u X)| = #|map2 set_binder_name names (inst_case_context l' u X)|.
Proof.
  assert (H : forall (f : aname -> context_decl -> context_decl) (a : list aname) (b : list context_decl),
    #|map2 f a b| = Nat.min #|a| #|b|).
  { intros f a. induction a as [|x a IH]; intros [|y b]; cbn; try reflexivity. rewrite IH. reflexivity. }
  rewrite !H, !inst_case_context_length. reflexivity.
Qed.

Lemma pctx_bodies Γ ind mdecl idecl p p' : p'.(puinst) = p.(puinst) -> p'.(pcontext) = p.(pcontext) ->
  ValueOrigin.assumptions (case_predicate_context ind mdecl idecl p) ->
  ValueOrigin.assumptions (case_predicate_context ind mdecl idecl p') ×
  same_bodies (Γ ,,, case_predicate_context ind mdecl idecl p') (Γ ,,, case_predicate_context ind mdecl idecl p).
Proof.
  intros eu ec H. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen in *.
  rewrite eu, ec. assert (H' := inst_ctx_assumptions _ _ p'.(pparams) _ _ H).
  split; [exact H'|]. apply same_bodies_app_r; [|apply inst_ctx_length].
  apply same_bodies_assumptions; [exact H'|exact H|apply inst_ctx_length].
Qed.

Lemma bctx_bodies Γ ind mdecl p p' bctx cdecl : p'.(puinst) = p.(puinst) ->
  ValueOrigin.assumptions (case_branch_context ind mdecl p bctx cdecl) ->
  ValueOrigin.assumptions (case_branch_context ind mdecl p' bctx cdecl) ×
  same_bodies (Γ ,,, case_branch_context ind mdecl p' bctx cdecl) (Γ ,,, case_branch_context ind mdecl p bctx cdecl).
Proof.
  intros eu H. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen in *.
  rewrite eu. assert (H' := inst_ctx_assumptions _ _ p'.(pparams) _ _ H).
  split; [exact H'|]. apply same_bodies_app_r; [|apply inst_ctx_length].
  apply same_bodies_assumptions; [exact H'|exact H|apply inst_ctx_length].
Qed.

Definition case_comp (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (p' : predicate term) (brs' : list (branch term)) : Type :=
  All2 (reds_a Σ Γ) p.(pparams) p'.(pparams) ×
  All2 (reds_a Σ Γ) p.(pindices) p'.(pindices) ×
  ((p'.(psort), p'.(puinst), p'.(pcontext)) = (p.(psort), p.(puinst), p.(pcontext))) ×
  (forall mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     ValueOrigin.assumptions (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
     reds_a Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) p'.(preturn)) ×
  (#|brs'| = #|brs|) ×
  (forall i br br', nth_error brs i = Some br -> nth_error brs' i = Some br' ->
     (br'.(bcontext) = br.(bcontext)) ×
     (forall mdecl idecl cdecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        nth_error idecl.(ind_ctors) i = Some cdecl ->
        ValueOrigin.assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) ->
        reds_a Σ (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
          br.(bbody) br'.(bbody))).

Lemma case_comp_refl Γ ci p brs : case_comp Γ ci p brs p brs.
Proof.
  split; [exact (All2_reds_refl _ _)|]. split; [exact (All2_reds_refl _ _)|]. split; [reflexivity|].
  split; [intros; exact (rs_refl _)|]. split; [reflexivity|].
  intros i br br' E E'. rewrite E in E'. injection E' as <-. split; [reflexivity|]. intros; exact (rs_refl _).
Qed.

Lemma case_comp_trans {Γ ci p1 brs1 p2 brs2 p3 brs3} :
  case_comp Γ ci p1 brs1 p2 brs2 -> case_comp Γ ci p2 brs2 p3 brs3 -> case_comp Γ ci p1 brs1 p3 brs3.
Proof.
  intros (a1 & b1 & e1 & r1 & l1 & h1) (a2 & b2 & e2 & r2 & l2 & h2).
  injection e1 as es1 eu1 ec1. injection e2 as es2 eu2 ec2.
  split; [exact (All2_reds_trans a1 a2)|]. split; [exact (All2_reds_trans b1 b2)|].
  split; [rewrite es2, eu2, ec2, es1, eu1, ec1; reflexivity|].
  split.
  - intros mdecl idecl D A. destruct (pctx_bodies Γ _ mdecl idecl p1 p2 eu1 ec1 A) as [A2 S2].
    exact (reds_trans _ (r1 _ _ D A) (reds_bodies _ S2 (r2 _ _ D A2))).
  - split; [lia|]. intros i br br'' E E''.
    assert (Hi : i < #|brs2|) by (apply nth_error_Some_length in E; lia).
    destruct (nth_error brs2 i) as [br'|] eqn:E'; [|apply nth_error_None in E'; lia].
    destruct (h1 i br br' E E') as [c1 k1]. destruct (h2 i br' br'' E' E'') as [c2 k2].
    split; [congruence|]. intros mdecl idecl cdecl D C A.
    destruct (bctx_bodies Γ _ mdecl p1 p2 (forget_types br.(bcontext)) cdecl eu1 A) as [A2 S2].
    rewrite c1 in k2.
    exact (reds_trans _ (k1 _ _ _ D C A) (reds_bodies _ S2 (k2 _ _ _ D C A2))).
Qed.

Lemma nth_error_replace {X} (l : list X) i x j : i < #|l| ->
  nth_error (firstn i l ++ x :: skipn (S i) l) j = if Nat.eqb j i then Some x else nth_error l j.
Proof.
  intros Hi. destruct (Nat.eqb_spec j i) as [->|Hne].
  - rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (i - Nat.min i #|l|) with 0 by lia. reflexivity.
  - destruct (Nat.ltb_spec j i) as [Hj|Hj].
    + rewrite nth_error_app1 by (rewrite length_firstn; lia).
      rewrite <- (firstn_skipn i l) at 2. rewrite nth_error_app1 by (rewrite length_firstn; lia). reflexivity.
    + rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (j - Nat.min i #|l|) with (S (j - S i)) by lia. cbn.
      rewrite <- (firstn_skipn (S i) l) at 2. rewrite nth_error_app2 by (rewrite length_firstn; lia).
      rewrite length_firstn. f_equal. lia.
Qed.

Lemma decl_ind_eq {ind mdecl idecl mdecl' idecl'} :
  declared_inductive Σ ind mdecl idecl -> declared_inductive Σ ind mdecl' idecl' -> mdecl = mdecl' /\ idecl = idecl'.
Proof.
  intros D1 D2. destruct (VGDeclInj.di_ind _ dinj _ _ _ _ _ D1 D2) as [-> ->]. split; reflexivity.
Qed.

Lemma case_step_frozen Γ ci p c brs y : frozen (Σ := Σ) Γ (tCase ci p c brs) ->
  red1a Σ Γ (tCase ci p c brs) y ->
  ∑ p' c' brs', (y = tCase ci p' c' brs') × case_comp Γ ci p brs p' brs' × reds_a Σ Γ c c'.
Proof.
  intros [H Hco] r.
  assert (Hc : (∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl × (idecl.(ind_relevance) = Irrelevant)) +
               EngineSpec.whne_s Σ Γ c).
  { remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate; try mkneq.
    - injection Ex as -> -> -> ->. right. exact H.
    - injection Ex as -> -> -> ->. left. exists mdecl, idecl. split; assumption. }
  remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct r; intros Ex; try discriminate; try mkneq;
    injection Ex; intros; subst.
  - exfalso. destruct Hc as [(m' & i' & D & R)|Hc].
    + destruct (decl_ind_eq d D) as [_ ->]. congruence.
    + exact (whne_not_construct _ _ _ _ _ _ Hc).
  - eexists _, c, brs. split; [reflexivity|]. split; [|exact (rs_refl _)].
    split; [exact (OnOne2_All2_reds o)|]. split; [exact (All2_reds_refl _ _)|]. split; [reflexivity|].
    split; [intros; exact (rs_refl _)|]. split; [reflexivity|].
    intros i br br' E E'. rewrite E in E'. injection E' as <-. split; [reflexivity|]. intros; exact (rs_refl _).
  - eexists _, c, brs. split; [reflexivity|]. split; [|exact (rs_refl _)].
    split; [exact (All2_reds_refl _ _)|]. split; [exact (OnOne2_All2_reds o)|]. split; [reflexivity|].
    split; [intros; exact (rs_refl _)|]. split; [reflexivity|].
    intros i br br' E E'. rewrite E in E'. injection E' as <-. split; [reflexivity|]. intros; exact (rs_refl _).
  - eexists _, c, brs. split; [reflexivity|]. split; [|exact (rs_refl _)].
    split; [exact (All2_reds_refl _ _)|]. split; [exact (All2_reds_refl _ _)|]. split; [reflexivity|].
    split; [|split; [reflexivity|]].
    + intros mdecl' idecl' D _. destruct (decl_ind_eq d D) as [<- <-]. exact (rs_step _ _ _ r (rs_refl _)).
    + intros i br br' E E'. rewrite E in E'. injection E' as <-. split; [reflexivity|]. intros; exact (rs_refl _).
  - exists p, c', brs. split; [reflexivity|]. split; [exact (case_comp_refl _ _ _ _)|exact (rs_step _ _ _ r (rs_refl _))].
  - assert (Hi : i < #|brs|) by (apply nth_error_Some_length in e; exact e).
    eexists p, c, _. split; [reflexivity|]. split; [|exact (rs_refl _)].
    split; [exact (All2_reds_refl _ _)|]. split; [exact (All2_reds_refl _ _)|]. split; [reflexivity|].
    split; [intros; exact (rs_refl _)|]. split.
    + rewrite length_app, length_firstn. cbn [List.length]. rewrite length_skipn. lia.
    + intros j br0 br0' E E'. rewrite (nth_error_replace _ _ _ _ Hi) in E'.
      destruct (Nat.eqb_spec j i) as [->|Hne].
      * injection E' as <-. rewrite e in E. injection E as <-. split; [reflexivity|].
        intros mdecl' idecl' cdecl' D C _. destruct (decl_ind_eq d D) as [<- <-]. rewrite e0 in C. injection C as <-.
        exact (rs_step _ _ _ r (rs_refl _)).
      * rewrite E in E'. injection E' as <-. split; [reflexivity|]. intros; exact (rs_refl _).
Qed.

Lemma reds_case_frozen Γ ci p c brs t : frozen (Σ := Σ) Γ (tCase ci p c brs) ->
  reds_a Σ Γ (tCase ci p c brs) t ->
  ∑ p' c' brs', (t = tCase ci p' c' brs') × case_comp Γ ci p brs p' brs' × reds_a Σ Γ c c'.
Proof.
  intros Hz rs. remember (tCase ci p c brs) as x eqn:Ex. induction rs as [x|x y z r rs IH] in p, c, brs, Ex, Hz |- *.
  - subst. exists p, c, brs. split; [reflexivity|]. split; [exact (case_comp_refl _ _ _ _)|exact (rs_refl _)].
  - subst x. pose proof (frozen_red1a dinj Hz r) as Hz'.
    destruct (case_step_frozen _ _ _ _ _ _ Hz r) as (p1 & c1 & brs1 & -> & cc1 & rc1).
    destruct (IH p1 c1 brs1 eq_refl Hz') as (p2 & c2 & brs2 & -> & cc2 & rc2).
    exists p2, c2, brs2. split; [reflexivity|]. split; [exact (case_comp_trans cc1 cc2)|exact (reds_trans _ rc1 rc2)].
Qed.

End Cases.

(** ** 5. Frozen subterms and frozen spines *)

Section Sub.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (dinj : VGDeclInj.decl_inj Σ).

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma frozen_app_head Γ na sA sB A B f a : frozen (Σ := Σ) Γ (tApp na sA sB A B f a) -> frozen (Σ := Σ) Γ f.
Proof.
  intros [H Hco]. split; [|intros h; exact (Hco (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ h))].
  remember (tApp na sA sB A B f a) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate.
  - injection Ex as _ _ _ _ _ <- _. exact H.
  - destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & -> & -> & _).
    apply (ValueWhnf.whne_fix_prefix _ _ _ _ y _ _ e). left; left; exact e0.
  - destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & -> & -> & _).
    apply (ValueWhnf.whne_fix_prefix _ _ _ _ y _ _ e). left; right; exists a0; split; assumption.
  - destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & -> & -> & _).
    apply (ValueWhnf.whne_fix_prefix _ _ _ _ y _ _ e). right; exists a0; split; assumption.
Qed.

Lemma frozen_proj_inner Γ p u pars s c : frozen (Σ := Σ) Γ (tProj p u pars s c) -> frozen (Σ := Σ) Γ c.
Proof.
  intros [H Hco]. split; [|intros h; exact (Hco (ValueWhnf.vch_proj _ _ _ _ _ _ _ h))].
  remember (tProj p u pars s c) as x eqn:Ex. revert Ex Hco. destruct H; intros Ex Hco; try discriminate; try mkneq.
  - injection Ex as -> -> -> -> ->. exact H.
  - injection Ex as -> -> -> -> <-. exfalso. exact (Hco (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)).
Qed.

Lemma frozen_case_inner Γ ci p c brs mdecl idecl : frozen (Σ := Σ) Γ (tCase ci p c brs) ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant -> frozen (Σ := Σ) Γ c.
Proof.
  intros [H Hco] D R. split; [|intros h; exact (Hco (ValueWhnf.vch_case _ _ _ _ _ _ _ _ D R h))].
  remember (tCase ci p c brs) as x eqn:Ex. revert Ex. destruct H; intros Ex; try discriminate; try mkneq.
  - injection Ex as -> -> -> ->. exact H.
  - injection Ex as -> -> -> ->. exfalso. destruct (VGDeclInj.di_ind _ dinj _ _ _ _ _ d D) as [_ ->]. congruence.
Qed.

(** The recursive argument of a frozen fixpoint application, when relevant. *)
Lemma frozen_fix_arg Γ m i args narg fn arg : frozen (Σ := Σ) Γ (mkApps (tFix m i) args) ->
  unfold_fix m i = Some (narg, fn) -> nth_error args narg = Some arg -> isSortRel arg.(aa_sdom) Relevant ->
  frozen (Σ := Σ) Γ arg.(aa_arg).
Proof.
  intros [H Hco] U N R. split; [|intros h; exact (Hco (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ U N R h))].
  remember (mkApps (tFix m i) args) as x eqn:Ex. revert Ex. destruct H; intros Ex; try mkneq.
  - symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & y & _ & -> & _).
    unfold isFixApp in e. rewrite head_mkApps in e. discriminate.
  - destruct (mkApps_fix_inj (l := []) Ex) as (-> & -> & <-). destruct narg; discriminate.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). rewrite e in U. injection U as <- _.
    rewrite nth_error_map, N in e0. discriminate.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). rewrite e in U. injection U as <- _.
    rewrite nth_error_map, N in e0. injection e0 as <-. assumption.
  - destruct (mkApps_fix_inj Ex) as (-> & -> & ->). rewrite e in U. injection U as <- _.
    rewrite e0 in N. injection N as <-. exfalso. congruence.
Qed.

(** Componentwise arguments: same annotations, the arguments reduced. *)
Definition args_reds (Γ : context) (l l' : list app_annot) : Type :=
  All2 (fun a a' => (a' = with_arg a a'.(aa_arg)) × reds_a Σ Γ a.(aa_arg) a'.(aa_arg)) l l'.

(** A frozen application spine reduces componentwise, its head frozen. *)
Lemma reds_mkApps_frozen Γ h : isApp h = false -> forall l s, frozen (Σ := Σ) Γ (mkApps h l) ->
  reds_a Σ Γ (mkApps h l) s ->
  ∑ h' l', (s = mkApps h' l') × reds_a Σ Γ h h' × args_reds Γ l l' × frozen (Σ := Σ) Γ h.
Proof.
  intros Hh l. induction l as [|x l IH] using rev_ind; intros s Hz rs.
  - exists s, []. split; [reflexivity|]. split; [exact rs|]. split; [constructor|exact Hz].
  - rewrite mkApps_app in Hz, rs. cbn in Hz, rs.
    destruct (reds_app_frozen dinj _ _ _ _ _ _ _ _ _ Hz rs) as (f' & a' & -> & rf & ra).
    destruct (IH f' (frozen_app_head _ _ _ _ _ _ _ _ Hz) rf) as (h' & l' & -> & rh & rl & Hzh).
    exists h', (l' ++ [with_arg x a']). split; [rewrite mkApps_app; reflexivity|]. split; [exact rh|].
    split; [|exact Hzh]. apply All2_app; [exact rl|]. constructor; [|constructor].
    split; [reflexivity|exact ra].
Qed.

Lemma reds_mkApps_rigid Γ h : rigid h -> forall l s, reds_a Σ Γ (mkApps h l) s ->
  ∑ h' l', (s = mkApps h' l') × reds_a Σ Γ h h' × args_reds Γ l l'.
Proof.
  intros Hh l. induction l as [|x l IH] using rev_ind; intros s rs.
  - exists s, []. split; [reflexivity|]. split; [exact rs|constructor].
  - rewrite mkApps_app in rs. cbn in rs.
    assert (Hr : rigid (mkApps h l)).
    { clear - gcc Hh. induction l as [|y l IH] using rev_ind; [exact Hh|]. rewrite mkApps_app. constructor. exact IH. }
    destruct (reds_app_rigid _ _ _ _ _ _ _ _ _ Hr rs) as (f' & a' & -> & rf & ra).
    destruct (IH f' rf) as (h' & l' & -> & rh & rl).
    exists h', (l' ++ [with_arg x a']). split; [rewrite mkApps_app; reflexivity|]. split; [exact rh|].
    apply All2_app; [exact rl|]. constructor; [|constructor]. split; [reflexivity|exact ra].
Qed.

End Sub.

(** ** Agreement with [Red1aSpine] at a well-formed [Σ]

    [frozen] is the same predicate in both files; the [wf Σ] results of
    [Red1aSpine] follow from the ones here by [decl_inj_wf]. *)

Section WfAgree.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma frozen_agree Γ t : frozen (Σ := Σ) Γ t = Red1aSpine.frozen (Σ := Σ) Γ t.
Proof. reflexivity. Qed.

Corollary frozen_step_wf Γ t : EngineSpec.whne_s Σ Γ t -> forall u, (ValueWhnf.vcofix_head Σ Γ t -> False) ->
  red1a Σ Γ t u -> Red1aSpine.frozen (Σ := Σ) Γ u × (hkind u = hkind t).
Proof. exact (frozen_step (VGDeclInj.decl_inj_wf wfΣ) Γ t). Qed.

Corollary reds_mkApps_frozen_wf Γ h : isApp h = false -> forall l s, Red1aSpine.frozen (Σ := Σ) Γ (mkApps h l) ->
  reds_a Σ Γ (mkApps h l) s ->
  ∑ h' l', (s = mkApps h' l') × reds_a Σ Γ h h' × Red1aSpine.args_reds (Σ := Σ) Γ l l'
    × Red1aSpine.frozen (Σ := Σ) Γ h.
Proof. exact (reds_mkApps_frozen (VGDeclInj.decl_inj_wf wfΣ) Γ h). Qed.

Corollary reds_case_frozen_wf Γ ci p c brs t : Red1aSpine.frozen (Σ := Σ) Γ (tCase ci p c brs) ->
  reds_a Σ Γ (tCase ci p c brs) t ->
  ∑ p' c' brs', (t = tCase ci p' c' brs') × Red1aSpine.case_comp (Σ := Σ) Γ ci p brs p' brs'
    × reds_a Σ Γ c c'.
Proof. exact (reds_case_frozen (VGDeclInj.decl_inj_wf wfΣ) Γ ci p c brs t). Qed.

End WfAgree.
