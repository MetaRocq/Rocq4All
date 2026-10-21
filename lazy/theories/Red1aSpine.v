(* Distributed under the terms of the MIT license. *)
(** * Red1aSpine.v — [red1a] on a frozen weak-head spine (WP-V3, [view_holds] (a))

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
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped ValueRep.
From MetaRocq.Lazy Require ValueWhnf ValueOrigin.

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
Context {cf : checker_flags} (Σ : global_env_ext).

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
Context {cf : checker_flags} (Σ : global_env_ext).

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
