(* Distributed under the terms of the MIT license. *)
(** * Red1aOrd.v — the SN order on typed PCUIC terms in context (WP-U7f3c, phase 1)

    il2's halting order [ILLazyOrd.olt] ("a reduct or an immediate
    subterm", transitively) transcribed to PCUIC witnesses (plan §2.6 and
    its addendum: the carrier of the driver's measure is the witness [r]
    of [VGReduct.rwit], an annotated PCUIC term typed in the call's
    context).  A PCUIC subterm lives in a context: the binder positions
    extend it with exactly the context [red1a]'s congruence rule uses
    there, so an element of the order is a pair [(Γ, t)].

    [isub] lists exactly [red1a]'s congruence positions ([EngineSpec.v],
    "Congruences, erased positions only"), so a step of a subterm is a
    step of the whole ([isub_red]); with the size of the subterm smaller,
    [sn_ostep_sub] is [ILLazyOrd.sn_ostep_sub]'s argument verbatim, and
    [Acc_sub_red] is its consequence from [EngineSpec.SN]. *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICSize PCUICOnOne.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require EngineSpec.

Set Default Goal Selector "!".

(** ** 0. Replacing one element of a list *)

Fixpoint lset {A} (l : list A) (i : nat) (x : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: l, 0 => x :: l
  | y :: l, S i => y :: lset l i x
  end.

Lemma lset_OnOne2 {A} (P : A -> A -> Type) : forall l i a a',
  nth_error l i = Some a -> P a a' -> OnOne2 P l (lset l i a').
Proof.
  induction l as [|y l IH]; intros [|i] a a' H R; cbn in *; try discriminate.
  - injection H as ->. constructor. exact R.
  - constructor. exact (IH i a a' H R).
Qed.

Lemma lset_nth {A} : forall (l : list A) i a a', nth_error l i = Some a -> nth_error (lset l i a') i = Some a'.
Proof. induction l as [|y l IH]; intros [|i] a a' H; cbn in *; try discriminate; eauto. Qed.

Lemma lset_firstn {A} : forall (l : list A) i a a', nth_error l i = Some a ->
  firstn i l ++ a' :: skipn (S i) l = lset l i a'.
Proof.
  induction l as [|y l IH]; intros [|i] a a' H; cbn in *; try discriminate; [reflexivity|].
  f_equal. exact (IH i a a' H).
Qed.

(** ** 1. Immediate subterms at [red1a]'s congruence positions, in context *)

Section Ord.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext).

Abbreviation red1a := (EngineSpec.red1a Σ).

(** A term in its context. *)
Definition cterm : Type := context * term.

Inductive isub : cterm -> cterm -> Prop :=
| is_prod_l Γ na sA sB A B : isub (Γ, A) (Γ, tProd na sA sB A B)
| is_prod_r Γ na sA sB A B : isub (Γ ,, vass na sA A, B) (Γ, tProd na sA sB A B)
| is_lam_l Γ na sA sB A B t : isub (Γ, A) (Γ, tLambda na sA sB A B t)
| is_lam_r Γ na sA sB A B t : isub (Γ ,, vass na sA A, t) (Γ, tLambda na sA sB A B t)
| is_let_d Γ na sA a A t B : isub (Γ, a) (Γ, tLetIn na sA a A t B)
| is_let_ty Γ na sA a A t B : isub (Γ, A) (Γ, tLetIn na sA a A t B)
| is_let_b Γ na sA a A t B : isub (Γ ,, vdef na sA a A, t) (Γ, tLetIn na sA a A t B)
| is_app_l Γ na sA sB A B f a : isub (Γ, f) (Γ, tApp na sA sB A B f a)
| is_app_r Γ na sA sB A B f a : isub (Γ, a) (Γ, tApp na sA sB A B f a)
| is_ind_arg Γ ind u args i a : nth_error args i = Some a -> isub (Γ, a) (Γ, tInd ind u args)
| is_construct_arg Γ ind k u args i a : nth_error args i = Some a -> isub (Γ, a) (Γ, tConstruct ind k u args)
| is_case_par Γ ci p c brs i a : nth_error p.(pparams) i = Some a -> isub (Γ, a) (Γ, tCase ci p c brs)
| is_case_ind Γ ci p c brs i a : nth_error p.(pindices) i = Some a -> isub (Γ, a) (Γ, tCase ci p c brs)
| is_case_ret Γ ci mdecl idecl p c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    isub (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p, p.(preturn)) (Γ, tCase ci p c brs)
| is_case_scr Γ ci p c brs : isub (Γ, c) (Γ, tCase ci p c brs)
| is_case_br Γ ci mdecl idecl p c brs i br cdecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl ->
    isub (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl, br.(bbody))
         (Γ, tCase ci p c brs)
| is_proj_c Γ p u pars s c : isub (Γ, c) (Γ, tProj p u pars s c)
| is_fix_ty Γ mfix idx i d : nth_error mfix i = Some d -> isub (Γ, d.(dtype)) (Γ, tFix mfix idx)
| is_fix_body Γ mfix idx i d : nth_error mfix i = Some d ->
    isub (Γ ,,, fix_context mfix, d.(dbody)) (Γ, tFix mfix idx)
| is_cofix_ty Γ mfix idx i d : nth_error mfix i = Some d -> isub (Γ, d.(dtype)) (Γ, tCoFix mfix idx)
| is_cofix_body Γ mfix idx i d : nth_error mfix i = Some d ->
    isub (Γ ,,, fix_context mfix, d.(dbody)) (Γ, tCoFix mfix idx).

Lemma isub_size : forall a b, isub a b -> size (snd a) < size (snd b).
Proof.
  intros a b H; destruct H; cbn;
    repeat match goal with
    | h : nth_error _ _ = Some _ |- _ => first
        [ pose proof (nth_error_size size h) as ?; clear h
        | pose proof (nth_error_size (branch_size size) h) as ?; clear h
        | pose proof (nth_error_size (def_size size) h) as ?; clear h ]
    end;
    unfold predicate_size, mfixpoint_size, branch_size, def_size in *; cbn in *; lia.
Qed.

(** The context of a fixpoint block does not see the bodies. *)
Lemma mapi_rec_lset {A B} (f : nat -> A -> B) : forall l i k a x,
  nth_error l i = Some a -> (forall j, f j a = f j x) -> mapi_rec f (lset l i x) k = mapi_rec f l k.
Proof.
  induction l as [|y l IH]; intros [|i] k a x H E; cbn in *; try discriminate; [|f_equal; eauto].
  injection H as ->. rewrite E. reflexivity.
Qed.

Definition set_dtype (d : def sort term) (t : term) : def sort term :=
  {| dname := d.(dname); dtype := t; dbody := d.(dbody); rarg := d.(rarg); dsort := d.(dsort) |}.
Definition set_dbody (d : def sort term) (b : term) : def sort term :=
  {| dname := d.(dname); dtype := d.(dtype); dbody := b; rarg := d.(rarg); dsort := d.(dsort) |}.

Lemma fix_context_lset_body mfix i d b :
  nth_error mfix i = Some d -> fix_context (lset mfix i (set_dbody d b)) = fix_context mfix.
Proof. intros H. unfold fix_context, mapi. f_equal. refine (mapi_rec_lset (fun i d => vass (dname d) (dsort d) (lift0 i (dtype d))) _ _ _ _ (set_dbody d b) H (fun _ => eq_refl)). Qed.

(** A step of an immediate subterm is a step of the term. *)
Lemma isub_red : forall y x u, isub y x -> red1a (fst y) (snd y) u ->
  exists x', ∥ red1a (fst x) (snd x) x' ∥ /\ isub (fst y, u) (fst x, x').
Proof.
  intros y x u H R; destruct H; cbn in R |- *.
  - eexists; split; [sq; apply EngineSpec.ra_prod_l; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_prod_r; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_lam_l; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_lam_r; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_let_d; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_let_ty; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_let_b; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_app_l; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_app_r; exact R|constructor].
  - eexists; split; [sq; apply EngineSpec.ra_ind_arg; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    econstructor. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply EngineSpec.ra_construct_arg; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    econstructor. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply EngineSpec.ra_case_par; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    eapply is_case_par. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply EngineSpec.ra_case_ind; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    eapply is_case_ind. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; eapply EngineSpec.ra_case_ret; [exact H|exact R]|].
    exact (is_case_ret Γ ci mdecl idecl (set_preturn p u) c brs H).
  - eexists; split; [sq; apply EngineSpec.ra_case_scr; exact R|constructor].
  - eexists; split; [sq; eapply EngineSpec.ra_case_br; [exact H|exact H0|exact H1|exact R]|].
    rewrite (lset_firstn _ _ _ _ H0).
    exact (is_case_br Γ ci mdecl idecl p c _ i {| bcontext := br.(bcontext); bbody := u |} cdecl H
      (lset_nth _ _ _ _ H0) H1).
  - eexists; split; [sq; apply EngineSpec.ra_proj_c; exact R|constructor].
  - eexists; split.
    + sq; apply EngineSpec.ra_fix_ty. refine (lset_OnOne2 _ _ _ _ (set_dtype d u) H _). split; [exact R|reflexivity].
    + exact (is_fix_ty Γ _ idx i (set_dtype d u) (lset_nth _ _ _ _ H)).
  - eexists; split.
    + sq; apply EngineSpec.ra_fix_body. refine (lset_OnOne2 _ _ _ _ (set_dbody d u) H _). split; [exact R|reflexivity].
    + pose proof (is_fix_body Γ _ idx i (set_dbody d u) (lset_nth _ _ _ _ H)) as K.
      rewrite (fix_context_lset_body _ _ _ _ H) in K. exact K.
  - eexists; split.
    + sq; apply EngineSpec.ra_cofix_ty. refine (lset_OnOne2 _ _ _ _ (set_dtype d u) H _). split; [exact R|reflexivity].
    + exact (is_cofix_ty Γ _ idx i (set_dtype d u) (lset_nth _ _ _ _ H)).
  - eexists; split.
    + sq; apply EngineSpec.ra_cofix_body. refine (lset_OnOne2 _ _ _ _ (set_dbody d u) H _). split; [exact R|reflexivity].
    + pose proof (is_cofix_body Γ _ idx i (set_dbody d u) (lset_nth _ _ _ _ H)) as K.
      rewrite (fix_context_lset_body _ _ _ _ H) in K. exact K.
Qed.

(** Subterms, reflexive and transitive. *)
Definition isub_rt : cterm -> cterm -> Prop := clos_refl_trans_1n cterm isub.

Lemma isub_rt_red : forall a b u, isub_rt a b -> red1a (fst a) (snd a) u ->
  exists b', ∥ red1a (fst b) (snd b) b' ∥ /\ isub_rt (fst a, u) (fst b, b').
Proof.
  intros a b u H. revert u. induction H as [a|a c b Hac _ IH]; intros u R.
  - exists u. split; [sq; exact R|constructor].
  - destruct (isub_red a c u Hac R) as (c' & [Rc] & Hc').
    destruct (IH c' Rc) as (b' & Rb & Hb'). exists b'. split; [exact Rb|].
    econstructor; [exact Hc'|exact Hb'].
Qed.

End Ord.

(** ** 2. The order, generic in the one-step relation

    [ostepR R]: an [R]-step in the same context, or an immediate subterm.
    Everything below needs of [R] only that a step of an immediate subterm
    is a step of the whole ([Rcong]); [red1a] is the instance ([isub_red]).
    (Plan §2.6, addendum 3 under discussion: a step relation extending
    [red1a] by the guarded irrelevant singleton ι would be another
    instance.) *)

Section OrdR.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (R : context -> term -> term -> Type).
Hypothesis Rcong : forall y x u, isub Σ y x -> R (fst y) (snd y) u ->
  exists x', ∥ R (fst x) (snd x) x' ∥ /\ isub Σ (fst y, u) (fst x, x').

Lemma isub_rt_redR : forall a b u, isub_rt Σ a b -> R (fst a) (snd a) u ->
  exists b', ∥ R (fst b) (snd b) b' ∥ /\ isub_rt Σ (fst a, u) (fst b, b').
Proof.
  intros a b u H. revert u. induction H as [a|a c b Hac _ IH]; intros u Rs.
  - exists u. split; [sq; exact Rs|constructor].
  - destruct (Rcong a c u Hac Rs) as (c' & [Rc] & Hc').
    destruct (IH c' Rc) as (b' & Rb & Hb'). exists b'. split; [exact Rb|].
    econstructor; [exact Hc'|exact Hb'].
Qed.

Definition ostepR (y x : cterm) : Prop := (fst y = fst x /\ ∥ R (fst x) (snd x) (snd y) ∥) \/ isub Σ y x.

Theorem sn_ostep_subR : forall Γ b, Acc (fun u v => ∥ R Γ v u ∥) b ->
  forall a, isub_rt Σ a (Γ, b) -> Acc ostepR a.
Proof.
  intros Γ b Hb. induction Hb as [b _ IHb].
  intros a. induction a as [a IHa] using (well_founded_induction (well_founded_ltof cterm (fun a => size (snd a)))).
  intros Hab. constructor. intros [Γu u] Hs. destruct Hs as [[Hc Hr]|Hs].
  - destruct Hr as [Hr]. destruct a as [Γa ta]. cbn in Hc, Hr. subst Γu.
    destruct (isub_rt_redR (Γa, ta) (Γ, b) u Hab Hr) as (b' & Rb & Hub'). exact (IHb b' Rb _ Hub').
  - apply IHa; [exact (isub_size Σ _ a Hs)|]. econstructor; [exact Hs|exact Hab].
Qed.

Definition oltR : cterm -> cterm -> Prop := clos_trans cterm ostepR.
Definition oleR : cterm -> cterm -> Prop := clos_refl_trans cterm ostepR.

Corollary sn_oltR Γ t : Acc (fun u v => ∥ R Γ v u ∥) t -> Acc oltR (Γ, t).
Proof. intros H. apply Acc_clos_trans. exact (sn_ostep_subR Γ t H (Γ, t) (rt1n_refl _ _ _)). Qed.

End OrdR.

(** ** 3. The instance: [red1a] *)

Section Ord2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext).

Abbreviation red1a := (EngineSpec.red1a Σ).

Definition ostep : cterm -> cterm -> Prop := ostepR Σ red1a.

Theorem sn_ostep_sub : forall Γ b, Acc (fun u v => ∥ red1a Γ v u ∥) b ->
  forall a, isub_rt Σ a (Γ, b) -> Acc ostep a.
Proof. exact (sn_ostep_subR Σ red1a (isub_red Σ)). Qed.

Corollary sn_ostep Γ t : Acc (fun u v => ∥ red1a Γ v u ∥) t -> Acc ostep (Γ, t).
Proof. intros H. exact (sn_ostep_sub Γ t H (Γ, t) (rt1n_refl _ _ _)). Qed.

(** The strict order [⊲] and its reflexive closure [⊴]. *)
Definition olt : cterm -> cterm -> Prop := oltR Σ red1a.
Definition ole : cterm -> cterm -> Prop := oleR Σ red1a.

Corollary sn_olt Γ t : Acc (fun u v => ∥ red1a Γ v u ∥) t -> Acc olt (Γ, t).
Proof. exact (sn_oltR Σ red1a (isub_red Σ) Γ t). Qed.

(** [Acc_sub_red]: the plan's entry point — every typed term in context is
    accessible for [⊲], from [EngineSpec.SN]. *)
Theorem Acc_sub_red (sn : EngineSpec.SN Σ) Γ t A : typing Σ Γ t A -> Acc olt (Γ, t).
Proof. intros ht. exact (sn_olt Γ t (sn Γ t A ht)). Qed.

Lemma olt_red Γ t u : ∥ red1a Γ t u ∥ -> olt (Γ, u) (Γ, t).
Proof. intros H. apply t_step. left. split; [reflexivity|exact H]. Qed.

Lemma olt_sub y x : isub Σ y x -> olt y x.
Proof. intros H. apply t_step. right. exact H. Qed.

Lemma olt_ole_trans x y z : olt x y -> ole y z -> olt x z.
Proof.
  intros H1 H2. apply clos_rt_rt1n in H2. induction H2 as [|y w z s _ IH] in x, H1 |- *; [exact H1|].
  apply IH. eapply t_trans; [exact H1|apply t_step; exact s].
Qed.

Lemma ole_olt_trans x y z : ole x y -> olt y z -> olt x z.
Proof.
  intros H1 H2. apply clos_rt_rtn1 in H1. induction H1 as [|y w s _ IH] in H2 |- *; [exact H2|].
  apply IH. eapply t_trans; [apply t_step; exact s|exact H2].
Qed.

Lemma olt_ole x y : olt x y -> ole x y.
Proof. intros H. induction H; [apply rt_step; assumption|eapply rt_trans; eassumption]. Qed.

(** Accessibility is inherited downwards. *)
Lemma Acc_ole x y : Acc olt y -> ole x y -> Acc olt x.
Proof.
  intros Ha H. apply clos_rt_rt1n in H. destruct H as [|y0 w s H]; [exact Ha|].
  apply Acc_inv with (x := w); [exact Ha|]. apply clos_rt1n_rt in H.
  exact (olt_ole_trans _ _ _ (t_step _ _ _ _ s) H).
Qed.

End Ord2.

