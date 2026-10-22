(** * ILLazyOrd.v — the well-founded order of the tree evaluator's halting proof (R7c)

    The halting proof ([ILLazyTerm], DESIGN §20 C50, [ILTerm]'s route (2))
    inducts on the decoded configuration.  A nested evaluation starts
    either from a [cred F]-reduct of the current decoding (β, ι, fix,
    proj, ζ, δ) or from one of its immediate subterms (an argument, a
    scrutinee, a domain, a thunk's payload); so the order is the
    transitive closure of "reduct of" ∪ "immediate subterm of" ([ostep]),
    well founded on every term that is strongly normalising for [cred F]
    ([sn_ostep]): [cred] is a congruence at every immediate-subterm
    position ([isubp] lists exactly [cred]'s congruence positions), so a
    step of a subterm is a step of the whole ([isubp_cred]). *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. Immediate subterms at [cred]'s congruence positions *)

Inductive isubp : il -> il -> Prop :=
| is_prod_l na A B : isubp A (Iprod na A B)
| is_prod_r na A B : isubp B (Iprod na A B)
| is_lam_l na A b : isubp A (Ilam na A b)
| is_lam_r na A b : isubp b (Ilam na A b)
| is_let_d na d A b : isubp d (Ilet na d A b)
| is_let_ty na d A b : isubp A (Ilet na d A b)
| is_let_b na d A b : isubp b (Ilet na d A b)
| is_app_l f a : isubp f (Iapp f a)
| is_app_r f a : isubp a (Iapp f a)
| is_case_par ci p1 x p2 pr c brs : isubp x (Icase ci (p1 ++ x :: p2) pr c brs)
| is_case_ret ci pars pr c brs : isubp pr (Icase ci pars pr c brs)
| is_case_scr ci pars pr c brs : isubp c (Icase ci pars pr c brs)
| is_case_br ci pars pr c b1 ctx b b2 : isubp b (Icase ci pars pr c (b1 ++ (ctx, b) :: b2))
| is_proj p c : isubp c (Iproj p c)
| is_fix_ty m1 na ty ra b m2 i : isubp ty (Ifix (m1 ++ (na, ty, ra, b) :: m2) i)
| is_fix_body m1 na ty ra b m2 i : isubp b (Ifix (m1 ++ (na, ty, ra, b) :: m2) i).

(** The size of a term (every position [isubp] sees). *)
Fixpoint osize (t : il) : nat :=
  match t with
  | Irel _ | Iatom _ | Ictor _ => 1
  | Iprod _ A B | Ilam _ A B => S (osize A + osize B)
  | Ilet _ d A b => S (osize d + osize A + osize b)
  | Iapp f a => S (osize f + osize a)
  | Icase _ pars pr c brs =>
      S (list_sum (map osize pars) + osize pr + osize c + list_sum (map (fun br => osize (snd br)) brs))
  | Iproj _ c => S (osize c)
  | Ifix mfix _ => S (list_sum (map (fun d => osize (fd_type d) + osize (fd_body d)) mfix))
  | Ithunk p | Iforce p => S (osize p)
  end.

Lemma isubp_size : forall a b, isubp a b -> osize a < osize b.
Proof.
  intros a b H; destruct H; cbn; rewrite ?map_app, ?list_sum_app; cbn; lia.
Qed.

Section Ord.
Variables (rd : readings) (glob : gidx -> il) (F : flags).
Local Abbreviation CR := (cred rd glob F).

(** A step of an immediate subterm is a step of the term. *)
Lemma isubp_cred : forall a b a', isubp a b -> CR a a' -> exists b', CR b b' /\ isubp a' b'.
Proof.
  intros a b a' H R; destruct H.
  - eexists; split; [apply cr_prod_l; exact R|constructor].
  - eexists; split; [apply cr_prod_r; exact R|constructor].
  - eexists; split; [apply cr_lam_l; exact R|constructor].
  - eexists; split; [apply cr_lam_r; exact R|constructor].
  - eexists; split; [apply cr_let_d; exact R|constructor].
  - eexists; split; [apply cr_let_ty; exact R|constructor].
  - eexists; split; [apply cr_let_b; exact R|constructor].
  - eexists; split; [apply cr_app_l; exact R|constructor].
  - eexists; split; [apply cr_app_r; exact R|constructor].
  - eexists; split; [apply cr_case_par; exact R|constructor].
  - eexists; split; [apply cr_case_ret; exact R|constructor].
  - eexists; split; [apply cr_case_scr; exact R|constructor].
  - eexists; split; [apply cr_case_br; exact R|constructor].
  - eexists; split; [apply cr_proj; exact R|constructor].
  - eexists; split; [apply cr_fix_ty; exact R|constructor].
  - eexists; split; [apply cr_fix_body; exact R|constructor].
Qed.

(** Subterms, reflexive and transitive. *)
Definition isub_rt : il -> il -> Prop := clos_refl_trans_1n il isubp.

Lemma isub_rt_cred : forall a b a', isub_rt a b -> CR a a' -> exists b', CR b b' /\ isub_rt a' b'.
Proof.
  intros a b a' H. revert a'. induction H as [a|a c b Hac _ IH]; intros a' R.
  - exists a'. split; [exact R|constructor].
  - destruct (isubp_cred a c a' Hac R) as (c' & Rc & Hc').
    destruct (IH c' Rc) as (b' & Rb & Hb'). exists b'. split; [exact Rb|].
    econstructor; [exact Hc'|exact Hb'].
Qed.

Lemma isub_rt_step : forall a c b, isubp a c -> isub_rt c b -> isub_rt a b.
Proof. intros a c b H1 H2. econstructor; eassumption. Qed.

(** The order: [u] below [v] if [u] is a [cred]-reduct or an immediate
    subterm of [v]. *)
Definition ostep (u v : il) : Prop := CR v u \/ isubp u v.

(** Strong normalisation of [cred] makes it well founded, on the term and
    on all its subterms. *)
Theorem sn_ostep_sub : forall b, Acc (fun u v => CR v u) b -> forall a, isub_rt a b -> Acc ostep a.
Proof.
  intros b Hb. induction Hb as [b _ IHb].
  intros a. induction a as [a IHa] using (well_founded_induction (well_founded_ltof il osize)).
  intros Hab. constructor. intros u [Hr|Hs].
  - destruct (isub_rt_cred a b u Hab Hr) as (b' & Rb & Hub'). exact (IHb b' Rb u Hub').
  - apply IHa; [exact (isubp_size u a Hs)|]. exact (isub_rt_step u a b Hs Hab).
Qed.

Corollary sn_ostep : forall t, Acc (fun u v => CR v u) t -> Acc ostep t.
Proof. intros t H. exact (sn_ostep_sub t H t (rt1n_refl _ _ _)). Qed.

(** The transitive closure, for the induction ([ILLazyTerm]). *)
Definition olt : il -> il -> Prop := clos_trans il ostep.

Corollary sn_olt : forall t, Acc (fun u v => CR v u) t -> Acc olt t.
Proof. intros t H. apply Acc_clos_trans. exact (sn_ostep t H). Qed.

Lemma olt_red : forall t u, CR t u -> olt u t.
Proof. intros t u H. apply t_step. left. exact H. Qed.

Lemma olt_sub : forall u t, isubp u t -> olt u t.
Proof. intros u t H. apply t_step. right. exact H. Qed.

Lemma olt_trans : forall a b c, olt a b -> olt b c -> olt a c.
Proof. intros a b c H1 H2. eapply t_trans; eassumption. Qed.

(** A reduct in many steps, then a subterm. *)
Lemma olt_ired_sub : forall t t' u, ired rd glob F t t' -> isubp u t' -> olt u t.
Proof.
  intros t t' u Hr Hs. apply clos_rt_rt1n in Hr. revert u Hs.
  induction Hr as [t|t t1 t' H1 _ IH]; intros u Hs; [apply olt_sub; exact Hs|].
  eapply olt_trans; [exact (IH u Hs)|]. apply olt_red. exact H1.
Qed.

(** [ired] is equality or [olt] in reverse. *)
Lemma ired_olt : forall t u, ired rd glob F t u -> t = u \/ olt u t.
Proof.
  intros t u H. apply clos_rt_rt1n in H. induction H as [t|t t1 u H1 _ [<-|IH]].
  - left. reflexivity.
  - right. apply olt_red. exact H1.
  - right. eapply olt_trans; [exact IH|]. apply olt_red. exact H1.
Qed.

End Ord.
