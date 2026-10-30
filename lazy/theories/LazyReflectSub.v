(* Distributed under the terms of the MIT license. *)
(** * LazyReflectSub.v — the il side of the halting order (W3-HALT plan §4, packet H2)

    The halting order of the il2 engine on the non-block fragment:
    [ILLazyOrd.ostep_nb u v] is "[u] is a [cred_nb]-reduct of [v], or an
    immediate subterm of it ([ILLazyOrd.isubp])", and [ILLazyOrd.olt_nb]
    its transitive closure.  [NormalizationNb.acc_olt_nb_trans] proves the
    strict translation of a typed term accessible for it.

    This file holds the il-side facts that proof needs and that do not
    mention PCUIC: accessibility for [ostep_nb] gives it for its closure
    ([Acc_olt_nb_of_step]), and a spine of accessible arguments under an inert
    head (an atom without a δ-rule, a constructor) is accessible
    ([acc_inert_spine]): its only [cred_nb] steps are steps of an argument
    ([cred_nb_spine], no head step and no [ihead] at an inert head). *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed ILLazyOrd.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyAstLemmas LazyReflect LazyReflectNb.
Import ListNotations.

Set Default Goal Selector "!".

Section OrdNbIL.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

(** [ILLazyOrd.olt_nb] is the transitive closure of [ILLazyOrd.ostep_nb]. *)
Lemma Acc_olt_nb_of_step x : Acc (ostep_nb rd glob F) x -> Acc (olt_nb rd glob F) x.
Proof. exact (Acc_clos_trans il (ostep_nb rd glob F) x). Qed.

(** An inert head: no step, no subterm, and not a head of an [ihead]
    redex under arguments ([ihead_spine]: only [Ilam] and [Ifix] are). *)
Definition inert (h : il) : Prop :=
  (forall Y, ~ cred_nb rd glob F h Y) /\ (forall v, ~ isubp v h) /\ nonapp h /\
  (forall na A b, h <> Ilam na A b) /\ (forall mfix i, h <> Ifix mfix i).

Lemma acc_inert h : inert h -> Acc (ostep_nb rd glob F) h.
Proof.
  intros (Hc & Hs & _). constructor. intros v [H|H]; [destruct (Hc _ H)|destruct (Hs _ H)].
Qed.

Lemma acc_inert_app h (Hh : inert h) : forall X, Acc (ostep_nb rd glob F) X -> (exists l, X = mkIApps h l) ->
  forall a, Acc (ostep_nb rd glob F) a -> Acc (ostep_nb rd glob F) (Iapp X a).
Proof.
  pose proof Hh as (Hc & Hs & Hn & Hl & Hf).
  intros X AX. induction AX as [X AX IHX]. intros [l ->] a Aa. induction Aa as [a Aa IHa].
  constructor. intros v [Hv|Hv].
  - rewrite <- mkIApps_snoc in Hv.
    apply cred_nb_spine in Hv as [(h' & Hh' & _)|[(l1 & b & b' & l2 & E & Hb & ->)|(l1 & l2 & Z & E & Hn1 & HZ & _ & _)]].
    + destruct (Hc _ Hh').
    + destruct l2 as [|c l2 _] using rev_ind.
      * apply app_inj_tail in E as [-> ->]. rewrite mkIApps_snoc. apply IHa. left; exact Hb.
      * rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->].
        rewrite app_comm_cons, app_assoc, mkIApps_snoc.
        apply IHX; [|eexists; reflexivity|exact (Acc_intro _ Aa)].
        left. rewrite !mkIApps_app. cbn [mkIApps]. apply cred_nb_mkIApps_head. apply crn_app_r. exact Hb.
    + destruct (ihead_spine rd glob F h l1 Z Hn Hn1 HZ) as [(na & A & b & a0 & -> & _)|(mfix & i & narg & fn & -> & _)].
      * destruct (Hl _ _ _ eq_refl).
      * destruct (Hf _ _ eq_refl).
  - inversion Hv; subst; [exact (Acc_intro _ AX)|exact (Acc_intro _ Aa)].
Qed.

Lemma acc_inert_spine h : inert h -> forall l, Forall (Acc (ostep_nb rd glob F)) l -> Acc (ostep_nb rd glob F) (mkIApps h l).
Proof.
  intros Hh l. induction l as [|a l IH] using rev_ind; intros Hl; [exact (acc_inert h Hh)|].
  apply Forall_app in Hl as [Hl Ha]. inversion Ha; subst. rewrite mkIApps_snoc.
  apply (acc_inert_app h Hh); [exact (IH Hl)|eexists; reflexivity|assumption].
Qed.

Lemma inert_ctor r : inert (Ictor r).
Proof.
  repeat split.
  - intros Y H. inversion H; subst. no_head'.
  - intros v H. inversion H.
  - intros f a; discriminate.
  - intros na A b; discriminate.
  - intros mfix i; discriminate.
Qed.

End OrdNbIL.

(** An atom without a δ-rule is inert (the front-end hypotheses: an atom
    among the leaves δ-reduces exactly when it has a body). *)
Lemma inert_atom (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (L : leaf -> Prop) (FH : LazyReflect.front_hyps Σ Γ lvl tb rd glob F L) a :
  L (Latom a) -> atom_body Σ Γ a = None -> inert rd glob F (Iatom (tb_atom tb a)).
Proof.
  intros Ha Hb. repeat split.
  - intros Y. exact (Cnb.cred_noatom Σ Γ lvl tb rd glob F L FH a Y Ha Hb).
  - intros v H. inversion H.
  - intros f x; discriminate.
  - intros na A b; discriminate.
  - intros mfix i; discriminate.
Qed.

(** *** List facts for the subterm positions *)

Lemma map_eq_app_cons {A B} (f : A -> B) l m1 x m2 : map f l = m1 ++ x :: m2 ->
  exists y, nth_error l #|m1| = Some y /\ x = f y.
Proof.
  intros E. assert (H : nth_error (map f l) #|m1| = Some x).
  { rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  rewrite nth_error_map in H. destruct (nth_error l #|m1|) as [y|]; [|discriminate].
  injection H as <-. eauto.
Qed.

Lemma nth_error_combine_snd {A B} (l1 : list A) (l2 : list B) n a b :
  nth_error (combine l1 l2) n = Some (a, b) -> nth_error l2 n = Some b.
Proof.
  revert l2 n; induction l1 as [|x l1 IH]; intros [|y l2] [|n] H; cbn in *; try discriminate.
  - congruence.
  - exact (IH _ _ H).
Qed.

Lemma combine_eq_app_cons {A B} (l1 : list A) (l2 : list B) b1 ctx b b2 :
  combine l1 l2 = b1 ++ (ctx, b) :: b2 -> nth_error l2 #|b1| = Some b.
Proof.
  intros E. apply (nth_error_combine_snd l1 l2 _ ctx). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

Lemma nth_error_app_split {A} (l1 l2 : list A) n x : nth_error (l1 ++ l2) n = Some x ->
  nth_error l1 n = Some x \/ nth_error l2 (n - #|l1|) = Some x.
Proof.
  intros H. destruct (Nat.ltb_spec n #|l1|).
  - left. rewrite nth_error_app1 in H by lia. exact H.
  - right. rewrite nth_error_app2 in H by lia. exact H.
Qed.

(** *** [rfrag] of an application head *)

Lemma rfrag_mkApps_head Σ f args : napp_node f = true -> rfrag Σ (mkApps f args) = true -> rfrag Σ f = true.
Proof.
  intros Hn H. destruct args as [|a args]; [exact H|]. unfold rfrag in *.
  destruct f; try (cbn [mkApps htest] in H; apply andb_true_iff in H as [_ H];
    apply andb_true_iff in H as [H _]; exact H).
  cbn [mkApps htest] in H. cbn [htest rnode]. rewrite Hn. cbn [andb].
  apply andb_true_iff in H as [_ H]. apply andb_true_iff in H as [Hg Ha].
  rewrite forallb_app in Ha. apply andb_true_iff in Ha as [Ha _]. rewrite Hg, Ha. reflexivity.
Qed.

(** *** [rfrag] of application arguments *)

Lemma rfrag_mkApps_args Σ f args : rfrag Σ (mkApps f args) = true -> forallb (rfrag Σ) args = true.
Proof.
  intros H. destruct args as [|a args]; [reflexivity|]. unfold rfrag in *.
  destruct f; cbn [mkApps htest] in H; apply andb_true_iff in H as [_ H]; apply andb_true_iff in H as [_ H];
    try exact H.
  rewrite forallb_app in H. apply andb_true_iff in H as [_ H]. exact H.
Qed.

Lemma app_cons_nth_error {A} (l p1 p2 : list A) x : p1 ++ x :: p2 = l -> nth_error l #|p1| = Some x.
Proof. intros <-. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

Lemma nth_error_map_ex {A B} (f : A -> B) l n y : nth_error (map f l) n = Some y ->
  exists x, nth_error l n = Some x /\ y = f x.
Proof.
  rewrite nth_error_map. destruct (nth_error l n) as [x|]; cbn; intros E; [|discriminate].
  injection E as <-. eauto.
Qed.
