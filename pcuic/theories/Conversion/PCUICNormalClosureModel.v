(* Distributed under the terms of the MIT license. *)
(** A checked model of the closure lemma.

   [COMPLETENESS_PLAN.md] (section 3) proves completeness of the deep
   comparator from normalization derivations alone, through a closure lemma:
   equality of normal forms is stable under related closures. This file
   proves that lemma for a small model, to fix the induction before the
   development for the full calculus: the lambda fragment of the PCUIC
   syntax, an untyped weak-head step ([wh1]: beta and its congruence), and a
   deep normalization derivation ([nfd], [nfne]) that reduces to weak-head
   normal form and then normalizes under the binder or along the spine.

   [clos] relates a variable to itself, and two instances [g.[σ]] and
   [g'.[σ']] of sources with the same normal form under pointwise related
   substitutions. [closure_lemma] shows that related closures have equal
   normal forms. The induction has three levels, in lexicographic order:

   - the size of the derivation of the left instance, used when the instance
     takes a step or normalization enters a binder or an argument;
   - the closure of the head, used when the source is a variable, which is
     replaced by its own closure without any step being taken;
   - the source derivation, which follows the source to its weak-head normal
     form and down its neutral spine, turning the arguments it meets into
     related closures that join the application spine.

   Arguments are never normalized before they are used; they stay closures.
   No declarative conversion is inverted and there is no typing. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Inductive nform := NRel (i : nat) | NLam (b : nform) | NApp (f a : nform).

Inductive wh1 : term -> term -> Type :=
| wh_beta na A b a : wh1 (tApp (tLambda na A b) a) (b {0 := a})
| wh_app f f' a : wh1 f f' -> wh1 (tApp f a) (tApp f' a).
Derive Signature for wh1.

Inductive nfd : term -> nform -> Type :=
| nfd_step t u n : wh1 t u -> nfd u n -> nfd t n
| nfd_lam na A b nb : nfd b nb -> nfd (tLambda na A b) (NLam nb)
| nfd_ne t n : nfne t n -> nfd t n
with nfne : term -> nform -> Type :=
| nfne_rel i : nfne (tRel i) (NRel i)
| nfne_app f a nf na : nfne f nf -> nfd a na -> nfne (tApp f a) (NApp nf na).
Derive Signature for nfd nfne.

Fixpoint nfd_size {t n} (d : nfd t n) : nat :=
  match d with
  | nfd_step _ _ _ _ d => S (nfd_size d)
  | nfd_lam _ _ _ _ d => S (nfd_size d)
  | nfd_ne _ _ d => S (nfne_size d)
  end
with nfne_size {t n} (d : nfne t n) : nat :=
  match d with
  | nfne_rel _ => 1
  | nfne_app _ _ _ _ df da => S (nfne_size df + nfd_size da)
  end.

(* Determinism. *)
Lemma wh1_det {t u v} : wh1 t u -> wh1 t v -> u = v.
Proof.
  intro h. revert v. induction h; intros v h'; depelim h'.
  - reflexivity.
  - depelim h'.
  - depelim h.
  - now rw (IHh _ h').
Qed.

Lemma nfne_nostep {t n u} : nfne t n -> wh1 t u -> False.
Proof.
  intro h. revert u. induction h; intros u s; depelim s.
  - depelim h.
  - exact (IHh _ s).
Qed.

Lemma nfd_step_inv {t u n} (d : nfd t n) : wh1 t u -> { d' : nfd u n | nfd_size d' < nfd_size d }.
Proof.
  intro s. destruct d.
  - rw (wh1_det s w). exists d. cbn. lia.
  - depelim s.
  - exfalso. exact (nfne_nostep n0 s).
Qed.

(* Instantiation and application spines. *)
Lemma wh1_inst σ {t u} : wh1 t u -> wh1 t.[σ] u.[σ].
Proof.
  induction 1; cbn.
  - replace ((b {0 := a}).[σ]) with ((b.[up 1 σ]) {0 := a.[σ]}) by now sigma.
    apply wh_beta.
  - now apply wh_app.
Qed.

Lemma wh1_mkApps {f f'} l : wh1 f f' -> wh1 (mkApps f l) (mkApps f' l).
Proof. revert f f'. induction l; cbn; intros f f' h; [exact h|]. apply IHl. now apply wh_app. Qed.

(* Related closures. *)
Inductive clos : term -> term -> Type :=
| c_rel i : clos (tRel i) (tRel i)
| c_clos g g' n σ σ' : nfd g n -> nfd g' n -> (forall x, clos (σ x) (σ' x)) -> clos g.[σ] g'.[σ'].

Lemma clos_shift {t t'} : clos t t' -> clos t.[↑] t'.[↑].
Proof.
  induction 1 as [i|g g' n σ σ' S S' hs IH].
  - cbn. apply c_rel.
  - rw !inst_assoc. exact (c_clos g g' n _ _ S S' IH).
Qed.

Lemma clos_up {σ σ'} : (forall x, clos (σ x) (σ' x)) -> forall x, clos ((⇑ σ) x) ((⇑ σ') x).
Proof.
  intros h [|x]; [apply c_rel|]. unfold up, subst_compose. cbn. apply clos_shift, h.
Qed.

Lemma clos_cons {a a' σ σ'} : clos a a' -> (forall x, clos (σ x) (σ' x)) ->
  forall x, clos ((a ⋅ σ) x) ((a' ⋅ σ') x).
Proof. intros ha h [|x]; [exact ha|exact (h x)]. Qed.

(* The shape of a source whose normal form is given. *)
Inductive red : term -> term -> Type :=
| red_refl t : red t t
| red_step t u v : wh1 t u -> red u v -> red t v.

Lemma nfd_red {t u n} (r : red t u) (d : nfd t n) : { d' : nfd u n | nfd_size d' <= nfd_size d }.
Proof.
  induction r.
  - exists d. lia.
  - destruct (nfd_step_inv d w) as [d1 h1]. destruct (IHr d1) as [d2 h2]. exists d2. lia.
Qed.

Lemma red_inst σ {t u} : red t u -> red t.[σ] u.[σ].
Proof. induction 1; [apply red_refl|eapply red_step; [exact (wh1_inst σ w)|exact IHX]]. Qed.

Lemma red_mkApps l {t u} : red t u -> red (mkApps t l) (mkApps u l).
Proof. induction 1; [apply red_refl|eapply red_step; [exact (wh1_mkApps l w)|exact IHX]]. Qed.

Lemma nfd_lam_inv {g nb} : nfd g (NLam nb) -> ∑ na A b, red g (tLambda na A b) × nfd b nb.
Proof.
  intro d. remember (NLam nb) as n eqn:e.
  induction d as [t u n w d IH|na A b nb' d _|t n s].
  - destruct (IH e) as (na & A & b & r & db). exists na, A, b. split; [|exact db].
    eapply red_step; eassumption.
  - injection e as ->. exists na, A, b. split; [apply red_refl|exact d].
  - subst n. inversion s.
Qed.

Lemma nfd_rel_inv {g i} : nfd g (NRel i) -> red g (tRel i).
Proof.
  intro d. remember (NRel i) as n eqn:e.
  induction d as [t u n w d IH|na A b nb' d _|t n s].
  - eapply red_step; [eassumption|]. exact (IH e).
  - discriminate e.
  - subst n. inversion s; subst. apply red_refl.
Qed.

Lemma nfd_app_inv {g nf na} : nfd g (NApp nf na) -> ∑ f a, red g (tApp f a) × nfne f nf × nfd a na.
Proof.
  intro d. remember (NApp nf na) as n eqn:e.
  induction d as [t u n w d IH|na0 A b nb' d _|t n s].
  - destruct (IH e) as (f & a & r & hf & ha). exists f, a. repeat split; try assumption.
    eapply red_step; eassumption.
  - discriminate e.
  - subst n. inversion s; subst. eexists _, _. repeat split; try eassumption. apply red_refl.
Qed.

(* Heads that neither step nor are abstractions stay so under application. *)
Definition stuck (F : term) : Type := (forall u, wh1 F u -> False) × (isLambda F = false).

Lemma stuck_app {F} a : stuck F -> stuck (tApp F a).
Proof.
  intros [hs hl]. split; [|reflexivity]. intros u s. depelim s.
  - discriminate hl.
  - exact (hs _ s).
Qed.

Lemma stuck_mkApps {F} l : stuck F -> stuck (mkApps F l).
Proof. revert F. induction l; cbn; intros F h; [exact h|]. apply IHl. now apply stuck_app. Qed.

Lemma stuck_rel i : stuck (tRel i).
Proof. split; [|reflexivity]. intros u s. depelim s. Qed.

Lemma nfd_stuck_inv {T N} (D : nfd T N) : stuck T ->
  { d : nfne T N | nfne_size d < nfd_size D }.
Proof.
  intros [hs hl]. destruct D.
  - exfalso. exact (hs _ w).
  - discriminate hl.
  - exists n0. cbn. lia.
Qed.

Lemma nfd_lambda_inv {na A b N} (D : nfd (tLambda na A b) N) :
  ∑ nb (Db : nfd b nb), (N = NLam nb) × (nfd_size Db < nfd_size D).
Proof.
  depelim D.
  - match goal with H : wh1 (tLambda _ _ _) _ |- _ => depelim H end.
  - eexists _, D. split; [reflexivity|cbn; lia].
  - match goal with H : nfne (tLambda _ _ _) _ |- _ => depelim H end.
Qed.

Section Main.
Context (k : nat).
(* The induction hypothesis on smaller derivations. *)
Context (IHk : forall T T' (H : clos T T') l l', All2 clos l l' ->
  forall N N' (D : nfd (mkApps T l) N), nfd_size D <= k ->
  nfd (mkApps T' l') N' -> N = N').

Lemma IHk0 T T' (H : clos T T') N N' (D : nfd T N) : nfd_size D <= k -> nfd T' N' -> N = N'.
Proof. intros hk D'. exact (IHk T T' H [] [] All2_nil N N' D hk D'). Qed.

(* Neutral spines over heads with equal normal forms. *)
Lemma ne_spine l : forall l' F F', All2 clos l l' ->
  (forall NF NF' (dF : nfne F NF), nfne_size dF <= S k -> nfne F' NF' -> NF = NF') ->
  forall N N' (d : nfne (mkApps F l) N), nfne_size d <= S k ->
  nfne (mkApps F' l') N' -> N = N'.
Proof.
  induction l as [|a l IH]; intros l' F F' hl hF N N' d hk d'.
  - depelim hl. cbn in *. exact (hF _ _ d hk d').
  - depelim hl. cbn in d, d'. refine (IH _ (tApp F a) (tApp F' y) hl _ _ _ d hk d').
    intros NF NF' dF hdF dF'. depelim dF. depelim dF'. cbn in hdF.
    match goal with h1 : nfne F _, h1' : nfne F' _, h2 : nfd a _, h2' : nfd y _ |- _ =>
      rw (hF _ _ h1 ltac:(lia) h1'); rw (IHk0 _ _ c _ _ h2 ltac:(lia) h2') end.
    reflexivity.
Qed.

End Main.

(* The closure lemma. *)
Theorem closure_lemma_gen k : forall T T' (H : clos T T') l l', All2 clos l l' ->
  forall N N' (D : nfd (mkApps T l) N), nfd_size D <= k ->
  nfd (mkApps T' l') N' -> N = N'.
Proof.
  induction k as [|k IHk].
  { intros T T' H l l' hl N N' D hk. exfalso. destruct D; cbn in hk; lia. }
  intros T T' H. induction H as [i|g g' n σ σ' S S' hs IHH]; intros l l' hl N N' D hk D'.
  - (* a variable: a neutral spine *)
    destruct (nfd_stuck_inv D (stuck_mkApps l (stuck_rel i))) as [d hd].
    destruct (nfd_stuck_inv D' (stuck_mkApps l' (stuck_rel i))) as [d' _].
    refine (ne_spine k IHk l l' (tRel i) (tRel i) hl _ N N' d (Nat.lt_le_incl _ _ (Nat.lt_le_trans _ _ _ hd hk)) d').
    intros NF NF' dF _ dF'. depelim dF. depelim dF'. reflexivity.
  - (* a closure: induction on the source derivation *)
    revert g' S' l l' hl N N' D hk D'.
    induction S as [t u m w S1 IHS|na A b nb Sb _|t m s]; intros g' S' l l' hl N N' D hk D'.
    + (* the source steps *)
      destruct (nfd_step_inv D (wh1_mkApps l (wh1_inst σ w))) as [D1 h1].
      exact (IHk _ _ (c_clos u g' m σ σ' S1 S' hs) l l' hl N N' D1 (proj1 (Nat.lt_succ_r _ _) (Nat.lt_le_trans _ _ _ h1 hk)) D').
    + (* the source is an abstraction *)
      destruct (nfd_lam_inv S') as (na' & A' & b' & r' & Sb').
      destruct (nfd_red (red_mkApps l' (red_inst σ' r')) D') as [D'1 _]. cbn in D'1.
      destruct hl as [|a a' l l' ha hl].
      * cbn in D, D'1.
        destruct (nfd_lambda_inv D) as (nb1 & Db & -> & hb).
        destruct (nfd_lambda_inv D'1) as (nb2 & Db' & -> & _).
        f_equal.
        assert (eu : forall (τ : nat -> term) t, t.[⇑ τ] = t.[up 1 τ]) by (intros; now sigma).
        pose proof (IHk _ _ (c_clos b b' nb _ _ Sb Sb' (clos_up hs)) [] [] All2_nil) as hK.
        cbn in hK. rw (eu σ b) (eu σ' b') in hK.
        refine (hK _ _ Db _ Db'). exact (proj1 (Nat.lt_succ_r _ _) (Nat.lt_le_trans _ _ _ hb hk)).
      * cbn in D, D'1.
        destruct (nfd_step_inv D (wh1_mkApps l (wh_beta _ _ _ _))) as [D1 h1].
        destruct (nfd_step_inv D'1 (wh1_mkApps l' (wh_beta _ _ _ _))) as [D'2 _].
        assert (e : forall (σ0 : nat -> term) b0 a0, b0.[a0 ⋅ σ0] = (b0.[up 1 σ0]) {0 := a0}).
        { intros σ0 b0 a0. unfold subst1. rw subst0_inst inst_assoc. apply inst_ext.
          rw (up_Up σ0) subst_consn_tip. now rw Up_comp. }
        pose proof (IHk _ _ (c_clos b b' nb _ _ Sb Sb' (clos_cons ha hs)) l l' hl) as hK.
        rw (e σ b a) (e σ' b' a') in hK.
        exact (hK N N' D1 (proj1 (Nat.lt_succ_r _ _) (Nat.lt_le_trans _ _ _ h1 hk)) D'2).
    + (* the source is neutral: induction on its spine *)
      revert g' S' l l' hl N N' D hk D'.
      induction s as [y|f c nf nc sf IHf Sc]; intros g' S' l l' hl N N' D hk D'.
      * pose proof (nfd_rel_inv S') as r'.
        destruct (nfd_red (red_mkApps l' (red_inst σ' r')) D') as [D'1 _]. cbn in D'1.
        exact (IHH y l l' hl N N' D hk D'1).
      * destruct (nfd_app_inv S') as (f' & c' & r' & sf' & Sc').
        destruct (nfd_red (red_mkApps l' (red_inst σ' r')) D') as [D'1 _]. cbn in D'1.
        exact (IHf f' (nfd_ne _ _ sf') (c.[σ] :: l) (c'.[σ'] :: l')
          (All2_cons (c_clos c c' nc σ σ' Sc Sc' hs) hl) N N' D hk D'1).
Qed.

Theorem closure_lemma T T' N N' : clos T T' -> nfd T N -> nfd T' N' -> N = N'.
Proof.
  intros H D D'. exact (closure_lemma_gen (nfd_size D) T T' H [] [] All2_nil N N' D (le_n _) D').
Qed.

