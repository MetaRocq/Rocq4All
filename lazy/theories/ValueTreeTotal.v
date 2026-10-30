(* Distributed under the terms of the MIT license. *)
(** * ValueTreeTotal.v — the driver's termination measure at work (WP-U7f3c phase 2)
    [LAZY_URP_NOFUEL.md] §2.6 (addenda 1, 2, 4), gate [lazy/gates/WP-U7f3c.md] "Phase 2".
    1. [InvT]: the forward invariant of a driver call, over an abstract
       witness relation [wit] (the instance: [VGReduct.rwit P]), with the
       context [Γ] and the ghost η-variable set [E] explicit, and the
       wrapper calls' ghost sides (the spawning call's).  Every element in a
       ghost is the element ([cel]) of a typed witness, so the ghost is good.
    2. Steps of [μ] ([mu_lt_mode] … [mu_lt_len]): one per component.
    3. One decrease lemma per edge of [ValueDriverTree.drbody] (the edge table
       of addenda 2 and 4): given the parent's [InvT] and the forward facts the
       ops give (stated on witnesses: [⪯]/[≺] between elements), the child's
       ghost satisfies [InvT] and is [μ]-below the parent's.  The singleton
       edge [Dsingleton → Dreduce] is isolated in its own lemma
       ([edge_singleton_reduce]; addendum 3 / SN_k pending). *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TypingCertificates.
From MetaRocq.Lazy Require Import Red1aOrd Red1aK Red1aKTyping ValueTreeCore Red1aOrdK ValueTreeMeasure.
From MetaRocq.Lazy Require ValueCall ValueSpec ValueRep Red1aNb ValueTypedChain.
From IL2 Require ILLazyMachine.
Import ListNotations ValueCall.

Set Default Goal Selector "!".

Local Abbreviation tvalue := ILLazyMachine.tvalue.

(** ** 0. Elements of typed witnesses are good *)

Section Good.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ).

Lemma cel_bare E Γ i : E i = true -> cel Σ Γ E (tRel i) = None.
Proof. intros h. unfold cel. cbn. rewrite h. reflexivity. Qed.

End Good.

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (sn : SN_k Σ).

(** [wit Γ v r]: [r] is a typed witness of [v] in [Γ]. *)
Context (wit : context -> tvalue -> term -> Prop)
  (wit_typed : forall Γ v r, wit Γ v r -> ctyped (Σ := Σ) (Γ, r)).

(** [case_below Γ E c F]: the case frame [F] is the frame of a typed PCUIC
    case node all of whose immediate subterms (in their own contexts) have
    elements strictly below [c], and its predicate and branch closures are
    over bodies whose reducts are strictly below [c] (urp-u7f3q FINDING 2:
    frame-level, so that the instance can name the PCUIC node, whose
    predicate context the [Dtypes]/[Dcompare] children of a case frame run
    at; formerly a closure-level [clos_below]). *)
Context (case_below : context -> (nat -> bool) -> option ecterm -> ValueSpec.vframe tvalue -> Prop).

(** [blk_below Γ E c m]: the recursive block [m] (types and closure bodies)
    is the block of a typed PCUIC block whose bodies' reducts all have
    elements strictly below [c] in the block's own context (the instance
    names the PCUIC block, so the bodies' [Dcompare] children live at
    [Γ ,,, fix_context] of the left block; WP-U7f3c finding 1). *)
Context (blk_below : context -> (nat -> bool) -> option ecterm -> list (aname * tvalue * nat * tvalue) -> Prop).

(** [case_lets F]: the let-freeness test of a case frame
    ([ValueDriverTree.vframe_lets_ok]): the driver answers [None] on a
    let-ful case frame before touching its predicate and branches, so
    [frame_ok] asks for their closures only on let-free ones (WP-U7f3c
    finding 2). *)
Context (case_lets : ValueSpec.vframe tvalue -> bool).

Local Abbreviation oele := (oele (Σ := Σ)).
Local Abbreviation oelt := (oelt (Σ := Σ)).
Local Abbreviation ele := (ele (Σ := Σ)).
Local Abbreviation elt := (elt (Σ := Σ)).
Local Abbreviation celt := (cel Σ).
Local Abbreviation own_le := (own_le (Σ := Σ)).

(** *** Sides, arguments, positions *)

Definition bare (E : nat -> bool) (r : term) : Prop := exists i, r = tRel i /\ E i = true.

Definition side_le (Γ : context) (E : nat -> bool) (v : tvalue) (c : option ecterm) : Prop :=
  exists r, wit Γ v r /\ oele (celt Γ E r) c.

(** A pair of elements strictly below [(c1, c2)], componentwise. *)
Definition plt (e1 e2 c1 c2 : option ecterm) : Prop :=
  oele e1 c1 /\ oele e2 c2 /\ (oelt e1 c1 \/ oelt e2 c2).

(** A compared position of a wrapper: strictly below the ghost sides, or two
    bare η-variables (the D6 leaf). *)
Definition pos_ok (Γ : context) (E : nat -> bool) (c1 c2 : option ecterm) (x y : tvalue) : Prop :=
  exists r1 r2, wit Γ x r1 /\ wit Γ y r2 /\
    ((bare E r1 /\ bare E r2) \/ plt (celt Γ E r1) (celt Γ E r2) c1 c2).

(** A component of one side's frames: a bare η-variable, or strictly below. *)
Definition arg_below (Γ : context) (E : nat -> bool) (c : option ecterm) (v : tvalue) : Prop :=
  exists r, wit Γ v r /\ (bare E r \/ oelt (celt Γ E r) c).

Definition frame_ok (Γ : context) (E : nat -> bool) (c : option ecterm) (F : ValueSpec.vframe tvalue) : Prop :=
  match F with
  | ValueSpec.FApp xs => Forall (arg_below Γ E c) xs
  | ValueSpec.FCase _ _ pars inv _ _ _ =>
      Forall (arg_below Γ E c) pars /\ Forall (arg_below Γ E c) (option_default (fun l => l) inv []) /\
      (case_lets F = true -> case_below Γ E c F)
  | _ => True
  end.

(** A block pair: entry types strictly below, pairwise at the common positions (the blocks may
    differ in length: [Dneutral] calls [Dblock] on any two blocks, [vblock_types_t] rejects a
    length mismatch); each block's bodies below its side ([blk_below]). *)
Definition block_ok (Γ : context) (E : nat -> bool) (c1 c2 : option ecterm)
  (m1 m2 : list (aname * tvalue * nat * tvalue)) : Prop :=
  (forall k d1 d2, nth_error m1 k = Some d1 -> nth_error m2 k = Some d2 ->
    let '(_, ty1, _, _) := d1 in let '(_, ty2, _, _) := d2 in
    exists r1 r2, wit Γ ty1 r1 /\ wit Γ ty2 r2 /\ plt (celt Γ E r1) (celt Γ E r2) c1 c2) /\
  blk_below Γ E c1 m1 /\ blk_below Γ E c2 m2.

(** *** The invariant *)

Definition reduce_call (c : drcall) : bool :=
  match c with Dreduce _ _ _ | Dquot _ _ _ | Dsingleton _ _ _ _ | Dqnode _ _ => true | _ => false end.

Definition inv_body (Γ : context) (E : nat -> bool) (c : drcall) (g : ghost) : Prop :=
  match c with
  | Dcompare _ A _ v1 v2 =>
      exists rA, wit Γ A rA /\
      ((g.(g_kind) = 10 /\ g.(g_tau) = Some (Γ, E, rA) /\ side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2))
       \/ (g.(g_kind) = 2 /\ g.(g_tau) = None /\
           exists r1 r2, wit Γ v1 r1 /\ wit Γ v2 r2 /\ bare E r1 /\ bare E r2))
  | Dtypes _ v1 v2 | Deqappr _ _ v1 v2 | Deqwhnf _ _ v1 v2 _ _ | Drigid _ _ v1 v2 _ _ | Dneutral _ v1 v2 _ _ =>
      g.(g_kind) = kind_of false c /\ g.(g_tau) = None /\
      side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2)
  | Dreduce _ _ v | Dquot _ v _ | Dsingleton _ _ v _ | Dqnode _ v =>
      g.(g_kind) = kind_of false c /\ g.(g_tau) = None /\
      exists r o, g.(g_own) = Some o /\ wit Γ v r /\ own_le Γ E r o
  | Dtelescope _ _ _ _ _ xs ys =>
      g.(g_kind) = 3 /\ g.(g_tau) = None /\ Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs ys
  | Dargs _ ty _ xs ys =>
      g.(g_kind) = 3 /\ g.(g_tau) = None /\ Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs ys /\
      exists r, wit Γ ty r
  | Dframes _ _ _ _ ty _ K1 K2 _ =>
      g.(g_kind) = 4 /\ g.(g_tau) = None /\
      Forall (frame_ok Γ E g.(g_c1)) K1 /\ Forall (frame_ok Γ E g.(g_c2)) K2 /\ exists r, wit Γ ty r
  | Dblock _ m1 m2 =>
      g.(g_kind) = 3 /\ g.(g_tau) = None /\ block_ok Γ E g.(g_c1) g.(g_c2) m1 m2
  end.

Record InvT (m : bool) (c : drcall) (g : ghost) (Γ : context) (E : nat -> bool) : Prop := {
  it_good : mu_good wfΣ hNorm hInj hComparison sn g;
  it_mode : g.(g_mode) = if m then 1 else 0;
  it_len : g.(g_len) = len_of c;
  it_E : eassum E Γ;
  it_own : reduce_call c = false -> g.(g_own) = None;
  it_body : inv_body Γ E c g }.

(** The calls with their ghost data, context and η-variables, ordered by [μ]. *)
Definition tcall : Type :=
  { mc : bool * drcall & { gΓE : ghost * (context * (nat -> bool)) |
      InvT (fst mc) (snd mc) (fst gΓE) (fst (snd gΓE)) (snd (snd gΓE)) } }.
Definition tcall_lt (x y : tcall) : Prop :=
  mu_lt wfΣ hNorm hInj hComparison sn (fst (proj1_sig (projT2 x))) (fst (proj1_sig (projT2 y))).

Theorem wf_tcalls : well_founded tcall_lt.
Proof.
  enough (H : forall g, Acc (fun a b => mu_lt wfΣ hNorm hInj hComparison sn a b /\ mu_good wfΣ hNorm hInj hComparison sn a) g ->
            forall (x : tcall), fst (proj1_sig (projT2 x)) = g -> Acc tcall_lt x).
  { intros x. destruct x as [mc [[g ΓE] hg]].
    exact (H g (wf_mu wfΣ hNorm hInj hComparison sn g (it_good _ _ _ _ _ hg)) (existT _ mc (@exist _ _ (g, ΓE) hg)) eq_refl). }
  intros g A. induction A as [g _ IH]. intros [mc [[g0 ΓE] hg]] e. cbn in e. subst g0.
  constructor. intros [mc' [[g' ΓE'] hg']] r. unfold tcall_lt in r. cbn in r.
  exact (IH g' (conj r (it_good _ _ _ _ _ hg')) (existT _ mc' (@exist _ _ (g', ΓE') hg')) eq_refl).
Qed.

(** *** Goodness of the elements the edges build *)

Lemma cel_good Γ E r : ctyped (Σ := Σ) (Γ, r) -> opt_good (QElt wfΣ hNorm hInj hComparison sn) (celt Γ E r).
Proof.
  intros ht. destruct (celt Γ E r) as [e|] eqn:h; cbn; [|exact I].
  exact (cel_typed (Γ := Γ) (E := E) ht h).
Qed.

Lemma wit_good Γ E v r : wit Γ v r -> opt_good (QElt wfΣ hNorm hInj hComparison sn) (celt Γ E r).
Proof. intros h. apply cel_good, (wit_typed _ _ _ h). Qed.

Lemma wit_good_some Γ E v r : wit Γ v r -> opt_good (QElt wfΣ hNorm hInj hComparison sn) (Some (Γ, E, r)).
Proof. intros h. exact (wit_typed _ _ _ h). Qed.

Lemma good_intro g :
  opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_c1) -> opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_c2) ->
  opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_tau) -> opt_good (OBot (QElt wfΣ hNorm hInj hComparison sn)) g.(g_own) -> mu_good wfΣ hNorm hInj hComparison sn g.
Proof. intros. apply mu_good_iff. tauto. Qed.

(** ** 2. Steps of μ, one per component *)

Section Steps.
Variables (g' g : ghost).

Lemma mu_lt_mode : g'.(g_mode) < g.(g_mode) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h. left. exact h. Qed.

Lemma mu_lt_C : g'.(g_mode) = g.(g_mode) -> plt g'.(g_c1) g'.(g_c2) g.(g_c1) g.(g_c2) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros e [h1 [h2 h3]]. right. split; [cbn; lia|]. left. split; [split; assumption|exact h3].
Qed.

Lemma mu_lt_tau : g'.(g_mode) = g.(g_mode) -> oele g'.(g_c1) g.(g_c1) -> oele g'.(g_c2) g.(g_c2) ->
  oelt g'.(g_tau) g.(g_tau) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros e h1 h2 h3. right. split; [cbn; lia|]. right. split; [split; assumption|]. left. exact h3.
Qed.

Lemma mu_lt_own : g'.(g_mode) = g.(g_mode) -> oele g'.(g_c1) g.(g_c1) -> oele g'.(g_c2) g.(g_c2) ->
  oele g'.(g_tau) g.(g_tau) -> otop_lt (OBot (QElt wfΣ hNorm hInj hComparison sn)) g'.(g_own) g.(g_own) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros e h1 h2 h3 h4. right. split; [cbn; lia|]. right. split; [split; assumption|].
  right. split; [exact h3|]. left. exact h4.
Qed.

Lemma mu_lt_kind : g'.(g_mode) = g.(g_mode) -> oele g'.(g_c1) g.(g_c1) -> oele g'.(g_c2) g.(g_c2) ->
  oele g'.(g_tau) g.(g_tau) -> otop_le (OBot (QElt wfΣ hNorm hInj hComparison sn)) g'.(g_own) g.(g_own) ->
  g'.(g_kind) < g.(g_kind) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros e h1 h2 h3 h4 h5. right. split; [cbn; lia|]. right. split; [split; assumption|].
  right. split; [exact h3|]. right. split; [exact h4|]. left. exact h5.
Qed.

Lemma mu_lt_len : g'.(g_mode) = g.(g_mode) -> oele g'.(g_c1) g.(g_c1) -> oele g'.(g_c2) g.(g_c2) ->
  oele g'.(g_tau) g.(g_tau) -> otop_le (OBot (QElt wfΣ hNorm hInj hComparison sn)) g'.(g_own) g.(g_own) ->
  g'.(g_kind) = g.(g_kind) -> g'.(g_len) < g.(g_len) -> mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros e h1 h2 h3 h4 h5 h6. right. split; [cbn; lia|]. right. split; [split; assumption|].
  right. split; [exact h3|]. right. split; [exact h4|]. right. split; [cbn; lia|exact h6].
Qed.

End Steps.

(** *** Order facts on elements *)

Lemma oelt_le_lt a b c : oelt a b -> oele b c -> oelt a c.
Proof. destruct a, b, c; cbn; try tauto. apply elt_ele_elt. Qed.

Lemma oele_lt_lt a b c : oele a b -> oelt b c -> oelt a c.
Proof. destruct a, b, c; cbn; try tauto. apply ele_elt_elt. Qed.

Lemma oele_none a : oele None a.
Proof. exact I. Qed.

Lemma bare_cel Γ E r : bare E r -> celt Γ E r = None.
Proof. intros [i [-> h]]. exact (cel_bare E Γ i h). Qed.

Lemma pos_of_args Γ E c1 c2 x y : arg_below Γ E c1 x -> arg_below Γ E c2 y -> pos_ok Γ E c1 c2 x y.
Proof.
  intros [r1 [w1 h1]] [r2 [w2 h2]]. exists r1, r2. split; [exact w1|]. split; [exact w2|].
  destruct h1 as [b1|l1], h2 as [b2|l2].
  - left. split; assumption.
  - right. rewrite (bare_cel Γ E r1 b1). split; [exact I|]. split; [apply oelt_oele, l2|right; exact l2].
  - right. rewrite (bare_cel Γ E r2 b2). split; [apply oelt_oele, l1|]. split; [exact I|left; exact l1].
  - right. split; [apply oelt_oele, l1|]. split; [apply oelt_oele, l2|left; exact l1].
Qed.

Lemma pos_args_Forall2 Γ E c1 c2 xs ys : #|xs| = #|ys| ->
  Forall (arg_below Γ E c1) xs -> Forall (arg_below Γ E c2) ys -> Forall2 (pos_ok Γ E c1 c2) xs ys.
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys]; cbn; intros e h1 h2; try discriminate.
  - constructor.
  - inversion h1; inversion h2; subst. constructor; [apply pos_of_args; assumption|apply IH; auto].
Qed.

(** ** 3. The edges *)

Ltac fin :=
  cbn; repeat match goal with
  | H : g_tau _ = _ |- _ => rewrite H; cbn
  | H : g_own _ = _ |- _ => rewrite H; cbn
  | H : g_kind _ = _ |- _ => rewrite H; cbn
  end;
  first [ exact I | reflexivity | apply oele_refl | lia
        | eapply elt_ele_elt; eassumption | eapply ele_trans; eassumption | eassumption ].

(** The five calls whose invariant is "two sides below the ghost". *)
Definition side_call (c : drcall) : option (tvalue * tvalue) :=
  match c with
  | Dtypes _ v1 v2 | Deqappr _ _ v1 v2 | Deqwhnf _ _ v1 v2 _ _ | Drigid _ _ v1 v2 _ _ | Dneutral _ v1 v2 _ _ => Some (v1, v2)
  | _ => None
  end.

Lemma side_body Γ E c g v1 v2 : side_call c = Some (v1, v2) ->
  inv_body Γ E c g <-> (g.(g_kind) = kind_of false c /\ g.(g_tau) = None /\
                        side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2)).
Proof. destruct c; cbn; intros e; try discriminate; injection e as -> ->; reflexivity. Qed.

Lemma side_reduce c : side_call c <> None -> reduce_call c = false.
Proof. destruct c; cbn; congruence. Qed.

Lemma side_le_good Γ E v c : side_le Γ E v c -> True.
Proof. auto. Qed.

(** The ghost with one field replaced. *)
Definition gset (g : ghost) (c1 c2 tau : option ecterm) (own : option (option ecterm)) (kind len : nat) : ghost :=
  mkGhost g.(g_mode) c1 c2 tau own kind len.

Ltac goods :=
  repeat match goal with
  | h : InvT _ _ _ _ _ |- _ => let G := fresh "G" in pose proof (proj1 (mu_good_iff _ _ _ _ _ _) (it_good _ _ _ _ _ h)) as G;
                               destruct G as (? & ? & ? & ?); revert h
  end; intros.

Ltac good_tac :=
  apply good_intro; cbn;
  repeat first [ assumption | exact I | eapply wit_good; eassumption | eapply wit_good_some; eassumption ].

(** Inversion of the parent's invariant, by kind of call. *)
Lemma inv_side {m c g Γ E v1 v2} : InvT m c g Γ E -> side_call c = Some (v1, v2) ->
  g.(g_kind) = kind_of false c /\ g.(g_tau) = None /\ g.(g_own) = None /\
  side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2).
Proof.
  intros h e. pose proof (it_body _ _ _ _ _ h) as b. apply (side_body _ _ _ _ _ _ e) in b.
  pose proof (it_own _ _ _ _ _ h (side_reduce c ltac:(congruence))). tauto.
Qed.

(** Sides kept, kind down: [Dtypes → Deqappr], [Deqwhnf → Dneutral],
    [Deqwhnf → Drigid], [Drigid → Dneutral]. *)
Lemma edge_side_kind {m c c' g Γ E v1 v2} : InvT m c g Γ E ->
  side_call c = Some (v1, v2) -> side_call c' = Some (v1, v2) -> len_of c' = 0 ->
  kind_of false c' < kind_of false c ->
  exists g', InvT m c' g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h e e' l lt. destruct (inv_side h e) as (k & t & o & s1 & s2).
  pose proof (proj1 (mu_good_iff _ _ _ _ _ _) (it_good _ _ _ _ _ h)) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None (kind_of false c') 0). split.
  - constructor; cbn.
    + apply good_intro; cbn; auto.
    + exact (it_mode _ _ _ _ _ h).
    + symmetry; exact l.
    + exact (it_E _ _ _ _ _ h).
    + reflexivity.
    + apply (side_body _ _ _ _ _ _ e'). cbn. auto.
  - apply mu_lt_kind; cbn; auto using oele_refl.
    + destruct (g_own g); [discriminate|exact I].
    + lia.
Qed.

Lemma edge_types_eqappr m Γv A B g Γ E :
  InvT m (Dtypes Γv A B) g Γ E -> exists g', InvT m (Deqappr false Γv A B) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h. eapply edge_side_kind; [exact h|reflexivity|reflexivity|reflexivity|cbn; lia]. Qed.

Lemma edge_eqwhnf_neutral m rec Γv w1 w2 hK1 hK2 g Γ E :
  InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E -> exists g', InvT m (Dneutral Γv w1 w2 hK1 hK2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h. eapply edge_side_kind; [exact h|reflexivity|reflexivity|reflexivity|cbn; lia]. Qed.

Lemma edge_eqwhnf_rigid m rec Γv w1 w2 hK1 hK2 g Γ E :
  InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E -> exists g', InvT m (Drigid rec Γv w1 w2 hK1 hK2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h. eapply edge_side_kind; [exact h|reflexivity|reflexivity|reflexivity|cbn; lia]. Qed.

Lemma edge_rigid_neutral m rec Γv w1 w2 hK1 hK2 g Γ E :
  InvT m (Drigid rec Γv w1 w2 hK1 hK2) g Γ E -> exists g', InvT m (Dneutral Γv w1 w2 hK1 hK2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h. eapply edge_side_kind; [exact h|reflexivity|reflexivity|reflexivity|cbn; lia]. Qed.

Lemma inv_good {m c g Γ E} : InvT m c g Γ E ->
  opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_c1) /\ opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_c2) /\
  opt_good (QElt wfΣ hNorm hInj hComparison sn) g.(g_tau) /\ opt_good (OBot (QElt wfΣ hNorm hInj hComparison sn)) g.(g_own).
Proof. intros h. exact (proj1 (mu_good_iff _ _ _ _ _ _) (it_good _ _ _ _ _ h)). Qed.

Lemma inv_reduce {m c g Γ E v} : InvT m c g Γ E ->
  (match c with Dreduce _ _ w | Dquot _ w _ | Dsingleton _ _ w _ | Dqnode _ w => Some w | _ => None end) = Some v ->
  g.(g_kind) = kind_of false c /\ g.(g_tau) = None /\
  exists r o, g.(g_own) = Some o /\ wit Γ v r /\ own_le Γ E r o.
Proof.
  intros h e. pose proof (it_body _ _ _ _ _ h) as b.
  destruct c; cbn in e; try discriminate; injection e as ->; exact b.
Qed.

(** The child of a [Dreduce]/[Dsingleton] with the parent's sides, a new
    [own] witness and kind. *)
Lemma reduce_child {m c c' g Γ E v'} r' (k : nat) :
  InvT m c g Γ E -> reduce_call c' = true -> wit Γ v' r' ->
  (match c' with Dreduce _ _ w | Dquot _ w _ | Dsingleton _ _ w _ | Dqnode _ w => Some w | _ => None end) = Some v' ->
  k = kind_of false c' -> len_of c' = 0 ->
  InvT m c' (gset g g.(g_c1) g.(g_c2) None (Some (Some (Γ, E, r'))) k 0) Γ E.
Proof.
  intros h rc w e ek el. destruct (inv_good h) as (G1 & G2 & G3 & G4). constructor; cbn.
  - apply good_intro; cbn; auto. eapply wit_good_some; exact w.
  - exact (it_mode _ _ _ _ _ h).
  - symmetry; exact el.
  - exact (it_E _ _ _ _ _ h).
  - congruence.
  - destruct c'; cbn in e; try discriminate; injection e as ->; cbn; subst k;
      (split; [reflexivity|split; [reflexivity|exists r', (Some (Γ, E, r')); split; [reflexivity|split; [exact w|apply ele_refl]]]]).
Qed.

Lemma edge_compare_reduce m Γv A s v1 v2 g Γ E :
  InvT m (Dcompare Γv A s v1 v2) g Γ E -> exists g', InvT m (Dreduce Γv true A) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h. pose proof (it_body _ _ _ _ _ h) as (rA & wA & b). pose proof (it_own _ _ _ _ _ h eq_refl) as o.
  eexists. split; [exact (reduce_child (c' := Dreduce Γv true A) rA 1 h eq_refl wA eq_refl eq_refl eq_refl)|].
  destruct b as [(k & t & _)|(k & t & _)].
  - apply mu_lt_tau; fin.
  - apply mu_lt_own; fin.
Qed.

(** [Dcompare → Dcompare] (typed η at a product): the sides' elements are
    [⪯] (lifted: (c1), [core_reds]); the type is replaced by the codomain's,
    strictly below. *)
Lemma edge_compare_eta m Γv A s v1 v2 g Γ E Γv' c s' w1 w2 Γ' E' :
  InvT m (Dcompare Γv A s v1 v2) g Γ E -> g.(g_kind) = 10 -> eassum E' Γ' ->
  (forall r, wit Γ v1 r -> exists r', wit Γ' w1 r' /\ oele (celt Γ' E' r') (celt Γ E r)) ->
  (forall r, wit Γ v2 r -> exists r', wit Γ' w2 r' /\ oele (celt Γ' E' r') (celt Γ E r)) ->
  (forall rA, wit Γ A rA -> exists rc, wit Γ' c rc /\ elt (Γ', E', rc) (Γ, E, rA)) ->
  exists g', InvT m (Dcompare Γv' c s' w1 w2) g' Γ' E' /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h k hE h1 h2 hA. pose proof (it_body _ _ _ _ _ h) as (rA & wA & b).
  destruct b as [(_ & t & [r1 [x1 l1]] & [r2 [x2 l2]])|(k' & _)]; [|congruence].
  destruct (h1 r1 x1) as [r1' [y1 m1]], (h2 r2 x2) as [r2' [y2 m2]], (hA rA wA) as [rc [yc mc]].
  exists (gset g (celt Γ' E' r1') (celt Γ' E' r2') (Some (Γ', E', rc)) None 10 0). split.
  - constructor; cbn.
    + apply good_intro; cbn; [eapply wit_good; eassumption|eapply wit_good; eassumption|eapply wit_good_some; eassumption|exact I].
    + exact (it_mode _ _ _ _ _ h).
    + reflexivity.
    + exact hE.
    + reflexivity.
    + exists rc. split; [exact yc|]. left. split; [reflexivity|]. split; [reflexivity|].
      split; [exists r1'; split; [exact y1|apply oele_refl]|exists r2'; split; [exact y2|apply oele_refl]].
  - apply mu_lt_tau; cbn.
    + reflexivity.
    + eapply oele_trans; eassumption.
    + eapply oele_trans; eassumption.
    + rewrite t. exact mc.
Qed.

Lemma edge_compare_eqappr m Γv A s v1 v2 g Γ E rec :
  InvT m (Dcompare Γv A s v1 v2) g Γ E -> g.(g_kind) = 10 ->
  exists g', InvT m (Deqappr rec Γv v1 v2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h k. pose proof (it_body _ _ _ _ _ h) as (rA & wA & b).
  destruct b as [(_ & t & s1 & s2)|(k' & _)]; [|congruence].
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None 8 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; auto.
    + exact (it_mode _ _ _ _ _ h).
    + exact (it_E _ _ _ _ _ h).
  - apply mu_lt_tau; fin.
Qed.

(** The [own] clause along the reduction (WP-Q Q5): a witness [⪯] a reduced
    value's own witness keeps the clause if it stays bare with it; one strictly
    below a non-bare witness is strictly below [own]. *)
Lemma own_le_le {Γ E r r' o} : own_le Γ E r o -> ele (Γ, E, r') (Γ, E, r) -> (bare E r -> bare E r') ->
  own_le Γ E r' o.
Proof. destruct o as [e|]; cbn; intros h l b; [eapply ele_trans; eassumption|exact (b h)]. Qed.

Lemma own_le_lt {Γ E r r' o} : own_le Γ E r o -> ~ bare E r -> elt (Γ, E, r') (Γ, E, r) ->
  otop_lt (OBot (QElt wfΣ hNorm hInj hComparison sn)) (Some (Some (Γ, E, r'))) (Some o).
Proof. destruct o as [e|]; cbn; intros h nb l; [eapply elt_ele_elt; eassumption|exact (nb h)]. Qed.

Definition reduce_val (c : drcall) : option tvalue :=
  match c with Dreduce _ _ w | Dquot _ w _ | Dsingleton _ _ w _ | Dqnode _ w => Some w | _ => None end.

(** The child of a reduce call with the parent's sides and a given [own]. *)
Lemma reduce_child_own {m c c' g Γ E v'} r' (o : option ecterm) (k : nat) :
  InvT m c g Γ E -> reduce_call c' = true -> wit Γ v' r' ->
  opt_good (QElt wfΣ hNorm hInj hComparison sn) o -> own_le Γ E r' o ->
  reduce_val c' = Some v' -> k = kind_of false c' -> len_of c' = 0 ->
  InvT m c' (gset g g.(g_c1) g.(g_c2) None (Some o) k 0) Γ E.
Proof.
  intros h rc w go lo e ek el. destruct (inv_good h) as (G1 & G2 & G3 & G4). constructor; cbn.
  - apply good_intro; cbn; auto.
  - exact (it_mode _ _ _ _ _ h).
  - symmetry; exact el.
  - exact (it_E _ _ _ _ _ h).
  - congruence.
  - destruct c'; cbn in e; try discriminate; injection e as ->; cbn; subst k;
      (split; [reflexivity|split; [reflexivity|exists r', o; split; [reflexivity|split; [exact w|exact lo]]]]).
Qed.

(** A reduce call to a reduce call whose value is strictly below, at a non-bare
    witness: [own] strictly down. *)
Lemma edge_own_lt {m c g Γ E v} Γv d v' :
  InvT m c g Γ E -> reduce_val c = Some v ->
  (forall r, wit Γ v r -> ~ bare E r /\ exists r', wit Γ v' r' /\ elt (Γ, E, r') (Γ, E, r)) ->
  exists g', InvT m (Dreduce Γv d v') g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h ev hv. destruct (inv_reduce h ev) as (k & t & r & o & eo & w1 & l).
  destruct (hv r w1) as [nb [r' [w' l']]].
  eexists. split; [exact (reduce_child (c' := Dreduce Γv d v') r' 1 h eq_refl w' eq_refl eq_refl eq_refl)|].
  apply mu_lt_own; try fin. cbn. rewrite eo. exact (own_le_lt l nb l').
Qed.

(** A reduce call to a reduce call of smaller kind whose value is [⪯] (and stays
    bare with it): [own] kept, kind down. *)
Lemma edge_own_le {m c c' g Γ E v v'} :
  InvT m c g Γ E -> reduce_val c = Some v -> reduce_call c' = true -> reduce_val c' = Some v' ->
  len_of c' = 0 -> kind_of false c' < kind_of false c ->
  (forall r, wit Γ v r -> exists r', wit Γ v' r' /\ ele (Γ, E, r') (Γ, E, r) /\ (bare E r -> bare E r')) ->
  exists g', InvT m c' g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h ev rc ev' el lt hv. destruct (inv_reduce h ev) as (k & t & r & o & eo & w1 & l).
  destruct (hv r w1) as [r' [w' [l' b']]].
  destruct (inv_good h) as (G1 & G2 & G3 & G4). rewrite eo in G4.
  eexists. split; [exact (reduce_child_own (c' := c') r' o (kind_of false c') h rc w' G4 (own_le_le l l' b') ev' eq_refl el)|].
  apply mu_lt_kind; fin.
Qed.

(** [Dreduce v → Dreduce v'] after a δ step on a flex view (D4), or after a
    quotient step ([Dquot]'s answer, WP-Q Q5): strict. *)
Lemma edge_reduce_reduce m Γv d v v' g Γ E :
  InvT m (Dreduce Γv d v) g Γ E ->
  (forall r, wit Γ v r -> ~ bare E r /\ exists r', wit Γ v' r' /\ elt (Γ, E, r') (Γ, E, r)) ->
  exists g', InvT m (Dreduce Γv d v') g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h hv. exact (edge_own_lt Γv d v' h eq_refl hv). Qed.

(** [Dreduce w → Dsingleton w0] (at either [d], D7): [w0] a reduct, kind down. *)
Lemma edge_reduce_singleton m Γv d w w0 hK g Γ E :
  InvT m (Dreduce Γv d w) g Γ E ->
  (forall r, wit Γ w r -> exists r', wit Γ w0 r' /\ ele (Γ, E, r') (Γ, E, r) /\ (bare E r -> bare E r')) ->
  exists g', InvT m (Dsingleton Γv d w0 hK) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h hv. exact (edge_own_le (c' := Dsingleton Γv d w0 hK) h eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia) hv). Qed.

(** [Dreduce w → Dquot w0] (WP-Q Q5, §2.14 U7): [w0] a reduct, kind down. *)
Lemma edge_reduce_quot m Γv d w w0 hK g Γ E :
  InvT m (Dreduce Γv d w) g Γ E ->
  (forall r, wit Γ w r -> exists r', wit Γ w0 r' /\ ele (Γ, E, r') (Γ, E, r) /\ (bare E r -> bare E r')) ->
  exists g', InvT m (Dquot Γv w0 hK) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h hv. exact (edge_own_le (c' := Dquot Γv w0 hK) h eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia) hv). Qed.

(** [Dquot w → Dreduce true a], the matched node (WP-Q Q5, §2.14 U7 and risk
    (viii)): the node is a bare η-variable (⊥) or strictly below the
    eliminator spine's witness, which is not bare. *)
Lemma edge_quot_node m Γv w hK a g Γ E :
  InvT m (Dquot Γv w hK) g Γ E ->
  (forall r, wit Γ w r -> ~ bare E r /\ exists ra, wit Γ a ra /\ (bare E ra \/ elt (Γ, E, ra) (Γ, E, r))) ->
  exists g', InvT m (Dreduce Γv true a) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hv. destruct (inv_reduce h eq_refl) as (k & t & r & o & eo & w1 & l).
  destruct (hv r w1) as [nb [ra [wa [ba|la]]]].
  - eexists. split; [exact (reduce_child_own (c' := Dreduce Γv true a) ra None 1 h eq_refl wa I ba eq_refl eq_refl eq_refl)|].
    apply mu_lt_own; try fin. cbn. rewrite eo. destruct o as [e|]; [exact I|exact (nb l)].
  - eexists. split; [exact (reduce_child (c' := Dreduce Γv true a) ra 1 h eq_refl wa eq_refl eq_refl eq_refl)|].
    apply mu_lt_own; try fin. cbn. rewrite eo. exact (own_le_lt l nb la).
Qed.

(** WP-Q Q7: the node check [Dqnode].  [Dqnode a → Dreduce true a]: the same value, kind down. *)
Lemma edge_qnode_reduce m Γv a g Γ E :
  InvT m (Dqnode Γv a) g Γ E -> exists g', InvT m (Dreduce Γv true a) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h. apply (edge_own_le (c' := Dreduce Γv true a) h eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)).
  intros r hr. exists r. split; [exact hr|]. split; [apply ele_refl|exact (fun b => b)].
Qed.

(** [Dqnode a → Dqnode b], the node of [a]'s reduced spine: a bare η-variable (⊥) or strictly below
    [a]'s witness, which is not bare (as [edge_quot_node]). *)
Lemma edge_qnode_qnode m Γv a b g Γ E :
  InvT m (Dqnode Γv a) g Γ E ->
  (forall r, wit Γ a r -> ~ bare E r /\ exists rb, wit Γ b rb /\ (bare E rb \/ elt (Γ, E, rb) (Γ, E, r))) ->
  exists g', InvT m (Dqnode Γv b) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hv. destruct (inv_reduce h eq_refl) as (k & t & r & o & eo & w1 & l).
  destruct (hv r w1) as [nb [rb [wb [bb|lb]]]].
  - eexists. split; [exact (reduce_child_own (c' := Dqnode Γv b) rb None 2 h eq_refl wb I bb eq_refl eq_refl eq_refl)|].
    apply mu_lt_own; try fin. cbn. rewrite eo. destruct o as [e|]; [exact I|exact (nb l)].
  - eexists. split; [exact (reduce_child (c' := Dqnode Γv b) rb 2 h eq_refl wb eq_refl eq_refl eq_refl)|].
    apply mu_lt_own; try fin. cbn. rewrite eo. exact (own_le_lt l nb lb).
Qed.

(** A side call ([Deqwhnf]/[Dneutral]: its rejection, [vreject_t]) to [Dqnode a] for a witnessed
    node: [own] from ⊤ to an element. *)
Lemma edge_side_qnode {m c g Γ E v1 v2} Γv a ra :
  InvT m c g Γ E -> side_call c = Some (v1, v2) -> wit Γ a ra ->
  exists g', InvT m (Dqnode Γv a) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h e wa. destruct (inv_side h e) as (k & t & o & _ & _).
  eexists. split; [exact (reduce_child (c' := Dqnode Γv a) ra 2 h eq_refl wa eq_refl eq_refl eq_refl)|].
  apply mu_lt_own; fin.
Qed.

(** [Dcompare] (its type test, [vqok_t]) to [Dqnode a] for a witnessed node of the reduced type. *)
Lemma edge_compare_qnode m Γv A s v1 v2 g Γ E Γv' a ra :
  InvT m (Dcompare Γv A s v1 v2) g Γ E -> wit Γ a ra ->
  exists g', InvT m (Dqnode Γv' a) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h wa. pose proof (it_body _ _ _ _ _ h) as (rA & wA & b). pose proof (it_own _ _ _ _ _ h eq_refl) as o.
  eexists. split; [exact (reduce_child (c' := Dqnode Γv' a) ra 2 h eq_refl wa eq_refl eq_refl eq_refl)|].
  destruct b as [(k & t & _)|(k & t & _)].
  - apply mu_lt_tau; fin.
  - apply mu_lt_own; fin.
Qed.

(** THE SINGLETON EDGE, isolated (plan §2.6 D3 + D5; addendum 3 / [SN_k]
    pending the user): [Dsingleton → Dreduce b], the reduct [b] strictly
    below the reduced value (the field-less branch body, an immediate
    subterm of the case at the top of the spine). *)
Lemma edge_singleton_reduce m Γv d w hK b g Γ E :
  InvT m (Dsingleton Γv d w hK) g Γ E ->
  (forall r, wit Γ w r -> ~ bare E r /\ exists r', wit Γ b r' /\ elt (Γ, E, r') (Γ, E, r)) ->
  exists g', InvT m (Dreduce Γv d b) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h hv. exact (edge_own_lt Γv d b h eq_refl hv). Qed.

(** [Dsingleton → Dtypes vl vr], the guard (D2): the mode drops. *)
Lemma edge_singleton_guard Γv d w hK g Γ E Γv' vl vr Γ' E' rl rr :
  InvT true (Dsingleton Γv d w hK) g Γ E -> eassum E' Γ' -> wit Γ' vl rl -> wit Γ' vr rr ->
  exists g', InvT false (Dtypes Γv' vl vr) g' Γ' E' /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hE wl wr.
  exists (mkGhost 0 (celt Γ' E' rl) (celt Γ' E' rr) None None 9 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; [eapply wit_good; eassumption|eapply wit_good; eassumption|exact I|exact I].
    + split; [reflexivity|]. split; [reflexivity|].
      split; [exists rl; split; [exact wl|apply oele_refl]|exists rr; split; [exact wr|apply oele_refl]].
  - apply mu_lt_mode. cbn. rewrite (it_mode _ _ _ _ _ h). lia.
Qed.

(** [Deqappr → Dreduce vᵢ]: [own] from ⊤. *)
Lemma edge_eqappr_reduce m rec Γv v1 v2 v g Γ E :
  InvT m (Deqappr rec Γv v1 v2) g Γ E -> v = v1 \/ v = v2 ->
  exists g', InvT m (Dreduce Γv false v) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h ev. destruct (inv_side h eq_refl) as (k & t & o & [r1 [w1 _]] & [r2 [w2 _]]).
  assert (w : exists r, wit Γ v r) by (destruct ev; subst; eauto). destruct w as [r w].
  eexists. split; [exact (reduce_child (c' := Dreduce Γv false v) r 1 h eq_refl w eq_refl eq_refl eq_refl)|].
  apply mu_lt_own; fin.
Qed.

(** [Deqappr → Deqwhnf w₁ w₂]: the weak heads are reducts ([core_reds]). *)
Lemma edge_eqappr_eqwhnf m rec Γv v1 v2 w1 w2 hK1 hK2 g Γ E :
  InvT m (Deqappr rec Γv v1 v2) g Γ E ->
  (forall r, wit Γ v1 r -> exists r', wit Γ w1 r' /\ oele (celt Γ E r') (celt Γ E r)) ->
  (forall r, wit Γ v2 r -> exists r', wit Γ w2 r' /\ oele (celt Γ E r') (celt Γ E r)) ->
  exists g', InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h h1 h2. destruct (inv_side h eq_refl) as (k & t & o & [r1 [x1 l1]] & [r2 [x2 l2]]).
  destruct (h1 r1 x1) as [r1' [y1 m1]], (h2 r2 x2) as [r2' [y2 m2]].
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None 7 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; auto.
    + exact (it_mode _ _ _ _ _ h).
    + exact (it_E _ _ _ _ _ h).
    + split; [reflexivity|]. split; [reflexivity|].
      split; [exists r1'; split; [exact y1|eapply oele_trans; eassumption]|exists r2'; split; [exact y2|eapply oele_trans; eassumption]].
  - apply mu_lt_kind; fin.
Qed.

(** [Deqwhnf → Dreduce w'] after a strict [unfold1] of one side (flex):
    that side's element is strictly below; [C] decreases. *)
Lemma edge_eqwhnf_reduce m rec Γv w1 w2 hK1 hK2 w' (left : bool) g Γ E :
  InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E ->
  (forall r, wit Γ (if left then w1 else w2) r -> exists r', wit Γ w' r' /\ oelt (celt Γ E r') (celt Γ E r)) ->
  exists g', InvT m (Dreduce Γv false w') g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hv. destruct (inv_side h eq_refl) as (k & t & o & [r1 [x1 l1]] & [r2 [x2 l2]]).
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  destruct (hv (if left then r1 else r2) ltac:(destruct left; assumption)) as [r' [y m']].
  exists (gset g (if left then celt Γ E r' else g.(g_c1)) (if left then g.(g_c2) else celt Γ E r')
            None (Some (Some (Γ, E, r'))) 1 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; [destruct left; [eapply wit_good; eassumption|auto]|destruct left; [auto|eapply wit_good; eassumption]|exact I|eapply wit_good_some; eassumption].
    + exact (it_mode _ _ _ _ _ h).
    + exact (it_E _ _ _ _ _ h).
    + discriminate.
    + split; [reflexivity|]. split; [reflexivity|]. exists r', (Some (Γ, E, r')). split; [reflexivity|]. split; [exact y|apply ele_refl].
  - apply mu_lt_C; cbn; [reflexivity|]. destruct left; unfold plt.
    + split; [eapply oele_trans; [apply oelt_oele; exact m'|exact l1]|]. split; [apply oele_refl|].
      left. eapply oelt_le_lt; eassumption.
    + split; [apply oele_refl|]. split; [eapply oele_trans; [apply oelt_oele; exact m'|exact l2]|].
      right. eapply oelt_le_lt; eassumption.
Qed.

(** [Deqwhnf w₁ w₂ → Deqwhnf w₁'' w₂] (or the right side): strict on one side. *)
Lemma edge_eqwhnf_eqwhnf m rec Γv w1 w2 hK1 hK2 w1' w2' hK1' hK2' (left : bool) g Γ E :
  InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E ->
  (if left then w2' = w2 else w1' = w1) ->
  (forall r, wit Γ (if left then w1 else w2) r ->
     exists r', wit Γ (if left then w1' else w2') r' /\ oelt (celt Γ E r') (celt Γ E r)) ->
  exists g', InvT m (Deqwhnf rec Γv w1' w2' hK1' hK2') g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h ew hv. destruct (inv_side h eq_refl) as (k & t & o & [r1 [x1 l1]] & [r2 [x2 l2]]).
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  destruct (hv (if left then r1 else r2) ltac:(destruct left; assumption)) as [r' [y m']].
  exists (gset g (if left then celt Γ E r' else g.(g_c1)) (if left then g.(g_c2) else celt Γ E r')
            None None 7 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; [destruct left; [eapply wit_good; eassumption|auto]|destruct left; [auto|eapply wit_good; eassumption]|exact I|exact I].
    + exact (it_mode _ _ _ _ _ h).
    + exact (it_E _ _ _ _ _ h).
    + split; [reflexivity|]. split; [reflexivity|]. destruct left; subst.
      * split; [exists r'; split; [exact y|apply oele_refl]|exists r2; split; assumption].
      * split; [exists r1; split; assumption|exists r'; split; [exact y|apply oele_refl]].
  - apply mu_lt_C; cbn; [reflexivity|]. destruct left; unfold plt.
    + split; [eapply oele_trans; [apply oelt_oele; exact m'|exact l1]|]. split; [apply oele_refl|].
      left. eapply oelt_le_lt; eassumption.
    + split; [apply oele_refl|]. split; [eapply oele_trans; [apply oelt_oele; exact m'|exact l2]|].
      right. eapply oelt_le_lt; eassumption.
Qed.

(** *** The wrappers *)

(** A side call spawns a wrapper ([Dtelescope]: D1's [veta], [Dneutral]'s
    inductive/constructor arguments, the case parameters and indices;
    [Dblock]; [Dframes]) with its own sides as ghost sides: kind down. *)
Lemma wrapper_child {m c c' g Γ E v1 v2} (k : nat) :
  InvT m c g Γ E -> side_call c = Some (v1, v2) -> k < kind_of false c ->
  reduce_call c' = false ->
  inv_body Γ E c' (gset g g.(g_c1) g.(g_c2) None None k (len_of c')) ->
  exists g', InvT m c' g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h e lt rc b. destruct (inv_side h e) as (kk & t & o & _ & _).
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None k (len_of c')). split.
  - constructor; [|exact (it_mode _ _ _ _ _ h)|reflexivity|exact (it_E _ _ _ _ _ h)|intros; reflexivity|exact b].
    apply good_intro; cbn; auto.
  - apply mu_lt_kind; fin.
Qed.

Lemma edge_side_telescope {m c g Γ E v1 v2} Γv values tel inj j xs ys :
  InvT m c g Γ E -> side_call c = Some (v1, v2) -> 3 < kind_of false c ->
  Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs ys ->
  exists g', InvT m (Dtelescope Γv values tel inj j xs ys) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h e lt f. apply (wrapper_child (c' := Dtelescope Γv values tel inj j xs ys) 3 h e lt eq_refl). cbn. auto. Qed.

Lemma edge_side_block {m c g Γ E v1 v2} Γv m1 m2 :
  InvT m c g Γ E -> side_call c = Some (v1, v2) -> 3 < kind_of false c ->
  block_ok Γ E g.(g_c1) g.(g_c2) m1 m2 ->
  exists g', InvT m (Dblock Γv m1 m2) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h e lt f. apply (wrapper_child (c' := Dblock Γv m1 m2) 3 h e lt eq_refl). cbn. auto. Qed.

Lemma edge_side_frames {m c g Γ E v1 v2} Γv w Kw Kr ty cur K1 K2 pl rty :
  InvT m c g Γ E -> side_call c = Some (v1, v2) -> 4 < kind_of false c ->
  Forall (frame_ok Γ E g.(g_c1)) K1 -> Forall (frame_ok Γ E g.(g_c2)) K2 -> wit Γ ty rty ->
  exists g', InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof. intros h e lt f1 f2 w'. apply (wrapper_child (c' := Dframes Γv w Kw Kr ty cur K1 K2 pl) 4 h e lt eq_refl). cbn. eauto 7. Qed.

(** The wrappers' own facts. *)
Lemma inv_wrapper {m c g Γ E} : InvT m c g Γ E ->
  (match c with Dtelescope _ _ _ _ _ _ _ | Dargs _ _ _ _ _ | Dframes _ _ _ _ _ _ _ _ _ | Dblock _ _ _ => true | _ => false end) = true ->
  g.(g_tau) = None /\ g.(g_own) = None /\ (g.(g_kind) = 3 \/ g.(g_kind) = 4).
Proof.
  intros h e. pose proof (it_body _ _ _ _ _ h) as b.
  assert (o : g.(g_own) = None) by (apply (it_own _ _ _ _ _ h); destruct c; cbn in *; congruence).
  destruct c; cbn in e, b; try discriminate; intuition auto.
Qed.

(** A wrapper's successor on a shorter list, same ghost sides: [len] down. *)
Lemma wrapper_len {m c c' g Γ E} :
  InvT m c g Γ E -> reduce_call c' = false -> len_of c' < len_of c ->
  inv_body Γ E c' (gset g g.(g_c1) g.(g_c2) None None g.(g_kind) (len_of c')) ->
  (match c with Dtelescope _ _ _ _ _ _ _ | Dargs _ _ _ _ _ | Dframes _ _ _ _ _ _ _ _ _ | Dblock _ _ _ => true | _ => false end) = true ->
  exists g', InvT m c' g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h rc lt b w. destruct (inv_wrapper h w) as (t & o & _).
  destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None g.(g_kind) (len_of c')). split.
  - constructor; [|exact (it_mode _ _ _ _ _ h)|reflexivity|exact (it_E _ _ _ _ _ h)|intros; reflexivity|exact b].
    apply good_intro; cbn; auto.
  - apply mu_lt_len; try fin. cbn. rewrite (it_len _ _ _ _ _ h). exact lt.
Qed.

Lemma edge_frames_frames m Γv w Kw Kr ty cur K1 K2 pl Kw' Kr' ty' cur' K1' K2' rty g Γ E :
  InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g Γ E -> #|K1'| < #|K1| ->
  Forall (frame_ok Γ E g.(g_c1)) K1' -> Forall (frame_ok Γ E g.(g_c2)) K2' -> wit Γ ty' rty ->
  exists g', InvT m (Dframes Γv w Kw' Kr' ty' cur' K1' K2' pl) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h lt f1 f2 w'. pose proof (it_body _ _ _ _ _ h) as (k & _).
  apply (wrapper_len (c' := Dframes Γv w Kw' Kr' ty' cur' K1' K2' pl) h eq_refl lt); [|reflexivity]. cbn. rewrite k. eauto 7.
Qed.

Lemma edge_args_args m Γv ty cur x xs y ys ty2 cur2 rty g Γ E :
  InvT m (Dargs Γv ty cur (x :: xs) (y :: ys)) g Γ E -> wit Γ ty2 rty ->
  exists g', InvT m (Dargs Γv ty2 cur2 xs ys) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h w'. pose proof (it_body _ _ _ _ _ h) as (k & t & f & _). inversion f; subst.
  apply (wrapper_len (c' := Dargs Γv ty2 cur2 xs ys) h eq_refl); [cbn; lia| |reflexivity]. cbn. rewrite k. eauto 7.
Qed.

Lemma edge_telescope_telescope m Γv values tel inj j xs ys values' tel' inj' j' xs' ys' g Γ E :
  InvT m (Dtelescope Γv values tel inj j xs ys) g Γ E -> #|tel'| < #|tel| ->
  Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs' ys' ->
  exists g', InvT m (Dtelescope Γv values' tel' inj' j' xs' ys') g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h lt f. pose proof (it_body _ _ _ _ _ h) as (k & _).
  apply (wrapper_len (c' := Dtelescope Γv values' tel' inj' j' xs' ys') h eq_refl lt); [|reflexivity]. cbn. rewrite k. eauto 7.
Qed.

(** [Dframes → Dargs]: the application frames' arguments, kind down. *)
Lemma edge_frames_args m Γv w Kw Kr ty cur K1 K2 pl xs ys rty g Γ E :
  InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g Γ E ->
  Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs ys -> wit Γ ty rty ->
  exists g', InvT m (Dargs Γv ty cur xs ys) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h f w'. destruct (inv_wrapper h eq_refl) as (t & o & _).
  pose proof (it_body _ _ _ _ _ h) as (k & _). destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None 3 #|xs|). split.
  - constructor; [|exact (it_mode _ _ _ _ _ h)|reflexivity|exact (it_E _ _ _ _ _ h)|reflexivity|].
    + apply good_intro; cbn; auto.
    + cbn. eauto 7.
  - apply mu_lt_kind; fin.
Qed.

(** [Dframes → Dtelescope]: a case frame pair's parameters and indices, kind down. *)
Lemma edge_frames_telescope m Γv w Kw Kr ty cur K1 K2 pl Γv' values tel inj j xs ys g Γ E :
  InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g Γ E ->
  Forall2 (pos_ok Γ E g.(g_c1) g.(g_c2)) xs ys ->
  exists g', InvT m (Dtelescope Γv' values tel inj j xs ys) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h f. destruct (inv_wrapper h eq_refl) as (t & o & _).
  pose proof (it_body _ _ _ _ _ h) as (k & _). destruct (inv_good h) as (G1 & G2 & G3 & G4).
  exists (gset g g.(g_c1) g.(g_c2) None None 3 #|tel|). split.
  - constructor; [|exact (it_mode _ _ _ _ _ h)|reflexivity|exact (it_E _ _ _ _ _ h)|reflexivity|].
    + apply good_intro; cbn; auto.
    + cbn. eauto 7.
  - apply mu_lt_kind; fin.
Qed.

(** [Dframes → Dreduce ty], [Dargs → Dreduce ty]: [own] from ⊤. *)
Lemma edge_wrapper_reduce {m c g Γ E} Γv ty rty :
  InvT m c g Γ E ->
  (match c with Dargs _ _ _ _ _ | Dframes _ _ _ _ _ _ _ _ _ => true | _ => false end) = true ->
  wit Γ ty rty ->
  exists g', InvT m (Dreduce Γv true ty) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h e w. assert (e' : (match c with Dtelescope _ _ _ _ _ _ _ | Dargs _ _ _ _ _ | Dframes _ _ _ _ _ _ _ _ _ | Dblock _ _ _ => true | _ => false end) = true)
    by (destruct c; cbn in *; congruence).
  destruct (inv_wrapper h e') as (t & o & _).
  eexists. split; [exact (reduce_child (c' := Dreduce Γv true ty) rty 1 h eq_refl w eq_refl eq_refl eq_refl)|].
  apply mu_lt_own; fin.
Qed.

(** A compared position of a wrapper: strict [C] (a non-leaf [Dcompare]
    with its declared type as [τ]), or two bare η-variables (the D6 leaf,
    kind 3 → 2). *)
Lemma edge_pos_compare {m c g Γ E} Γv dom s x y rd :
  InvT m c g Γ E ->
  (match c with Dtelescope _ _ _ _ _ _ _ | Dargs _ _ _ _ _ => true | _ => false end) = true ->
  pos_ok Γ E g.(g_c1) g.(g_c2) x y -> wit Γ dom rd ->
  exists g', InvT m (Dcompare Γv dom s x y) g' Γ E /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h e [r1 [r2 [w1 [w2 p]]]] wd.
  assert (e' : (match c with Dtelescope _ _ _ _ _ _ _ | Dargs _ _ _ _ _ | Dframes _ _ _ _ _ _ _ _ _ | Dblock _ _ _ => true | _ => false end) = true)
    by (destruct c; cbn in *; congruence).
  destruct (inv_wrapper h e') as (t & o & _).
  assert (k : g.(g_kind) = 3) by (pose proof (it_body _ _ _ _ _ h) as b; destruct c; cbn in e, b; try discriminate; apply b).
  destruct p as [[b1 b2]|p].
  - exists (gset g None None None None 2 0). split.
    + constructor; cbn; auto.
      * apply good_intro; cbn; exact I.
      * exact (it_mode _ _ _ _ _ h).
      * exact (it_E _ _ _ _ _ h).
      * exists rd. split; [exact wd|]. right. split; [reflexivity|]. split; [reflexivity|]. eauto 7.
    + apply mu_lt_kind; fin.
  - exists (gset g (celt Γ E r1) (celt Γ E r2) (Some (Γ, E, rd)) None 10 0). split.
    + constructor; cbn; auto.
      * apply good_intro; cbn; [eapply wit_good; eassumption|eapply wit_good; eassumption|eapply wit_good_some; eassumption|exact I].
      * exact (it_mode _ _ _ _ _ h).
      * exact (it_E _ _ _ _ _ h).
      * exists rd. split; [exact wd|]. left. split; [reflexivity|]. split; [reflexivity|].
        split; [exists r1; split; [exact w1|apply oele_refl]|exists r2; split; [exact w2|apply oele_refl]].
    + apply mu_lt_C; [reflexivity|exact p].
Qed.

(** Strict [C] (a subterm descent: Π domains and codomains, case predicates,
    scrutinees and branches, block types and bodies), any parent, possibly
    under binders ([Γ'], [E'] with the new levels not η-variables). *)
Lemma edge_strict_types {m c g Γ E} Γv' A B Γ' E' r1 r2 :
  InvT m c g Γ E -> eassum E' Γ' -> wit Γ' A r1 -> wit Γ' B r2 ->
  plt (celt Γ' E' r1) (celt Γ' E' r2) g.(g_c1) g.(g_c2) ->
  exists g', InvT m (Dtypes Γv' A B) g' Γ' E' /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hE w1 w2 p.
  exists (gset g (celt Γ' E' r1) (celt Γ' E' r2) None None 9 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; [eapply wit_good; eassumption|eapply wit_good; eassumption|exact I|exact I].
    + exact (it_mode _ _ _ _ _ h).
    + split; [reflexivity|]. split; [reflexivity|].
      split; [exists r1; split; [exact w1|apply oele_refl]|exists r2; split; [exact w2|apply oele_refl]].
  - apply mu_lt_C; [reflexivity|exact p].
Qed.

Lemma edge_strict_compare {m c g Γ E} Γv' A s x y Γ' E' rA r1 r2 :
  InvT m c g Γ E -> eassum E' Γ' -> wit Γ' A rA -> wit Γ' x r1 -> wit Γ' y r2 ->
  plt (celt Γ' E' r1) (celt Γ' E' r2) g.(g_c1) g.(g_c2) ->
  exists g', InvT m (Dcompare Γv' A s x y) g' Γ' E' /\ mu_lt wfΣ hNorm hInj hComparison sn g' g.
Proof.
  intros h hE wA w1 w2 p.
  exists (gset g (celt Γ' E' r1) (celt Γ' E' r2) (Some (Γ', E', rA)) None 10 0). split.
  - constructor; cbn; auto.
    + apply good_intro; cbn; [eapply wit_good; eassumption|eapply wit_good; eassumption|eapply wit_good_some; eassumption|exact I].
    + exact (it_mode _ _ _ _ _ h).
    + exists rA. split; [exact wA|]. left. split; [reflexivity|]. split; [reflexivity|].
      split; [exists r1; split; [exact w1|apply oele_refl]|exists r2; split; [exact w2|apply oele_refl]].
  - apply mu_lt_C; [reflexivity|exact p].
Qed.

End Total.

(** ** 4. From reduction of witnesses to the element orders

    The forward facts the edges consume, from the reduct-form clauses
    ([VGReduct.rred] = [reds_a], [rred1] = one step then [reds_a]). *)

Section Bridge.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

(** [rred_k]: the kernel's reduction [red1a_k*] (§2.13 K6'); the reduct-form
    clauses ([reds_a], over [red1a]) feed it by [rk_red1a]. *)
Definition rred_k (Γ : context) : term -> term -> Prop := clos_refl_trans term (fun a b => ∥ red1a_k Σ Γ a b ∥).

Lemma reds_crt {Γ r r'} : ValueRep.reds_a Σ Γ r r' -> rred_k Γ r r'.
Proof.
  induction 1 as [t|t u w s _ IH]; [apply rt_refl|].
  eapply rt_trans; [apply rt_step; constructor; apply rk_red1a; exact s|exact IH].
Qed.

Lemma rred_k_trans {Γ r1 r2 r3} : rred_k Γ r1 r2 -> rred_k Γ r2 r3 -> rred_k Γ r1 r3.
Proof. intros h1 h2. exact (rt_trans _ _ _ _ _ h1 h2). Qed.

Lemma rred_rred_k {Γ r r'} : ∥ ValueRep.reds_a Σ Γ r r' ∥ -> rred_k Γ r r'.
Proof. intros [h]. exact (reds_crt h). Qed.

(** [rred_kn]: the typed kernel chain (W3a-R3) — [Red1aNb.red1a_kn] steps (the quotient and
    singleton steps, and [red1a_nb]) and [rredc] steps (a [reds_a] chain carrying its conversion).
    It projects to [rred_k] ([rred_kn_rred_k]: the measure stays on [red1a_k]) and keeps the type
    with no [GuardRed1Stable] ([rred_kn_cumul]: [Red1aNb.red1a_kn_cumul] and [rredc_conv]). *)
Definition rred_kn (Γ : context) : term -> term -> Prop :=
  clos_refl_trans term (fun a b => ∥ Red1aNb.red1a_kn Σ Γ a b ∥ \/ ValueTypedChain.rredc (Σ := Σ) Γ a b).

Lemma rred_kn_rred_k {Γ r r'} : rred_kn Γ r r' -> rred_k Γ r r'.
Proof.
  induction 1 as [a b [[s]|rr]|a|a b c _ IH1 _ IH2].
  - apply rt_step. constructor. exact (Red1aNb.red1a_kn_k Σ Γ a b s).
  - exact (rred_rred_k (ValueTypedChain.rredc_reds_a rr)).
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

Lemma rredc_rred_kn {Γ r r'} : ValueTypedChain.rredc (Σ := Σ) Γ r r' -> rred_kn Γ r r'.
Proof. intros rr. apply rt_step. right. exact rr. Qed.

Lemma red1a_kn_rred_kn {Γ r r'} : ∥ Red1aNb.red1a_kn Σ Γ r r' ∥ -> rred_kn Γ r r'.
Proof. intros s. apply rt_step. left. exact s. Qed.

Lemma rred_kn_trans {Γ r1 r2 r3} : rred_kn Γ r1 r2 -> rred_kn Γ r2 r3 -> rred_kn Γ r1 r3.
Proof. intros h1 h2. exact (rt_trans _ _ _ _ _ h1 h2). Qed.

(** [rred_kn] is conversion and keeps the type, with no guard hypothesis. *)
Lemma rred_kn_cumul {Γ r r' T} : typing Σ Γ r T -> rred_kn Γ r r' ->
  ∥ cumulSpec0 typing Σ Γ Conv r r' T ∥ /\ ∥ typing Σ Γ r' T ∥.
Proof.
  intros h H. apply clos_rt_rt1n_iff in H. induction H as [x|x y z s _ IH] in T, h |- *.
  - split; constructor; [exact (cumul_Refl typing Σ Γ Conv x T h)|exact h].
  - assert (c : ∥ cumulSpec0 typing Σ Γ Conv x y T ∥).
    { destruct s as [[s]|rr].
      - constructor. exact (Red1aNb.red1a_kn_cumul wfΣ hInj Γ x y T h s).
      - destruct (ValueTypedChain.rredc_conv rr h) as [[_ c]]. constructor. exact c. }
    destruct c as [c].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hy.
    destruct (IH T hy) as [[c'] hz]. split; [|exact hz]. constructor.
    exact (cumul_Trans typing Σ Γ Conv x y z T (wf_local_closed_context (typing_wf_local h)) c c').
Qed.

Lemma rred_kn_typing {Γ r r' T} : typing Σ Γ r T -> rred_kn Γ r r' -> ∥ typing Σ Γ r' T ∥.
Proof. intros h H. exact (proj2 (rred_kn_cumul h H)). Qed.

(** A frame closed under [red1a_kn] and [rredc] steps is closed under [rred_kn]
    (the frames of [ValueTreeDomain.xframes_of]: [red1a_kn]'s congruences and
    [ValueTypedFrame.rredc_*]). *)
Lemma ctx_rred_kn {Γ} (C : term -> term) :
  (forall a b, ∥ Red1aNb.red1a_kn Σ Γ a b ∥ -> ∥ Red1aNb.red1a_kn Σ Γ (C a) (C b) ∥) ->
  (forall a b, ValueTypedChain.rredc (Σ := Σ) Γ a b -> ValueTypedChain.rredc (Σ := Σ) Γ (C a) (C b)) ->
  forall a b, rred_kn Γ a b -> rred_kn Γ (C a) (C b).
Proof.
  intros hK hC a b H. induction H as [a b [s|rr]|a|a b c _ IH1 _ IH2].
  - apply rt_step. left. exact (hK _ _ s).
  - apply rt_step. right. exact (hC _ _ rr).
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(** One [red1a_k] step, then [red1a_k*]: the strict chain of a quotient or
    singleton step (WP-Q Q5, review F7). *)
Definition rred_k1 (Γ : context) (r r' : term) : Prop := exists r1, ∥ red1a_k Σ Γ r r1 ∥ /\ rred_k Γ r1 r'.

Lemma rred_k1_k {Γ r r'} : rred_k1 Γ r r' -> rred_k Γ r r'.
Proof. intros (r1 & s & h). exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ s) h). Qed.

(** An η-variable (an assumption) does not step ([red1a_k_assum]): its reducts are itself. *)
Lemma rred_k_bare {Γ E r r'} : eassum E Γ -> bare E r -> rred_k Γ r r' -> r' = r.
Proof.
  intros hE [i [-> Ei]] H. destruct (hE i Ei) as (d & e & eb).
  apply clos_rt_rt1n_iff in H. destruct H as [|y z [s] _]; [reflexivity|].
  destruct (red1a_k_assum e eb s).
Qed.

Lemma rred_k1_bare {Γ E r r'} : eassum E Γ -> bare E r -> rred_k1 Γ r r' -> False.
Proof.
  intros hE [i [-> Ei]] (r1 & [s] & _). destruct (hE i Ei) as (d & e & eb).
  exact (red1a_k_assum e eb s).
Qed.

Lemma rred_k_ele {Γ E r r'} : ctyped (Σ := Σ) (Γ, r) -> rred_k Γ r r' -> ele (Σ := Σ) (Γ, E, r') (Γ, E, r).
Proof.
  intros ht H. revert ht. induction H as [a b [s]|a|a b c H1 IH1 _ IH2]; intros ht.
  - apply elt_ele, elt_red; [exact (typed_red wfΣ hInj (E := E) ht s)|sq; exact s].
  - apply ele_refl.
  - eapply ele_trans; [exact (IH2 (typed_reds wfΣ hInj (E := E) H1 ht))|exact (IH1 ht)].
Qed.

Lemma rred_k1_elt {Γ E r r'} : ctyped (Σ := Σ) (Γ, r) -> rred_k1 Γ r r' -> elt (Σ := Σ) (Γ, E, r') (Γ, E, r).
Proof.
  intros ht (r1 & [s] & h).
  assert (ht1 : ctyped (Σ := Σ) (Γ, r1)) by exact (typed_red wfΣ hInj (E := E) ht s).
  eapply ele_elt_elt; [exact (rred_k_ele ht1 h)|]. apply elt_red; [exact ht1|sq; exact s].
Qed.

Lemma rred_k1_oelt {Γ E r r'} : eassum E Γ -> ctyped (Σ := Σ) (Γ, r) -> rred_k1 Γ r r' ->
  oelt (Σ := Σ) (cel Σ Γ E r') (cel Σ Γ E r).
Proof.
  intros hE ht (r1 & [s] & h).
  assert (ht1 : ctyped (Σ := Σ) (Γ, r1)) by exact (typed_red wfΣ hInj (E := E) ht s).
  eapply oele_lt_lt; [exact (cel_reds_oele wfΣ hInj hE ht1 h)|exact (cel_red_oelt wfΣ hInj hE ht s)].
Qed.

Lemma rred_ele {Γ E r r'} : ctyped (Σ := Σ) (Γ, r) -> ∥ ValueRep.reds_a Σ Γ r r' ∥ -> ele (Σ := Σ) (Γ, E, r') (Γ, E, r).
Proof. intros ht [h]. exact (rred_k_ele ht (reds_crt h)). Qed.

Lemma rred1_elt {Γ E r r'} : ctyped (Σ := Σ) (Γ, r) ->
  ∥ ∑ r1, EngineSpec.red1a Σ Γ r r1 × ValueRep.reds_a Σ Γ r1 r' ∥ -> elt (Σ := Σ) (Γ, E, r') (Γ, E, r).
Proof.
  intros ht [[r1 [s h]]].
  assert (ht1 : ctyped (Σ := Σ) (Γ, r1)) by exact (typed_red wfΣ hInj (E := E) ht (rk_red1a _ _ _ _ s)).
  eapply ele_elt_elt; [exact (rred_ele ht1 (sq h))|].
  apply elt_red; [exact ht1|sq; apply rk_red1a; exact s].
Qed.

Lemma rred_oele {Γ E r r'} : eassum E Γ -> ctyped (Σ := Σ) (Γ, r) -> ∥ ValueRep.reds_a Σ Γ r r' ∥ ->
  oele (Σ := Σ) (cel Σ Γ E r') (cel Σ Γ E r).
Proof. intros hE ht [h]. exact (cel_reds_oele wfΣ hInj hE ht (reds_crt h)). Qed.

Lemma rred1_oelt {Γ E r r'} : eassum E Γ -> ctyped (Σ := Σ) (Γ, r) ->
  ∥ ∑ r1, EngineSpec.red1a Σ Γ r r1 × ValueRep.reds_a Σ Γ r1 r' ∥ -> oelt (Σ := Σ) (cel Σ Γ E r') (cel Σ Γ E r).
Proof.
  intros hE ht [[r1 [s h]]].
  assert (ht1 : ctyped (Σ := Σ) (Γ, r1)) by exact (typed_red wfΣ hInj (E := E) ht (rk_red1a _ _ _ _ s)).
  eapply oele_lt_lt; [exact (cel_reds_oele wfΣ hInj hE ht1 (reds_crt h))|exact (cel_red_oelt wfΣ hInj hE ht (rk_red1a _ _ _ _ s))].
Qed.

(** The η child's context: the new level is the η-variable. *)
Lemma eassum_eta E Γ d : d.(decl_body) = None -> eassum E Γ -> eassum (Eη E) (Γ ,, d).
Proof.
  intros hd h [|i] e; cbn in e |- *; [exists d; split; [reflexivity|exact hd]|]. exact (h i e).
Qed.

(** Under any other binder (Π codomains, case predicates and branches, block
    bodies): the new levels are no η-variables ([Red1aOrdK.Eshift]). *)
Lemma eassum_shift E Γ Δ : eassum E Γ -> eassum (Eshift #|Δ| E) (Γ ,,, Δ).
Proof.
  intros h i e. unfold Eshift in e. destruct (Nat.ltb_spec i #|Δ|) as [l|l]; [discriminate|].
  destruct (h _ e) as [d [hd hb]]. exists d. split; [|exact hb].
  unfold app_context. rewrite nth_error_app2; [exact hd|exact l].
Qed.

(** (c1) + [rred_oele]: a reduct of the η child's side [lift f · x] has an
    element below [f]'s (the η-image, [cel_eta_ele]). *)
Lemma eta_side_oele {Γ E na s dom na' sA sB A B f r' T} : eassum E Γ ->
  wf_local Σ (Γ ,, vass na s dom) ->
  typing Σ (Γ ,, vass na s dom) (tApp na' sA sB A B (lift0 1 f) (tRel 0)) T ->
  ∥ ValueRep.reds_a Σ (Γ ,, vass na s dom) (tApp na' sA sB A B (lift0 1 f) (tRel 0)) r' ∥ ->
  oele (Σ := Σ) (cel Σ (Γ ,, vass na s dom) (Eη E) r') (cel Σ Γ E f).
Proof.
  intros hE w ht h. eapply oele_trans; [exact (rred_oele (eassum_eta E Γ (vass na s dom) eq_refl hE) (sq (T; ht)) h)|].
  exact (cel_eta_ele w ht).
Qed.

End Bridge.
