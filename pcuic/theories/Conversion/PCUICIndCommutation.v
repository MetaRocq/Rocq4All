(* Distributed under the terms of the MIT license. *)
(** * Consequences of the commutation of a lift with a cumulative inductive type

    The rule [conv_up_Ind] (TO_REVIEW note 118) is the only rule that relates
    two instances of a block with a variance.  This file derives from it the
    two conversions between nodes with no lift at the root that the comparison
    of types needs (TO_REVIEW notes 118.2 and 121):

    - two nodes whose sorts agree, one carrying the arguments of the other
      under lifts, are convertible ([conv_Ind_irr_sort]);
    - two nodes that are both images of a common lower node are convertible
      ([conv_Ind_irr_common]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.

Set Default Goal Selector "!".

Section IndCommutation.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** No lift at the root: the sorts of the two nodes agree. *)
  Lemma conv_Ind_irr_sort Γ i u u' args args' mdecl idecl v :
    wf_local Σ Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    ind_movable i mdecl idecl = true ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    All2 up_shape args args' ->
    wf_sort Σ (idecl.(ind_sort)@[u']) ->
    eq_sort Σ (idecl.(ind_sort)@[u]) (idecl.(ind_sort)@[u']) ->
    convSpec0 typing Σ Γ (tInd i u args) (tInd i u' args') (tSort (idecl.(ind_sort)@[u'])).
  Proof.
    intros wfΓ hd hv hm hu hu' hc ha ha' hsh hws he.
    assert (hty : Σ ;;; Γ |- tInd i u args : tSort (idecl.(ind_sort)@[u]))
      by (eapply type_Ind; tea).
    eapply conv_Trans; [exact (typing_closed_context hty)| |].
    - apply conv_Sym. exact (conv_up_refl _ _ _ _ _ _ hty hws he).
    - eapply conv_up_Ind; tea.
      + now apply eq_leq_sort.
      + reflexivity.
  Qed.

  (** Two images of one lower node. *)
  Lemma conv_Ind_irr_common Γ i u0 u u' args0 args args' mdecl idecl v s' :
    wf_local Σ Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    ind_movable i mdecl idecl = true ->
    consistent_instance_ext Σ mdecl.(ind_universes) u0 ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u0 u ->
    cmp_universe_instance_variance (eq_universe Σ) v u0 u' ->
    ctx_inst (typing Σ) Γ args0 (List.rev (ind_telescope mdecl idecl u0)) ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    All2 up_shape args0 args ->
    All2 up_shape args0 args' ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u0]) s' ->
    eq_sort Σ (idecl.(ind_sort)@[u]) s' ->
    eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
    convSpec0 typing Σ Γ (tInd i u args) (tInd i u' args') (tSort s').
  Proof.
    intros wfΓ hd hv hm hu0 hu hu' hc hc' ha0 ha ha' hsh hsh' hws hle he he'.
    assert (hty : Σ ;;; Γ |- tInd i u0 args0 : tSort (idecl.(ind_sort)@[u0]))
      by (eapply type_Ind; tea).
    eapply conv_Trans; [exact (typing_closed_context hty)| |].
    - apply conv_Sym.
      exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu0 hu hc ha0 ha hsh hws hle he).
    - exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu0 hu' hc' ha0 ha' hsh' hws hle he').
  Qed.
End IndCommutation.

(** ** The join of two instances

    The common instance of two nodes of a cumulative block is the pointwise
    supremum of their instances (TO_REVIEW note 124).  A universe expression
    commutes with the pointwise maximum of two valuations, so every constraint
    valid at both instances is valid at their join. *)
Definition join_instance (u u' : Instance.t) : Instance.t := map2 Universe.sup u u'.

Lemma join_instance_length u u' : #|u| = #|u'| -> #|join_instance u u'| = #|u|.
Proof. intro h. unfold join_instance. rewrite map2_length; lia. Qed.

Lemma nth_join_instance v u u' n :
  #|u| = #|u'| ->
  val v (nth n (join_instance u u') Universe.zero)
  = Nat.max (val v (nth n u Universe.zero)) (val v (nth n u' Universe.zero)).
Proof.
  unfold join_instance.
  induction u in u', n |- *; destruct u'; cbn; intro h; try discriminate.
  - destruct n; cbn; lia.
  - destruct n; cbn.
    + apply val_sup.
    + apply IHu. lia.
Qed.

Lemma val_level_join v u u' (l : Level.t) :
  #|u| = #|u'| ->
  val (subst_instance_valuation (join_instance u u') v) l
  = Nat.max (val (subst_instance_valuation u v) l) (val (subst_instance_valuation u' v) l).
Proof.
  intro h. destruct l; cbn; try lia.
  now apply nth_join_instance.
Qed.

Lemma val_universe_join v u u' (l : Universe.t) :
  #|u| = #|u'| ->
  val (subst_instance_valuation (join_instance u u') v) l
  = Nat.max (val (subst_instance_valuation u v) l) (val (subst_instance_valuation u' v) l).
Proof.
  intro h.
  apply val_caract. split.
  - intros e he.
    pose proof (val_In_le l (subst_instance_valuation u v) e he) as h1.
    pose proof (val_In_le l (subst_instance_valuation u' v) e he) as h2.
    destruct e as [x k]. cbn in *.
    rewrite (val_level_join v u u' x h). lia.
  - destruct (val_In_max l (subst_instance_valuation u v)) as [e1 [hi1 he1]].
    destruct (val_In_max l (subst_instance_valuation u' v)) as [e2 [hi2 he2]].
    pose proof (val_In_le l (subst_instance_valuation u v) e2 hi2) as h21.
    pose proof (val_In_le l (subst_instance_valuation u' v) e1 hi1) as h12.
    destruct (Nat.le_ge_cases (val (subst_instance_valuation u v) l)
                (val (subst_instance_valuation u' v) l)) as [hle|hle].
    + exists e2. split; [exact hi2|].
      destruct e2 as [x k]. cbn in *.
      rewrite (val_level_join v u u' x h). lia.
    + exists e1. split; [exact hi1|].
      destruct e1 as [x k]. cbn in *.
      rewrite (val_level_join v u u' x h). lia.
Qed.

Lemma satisfies_join v u u' cstrs :
  #|u| = #|u'| ->
  satisfies (subst_instance_valuation u v) cstrs ->
  satisfies (subst_instance_valuation u' v) cstrs ->
  satisfies (subst_instance_valuation (join_instance u u') v) cstrs.
Proof.
  intros h h1 h2 c hc.
  specialize (h1 c hc). specialize (h2 c hc).
  destruct h1; depelim h2; constructor; rewrite !(val_universe_join v u u' _ h); lia.
Qed.

Lemma levels_sup_subset a b lvs :
  LevelSet.subset (Universe.levels a) lvs ->
  LevelSet.subset (Universe.levels b) lvs ->
  LevelSet.subset (Universe.levels (Universe.sup a b)) lvs.
Proof.
  intros ha hb.
  apply LevelSet.subset_spec in ha. apply LevelSet.subset_spec in hb.
  apply LevelSet.subset_spec. intros l hl.
  apply Universe.leset_levels_spec in hl. destruct hl as [k hk].
  apply LevelExprSet.union_spec in hk. destruct hk as [hk|hk].
  - apply ha. apply Universe.leset_levels_spec. now exists k.
  - apply hb. apply Universe.leset_levels_spec. now exists k.
Qed.

Lemma consistent_instance_join {cf : checker_flags} lvs φ uctx u u' :
  consistent_instance lvs φ uctx u ->
  consistent_instance lvs φ uctx u' ->
  consistent_instance lvs φ uctx (join_instance u u').
Proof.
  destruct uctx as [|c]; cbn.
  - intros h h'. destruct u; [reflexivity|discriminate].
  - intros [hl [hn hc]] [hl' [hn' hc']].
    assert (hlen : #|u| = #|u'|) by lia.
    split; [|split].
    + clear -hl hl' hlen. unfold join_instance.
      induction u in u', hl, hl', hlen |- *; destruct u'; cbn in *; try discriminate; auto.
      move/andP: hl => [h1 h2]. move/andP: hl' => [h1' h2'].
      apply/andP; split.
      * now apply levels_sup_subset.
      * apply IHu; auto.
    + rewrite join_instance_length; auto.
    + intros v hv.
      apply satisfies_subst_instance_ctr.
      apply satisfies_join; [exact hlen| |].
      * apply satisfies_subst_instance_ctr. exact (hc v hv).
      * apply satisfies_subst_instance_ctr. exact (hc' v hv).
Qed.

Lemma consistent_instance_ext_join {cf : checker_flags} (Σ : global_env_ext) uctx u u' :
  consistent_instance_ext Σ uctx u ->
  consistent_instance_ext Σ uctx u' ->
  consistent_instance_ext Σ uctx (join_instance u u').
Proof. apply consistent_instance_join. Qed.

(** Each instance is below the join, up to the variance: the two agree with it
    wherever the variance compares. *)
Lemma cmp_variance_join_l {cf : checker_flags} φ v u u' :
  cmp_universe_instance_variance (eq_universe φ) v u u' ->
  cmp_universe_instance_variance (eq_universe φ) v u (join_instance u u').
Proof.
  unfold cmp_universe_instance_variance, join_instance.
  induction 1 as [|x y z l l' l'' hxyz hrest IH]; cbn; constructor; auto.
  destruct x; cbn in *; auto.
  all: intros w hw; rewrite val_sup; specialize (hxyz w hw); lia.
Qed.

Lemma cmp_variance_join_r {cf : checker_flags} φ v u u' :
  cmp_universe_instance_variance (eq_universe φ) v u u' ->
  cmp_universe_instance_variance (eq_universe φ) v u' (join_instance u u').
Proof.
  unfold cmp_universe_instance_variance, join_instance.
  induction 1 as [|x y z l l' l'' hxyz hrest IH]; cbn; constructor; auto.
  destruct x; cbn in *; auto.
  all: intros w hw; rewrite val_sup; specialize (hxyz w hw); lia.
Qed.

(** A sort grows from each instance to the join. *)
Lemma leq_sort_join_l {cf : checker_flags} φ (s : sort) u u' :
  #|u| = #|u'| ->
  leq_sort φ (subst_instance_sort u s) (subst_instance_sort (join_instance u u') s).
Proof.
  intro h. destruct s as [| |l]; cbn; auto.
  intros w hw. cbn.
  rewrite !subst_instance_universe_val' (val_universe_join w u u' l h). lia.
Qed.

Lemma leq_sort_join_r {cf : checker_flags} φ (s : sort) u u' :
  #|u| = #|u'| ->
  leq_sort φ (subst_instance_sort u' s) (subst_instance_sort (join_instance u u') s).
Proof.
  intro h. destruct s as [| |l]; cbn; auto.
  intros w hw. cbn.
  rewrite !subst_instance_universe_val' (val_universe_join w u u' l h). lia.
Qed.

Lemma cmp_variance_length {cf : checker_flags} φ v u u' :
  cmp_universe_instance_variance (eq_universe φ) v u u' -> #|u| = #|u'|.
Proof.
  unfold cmp_universe_instance_variance. induction 1; cbn; congruence.
Qed.

(** ** The target of two composed coercions (TO_REVIEW notes 201.24 and
    201.25)

    [cov_join cv u0 u2] agrees with [u2] where [cv] compares and is the
    supremum of [u0] and [u2] at the Irrelevant positions. When [u0] is
    below [u2] at the variance, its valuation is the pointwise maximum of
    those of [u0] and [u2], so it inherits the constraints of both, as the
    join does. *)
Lemma val_universe_pointwise_max v w u u' (l : Universe.t) :
  (forall x : Level.t, val (subst_instance_valuation w v) x
     = Nat.max (val (subst_instance_valuation u v) x) (val (subst_instance_valuation u' v) x)) ->
  val (subst_instance_valuation w v) l
  = Nat.max (val (subst_instance_valuation u v) l) (val (subst_instance_valuation u' v) l).
Proof.
  intro h.
  apply val_caract. split.
  - intros e he.
    pose proof (val_In_le l (subst_instance_valuation u v) e he) as h1.
    pose proof (val_In_le l (subst_instance_valuation u' v) e he) as h2.
    destruct e as [x k]. cbn in *.
    rewrite (h x). lia.
  - destruct (val_In_max l (subst_instance_valuation u v)) as [e1 [hi1 he1]].
    destruct (val_In_max l (subst_instance_valuation u' v)) as [e2 [hi2 he2]].
    pose proof (val_In_le l (subst_instance_valuation u v) e2 hi2) as h21.
    pose proof (val_In_le l (subst_instance_valuation u' v) e1 hi1) as h12.
    destruct (Nat.le_ge_cases (val (subst_instance_valuation u v) l)
                (val (subst_instance_valuation u' v) l)) as [hle|hle].
    + exists e2. split; [exact hi2|].
      destruct e2 as [x k]. cbn in *.
      rewrite (h x). lia.
    + exists e1. split; [exact hi1|].
      destruct e1 as [x k]. cbn in *.
      rewrite (h x). lia.
Qed.

Lemma nth_cov_join {cf : checker_flags} (Σ : global_env_ext) v cv u0 u2 n :
  satisfies v (global_ext_constraints Σ) ->
  cmp_universe_instance_cov Σ cv u0 u2 ->
  val v (nth n (cov_join cv u0 u2) Universe.zero)
  = Nat.max (val v (nth n u0 Universe.zero)) (val v (nth n u2 Universe.zero)).
Proof.
  intros hv h. unfold cmp_universe_instance_cov in h.
  induction h as [|x y z l l' l'' hxyz hrest IH] in n |- *.
  - destruct n; cbn; lia.
  - destruct x; cbn [cov_join]; destruct n; cbn [nth]; try apply IH.
    + apply val_sup.
    + cbn in hxyz. specialize (hxyz v hv). lia.
    + cbn in hxyz. specialize (hxyz v hv). lia.
Qed.

Lemma val_level_cov_join {cf : checker_flags} (Σ : global_env_ext) v cv u0 u2 (x : Level.t) :
  satisfies v (global_ext_constraints Σ) ->
  cmp_universe_instance_cov Σ cv u0 u2 ->
  val (subst_instance_valuation (cov_join cv u0 u2) v) x
  = Nat.max (val (subst_instance_valuation u0 v) x) (val (subst_instance_valuation u2 v) x).
Proof.
  intros hv h. destruct x; cbn; try lia.
  now apply (nth_cov_join Σ).
Qed.

Lemma cov_join_length {cf : checker_flags} (Σ : global_env_ext) cv u0 u2 :
  cmp_universe_instance_cov Σ cv u0 u2 -> #|cov_join cv u0 u2| = #|u2|.
Proof.
  unfold cmp_universe_instance_cov.
  induction 1 as [|x y z l l' l'' hxyz hrest IH]; [reflexivity|].
  destruct x; cbn; now rewrite IH.
Qed.

Lemma consistent_instance_ext_cov_join {cf : checker_flags} (Σ : global_env_ext) uctx cv u0 u2 :
  consistent_instance_ext Σ uctx u0 ->
  consistent_instance_ext Σ uctx u2 ->
  cmp_universe_instance_cov Σ cv u0 u2 ->
  consistent_instance_ext Σ uctx (cov_join cv u0 u2).
Proof.
  intros h0 h2 hcov.
  pose proof (cov_join_length Σ cv u0 u2 hcov) as hl.
  unfold consistent_instance_ext, consistent_instance in *.
  destruct uctx as [|c].
  - now rewrite hl.
  - destruct h0 as [hl0 [hn0 hc0]], h2 as [hl2 [hn2 hc2]].
    split; [|split].
    + clear -hl0 hl2 hcov. unfold cmp_universe_instance_cov in hcov.
      induction hcov as [|x y z l l' l'' hxyz hrest IH]; [exact hl2|].
      cbn in hl0, hl2. move/andP: hl0 => [h1 h1']. move/andP: hl2 => [h2 h2'].
      destruct x; cbn; apply/andP; split; auto.
      now apply levels_sup_subset.
    + now rewrite hl.
    + intros v hv.
      apply satisfies_subst_instance_ctr.
      pose proof (proj1 (satisfies_subst_instance_ctr _ _ _) (hc0 v hv)) as s0.
      pose proof (proj1 (satisfies_subst_instance_ctr _ _ _) (hc2 v hv)) as s2.
      intros cs hcs. specialize (s0 cs hcs). specialize (s2 cs hcs).
      pose proof (fun l => val_universe_pointwise_max v (cov_join cv u0 u2) u0 u2 l
        (fun x => val_level_cov_join Σ v cv u0 u2 x hv hcov)) as e.
      destruct s0; depelim s2; constructor; rewrite !e; lia.
Qed.

Lemma leq_sort_cov_join_l {cf : checker_flags} (Σ : global_env_ext) (s : sort) cv u0 u2 :
  cmp_universe_instance_cov Σ cv u0 u2 ->
  leq_sort Σ (subst_instance_sort u0 s) (subst_instance_sort (cov_join cv u0 u2) s).
Proof.
  intro h. destruct s as [| |l]; cbn; auto.
  intros w hw. cbn.
  rewrite !subst_instance_universe_val'
    (val_universe_pointwise_max w (cov_join cv u0 u2) u0 u2 l
       (fun x => val_level_cov_join Σ w cv u0 u2 x hw h)).
  lia.
Qed.

Lemma leq_sort_cov_join_r {cf : checker_flags} (Σ : global_env_ext) (s : sort) cv u0 u2 :
  cmp_universe_instance_cov Σ cv u0 u2 ->
  leq_sort Σ (subst_instance_sort u2 s) (subst_instance_sort (cov_join cv u0 u2) s).
Proof.
  intro h. destruct s as [| |l]; cbn; auto.
  intros w hw. cbn.
  rewrite !subst_instance_universe_val'
    (val_universe_pointwise_max w (cov_join cv u0 u2) u0 u2 l
       (fun x => val_level_cov_join Σ w cv u0 u2 x hw h)).
  lia.
Qed.

Lemma cmp_cov_cov_join {cf : checker_flags} (Σ : global_env_ext) cv u0 u2 :
  cmp_universe_instance_cov Σ cv u0 u2 ->
  cmp_universe_instance_cov Σ cv u0 (cov_join cv u0 u2).
Proof.
  unfold cmp_universe_instance_cov.
  induction 1 as [|x y z l l' l'' hxyz hrest IH]; [constructor|].
  destruct x; cbn; constructor; auto.
Qed.

Lemma cmp_variance_cov_join_r {cf : checker_flags} (Σ : global_env_ext) cv u0 u2 :
  cmp_universe_instance_cov Σ cv u0 u2 ->
  cmp_universe_instance_variance (eq_universe Σ) cv (cov_join cv u0 u2) u2.
Proof.
  unfold cmp_universe_instance_cov, cmp_universe_instance_variance.
  induction 1 as [|x y z l l' l'' hxyz hrest IH]; [constructor|].
  destruct x; cbn; constructor; auto; cbn; try exact I; intros w hw; reflexivity.
Qed.

(** Two coercions compose at the variance when the middle instances agree
    where the variance compares. *)
Lemma cmp_cov_trans_mid {cf : checker_flags} (Σ : global_env_ext) cv u0 u1' u1 u2 :
  cmp_universe_instance_cov Σ cv u0 u1' ->
  cmp_universe_instance_variance (eq_universe Σ) cv u1' u1 ->
  cmp_universe_instance_cov Σ cv u1 u2 ->
  cmp_universe_instance_cov Σ cv u0 u2.
Proof.
  unfold cmp_universe_instance_cov, cmp_universe_instance_variance.
  intros h1. revert u1 u2.
  induction h1 as [|x y z l l' l'' hxyz hrest IH]; intros u1 u2 hm h2;
    depelim hm; depelim h2; constructor; [|eapply IH; eassumption].
  destruct x; cbn in *; auto;
    unfold leq_universe, eq_universe, leq0_universe, eq0_universe in *; intros w hw;
    repeat match goal with H : forall v, satisfies v _ -> _ |- _ => specialize (H w hw) end; lia.
Qed.

Section IndJoin.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** Two nodes of a cumulative block whose arguments both lift to the
      arguments of the node at the join of their instances are equal once
      lifted to the sort of that node (TO_REVIEW note 124). *)
  Lemma conv_Ind_irr_join Γ i u u' args args' argsJ mdecl idecl v :
    let uJ := join_instance u u' in
    let sJ := idecl.(ind_sort)@[uJ] in
    wf_local Σ Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    ind_movable i mdecl idecl = true ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    ctx_inst (typing Σ) Γ argsJ (List.rev (ind_telescope mdecl idecl uJ)) ->
    All2 up_shape args argsJ ->
    All2 up_shape args' argsJ ->
    wf_sort Σ sJ ->
    convSpec0 typing Σ Γ
      (tUp (idecl.(ind_sort)@[u]) sJ (tInd i u args))
      (tUp (idecl.(ind_sort)@[u']) sJ (tInd i u' args'))
      (tSort sJ).
  Proof.
    intros uJ sJ wfΓ hd hv hm hu hu' hc ha ha' haJ hsh hsh' hws.
    pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
    assert (huJ : consistent_instance_ext Σ mdecl.(ind_universes) uJ)
      by now apply consistent_instance_ext_join.
    assert (hty : Σ ;;; Γ |- tInd i uJ argsJ : tSort sJ)
      by (eapply type_Ind; tea).
    eapply conv_Trans; [exact (typing_closed_context hty)| |].
    - exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu huJ
               (cmp_variance_join_l _ _ _ _ hc) ha haJ hsh hws
               (leq_sort_join_l _ _ _ _ hlen) ltac:(reflexivity)).
    - apply conv_Sym.
      exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu' huJ
               (cmp_variance_join_r _ _ _ _ hc) ha' haJ hsh' hws
               (leq_sort_join_r _ _ _ _ hlen) ltac:(reflexivity)).
  Qed.
End IndJoin.
