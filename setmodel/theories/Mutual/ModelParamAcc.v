(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelAccess.

(** * Accessibility in a family parameter (run 272)

    Two semantic building blocks for blocks and containers that depend on
    TWO families at once.

    - [jacc_of_sep]/[nest_param_acc] (design r268 Q3): a block [μY. Θ P Y]
      whose fields are accessible separately in its family parameter [P]
      (the self part fixed) and in itself (the parameter fixed), with
      uniform data, is a container in [P]: [P ↦ μY. Θ P Y] is canonically
      accessible ([lfpP_acc]), monotone, maps small tuples to small tuples,
      and its least fixed point is small.  This is the semantic side of
      reading [convSpec0] as a container in its parameter [typing].

    - [acc_comp2]: a two-position container [C X Y] (jointly accessible in
      its two family arguments, [JAcc]) applied to two accessible readings
      [Ψ1 X], [Ψ2 X] of the same hole is a reading of the hole.  This is
      the shape of the uses [case_side_conditions[.., wf_local_fun, typing, ..]]
      and [case_branch_typing[..]], where both family arguments mention the
      block. *)

Module ModelParamAcc (Import Z : IZFU).
Module AC := ModelAccess.ModelAccess Z.
Import AC. Import AC.L.
Set Default Goal Selector "!".

Section Sep.
Context (n : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : AX ∈ 𝕍 n) (hAY : AY ∈ 𝕍 n)
  (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet).

(** Joint accessibility from two SEPARATE accessibility statements with
    uniform data. *)
Lemma jacc_of_sep :
  (forall Y, TSp n Y -> AccC n (fun X => Θ X Y) AX BX gX) ->
  (forall X, TSp n X -> AccC n (Θ X) AY BY gY) ->
  JAcc n Θ AX AY BX BY gX gY.
Proof.
  intros hx hy X Y hX hY j x hxj.
  destruct (hx Y hY j X hX x hxj) as [hBX [hgX hcX]].
  destruct (hy X hX j Y hY x hxj) as [hBY [hgY _]].
  split; [exact hBX|split; [exact hBY|split; [exact hgX|split; [exact hgY|]]]].
  intros X' Y' hX' hY' h1 h2.
  destruct (hy X' hX' j Y hY x (hcX X' hX' h1)) as [_ [_ hcY]].
  exact (hcY Y' hY' h2).
Qed.

(** The parameter [P] of a nested block, [P ↦ μY. Θ P Y]. *)
Theorem nest_param_acc :
  JMaps n Θ -> JAcc n Θ AX AY BX BY gX gY ->
  AccC n (Nest n Θ) (Paths n AX AY) (Bmu n Θ BX BY gX gY) (gmu n Θ BX BY gX gY)
  ∧ Mono n (Nest n Θ) ∧ Maps n (Nest n Θ) ∧ Paths n AX AY ∈ 𝕍 n
  ∧ TSp n (mu n (Nest n Θ)).
Proof.
  intros hm ha.
  pose proof (lfpP_acc n Θ AX AY hAX hAY BX BY gX gY hm ha) as h.
  split; [exact h|split; [exact (AccC_mono n _ _ _ _ h)|split;
    [exact (Nest_maps n Θ AX AY hAY BX BY gX gY hm ha)|split; [exact (Paths_small n AX AY hAX hAY)|]]]].
  exact (mu_small_C n _ _ _ _ (Paths_small n AX AY hAX hAY) (Nest_maps n Θ AX AY hAY BX BY gX gY hm ha) h).
Qed.

(** The separate statements from a joint one (the converse direction). *)
Lemma jacc_left : JAcc n Θ AX AY BX BY gX gY -> forall Y, TSp n Y -> AccC n (fun X => Θ X Y) AX BX gX.
Proof.
  intros ha Y hY j X hX x hx. destruct (ha X Y hX hY j x hx) as [hB [_ [hg [hgY hs]]]].
  split; [exact hB|split; [exact hg|]].
  intros X' hX' h. exact (hs X' Y hX' hY h hgY).
Qed.

Lemma jacc_right : JAcc n Θ AX AY BX BY gX gY -> forall X, TSp n X -> AccC n (Θ X) AY BY gY.
Proof.
  intros ha X hX j Y hY x hx. destruct (ha X Y hX hY j x hx) as [_ [hB [hgX [hg hs]]]].
  split; [exact hB|split; [exact hg|]].
  intros Y' hY' h. exact (hs X Y' hX hY' hgX h).
Qed.
End Sep.

(** ** Two-position composition *)
Section Comp2.
Context (n : nat) (C : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (Ψ1 Ψ2 : (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (A1 A2 : ZFSet) (B1 B2 : ZFSet -> ZFSet -> ZFSet) (g1 g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet).

Definition c2S1 (j x : ZFSet) : ZFSet := dpairs (BX j x) (fun a => B1 (pfst (gX j x a)) (psnd (gX j x a))).
Definition c2S2 (j x : ZFSet) : ZFSet := dpairs (BY j x) (fun a => B2 (pfst (gY j x a)) (psnd (gY j x a))).
Definition c2G1 (j x q : ZFSet) : ZFSet := g1 (pfst (gX j x (pfst q))) (psnd (gX j x (pfst q))) (psnd q).
Definition c2G2 (j x q : ZFSet) : ZFSet := g2 (pfst (gY j x (pfst q))) (psnd (gY j x (pfst q))) (psnd q).

(** One side of [acc_comp]: the supports of [x] through one argument. *)
Lemma comp_side (Ψ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) A B g (Bc : ZFSet) (gc : ZFSet -> ZFSet) X :
  Maps n Ψ -> AccC n Ψ A B g -> TSp n X -> (forall a, a ∈ Bc -> InT (Ψ X) (gc a)) ->
  let S := dpairs Bc (fun a => B (pfst (gc a)) (psnd (gc a))) in
  let G := fun q => g (pfst (gc (pfst q))) (psnd (gc (pfst q))) (psnd q) in
  (forall Ac, Bc ⊂ Ac -> S ⊂ Ac ⨯ A) ∧ (forall q, q ∈ S -> InT X (G q)) ∧
  (forall X', TSp n X' -> (forall q, q ∈ S -> InT X' (G q)) -> forall a, a ∈ Bc -> InT (Ψ X') (gc a)).
Proof.
  intros hΨ hA hX hg S G.
  assert (hin : forall a, a ∈ Bc -> psnd (gc a) ∈ Ψ X (pfst (gc a))).
  { intros a ha. exact (sndS (InT_eta _ _ (hg a ha))). }
  split; [|split].
  - intros Ac hB p hp. destruct (dpairs_eta _ _ _ hp) as [ha [hb e]].
    refine (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing (hB _ ha) _)).
    exact (fstS (hA _ X hX _ (hin _ ha)) _ hb).
  - intros p hp. destruct (dpairs_eta _ _ _ hp) as [ha [hb _]].
    exact (fstS (sndS (hA _ X hX _ (hin _ ha))) _ hb).
  - intros X' hX' hit a ha. apply (InT_of (Ψ X) (Ψ X') _ (hg a ha)).
    apply (sndS (sndS (hA _ X hX _ (hin _ ha))) X' hX').
    intros b hb. pose proof (hit ⟨ a ; b ⟩ (dpairs_intro _ _ a b ha hb)) as h.
    refine (transpS (InT X') _ h).
    exact (fequal2 (fun a b => g (pfst (gc a)) (psnd (gc a)) b) (pfst_pair a b) (psnd_pair a b)).
Qed.

Lemma acc_comp2 j :
  JAcc n C AX AY BX BY gX gY -> Maps n Ψ1 -> AccC n Ψ1 A1 B1 g1 -> Maps n Ψ2 -> AccC n Ψ2 A2 B2 g2 ->
  AccR n (fun X => C (Ψ1 X) (Ψ2 X) j) (tsumS (AX ⨯ A1) (AY ⨯ A2))
    (fun x => tinj (c2S1 j x) (c2S2 j x))
    (fun x p => pick (pfst p) (c2G1 j x (psnd p)) (c2G2 j x (psnd p))).
Proof.
  intros hC hm1 ha1 hm2 ha2 X hX x hx.
  destruct (hC (Ψ1 X) (Ψ2 X) (hm1 X hX) (hm2 X hX) j x hx) as [hBX [hBY [hgX [hgY hs]]]].
  destruct (comp_side Ψ1 A1 B1 g1 (BX j x) (gX j x) X hm1 ha1 hX hgX) as [s1 [i1 c1]].
  destruct (comp_side Ψ2 A2 B2 g2 (BY j x) (gY j x) X hm2 ha2 hX hgY) as [s2 [i2 c2]].
  split; [exact (tinj_sub _ _ _ _ (s1 AX hBX) (s2 AY hBY))|split].
  - intros p hp. destruct (tinj_cases _ _ _ hp) as [[ep [hb _]]|[ep [hb _]]].
    + exact (transpS (InT X) (sym (pick_l _ _ _ ep)) (i1 _ hb)).
    + exact (transpS (InT X) (sym (pick_r _ _ _ ep)) (i2 _ hb)).
  - intros X' hX' hit. apply (hs (Ψ1 X') (Ψ2 X') (hm1 X' hX') (hm2 X' hX')).
    + apply (c1 X' hX'). intros q hq. pose proof (hit _ (tinj_l _ _ _ hq)) as h.
      refine (transpS (InT X') _ h). refine (trans (pick_l _ _ _ (pfst_pair _ _)) _).
      exact (fequal (c2G1 j x) (psnd_pair _ _)).
    + apply (c2 X' hX'). intros q hq. pose proof (hit _ (tinj_r _ _ _ hq)) as h.
      refine (transpS (InT X') _ h). refine (trans (pick_r _ _ _ (pfst_pair _ _)) _).
      exact (fequal (c2G2 j x) (psnd_pair _ _)).
Qed.
End Comp2.
End ModelParamAcc.
