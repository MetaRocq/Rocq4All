(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import FunctionalExtensionality Description.
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTreeOps ZFTower ZFTreeUniv.

(** * Universes are closed under W-types

    For [A ∈ 𝕍 n] and [B] small on [A], take injective coded enumerations
    [xa : El cA -> A] and [xb a : El (cB a) -> B (xa a)] ([ZFenum],
    [B_enum]).  [W] is the set of encodings [⟨xa a, graph⟩] of the trees of
    [Wt (El cA) (El ∘ cB)]; it is small via [c_W].  The encoding is
    injective, so the graph of a function into [W] determines a tree
    ([constructive_definite_description]).  [W] needs no least fixed point:
    its characterisation and structural induction are the interface.

    Enumerations: [ZFenum] quotients the children of a code of [A] by
    equality; [B_enum] enumerates [⋃ B[A]] once ([ZFimg_union], by
    collection) and restricts it to each [B (xa a)].  Axioms: those of
    [ZFTreeUniv.v]. *)

Lemma unsig_inj (n : Lv) {c : U n} {P : El n c -> Prop}
  (q q' : El n (c_sig (CL n) c (fun j => c_Prop (CL n) (P j)))) :
  projT1 (unsig n q) = projT1 (unsig n q') -> q = q'.
Proof.
  intros e. rewrite <- (resig_unsig n q), <- (resig_unsig n q'). f_equal. revert e.
  destruct (unsig n q) as [j p], (unsig n q') as [j' p']; cbn; intros <-.
  f_equal; apply El_Prop_irrel.
Qed.

Lemma ZFenum (n : nat) (X : ZFSet) : X ∈ ZFuniv n ->
  exists (c : U n) (e : El n c -> ZFSet),
    (forall a, e a ∈ X) /\ (forall x, x ∈ X -> exists a, x = e a) /\ (forall a a', e a = e a' -> a = a').
Proof.
  intros hX. destruct (proj1 (ZFin_univ n X) hX) as [t et]. change (tr X ≈ embed t) in et.
  assert (hz : forall a, small (embed (kids t a))) by (intros a; apply (small_of n), in_univ_embed).
  pose (z a := can (embed (kids t a)) (hz a)).
  assert (zin : forall a, z a ∈ X).
  { intros a. apply (mem_eqv_l _ _ _ (eqv_sym _ _ (tr_can_eqv _ _))), (mem_eqv_r _ _ _ (eqv_sym _ _ et)).
    rewrite (embed_kids t). exists a; apply eqv_refl. }
  assert (zonto : forall x, x ∈ X -> exists a, x = z a).
  { intros x hx. pose proof (mem_eqv_r _ _ _ et hx) as h. rewrite (embed_kids t) in h.
    destruct h as [a e]. exists a. symmetry; apply can_eqv; exact e. }
  pose (cP := c_pi (CL n) (root t) (fun _ => c_PropU (CL n))).
  pose (dP := fun Q : El n cP => c_Prop (CL n) (exists a, dec n Q = fun a' => z a' = z a)).
  pose (c := c_sig (CL n) cP dP).
  pose (F (q : El n c) x := dec n (projT1 (unsig n q)) = fun a' => z a' = x).
  assert (H : forall q, exists! x, F q x).
  { intros q. destruct (toP n (projT2 (unsig n q))) as [a ha]. exists (z a); split; [exact ha |].
    intros x hx. unfold F in hx; rewrite ha in hx.
    exact (match equal_f hx a in _ = P return P with eq_refl => eq_refl end). }
  pose (e q := proj1_sig (constructive_definite_description _ (H q))).
  assert (he : forall q, F q (e q)) by (intros q; exact (proj2_sig (constructive_definite_description _ (H q)))).
  assert (hez : forall q, exists a, e q = z a).
  { intros q. destruct (toP n (projT2 (unsig n q))) as [a ha]. exists a.
    pose proof (he q) as h; unfold F in h; rewrite ha in h.
    exact (eq_sym (match equal_f h a in _ = P return P with eq_refl => eq_refl end)). }
  exists c, e. split; [| split].
  - intros q. destruct (hez q) as [a ->]. apply zin.
  - intros x hx. destruct (zonto x hx) as [a ->].
    pose (Q := enc n (fun a' => z a' = z a)).
    assert (hQ : exists a0, dec n Q = fun a' => z a' = z a0) by (exists a; apply dec_enc).
    pose (q0 := @resig n cP dP (existT _ Q (ofP n hQ))).
    assert (e0 : projT1 (unsig n q0) = Q) by (unfold q0; rewrite unsig_resig; reflexivity).
    exists q0. pose proof (he q0) as h. unfold F in h.
    rewrite e0 in h. unfold Q in h; rewrite dec_enc in h.
    exact (match equal_f h a in _ = P return P with eq_refl => eq_refl end).
  - intros q q' eq. apply unsig_inj, dec_inj.
    etransitivity; [exact (he q) |]. rewrite eq. symmetry. exact (he q').
Qed.

Lemma B_enum (n : nat) (A : ZFSet) (B : ZFSet -> ZFSet) {cA : U n} (xa : El n cA -> ZFSet) :
  A ∈ ZFuniv n -> (∀ a ∈ A, B a ∈ ZFuniv n) -> (forall a, xa a ∈ A) ->
  exists (cB : El n cA -> U n) (xb : forall a, El n (cB a) -> ZFSet),
    (forall a b, xb a b ∈ B (xa a)) /\ (forall a x, x ∈ B (xa a) -> exists b, x = xb a b) /\
    (forall a b b', xb a b = xb a b' -> b = b').
Proof.
  intros hA hB hxa.
  pose (UB := ⋃ (ZFreplacement A (fun x y => y = B x))).
  assert (hf : ∀ x ∈ A, exU ZFSet (fun y => y = B x)).
  { intros x _. exists (B x). split; [reflexivity | intros y' e; exact (eq_eqS _ _ (eq_sym e))]. }
  assert (hUB : forall z, z ∈ UB <-> exists i s, i ∈ A /\ s = B i /\ z ∈ s).
  { intros z; split.
    - intros hz. destruct (fstS (ZFinunion _ _) hz) as [y [hy hzy]].
      destruct (fstS (ZFinreplacement A _ y hf) hy) as [x [hx ey]].
      exists x, y. split; [exact hx | split; [exact ey | exact hzy]].
    - intros [i [s [hi [es hz]]]]. apply (sndS (ZFinunion _ _)). exists s. split; [| exact hz].
      apply (sndS (ZFinreplacement A _ s hf)). exists i. split; [exact hi | exact es]. }
  assert (hU : UB ∈ ZFuniv n).
  { apply (ZFimg_union n A UB (fun i s => s = B i) hA).
    - intros i s s' _ -> ->; reflexivity.
    - intros i s hi ->. exact (hB i hi).
    - exact hUB. }
  destruct (ZFenum n UB hU) as [cE [eE [eE_in [eE_onto eE_inj]]]].
  exists (fun a => c_sig (CL n) cE (fun j => c_Prop (CL n) (eE j ∈ B (xa a)))).
  exists (fun a q => eE (projT1 (unsig n q))). split; [| split].
  - intros a q. exact (toP n (projT2 (unsig n q))).
  - intros a x hx.
    destruct (eE_onto x (proj2 (hUB x) (ex_intro _ (xa a) (ex_intro _ (B (xa a)) (conj (hxa a) (conj eq_refl hx))))))
      as [j ->].
    exists (resig n (existT _ j (ofP n hx))). rewrite unsig_resig. reflexivity.
  - intros a q q' e. apply unsig_inj, eE_inj, e.
Qed.

Section WType.
  Context (n : nat) (A : ZFSet) (B : ZFSet -> ZFSet).
  Hypothesis hA : A ∈ ZFuniv n.
  Hypothesis hB : ∀ a ∈ A, B a ∈ ZFuniv n.
  Context (cA : U n) (xa : El n cA -> ZFSet) (cB : El n cA -> U n) (xb : forall a, El n (cB a) -> ZFSet).
  Hypothesis xa_in : forall a, xa a ∈ A.
  Hypothesis xa_onto : forall x, x ∈ A -> exists a, x = xa a.
  Hypothesis xa_inj : forall a a', xa a = xa a' -> a = a'.
  Hypothesis xb_in : forall a b, xb a b ∈ B (xa a).
  Hypothesis xb_onto : forall a x, x ∈ B (xa a) -> exists b, x = xb a b.
  Hypothesis xb_inj : forall a b b', xb a b = xb a b' -> b = b'.

  Let WT := Wt (El n cA) (fun a => El n (cB a)).

  Fixpoint encW (t : WT) : V :=
    match t with
    | wsup a g => kpair_tree (tr (xa a)) (sup (fun b => kpair_tree (tr (xb a b)) (encW (g b))))
    end.
  Let gr a (g : El n (cB a) -> WT) : V := sup (fun b => kpair_tree (tr (xb a b)) (encW (g b))).

  Lemma xa_univ a : in_univ n (tr (xa a)).
  Proof. apply ZFin_univ, (ZFuniv_trans n _ _ (xa_in a) hA). Qed.

  Lemma xb_univ a b : in_univ n (tr (xb a b)).
  Proof. apply ZFin_univ, (ZFuniv_trans n _ _ (xb_in a b) (hB _ (xa_in a))). Qed.

  (** *** The encoding *)

  Lemma encW_univ t : in_univ n (encW t).
  Proof.
    induction t as [a g IH].
    assert (hg : in_univ n (gr a g)).
    { apply (in_univ_sup_eq n (cB a) eq_refl). intros b.
      apply in_univ_pair; apply in_univ_pair; auto using xb_univ. }
    apply in_univ_pair; apply in_univ_pair; auto using xa_univ.
  Qed.

  Lemma small_encW t : small (encW t).
  Proof. exact (small_of n _ (encW_univ t)). Qed.

  Lemma small_gr a g : small (gr a g).
  Proof.
    apply (small_of n), (in_univ_mem n _ (pair_tree (tr (xa a)) (gr a g))).
    - apply mem_pair_tree; right; apply eqv_refl.
    - apply (in_univ_mem n _ (encW (wsup a g))); [apply mem_pair_tree; right; apply eqv_refl |].
      apply encW_univ.
  Qed.

  Lemma W_tree_univ : in_univ n (sup encW).
  Proof. exact (in_univ_sup_eq n (c_W (CL n) cA cB) (El_W (CL n) _ _) encW encW_univ). Qed.

  Let cw t := can (encW t) (small_encW t).
  Let cg a g := can (gr a g) (small_gr a g).
  Let W := can (sup encW) (small_of n _ W_tree_univ).

  Lemma tr_pair_cw x t : tr (ZFpair x (cw t)) ≈ kpair_tree (tr x) (encW t).
  Proof. exact (eqv_trans _ _ _ (tr_ZFpair _ _) (kpair_tree_eqv _ _ _ _ (eqv_refl _) (tr_can_eqv _ _))). Qed.

  Lemma node a g : cw (wsup a g) = ZFpair (xa a) (cg a g).
  Proof.
    apply can_eqv.
    exact (eqv_trans _ _ _ (tr_ZFpair _ _) (kpair_tree_eqv _ _ _ _ (eqv_refl _) (tr_can_eqv _ _))).
  Qed.

  Lemma encW_inj t t' : encW t ≈ encW t' -> t = t'.
  Proof.
    revert t'; induction t as [a g IH]; intros [a' g'] e.
    destruct (kpair_tree_inj _ _ _ _ (tr_small _) (small_gr _ _) (tr_small _) (small_gr _ _) e) as [e1 e2].
    pose proof (xa_inj a a' (ZF_eqv _ _ e1)) as ea; subst a'.
    f_equal; apply functional_extensionality; intros b.
    apply IH. destruct (mem_eqv_r _ _ _ e2 (mem_sub (gr a g) b)) as [b' eb].
    destruct (kpair_tree_inj _ _ _ _ (tr_small _) (small_encW _) (tr_small _) (small_encW _) eb) as [eb1 eb2].
    pose proof (xb_inj a b b' (ZF_eqv _ _ eb1)) as ->. exact eb2.
  Qed.

  Lemma W_univ : W ∈ ZFuniv n.
  Proof. apply can_in_univ, W_tree_univ. Qed.

  Lemma in_W w : w ∈ W <-> exists t, w = cw t.
  Proof.
    split.
    - intros h. destruct (proj1 (in_can _ _ _) h) as [t e]. exists t. symmetry; exact (can_eqv _ _ _ e).
    - intros [t ->]. apply in_can. exists t. apply tr_can_eqv.
  Qed.

  Lemma encW_in t : cw t ∈ W.
  Proof. apply in_W; exists t; reflexivity. Qed.

  Lemma in_gr a g p : p ∈ cg a g <-> exists b, p = ZFpair (xb a b) (cw (g b)).
  Proof.
    split.
    - intros h. destruct (proj1 (in_can _ _ _) h) as [b e]. exists b.
      exact (ZF_eqv _ _ (eqv_trans _ _ _ e (eqv_sym _ _ (tr_pair_cw _ _)))).
    - intros [b ->]. apply in_can. exists b. apply tr_pair_cw.
  Qed.

  Lemma graph_gr a g : ZFgraph (cg a g) (B (xa a)) W.
  Proof.
    split.
    - intros p hp. destruct (proj1 (in_gr a g p) hp) as [b ->].
      exists (xb a b); split; [apply xb_in |].
      exists (cw (g b)); split; [apply encW_in | reflexivity].
    - intros x hx. destruct (xb_onto a x hx) as [b ->].
      exists (cw (g b)); split.
      + split; [apply encW_in | apply in_gr; exists b; reflexivity].
      + intros y [_ hy]. destruct (proj1 (in_gr a g _) hy) as [b' e].
        destruct (ZFpair_inj _ _ _ _ (eq_eqS _ _ e)) as [e1 e2].
        pose proof (xb_inj a b b' (eqS_eq _ _ e1)) as ->. exact (sym e2).
  Qed.

  (** *** The [IZFU] properties *)

  Lemma W_char w :
    w ∈ W ↔ ∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f).
  Proof.
    split.
    - intros hw. destruct (proj1 (in_W w) hw) as [[a g] ->].
      exists (xa a); split; [apply xa_in |].
      exists (cg a g); split; [apply graph_gr | rewrite node; reflexivity].
    - intros [a0 [ha0 [f [hf hw]]]]. apply eqS_eq in hw; subst w.
      destruct (xa_onto a0 ha0) as [a ->]. destruct hf as [hf1 hf2].
      assert (H : forall b, exists! t : WT, ZFpair (xb a b) (cw t) ∈ f).
      { intros b. destruct (hf2 _ (xb_in a b)) as [y [[hy hyf] uy]].
        destruct (proj1 (in_W y) hy) as [t ->]. exists t; split; [exact hyf |].
        intros t' ht'. apply encW_inj, (can_inj _ _ (small_encW _) (small_encW _)), eqS_eq, (uy _ (mkAndS (encW_in t') ht')). }
      set (g b := proj1_sig (constructive_definite_description _ (H b))).
      assert (hg : forall b, ZFpair (xb a b) (cw (g b)) ∈ f).
      { intros b; exact (proj2_sig (constructive_definite_description _ (H b))). }
      assert (ef : f = cg a g).
      { apply eqS_eq, ZFext; intros p hp.
        - destruct (hf1 p hp) as [x [hx [y [hy e]]]]. apply eqS_eq in e; subst p.
          destruct (xb_onto a x hx) as [b ->]. apply in_gr. exists b.
          destruct (hf2 _ (xb_in a b)) as [y0 [_ u0]].
          rewrite <- (eqS_eq _ _ (u0 _ (mkAndS hy hp))).
          rewrite (eqS_eq _ _ (u0 _ (mkAndS (encW_in (g b)) (hg b)))). reflexivity.
        - destruct (proj1 (in_gr a g p) hp) as [b ->]. apply hg. }
      rewrite ef, <- node. apply encW_in.
  Qed.

  Lemma W_ind (P : ZFSet -> Prop) :
    (forall a f, a ∈ A -> ZFgraph f (B a) W -> (forall b w, ZFpair b w ∈ f -> P w) ->
       P (ZFpair a f)) ->
    ∀ w ∈ W, P w.
  Proof.
    intros hP w hw. destruct (proj1 (in_W w) hw) as [t ->]. clear hw.
    induction t as [a g IH]. rewrite node.
    apply hP; [apply xa_in | apply graph_gr |].
    intros b w hbw. destruct (proj1 (in_gr a g _) hbw) as [b' e].
    destruct (ZFpair_inj _ _ _ _ (eq_eqS _ _ e)) as [_ e2].
    rewrite (eqS_eq _ _ e2). apply IH.
  Qed.

  Lemma W_exists : exS ZFSet (fun W =>
    W ∈ ZFuniv n ∧
    (forall w, w ∈ W ↔ ∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f)) ∧
    (forall P : ZFSet -> Prop,
       (forall a f, a ∈ A -> ZFgraph f (B a) W ->
          (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
       ∀ w ∈ W, P w)).
  Proof. exists W. split; [apply W_univ | split; [intros w; apply W_char | apply W_ind]]. Qed.
End WType.

Theorem ZFuniv_W : forall n (A : ZFSet) (B : ZFSet -> ZFSet),
  A ∈ ZFuniv n -> (∀ a ∈ A, B a ∈ ZFuniv n) ->
  exS ZFSet (fun W =>
    W ∈ ZFuniv n ∧
    (forall w, w ∈ W ↔ ∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f)) ∧
    (forall P : ZFSet -> Prop,
       (forall a f, a ∈ A -> ZFgraph f (B a) W ->
          (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
       ∀ w ∈ W, P w)).
Proof.
  intros n A B hA hB.
  destruct (ZFenum n A hA) as [cA [xa [xa_in [xa_onto xa_inj]]]].
  destruct (B_enum n A B xa hA hB xa_in) as [cB [xb [xb_in [xb_onto xb_inj]]]].
  eapply (W_exists n A B); eassumption.
Qed.
