(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import FunctionalExtensionality Description.
From MetaRocq.SetModel Require Import SetLogic ZFTrees ZFTreeOps ZFTower ZFTreeUniv.

(** * Universes are closed under W-types

    For [A ∈ 𝕍 n] and [B] small on [A], [W] is the set of encodings
    [⟨a, graph⟩] of the trees of [Wt (El tA) (El ∘ tB)], with [tA], [tB a]
    the codes of [A] and [B a].  It is small via [c_W]; the encoding is
    injective by [code_inj], so the graph of a function into [W] determines
    a tree ([constructive_definite_description]).  [W] needs no least fixed
    point: its characterisation and structural induction are the interface.

    Axioms: those of [ZFTreeUniv.v] and [constructive_definite_description]. *)

Section WType.
  Context (n : nat) (A : ZFSet) (B : ZFSet -> ZFSet).
  Hypothesis hA : A ∈ ZFuniv n.
  Hypothesis hB : ∀ a ∈ A, B a ∈ ZFuniv n.

  Let tA := code_of n A.
  Let xa (a : El n (root tA)) : ZFSet := can (embed (kids tA a)).
  Let tB a := code_of n (B (xa a)).
  Let xb a (b : El n (root (tB a))) : ZFSet := can (embed (kids (tB a) b)).
  Let WT := Wt (El n (root tA)) (fun a => El n (root (tB a))).

  Fixpoint encW (t : WT) : V :=
    match t with
    | wsup a g => kpair_tree (embed (kids tA a))
                    (sup (fun b => kpair_tree (embed (kids (tB a) b)) (encW (g b))))
    end.
  Let gr a (g : El n (root (tB a)) -> WT) : V :=
    sup (fun b => kpair_tree (embed (kids (tB a) b)) (encW (g b))).
  Let W := can (sup encW).

  Lemma small_embed (t : Vc n) : small (embed t).
  Proof. exact (small_of n _ (in_univ_embed n t)). Qed.

  (** *** Children of the codes *)

  Lemma xa_in a : xa a ∈ A.
  Proof.
    apply can_in, (mem_eqv_r _ _ _ (code_of_spec n A hA)).
    change (code_of n A) with tA. rewrite (embed_kids tA). exists a; apply eqv_refl.
  Qed.

  Lemma xa_onto x : x ∈ A -> exists a, x = xa a.
  Proof.
    intros hx. pose proof (mem_eqv_r _ _ _ (eqv_sym _ _ (code_of_spec n A hA)) hx) as h.
    change (code_of n A) with tA in h. rewrite (embed_kids tA) in h.
    destruct h as [a e]. exists a. symmetry; exact (can_eqv _ _ e).
  Qed.

  Lemma xa_inj a a' : xa a = xa a' -> a = a'.
  Proof. intros e. exact (code_of_inj n A a a' (can_inj _ _ (small_embed _) (small_embed _) e)). Qed.

  Let hBa a : B (xa a) ∈ ZFuniv n := hB _ (xa_in a).

  Lemma xb_in a b : xb a b ∈ B (xa a).
  Proof.
    apply can_in, (mem_eqv_r _ _ _ (code_of_spec n _ (hBa a))).
    change (code_of n (B (xa a))) with (tB a). rewrite (embed_kids (tB a)).
    exists b; apply eqv_refl.
  Qed.

  Lemma xb_onto a x : x ∈ B (xa a) -> exists b, x = xb a b.
  Proof.
    intros hx. pose proof (mem_eqv_r _ _ _ (eqv_sym _ _ (code_of_spec n _ (hBa a))) hx) as h.
    change (code_of n (B (xa a))) with (tB a) in h. rewrite (embed_kids (tB a)) in h.
    destruct h as [b e]. exists b. symmetry; exact (can_eqv _ _ e).
  Qed.

  Lemma xb_inj a b b' : xb a b = xb a b' -> b = b'.
  Proof. intros e. exact (code_of_inj n _ b b' (can_inj _ _ (small_embed _) (small_embed _) e)). Qed.

  (** *** The encoding *)

  Lemma encW_univ t : in_univ n (encW t).
  Proof.
    induction t as [a g IH].
    assert (hg : in_univ n (gr a g)).
    { apply (in_univ_sup_eq n (root (tB a)) eq_refl). intros b.
      apply in_univ_pair; apply in_univ_pair; auto using in_univ_embed. }
    apply in_univ_pair; apply in_univ_pair; auto using in_univ_embed.
  Qed.

  Lemma small_encW t : small (encW t).
  Proof. exact (small_of n _ (encW_univ t)). Qed.

  Lemma small_gr a g : small (gr a g).
  Proof.
    apply (small_of n), (in_univ_mem n _ (pair_tree (embed (kids tA a)) (gr a g))).
    - apply mem_pair_tree; right; apply eqv_refl.
    - apply (in_univ_mem n _ (encW (wsup a g))); [apply mem_pair_tree; right; apply eqv_refl |].
      apply encW_univ.
  Qed.

  Lemma small_W : small (sup encW).
  Proof.
    exact (small_of n _ (in_univ_sup_eq n (c_W (CL n) (root tA) (fun a => root (tB a))) (El_W (CL n) _ _)
             encW encW_univ)).
  Qed.

  Lemma tr_pair_can s t : small s -> small t -> tr (ZFpair (can s) (can t)) ≈ kpair_tree s t.
  Proof.
    intros hs ht.
    exact (eqv_trans _ _ _ (tr_ZFpair _ _) (kpair_tree_eqv _ _ _ _ (tr_can_eqv s hs) (tr_can_eqv t ht))).
  Qed.

  Lemma node a g : can (encW (wsup a g)) = ZFpair (xa a) (can (gr a g)).
  Proof. apply can_eqv, tr_pair_can; [apply small_embed | apply small_gr]. Qed.

  Lemma encW_inj t t' : encW t ≈ encW t' -> t = t'.
  Proof.
    revert t'; induction t as [a g IH]; intros [a' g'] e.
    destruct (kpair_tree_inj _ _ _ _ (small_embed _) (small_gr _ _) (small_embed _) (small_gr _ _) e) as [e1 e2].
    pose proof (xa_inj a a' (can_sound _ _ e1)) as ea; subst a'.
    f_equal; apply functional_extensionality; intros b.
    apply IH. destruct (mem_eqv_r _ _ _ e2 (mem_sub (gr a g) b)) as [b' eb].
    destruct (kpair_tree_inj _ _ _ _ (small_embed _) (small_encW _) (small_embed _) (small_encW _) eb) as [eb1 eb2].
    pose proof (xb_inj a b b' (can_sound _ _ eb1)) as ->. exact eb2.
  Qed.

  Lemma W_univ : W ∈ ZFuniv n.
  Proof.
    apply can_in_univ.
    exact (in_univ_sup_eq n (c_W (CL n) (root tA) (fun a => root (tB a))) (El_W (CL n) _ _)
             encW encW_univ).
  Qed.

  Lemma in_W w : w ∈ W <-> exists t, w = can (encW t).
  Proof.
    split.
    - intros h. destruct (in_can_r _ _ small_W h) as [t e]. exists t. symmetry; exact (can_eqv _ _ e).
    - intros [t ->]. apply (can_in_l _ _ small_W). exact (mem_sub (sup encW) t).
  Qed.

  Lemma encW_in t : can (encW t) ∈ W.
  Proof. apply in_W; exists t; reflexivity. Qed.

  Lemma in_gr a g p : p ∈ can (gr a g) <-> exists b, p = ZFpair (xb a b) (can (encW (g b))).
  Proof.
    split.
    - intros h. destruct (in_can_r _ _ (small_gr a g) h) as [b e]. exists b.
      exact (ZF_eqv _ _ (eqv_trans _ _ _ e (eqv_sym _ _ (tr_pair_can _ _ (small_embed _) (small_encW _))))).
    - intros [b ->]. apply (can_in_r _ _ (small_gr a g)). exists b. apply tr_pair_can; [apply small_embed | apply small_encW].
  Qed.

  Lemma graph_gr a g : ZFgraph (can (gr a g)) (B (xa a)) W.
  Proof.
    split.
    - intros p hp. destruct (proj1 (in_gr a g p) hp) as [b ->].
      exists (xb a b); split; [apply xb_in |].
      exists (can (encW (g b))); split; [apply encW_in | reflexivity].
    - intros x hx. destruct (xb_onto a x hx) as [b ->].
      exists (can (encW (g b))); split.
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
      exists (can (gr a g)); split; [apply graph_gr | rewrite node; reflexivity].
    - intros [a0 [ha0 [f [hf hw]]]]. apply eqS_eq in hw; subst w.
      destruct (xa_onto a0 ha0) as [a ->]. destruct hf as [hf1 hf2].
      assert (H : forall b, exists! t : WT, ZFpair (xb a b) (can (encW t)) ∈ f).
      { intros b. destruct (hf2 _ (xb_in a b)) as [y [[hy hyf] uy]].
        destruct (proj1 (in_W y) hy) as [t ->]. exists t; split; [exact hyf |].
        intros t' ht'. apply encW_inj, (can_inj _ _ (small_encW _) (small_encW _)), eqS_eq, (uy _ (mkAndS (encW_in t') ht')). }
      set (g b := proj1_sig (constructive_definite_description _ (H b))).
      assert (hg : forall b, ZFpair (xb a b) (can (encW (g b))) ∈ f).
      { intros b; exact (proj2_sig (constructive_definite_description _ (H b))). }
      assert (ef : f = can (gr a g)).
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
  intros n A B hA hB. exists (can (sup (encW n A B))).
  split; [apply W_univ | split; [intros w; apply W_char | apply W_ind]]; assumption.
Qed.
