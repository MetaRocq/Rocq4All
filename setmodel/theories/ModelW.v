(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelRecursive.

(** * A small bound for the values of a recursive block

    The values of a recursive block in [Type] are built by finitely many
    kinds of nodes (one per constructor of one of its types): a node has a
    datum from a small set, and for each of finitely many recursive
    positions, a family of children indexed by a small set, each child a
    value of a type of the block determined by the position.  The nodes are
    the trees of a W-type, [ZFuniv_W], and their values are read off by
    recursion on the trees.  When a node's value determines its kind among
    the kinds of the same type, its datum and its children, the values of
    each type form a small set closed under the nodes. *)

Module ModelW (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.

Set Default Goal Selector "!".

Section WBound.
  Context (n : nat).
  (** The kinds of nodes, the type each builds, its data, its recursive
      positions with the type of their children and the index set of each
      family of children, and the value of a node. *)
  Context (nsh : nat) (bd : nat -> nat) (NR : nat -> ZFSet) (npos : nat -> nat)
    (cb : nat -> nat -> nat) (Dom : nat -> nat -> ZFSet -> ZFSet)
    (mkv : nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet).

  Context (hNR : forall c, c < nsh -> NR c ∈ 𝕍 n).
  Context (hDom : forall c p nr, c < nsh -> p < npos c -> nr ∈ NR c -> Dom c p nr ∈ 𝕍 n).
  Context (hext : forall c nr h h', (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d) ->
    mkv c nr h ≡ mkv c nr h').
  Context (hsmall : forall c nr h, c < nsh -> nr ∈ NR c ->
    (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) -> mkv c nr h ∈ 𝕍 n).
  Context (hinj : forall c c' nr nr' h h', c < nsh -> c' < nsh -> bd c = bd c' ->
    nr ∈ NR c -> nr' ∈ NR c' -> mkv c nr h ≡ mkv c' nr' h' ->
    c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d)).

  Definition lab c nr : ZFSet := ⟨ tag c ; nr ⟩.
  Definition pos p d : ZFSet := ⟨ tag p ; d ⟩.

  Definition Aset : ZFSet := union_list (map (fun c => repl (NR c) (lab c)) (seq 0 nsh)).

  Definition Bset (a : ZFSet) : ZFSet :=
    union_list (map (fun c =>
      { b ϵ union_list (map (fun p => repl (Dom c p (psnd a)) (pos p)) (seq 0 (npos c))) ∣ pfst a ≡ tag c })
      (seq 0 nsh)).

  (** ** Finite unions over [seq] *)

  Lemma in_union_seq (F : nat -> ZFSet) m k x :
    x ∈ union_list (map F (seq k m)) ↔ exS nat (fun c => (if (k <=? c) && (c <? k + m) then TrueS else FalseS) ∧ x ∈ F c).
  Proof.
    induction m as [|m IH] in k |- *; cbn.
    - split; [intros h; destruct (ZFinempty x h)|].
      intros [c [hc _]]. destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + 0)); cbn in hc; try destruct hc; lia.
    - split.
      + intros h. apply inSetUnion in h. destruct h as [h|h].
        * exists k. split; [|exact h]. destruct (Nat.leb_spec k k), (Nat.ltb_spec k (k + S m)); try lia. exact ttS.
        * apply IH in h. destruct h as [c [hc h]]. exists c. split; [|exact h].
          destruct (Nat.leb_spec (S k) c), (Nat.ltb_spec c (S k + m)); cbn in hc; try destruct hc.
          destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + S m)); try lia. exact ttS.
      + intros [c [hc h]]. apply inSetUnion.
        destruct (Nat.eqb_spec c k) as [->|hne]; [left; exact h|right].
        apply IH. exists c. split; [|exact h].
        destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + S m)); cbn in hc; try destruct hc.
        destruct (Nat.leb_spec (S k) c), (Nat.ltb_spec c (S k + m)); try lia. exact ttS.
  Qed.

  Lemma union_seq_in_univ (F : nat -> ZFSet) m k :
    (forall c, k <= c -> c < k + m -> F c ∈ 𝕍 n) -> union_list (map F (seq k m)) ∈ 𝕍 n.
  Proof.
    induction m as [|m IH] in k |- *; cbn; intros h; [apply empty_in_univ|].
    apply setUnion_typing; [apply h; lia|]. apply IH. intros c h1 h2. apply h; lia.
  Qed.

  Definition ltS (p m : nat) : SProp := if p <? m then TrueS else FalseS.

  Lemma ltS_lt p m : ltS p m -> p < m.
  Proof. unfold ltS. destruct (Nat.ltb_spec p m); [easy|intros []]. Qed.

  Lemma lt_ltS p m : p < m -> ltS p m.
  Proof. unfold ltS. destruct (Nat.ltb_spec p m); [intros; exact ttS|lia]. Qed.

  Lemma in_Aset a : a ∈ Aset ↔ exS nat (fun c => ltS c nsh ∧ exS ZFSet (fun nr => nr ∈ NR c ∧ a ≡ lab c nr)).
  Proof.
    unfold Aset. refine (bi_trans (in_union_seq _ _ _ _) _). split.
    - intros [c [hc h]]. exists c. split.
      + apply lt_ltS. destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + nsh)); cbn in hc; try destruct hc; lia.
      + apply in_repl in h. destruct h as [nr [hnr e]]. exists nr. split; [exact hnr|exact e].
    - intros [c [hc [nr [hnr e]]]]. exists c. split.
      + apply ltS_lt in hc. destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + nsh)); try lia. exact ttS.
      + apply in_repl. exists nr. split; [exact hnr|exact e].
  Qed.

  Lemma lab_inj c c' nr nr' : lab c nr ≡ lab c' nr' -> c ≡ c' ∧ nr ≡ nr'.
  Proof. intros e. destruct (pair_inj _ _ _ _ e) as [e1 e2]. split; [exact (tag_inj _ _ e1)|exact e2]. Qed.

  Lemma pos_inj p p' d d' : pos p d ≡ pos p' d' -> p ≡ p' ∧ d ≡ d'.
  Proof. intros e. destruct (pair_inj _ _ _ _ e) as [e1 e2]. split; [exact (tag_inj _ _ e1)|exact e2]. Qed.

  Lemma in_Bset c nr b : c < nsh ->
    b ∈ Bset (lab c nr) ↔ exS nat (fun p => ltS p (npos c) ∧ exS ZFSet (fun d => d ∈ Dom c p nr ∧ b ≡ pos p d)).
  Proof.
    intros hc. unfold Bset. refine (bi_trans (in_union_seq _ _ _ _) _). split.
    - intros [c' [hc' h]]. apply ZFincomp in h. destruct h as [h e].
      unfold lab in e. pose proof (tag_inj _ _ (trans (sym (pfst_pair _ _)) e)) as ec.
      apply (eqS_nat_elim _ _ _ ec). intros <-. unfold lab in h.
      pose proof (transpS (fun z => b ∈ union_list (map (fun p => repl (Dom c p z) (pos p)) (seq 0 (npos c))))
                    (psnd_pair _ _) h) as h'.
      apply in_union_seq in h'. clear h. rename h' into h. destruct h as [p [hp h]].
      apply in_repl in h. destruct h as [d [hd ed]].
      exists p. split.
      + apply lt_ltS. destruct (Nat.leb_spec 0 p), (Nat.ltb_spec p (0 + npos c)); cbn in hp; try destruct hp; lia.
      + exists d. split; [exact hd|exact ed].
    - intros [p [hp [d [hd e]]]]. exists c. split.
      + destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + nsh)); try lia. exact ttS.
      + apply ZFincomp. split; [|unfold lab; apply pfst_pair].
        unfold lab.
        refine (transpS (fun z => b ∈ union_list (map (fun p => repl (Dom c p z) (pos p)) (seq 0 (npos c))))
                  (sym (psnd_pair _ _)) _).
        apply in_union_seq. exists p. split.
        * apply ltS_lt in hp. destruct (Nat.leb_spec 0 p), (Nat.ltb_spec p (0 + npos c)); try lia. exact ttS.
        * apply in_repl. exists d. split; [exact hd|exact e].
  Qed.

  Lemma sub_in_univ X Y : X ⊂ Y -> Y ∈ 𝕍 n -> X ∈ 𝕍 n.
  Proof.
    intros h hY. apply (ZFuniv_trans _ _ (𝒫 Y)); [apply ZFinpower; exact h|].
    exact (ZFuniv_power _ _ hY).
  Qed.

  Lemma Bset_in_univ c nr : c < nsh -> nr ∈ NR c -> Bset (lab c nr) ∈ 𝕍 n.
  Proof.
    intros hc hnr.
    apply sub_in_univ with (union_list (map (fun p => repl (Dom c p nr) (pos p)) (seq 0 (npos c)))).
    - intros b hb. apply (in_Bset c nr b hc) in hb. destruct hb as [p [hp [d [hd e]]]].
      apply in_union_seq. exists p. split.
      + apply ltS_lt in hp. destruct (Nat.leb_spec 0 p), (Nat.ltb_spec p (0 + npos c)); try lia. exact ttS.
      + apply in_repl. exists d. split; [exact hd|exact e].
    - apply union_seq_in_univ. intros p _ hp.
      apply repl_in_univ; [apply hDom; [exact hc|lia|exact hnr]|].
      intros d hd. unfold pos. apply setMkPair_sorting; [apply tag_in_univ|].
      exact (ZFuniv_trans _ _ _ hd (hDom c p nr hc ltac:(lia) hnr)).
  Qed.
  (** ** Graphs *)

  Lemma graph_snd f X Y x y : ZFgraph f X Y -> ZFpair x y ∈ f -> y ∈ Y.
  Proof.
    intros [hp _] h. destruct (hp _ h) as [x' [hx' [y' [hy' e]]]].
    destruct (pair_inj _ _ _ _ e) as [_ e2]. exact (transpS (fun z => z ∈ Y) (sym e2) hy').
  Qed.

  Lemma graph_app f X Y x : ZFgraph f X Y -> x ∈ X -> app f x ∈ Y ∧ ZFpair x (app f x) ∈ f.
  Proof.
    intros hg hx. pose proof hg as [_ hu]. destruct (hu x hx) as [y [[hy hyf] huy]].
    assert (e : app f x ≡ y).
    { apply app_unique; [exact hyf|]. intros y' hy'.
      exact (sym (huy y' (mkAndS (graph_snd f X Y x y' hg hy') hy'))). }
    split; [exact (transpS (fun z => z ∈ Y) (sym e) hy)|exact (transpS (fun z => ZFpair x z ∈ f) (sym e) hyf)].
  Qed.

  Lemma graph_ext f f' X Y : ZFgraph f X Y -> ZFgraph f' X Y ->
    (forall x, x ∈ X -> app f x ≡ app f' x) -> f ≡ f'.
  Proof.
    intros hg hg' e.
    assert (h : forall g g', ZFgraph g X Y -> ZFgraph g' X Y -> (forall x, x ∈ X -> app g x ≡ app g' x) ->
              forall q, q ∈ g -> q ∈ g').
    { intros g g' hg1 hg2 e' q hq. pose proof hg1 as [hp _].
      destruct (hp q hq) as [x [hx [y [hy eq]]]].
      have hxy := transpS (fun z => z ∈ g) eq hq.
      assert (ey : app g x ≡ y).
      { apply app_unique; [exact hxy|]. intros y' hy'. pose proof hg1 as [_ hu].
        destruct (hu x hx) as [y0 [[hy0 _] hu0]].
        exact (trans (sym (hu0 y' (mkAndS (graph_snd g X Y x y' hg1 hy') hy')))
                     (hu0 y (mkAndS hy hxy))). }
      refine (transpS (fun z => z ∈ g') (sym eq) _).
      refine (transpS (fun z => ZFpair x z ∈ g') (trans (sym (e' x hx)) ey) _).
      exact (sndS (graph_app g' X Y x hg2 hx)). }
    apply ZFext; [exact (h f f' hg hg' e)|].
    exact (h f' f hg' hg (fun x hx => sym (e x hx))).
  Qed.

  (** ** The values of the trees *)

  Section Trees.
    Context (W : ZFSet) (hWn : W ∈ 𝕍 n).
    Context (hWchar : forall w, w ∈ W ↔ ∃ a ∈ Aset, exS ZFSet (fun f => ZFgraph f (Bset a) W ∧ w ≡ ZFpair a f)).

    Definition Dcl (R : nat -> ZFSet -> ZFSet -> SProp) : SProp :=
      forall c nr f h, c < nsh -> nr ∈ NR c -> ZFgraph f (Bset (lab c nr)) W ->
        (forall p d, p < npos c -> d ∈ Dom c p nr -> R (cb c p) (app f (pos p d)) (h p d)) ->
        R (bd c) (ZFpair (lab c nr) f) (mkv c nr h).

    Definition D (j : nat) (t y : ZFSet) : SProp := forall R, Dcl R -> R j t y.

    Lemma D_intro : Dcl D.
    Proof. intros c nr f h hc hnr hf hch R hR. apply hR; [exact hc|exact hnr|exact hf|]. intros p d hp hd. exact (hch p d hp hd R hR). Qed.

    Definition Dinv (j : nat) (t y : ZFSet) : SProp :=
      exS nat (fun c => ltS c nsh ∧ bd c ≡ j ∧ exS ZFSet (fun nr => nr ∈ NR c ∧
        exS ZFSet (fun f => ZFgraph f (Bset (lab c nr)) W ∧
          exS (nat -> ZFSet -> ZFSet) (fun h =>
            (forall p d, p < npos c -> d ∈ Dom c p nr -> D (cb c p) (app f (pos p d)) (h p d)) ∧
            t ≡ ZFpair (lab c nr) f ∧ y ≡ mkv c nr h)))).

    Lemma D_inv j t y : D j t y -> Dinv j t y.
    Proof.
      intros hd. refine (sndS (hd (fun j t y => D j t y ∧ Dinv j t y) _)).
      intros c nr f h hc hnr hf hch. split.
      - apply D_intro; [exact hc|exact hnr|exact hf|]. intros p d hp hdd. exact (fstS (hch p d hp hdd)).
      - exists c. split; [exact (lt_ltS _ _ hc)|]. split; [reflexivity|].
        exists nr. split; [exact hnr|]. exists f. split; [exact hf|]. exists h.
        split; [intros p d hp hdd; exact (fstS (hch p d hp hdd))|]. split; reflexivity.
    Qed.

    Lemma D_small j t y : D j t y -> y ∈ 𝕍 n.
    Proof.
      intros hd. apply (hd (fun _ _ y => y ∈ 𝕍 n)).
      intros c nr f h hc hnr hf hch. exact (hsmall c nr h hc hnr hch).
    Qed.

    Lemma D_func j t y : D j t y -> forall y', D j t y' -> y ≡ y'.
    Proof.
      intros hd. apply (hd (fun j t y => forall y', D j t y' -> y ≡ y')).
      intros c nr f h hc hnr hf IH y' hy'.
      destruct (D_inv _ _ _ hy') as [c' [hc' [_ [nr' [hnr' [f' [hf' [h' [hch' [et ey]]]]]]]]]].
      destruct (pair_inj _ _ _ _ et) as [el ef].
      destruct (lab_inj _ _ _ _ el) as [ec enr].
      apply (eqS_nat_elim _ _ _ ec). intros <-.
      refine (trans _ (sym ey)).
      refine (trans _ (fequal (fun z => mkv c z h') enr)).
      apply hext. intros p d hp hdd.
      apply IH; [exact hp|exact hdd|].
      have hdd' := transpS (fun z => d ∈ Dom c p z) enr hdd.
      have hc'' := hch' p d hp hdd'.
      exact (transpS (fun z => D (cb c p) (app z (pos p d)) (h' p d)) (sym ef) hc'').
    Qed.

    Lemma D_inj j t y : D j t y -> forall t', D j t' y -> t ≡ t'.
    Proof.
      intros hd. apply (hd (fun j t y => forall t', D j t' y -> t ≡ t')).
      intros c nr f h hc hnr hf IH t' ht'.
      destruct (D_inv _ _ _ ht') as [c' [hc' [eb [nr' [hnr' [f' [hf' [h' [hch' [et ey]]]]]]]]]].
      apply (eqS_nat_elim _ _ _ eb). intros eb'.
      destruct (hinj c c' nr nr' h h' hc (ltS_lt _ _ hc') (eq_sym eb') hnr hnr' ey) as [ec [enr eh]].
      apply (eqS_nat_elim _ _ _ ec). intros <-.
      refine (trans _ (sym et)).
      refine (trans _ (fequal (fun z => ZFpair (lab c z) f') enr)).
      apply (fequal (ZFpair (lab c nr))).
      have hf'' := transpS (fun z => ZFgraph f' (Bset (lab c z)) W) (sym enr) hf'.
      apply (graph_ext f f' _ W hf hf'').
      intros b hb. apply (in_Bset c nr b hc) in hb. destruct hb as [p [hp [d [hdd eb2]]]].
      refine (transpS (fun z => app f z ≡ app f' z) (sym eb2) _).
      apply (IH p d (ltS_lt _ _ hp) hdd).
      have hdd' := transpS (fun z => d ∈ Dom c p z) enr hdd.
      exact (transpS (fun z => D (cb c p) (app f' (pos p d)) z) (sym (eh p d (ltS_lt _ _ hp) hdd))
               (hch' p d (ltS_lt _ _ hp) hdd')).
    Qed.

    (** ** The values of each type *)

    Definition Wj (j : nat) : ZFSet := ZFcomp W (fun t => exS ZFSet (fun y => D j t y)).

    Definition valj (j : nat) (t : ZFSet) : ZFSet := ι (ZFcomp (𝕍 n) (fun y => D j t y)).

    Definition Sj (j : nat) : ZFSet := repl (Wj j) (valj j).

    Lemma valj_spec j t y : D j t y -> valj j t ≡ y.
    Proof.
      intros hd.
      assert (h : valj j t ∈ ZFcomp (𝕍 n) (fun y => D j t y)).
      { apply ZFindescr. exists y. split.
        - apply ZFincomp. split; [exact (D_small _ _ _ hd)|exact hd].
        - intros y' hy'. apply ZFincomp in hy'. exact (D_func _ _ _ hd _ (sndS hy')). }
      apply ZFincomp in h. exact (D_func _ _ _ (sndS h) _ hd).
    Qed.

    Lemma in_Sj j y : y ∈ Sj j ↔ exS ZFSet (fun t => t ∈ W ∧ D j t y).
    Proof.
      unfold Sj. split.
      - intros h. apply in_repl in h. destruct h as [t [ht e]]. apply ZFincomp in ht.
        destruct ht as [ht [y0 hy0]]. exists t. split; [exact ht|].
        exact (transpS (fun z => D j t z) (trans (sym (valj_spec _ _ _ hy0)) (sym e)) hy0).
      - intros [t [ht hd]]. apply in_repl. exists t. split.
        + apply ZFincomp. split; [exact ht|]. exists y. exact hd.
        + exact (sym (valj_spec _ _ _ hd)).
    Qed.

    Lemma Sj_in_univ j : Sj j ∈ 𝕍 n.
    Proof.
      unfold Sj. apply repl_in_univ.
      - apply (sub_in_univ _ W); [|exact hWn]. intros t ht. apply ZFincomp in ht. exact (fstS ht).
      - intros t ht. apply ZFincomp in ht. destruct ht as [_ [y hy]].
        exact (transpS (fun z => z ∈ 𝕍 n) (sym (valj_spec _ _ _ hy)) (D_small _ _ _ hy)).
    Qed.

    (** The tree a value of a type comes from. *)
    Definition tree_of (j : nat) (y : ZFSet) : ZFSet := ι (ZFcomp W (fun t => D j t y)).

    Lemma tree_of_spec j y : y ∈ Sj j -> tree_of j y ∈ W ∧ D j (tree_of j y) y.
    Proof.
      intros hy. apply in_Sj in hy. destruct hy as [t [ht hd]].
      assert (h : tree_of j y ∈ ZFcomp W (fun t => D j t y)).
      { apply ZFindescr. exists t. split.
        - apply ZFincomp. split; [exact ht|exact hd].
        - intros t' ht'. apply ZFincomp in ht'. exact (D_inj _ _ _ hd _ (sndS ht')). }
      apply ZFincomp in h. exact h.
    Qed.

    Lemma Sj_closed c nr h : c < nsh -> nr ∈ NR c ->
      (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ Sj (cb c p)) -> mkv c nr h ∈ Sj (bd c).
    Proof.
      intros hc hnr hch.
      set (φ := fun b x => exS nat (fun p => exS ZFSet (fun d =>
                  ltS p (npos c) ∧ d ∈ Dom c p nr ∧ b ≡ pos p d ∧
                  x ≡ ZFpair b (tree_of (cb c p) (h p d))))).
      assert (hex : forall b, b ∈ Bset (lab c nr) -> exU ZFSet (φ b)).
      { intros b hb. apply (in_Bset c nr b hc) in hb. destruct hb as [p [hp [d [hdd eb]]]].
        exists (ZFpair b (tree_of (cb c p) (h p d))). split.
        - exists p. exists d. split; [exact hp|]. split; [exact hdd|]. split; [exact eb|reflexivity].
        - intros x [p' [d' [_ [_ [eb' ex]]]]]. refine (trans _ (sym ex)).
          destruct (pos_inj _ _ _ _ (trans (sym eb) eb')) as [ep ed].
          apply (eqS_nat_elim _ _ _ ep). intros <-.
          exact (fequal (fun z => ZFpair b (tree_of (cb c p) (h p z))) ed). }
      set (f := ZFreplacement (Bset (lab c nr)) φ).
      have hinf := fun x => ZFinreplacement (Bset (lab c nr)) φ x hex.
      assert (happ : forall p d, p < npos c -> d ∈ Dom c p nr ->
                ZFpair (pos p d) (tree_of (cb c p) (h p d)) ∈ f).
      { intros p d hp hdd. apply hinf. exists (pos p d). split.
        - apply (in_Bset c nr _ hc). exists p. split; [exact (lt_ltS _ _ hp)|]. exists d. split; [exact hdd|reflexivity].
        - exists p. exists d. split; [exact (lt_ltS _ _ hp)|]. split; [exact hdd|]. split; reflexivity. }
      assert (hgraph : ZFgraph f (Bset (lab c nr)) W).
      { split.
        - intros q hq. apply hinf in hq. destruct hq as [b [hb [p [d [hp [hdd [eb eq]]]]]]].
          exists b. split; [exact hb|]. exists (tree_of (cb c p) (h p d)). split; [|exact eq].
          exact (fstS (tree_of_spec _ _ (hch p d (ltS_lt _ _ hp) hdd))).
        - intros b hb. pose proof hb as hb'. apply (in_Bset c nr b hc) in hb'.
          destruct hb' as [p [hp [d [hdd eb]]]].
          exists (tree_of (cb c p) (h p d)). split.
          + split; [exact (fstS (tree_of_spec _ _ (hch p d (ltS_lt _ _ hp) hdd)))|].
            exact (transpS (fun z => ZFpair z _ ∈ f) (sym eb) (happ p d (ltS_lt _ _ hp) hdd)).
          + intros t [_ ht]. apply hinf in ht. destruct ht as [b' [_ [p' [d' [_ [_ [eb' eq]]]]]]].
            destruct (pair_inj _ _ _ _ eq) as [e1 e2].
            destruct (pos_inj _ _ _ _ (trans (trans (sym eb) e1) eb')) as [ep ed].
            apply (eqS_nat_elim _ _ _ ep). intros <-.
            refine (trans _ (sym e2)). exact (fequal (fun z => tree_of (cb c p) (h p z)) ed). }
      assert (hat : forall p d, p < npos c -> d ∈ Dom c p nr -> app f (pos p d) ≡ tree_of (cb c p) (h p d)).
      { intros p d hp hdd.
        assert (hb : pos p d ∈ Bset (lab c nr)).
        { apply (in_Bset c nr _ hc). exists p. split; [exact (lt_ltS _ _ hp)|]. exists d. split; [exact hdd|reflexivity]. }
        destruct (graph_app f _ W (pos p d) hgraph hb) as [_ hpa].
        pose proof hgraph as [_ hu]. destruct (hu _ hb) as [y [[hy hyf] huy]].
        exact (trans (sym (huy _ (mkAndS (graph_snd _ _ _ _ _ hgraph hpa) hpa)))
                     (huy _ (mkAndS (fstS (tree_of_spec _ _ (hch p d hp hdd))) (happ p d hp hdd)))). }
      apply in_Sj. exists (ZFpair (lab c nr) f). split.
      - apply hWchar. exists (lab c nr). split.
        + apply in_Aset. exists c. split; [exact (lt_ltS _ _ hc)|]. exists nr. split; [exact hnr|reflexivity].
        + exists f. split; [exact hgraph|reflexivity].
      - apply D_intro; [exact hc|exact hnr|exact hgraph|]. intros p d hp hdd.
        exact (transpS (fun z => D (cb c p) z (h p d)) (sym (hat p d hp hdd))
                 (sndS (tree_of_spec _ _ (hch p d hp hdd)))).
    Qed.
  End Trees.

  Lemma Aset_in_univ : Aset ∈ 𝕍 n.
  Proof.
    unfold Aset. apply union_seq_in_univ. intros c _ hc.
    apply repl_in_univ; [apply hNR; lia|]. intros nr hnr. unfold lab.
    apply setMkPair_sorting; [apply tag_in_univ|exact (ZFuniv_trans _ _ _ hnr (hNR c ltac:(lia)))].
  Qed.

  Lemma Bset_small a : a ∈ Aset -> Bset a ∈ 𝕍 n.
  Proof.
    intros ha. apply in_Aset in ha. destruct ha as [c [hc [nr [hnr e]]]].
    exact (transpS (fun z => Bset z ∈ 𝕍 n) (sym e) (Bset_in_univ c nr (ltS_lt _ _ hc) hnr)).
  Qed.

  (** The small bound. *)
  Theorem W_bound :
    exS (nat -> ZFSet) (fun S => (forall j, S j ∈ 𝕍 n) ∧
      (forall c nr h, c < nsh -> nr ∈ NR c ->
         (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ S (cb c p)) -> mkv c nr h ∈ S (bd c))).
  Proof.
    destruct (ZFuniv_W n Aset Bset Aset_in_univ Bset_small) as [W [hWn [hWchar _]]].
    exists (Sj W). split.
    - intros j. exact (Sj_in_univ W hWn j).
    - intros c nr h hc hnr hch. exact (Sj_closed W hWchar c nr h hc hnr hch).
  Qed.
End WBound.
End ModelW.
