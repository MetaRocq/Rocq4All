(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFNat.

(** * The universes are closed under W-types

    The functor [UnivW] proves [univ_W] over [IZFU] of [SetTheory.v]: each
    universe [𝕍 n] is closed under W-types.  This used to be the axiom
    [ZFuniv_W] of [IZFU]; it is derivable from the other axioms,
    intuitionistically, without choice and without ∈-induction, and the
    statement below is literally the one of the former axiom (with the
    definitions [ZFpair] and [ZFgraph] of [IZFU]).

    Construction (see [design/R331-zfuniv-w.md]).  A tree is coded by the
    set of its labelled nodes [(a, s)], [a ∈ A] its label and [s] its
    address, an element of [N := 𝒫 (ω × C)] with [C] the union of the
    [B a]; [cons b s] shifts [s] by one and puts [b] at [0].  Codes are
    elements of the small set [𝒫 (A × N)].  An impredicative relation
    [R t w] ("[t] codes the tree [w]") decodes them; it is functional and
    injective, and [W] is its (small) image. *)

Module UnivW (Import Z : IZFU).

(** The set-theoretic library over [Z]: singletons, binary unions,
    products and their Kuratowski pairs (which are [ZFpair]), families of
    sets and the facts about [ω]. *)
Module Import L := ZFNat.ZFNat Z.

(** ** Basic facts not in the library *)

(** As [ModelSets.pair_inj] (with the same proof); [ModelSets] is not
    instantiated here, as requiring it costs more than this file. *)
Lemma pair_inj {a b a' b' : ZFSet} : ZFpair a b ≡ ZFpair a' b' -> a ≡ a' ∧ b ≡ b'.
Proof.
  intros e.
  assert (ha : a ∈ { a ; a' }) by (apply ZFinpairing; now left).
  assert (hc : a' ∈ { a ; a' }) by (apply ZFinpairing; now right).
  assert (hb : b ∈ { b ; b' }) by (apply ZFinpairing; now left).
  assert (hd : b' ∈ { b ; b' }) by (apply ZFinpairing; now right).
  split.
  - refine (trans (sym (setPairβ1 ha hb)) _).
    refine (trans _ (setPairβ1 hc hd)).
    exact (fequal (setFstPair { a ; a' } { b ; b' }) e).
  - refine (trans (sym (setPairβ2 ha hb)) _).
    refine (trans _ (setPairβ2 hc hd)).
    exact (fequal (setSndPair { a ; a' } { b ; b' }) e).
Qed.

Lemma comp_sub (A : ZFSet) (φ : ZFSet -> SProp) : { x ϵ A ∣ φ x } ⊂ A.
Proof. intros x Hx. apply ZFincomp in Hx. exact (fstS Hx). Qed.

Lemma ext_iff {X Y : ZFSet} : (forall z, z ∈ X ↔ z ∈ Y) -> X ≡ Y.
Proof.
  intro H. apply ZFext; intros z Hz; apply (H z); exact Hz.
Qed.

Lemma small_sub (n : nat) {X Y : ZFSet} : X ⊂ Y -> Y ∈ 𝕍 n -> X ∈ 𝕍 n.
Proof.
  intros HXY HY. apply (ZFuniv_trans n X (𝒫 Y)).
  - apply ZFinpower. exact HXY.
  - apply ZFuniv_power. exact HY.
Qed.

Lemma prod_inv {X Y p : ZFSet} : p ∈ X ⨯ Y -> ∃ x ∈ X, (∃ y ∈ Y, p ≡ ZFpair x y).
Proof. intro H. apply ZFincomp in H. exact (sndS H). Qed.

(** ** Codes of trees *)

Section Codes.
Variable n : nat.
Variable A : ZFSet.
Variable B : ZFSet -> ZFSet.
Hypothesis HA : A ∈ 𝕍 n.
Hypothesis HB : ∀ a ∈ A, B a ∈ 𝕍 n.

Lemma A_small_elt {a : ZFSet} : a ∈ A -> a ∈ 𝕍 n.
Proof. intro Ha. exact (ZFuniv_trans n a A Ha HA). Qed.

(** All arities at once. *)
Definition C : ZFSet := setFamUnion n A B.

Lemma C_small : C ∈ 𝕍 n.
Proof. exact (setFamUnion_typing n HA HB). Qed.

Lemma in_C {a b : ZFSet} : a ∈ A -> b ∈ B a -> b ∈ C.
Proof. intros Ha Hb. exact (inSetFamUnion HB Ha Hb). Qed.

(** Addresses: arbitrary relations between ω and [C]. *)
Definition ωC : ZFSet := ω ⨯ C.
Definition N : ZFSet := 𝒫 ωC.

Lemma N_small : N ∈ 𝕍 n.
Proof.
  apply ZFuniv_power. apply setProd_typing. 1: apply ZFuniv_uncountable. exact C_small.
Qed.

Lemma empty_in_N : ∅ ∈ N.
Proof. apply ZFinpower. intros z Hz. destruct (ZFinempty z Hz). Qed.

Definition cons (b s : ZFSet) : ZFSet :=
  { q ϵ ωC ∣ q ≡ ZFpair ∅ b ∨
             exS ZFSet (fun i => exS ZFSet (fun x => ZFpair i x ∈ s ∧ q ≡ ZFpair (ZFsuc i) x)) }.

Lemma cons_N (b s : ZFSet) : cons b s ∈ N.
Proof. apply ZFinpower. apply comp_sub. Qed.

Lemma head_in_cons {b : ZFSet} (s : ZFSet) : b ∈ C -> ZFpair ∅ b ∈ cons b s.
Proof.
  intro Hb. apply ZFincomp. split. 2: now left.
  apply setMkPair_typing. 1: exact zero_typing. exact Hb.
Qed.

Lemma nil_ne_cons {b s : ZFSet} : b ∈ C -> ∅ ≡ cons b s -> FalseS.
Proof.
  intros Hb H. apply (ZFinempty (ZFpair ∅ b)).
  refine (transpS (fun X => ZFpair ∅ b ∈ X) (sym H) _). now apply head_in_cons.
Qed.

Lemma cons_head {b b' s s' : ZFSet} : b ∈ C -> cons b s ⊂ cons b' s' -> b ≡ b'.
Proof.
  intros Hb H. pose proof (H _ (head_in_cons s Hb)) as H0.
  apply ZFincomp in H0. destruct H0 as [ _ [ H0 | [ i [ x [ _ H0 ] ] ] ] ].
  - exact (sndS (pair_inj H0)).
  - destruct (zero_ne_suc i (fstS (pair_inj H0))).
Qed.

Lemma cons_tail {b b' s s' : ZFSet} : s ∈ N -> s' ∈ N -> cons b s ⊂ cons b' s' -> s ⊂ s'.
Proof.
  intros Hs Hs' H z Hz.
  pose proof (fstS (ZFinpower _ _) Hs z Hz) as Hz'.
  apply prod_inv in Hz'. destruct Hz' as [ i [ Hi [ x [ Hx Hzix ] ] ] ].
  destruct (sym Hzix).
  assert (Hc : ZFpair (ZFsuc i) x ∈ cons b s).
  { apply ZFincomp. split.
    - apply setMkPair_typing. 1: now apply suc_typing. exact Hx.
    - right. exists i. exists x. split. 1: exact Hz. reflexivity. }
  apply H in Hc. apply ZFincomp in Hc. destruct Hc as [ _ [ Hc | [ i' [ x' [ Hix' Hc ] ] ] ] ].
  - destruct (zero_ne_suc i (sym (fstS (pair_inj Hc)))).
  - destruct (pair_inj Hc) as [ Hii Hxx ].
    pose proof (fstS (ZFinpower _ _) Hs' _ Hix') as Hi'.
    apply setMkPair_detyping in Hi'.
    pose proof (suc_inj Hi (fstS Hi') Hii) as Hii'.
    destruct (sym Hii'), (sym Hxx). exact Hix'.
Qed.

Lemma cons_inj {b b' s s' : ZFSet} : b ∈ C -> b' ∈ C -> s ∈ N -> s' ∈ N ->
  cons b s ≡ cons b' s' -> b ≡ b' ∧ s ≡ s'.
Proof.
  intros Hb Hb' Hs Hs' H. split.
  - apply (cons_head (s := s) (s' := s') Hb). intros z Hz. exact (transpS (fun X => z ∈ X) H Hz).
  - apply ZFext.
    + apply (cons_tail (b := b) (b' := b') Hs Hs'). intros z Hz. exact (transpS (fun X => z ∈ X) H Hz).
    + apply (cons_tail (b := b') (b' := b) Hs' Hs). intros z Hz. exact (transpS (fun X => z ∈ X) (sym H) Hz).
Qed.

(** Labelled nodes, and the code of a tree with root label [a] and
    subtree codes [c b]. *)
Definition Nd : ZFSet := A ⨯ N.

Lemma Nd_small : 𝒫 Nd ∈ 𝕍 n.
Proof. apply ZFuniv_power. apply setProd_typing. 1: exact HA. exact N_small. Qed.

Definition mk (a : ZFSet) (c : ZFSet -> ZFSet) : ZFSet :=
  { x ϵ Nd ∣ x ≡ ZFpair a ∅ ∨
     (∃ b ∈ B a, exS ZFSet (fun a' => exS ZFSet (fun s => ZFpair a' s ∈ c b ∧ x ≡ ZFpair a' (cons b s)))) }.

Lemma mk_code (a : ZFSet) (c : ZFSet -> ZFSet) : mk a c ∈ 𝒫 Nd.
Proof. apply ZFinpower. apply comp_sub. Qed.

Lemma root_in_mk {a : ZFSet} (c : ZFSet -> ZFSet) : a ∈ A -> ZFpair a ∅ ∈ mk a c.
Proof.
  intro Ha. apply ZFincomp. split. 2: now left.
  apply setMkPair_typing. 1: exact Ha. exact empty_in_N.
Qed.

Definition sub_codes (a : ZFSet) (c : ZFSet -> ZFSet) : SProp := ∀ b ∈ B a, c b ⊂ Nd.

Lemma mk_root {a a' : ZFSet} {c c' : ZFSet -> ZFSet} : a ∈ A -> a' ∈ A ->
  mk a c ⊂ mk a' c' -> a ≡ a'.
Proof.
  intros Ha Ha' H. pose proof (H _ (root_in_mk c Ha)) as H0.
  apply ZFincomp in H0. destruct H0 as [ _ [ H0 | [ b [ Hb [ a2 [ s [ _ H0 ] ] ] ] ] ] ].
  - exact (fstS (pair_inj H0)).
  - destruct (nil_ne_cons (in_C Ha' Hb) (sndS (pair_inj H0))).
Qed.

Lemma mk_child {a : ZFSet} {c c' : ZFSet -> ZFSet} : a ∈ A -> sub_codes a c -> sub_codes a c' ->
  mk a c ⊂ mk a c' -> ∀ b ∈ B a, c b ⊂ c' b.
Proof.
  intros Ha Hc Hc' H b Hb z Hz.
  pose proof (Hc b Hb z Hz) as Hz'. apply prod_inv in Hz'.
  destruct Hz' as [ a1 [ Ha1 [ s [ Hs Hzs ] ] ] ]. destruct (sym Hzs).
  assert (Hm : ZFpair a1 (cons b s) ∈ mk a c).
  { apply ZFincomp. split.
    - apply setMkPair_typing. 1: exact Ha1. apply cons_N.
    - right. exists b. split. 1: exact Hb. exists a1. exists s. split. 1: exact Hz. reflexivity. }
  apply H in Hm. apply ZFincomp in Hm.
  destruct Hm as [ _ [ Hm | [ b' [ Hb' [ a2 [ s2 [ Hs2 Hm ] ] ] ] ] ] ].
  - destruct (nil_ne_cons (in_C Ha Hb) (sym (sndS (pair_inj Hm)))).
  - destruct (pair_inj Hm) as [ Haa Hcons ].
    pose proof (setMkPair_detyping (Hc' b' Hb' _ Hs2)) as Hs2'.
    destruct (cons_inj (in_C Ha Hb) (in_C Ha Hb') Hs (sndS Hs2') Hcons) as [ Hbb Hss ].
    destruct (sym Haa), (sym Hbb), (sym Hss). exact Hs2.
Qed.

Lemma mk_inj {a a' : ZFSet} {c c' : ZFSet -> ZFSet} : a ∈ A -> a' ∈ A ->
  sub_codes a c -> sub_codes a' c' -> mk a c ≡ mk a' c' -> a ≡ a' ∧ (∀ b ∈ B a, c b ≡ c' b).
Proof.
  intros Ha Ha' Hc Hc' H.
  assert (Haa : a ≡ a').
  { apply (mk_root (c := c) (c' := c') Ha Ha'). intros z Hz. exact (transpS (fun X => z ∈ X) H Hz). }
  split. 1: exact Haa. destruct (sym Haa).
  intros b Hb. apply ZFext.
  - apply (mk_child Ha Hc Hc'). 2: exact Hb. intros z Hz. exact (transpS (fun X => z ∈ X) H Hz).
  - apply (mk_child Ha Hc' Hc). 2: exact Hb. intros z Hz. exact (transpS (fun X => z ∈ X) (sym H) Hz).
Qed.

Lemma mk_cong {a : ZFSet} {c c' : ZFSet -> ZFSet} : (∀ b ∈ B a, c b ≡ c' b) -> mk a c ≡ mk a c'.
Proof.
  intro H. apply ext_iff. intro z. split.
  - intro Hz. apply ZFincomp in Hz. destruct Hz as [ Hz [ Hz' | [ b [ Hb [ a' [ s [ Hs Hzs ] ] ] ] ] ] ];
      apply ZFincomp; split; try exact Hz.
    + now left.
    + right. exists b. split. 1: exact Hb. exists a'. exists s. split. 2: exact Hzs.
      exact (transpS (fun X => ZFpair a' s ∈ X) (H b Hb) Hs).
  - intro Hz. apply ZFincomp in Hz. destruct Hz as [ Hz [ Hz' | [ b [ Hb [ a' [ s [ Hs Hzs ] ] ] ] ] ] ];
      apply ZFincomp; split; try exact Hz.
    + now left.
    + right. exists b. split. 1: exact Hb. exists a'. exists s. split. 2: exact Hzs.
      exact (transpS (fun X => ZFpair a' s ∈ X) (sym (H b Hb)) Hs).
Qed.

(** ** Decoding: [R t w], "[t] codes the tree [w]" *)

(** One node: root label [a], children graph [f], children codes [c]. *)
Definition node (Q : ZFSet -> ZFSet -> SProp) (a f : ZFSet) (c : ZFSet -> ZFSet) : SProp :=
  a ∈ A ∧ sub_codes a c ∧
  (∀ p ∈ f, (∃ b ∈ B a, exS ZFSet (fun y => p ≡ ZFpair b y ∧ Q (c b) y))) ∧
  (∀ b ∈ B a, exS ZFSet (fun y => ZFpair b y ∈ f)).

Definition Rclosed (Q : ZFSet -> ZFSet -> SProp) : SProp :=
  forall a f (c : ZFSet -> ZFSet), node Q a f c -> Q (mk a c) (ZFpair a f).

Definition R (t w : ZFSet) : SProp := forall Q, Rclosed Q -> Q t w.

Lemma node_mono {Q Q' : ZFSet -> ZFSet -> SProp} {a f : ZFSet} {c : ZFSet -> ZFSet} :
  (forall t w, Q t w -> Q' t w) -> node Q a f c -> node Q' a f c.
Proof.
  intros HQ [ Ha [ Hc [ H1 H2 ] ] ]. split. 1: exact Ha. split. 1: exact Hc. split. 2: exact H2.
  intros p Hp. destruct (H1 p Hp) as [ b [ Hb [ y [ Hpy Hy ] ] ] ].
  exists b. split. 1: exact Hb. exists y. split. 1: exact Hpy. now apply HQ.
Qed.

Lemma R_intro : Rclosed R.
Proof.
  intros a f c H Q HQ. apply HQ. refine (node_mono _ H). intros t w Htw. exact (Htw Q HQ).
Qed.

Lemma R_ind (Q : ZFSet -> ZFSet -> SProp) : Rclosed Q -> forall t w, R t w -> Q t w.
Proof. intros HQ t w H. exact (H Q HQ). Qed.

Lemma R_inv {t w : ZFSet} : R t w ->
  exS ZFSet (fun a => exS ZFSet (fun f => exS (ZFSet -> ZFSet) (fun c =>
    node R a f c ∧ t ≡ mk a c ∧ w ≡ ZFpair a f))).
Proof.
  intro H. refine (sndS (R_ind (fun t w => R t w ∧ exS ZFSet (fun a => exS ZFSet (fun f => exS (ZFSet -> ZFSet) (fun c =>
    node R a f c ∧ t ≡ mk a c ∧ w ≡ ZFpair a f)))) _ t w H)).
  intros a f c Hn. split.
  - apply R_intro. refine (node_mono _ Hn). intros t' w' Htw. exact (fstS Htw).
  - exists a. exists f. exists c. split. 2: split; reflexivity.
    refine (node_mono _ Hn). intros t' w' Htw. exact (fstS Htw).
Qed.

Lemma node_lookup {Q : ZFSet -> ZFSet -> SProp} {a f b y : ZFSet} {c : ZFSet -> ZFSet} :
  node Q a f c -> ZFpair b y ∈ f -> b ∈ B a ∧ Q (c b) y.
Proof.
  intros [ _ [ _ [ H1 _ ] ] ] Hp. destruct (H1 _ Hp) as [ b' [ Hb' [ y' [ Hpy Hy ] ] ] ].
  destruct (pair_inj Hpy) as [ Hbb Hyy ]. destruct (sym Hbb), (sym Hyy). split; assumption.
Qed.

Lemma R_code {t w : ZFSet} : R t w -> t ∈ 𝒫 Nd.
Proof.
  apply (R_ind (fun t w => t ∈ 𝒫 Nd)). intros a f c _. apply mk_code.
Qed.

Lemma R_fun {t w w' : ZFSet} : R t w -> R t w' -> w ≡ w'.
Proof.
  intro H. revert w'. revert t w H.
  apply (R_ind (fun t w => forall w', R t w' -> w ≡ w')).
  intros a f c Hn w' Hw'.
  destruct (R_inv Hw') as [ a' [ f' [ c' [ Hn' [ Ht Hw ] ] ] ] ].
  destruct (mk_inj (fstS Hn) (fstS Hn') (fstS (sndS Hn)) (fstS (sndS Hn')) Ht) as [ Haa Hcc ].
  destruct (sym Hw). destruct Haa. refine (fequal (ZFpair a) _).
  apply ext_iff. intro z. split.
  - intro Hz. destruct (fstS (sndS (sndS Hn)) z Hz) as [ b [ Hb [ y [ Hzy Hy ] ] ] ].
    destruct (sym Hzy).
    destruct (sndS (sndS (sndS Hn')) b Hb) as [ y' Hy' ].
    pose proof (sndS (node_lookup Hn' Hy')) as Ry'.
    pose proof (transpS (fun X => R X y') (sym (Hcc b Hb)) Ry') as Ry''.
    pose proof (Hy y' Ry'') as Hyy. destruct (sym Hyy). exact Hy'.
  - intro Hz. destruct (fstS (sndS (sndS Hn')) z Hz) as [ b [ Hb [ y' [ Hzy Hy' ] ] ] ].
    destruct (sym Hzy).
    destruct (sndS (sndS (sndS Hn)) b Hb) as [ y Hy ].
    pose proof (sndS (node_lookup Hn Hy)) as Qy.
    pose proof (transpS (fun X => R X y') (sym (Hcc b Hb)) Hy') as Ry''.
    pose proof (Qy y' Ry'') as Hyy. destruct (sym Hyy). exact Hy.
Qed.

Lemma R_inj {t t' w : ZFSet} : R t w -> R t' w -> t ≡ t'.
Proof.
  intro H. revert t'. revert t w H.
  apply (R_ind (fun t w => forall t', R t' w -> t ≡ t')).
  intros a f c Hn t' Ht'.
  destruct (R_inv Ht') as [ a' [ f' [ c' [ Hn' [ Ht Hw ] ] ] ] ].
  destruct (pair_inj Hw) as [ Haa Hff ]. destruct (sym Ht). destruct Haa, Hff.
  apply mk_cong. intros b Hb.
  destruct (sndS (sndS (sndS Hn)) b Hb) as [ y Hy ].
  pose proof (sndS (node_lookup Hn Hy)) as Qy.
  pose proof (sndS (node_lookup Hn' Hy)) as Ry.
  exact (Qy _ Ry).
Qed.

Lemma R_small {t w : ZFSet} : R t w -> w ∈ 𝕍 n.
Proof.
  intro H. refine (sndS (R_ind (fun t w => R t w ∧ w ∈ 𝕍 n) _ t w H)).
  intros a f c Hn. split.
  - apply R_intro. refine (node_mono _ Hn). intros t' w' Htw. exact (fstS Htw).
  - destruct Hn as [ Ha [ Hc [ H1 H2 ] ] ].
    pose proof (HB a Ha) as HBa.
    apply setMkPair_sorting. 1: exact (A_small_elt Ha).
    pose (φ := fun b x => exS ZFSet (fun y => ZFpair b y ∈ f ∧ x ≡ setSingl (ZFpair b y))).
    refine (small_sub n (Y := ⋃ { x ϵ 𝕍 n ∣ ∃ i ∈ B a, φ i x }) _ _).
    + intros z Hz. destruct (H1 z Hz) as [ b [ Hb [ y [ Hzy _ ] ] ] ].
      destruct (sym Hzy).
      pose proof (sndS (sndS (node_lookup (Q := fun t w => R t w ∧ w ∈ 𝕍 n) (mkAndS Ha (mkAndS Hc (mkAndS H1 H2))) Hz))) as Hy.
      apply ZFinunion. exists (setSingl (ZFpair b y)). split. 2: now apply inSetSingl.
      apply ZFincomp. split.
      * apply setSingl_sorting. apply setMkPair_sorting. 2: exact Hy. exact (ZFuniv_trans n b (B a) Hb HBa).
      * exists b. split. 1: exact Hb. exists y. split. 1: exact Hz. reflexivity.
    + apply ZFuniv_union. 1: exact HBa.
      intros b Hb. destruct (H2 b Hb) as [ y Hy ].
      pose proof (node_lookup (Q := fun t w => R t w ∧ w ∈ 𝕍 n) (mkAndS Ha (mkAndS Hc (mkAndS H1 H2))) Hy) as [ _ [ Ry Hys ] ].
      exists (setSingl (ZFpair b y)). split.
      * split.
        -- apply setSingl_sorting. apply setMkPair_sorting. 2: exact Hys. exact (ZFuniv_trans n b (B a) Hb HBa).
        -- exists y. split. 1: exact Hy. reflexivity.
      * intros x [ _ [ y' [ Hy' Hx ] ] ]. destruct (sym Hx).
        pose proof (node_lookup (Q := fun t w => R t w ∧ w ∈ 𝕍 n) (mkAndS Ha (mkAndS Hc (mkAndS H1 H2))) Hy') as [ _ [ Ry' _ ] ].
        destruct (R_fun Ry Ry'). reflexivity.
Qed.

(** ** The W-type: the image of the decoding *)

Definition Wc : ZFSet := { t ϵ 𝒫 Nd ∣ exS ZFSet (fun w => R t w) }.

Definition W : ZFSet :=
  ⋃ { x ϵ 𝕍 n ∣ ∃ t ∈ Wc, (exS ZFSet (fun w => R t w ∧ x ≡ setSingl w)) }.

Lemma W_small : W ∈ 𝕍 n.
Proof.
  apply ZFuniv_union. 1: exact (setComp_sorting n Nd_small).
  intros t Ht. apply ZFincomp in Ht. destruct Ht as [ _ [ w Hw ] ].
  exists (setSingl w). split.
  - split. 1: exact (setSingl_sorting (R_small Hw)). exists w. split. 1: exact Hw. reflexivity.
  - intros x [ _ [ w' [ Hw' Hx ] ] ]. destruct (sym Hx). destruct (R_fun Hw Hw'). reflexivity.
Qed.

Lemma in_W_iff (w : ZFSet) : w ∈ W ↔ exS ZFSet (fun t => R t w).
Proof.
  split.
  - intro H. apply ZFinunion in H. destruct H as [ x [ Hx Hwx ] ].
    apply ZFincomp in Hx. destruct Hx as [ _ [ t [ _ [ w' [ Hw' Hx ] ] ] ] ].
    destruct (sym Hx). apply inSetSingl in Hwx. destruct (sym Hwx). exists t. exact Hw'.
  - intros [ t Ht ]. apply ZFinunion. exists (setSingl w). split. 2: now apply inSetSingl.
    apply ZFincomp. split. 1: exact (setSingl_sorting (R_small Ht)).
    exists t. split.
    + apply ZFincomp. split. 1: exact (R_code Ht). exists w. exact Ht.
    + exists w. split. 1: exact Ht. reflexivity.
Qed.

Lemma graph_unique {f X Y x y y' : ZFSet} : ZFgraph f X Y -> x ∈ X -> y ∈ Y -> y' ∈ Y ->
  ZFpair x y ∈ f -> ZFpair x y' ∈ f -> y ≡ y'.
Proof.
  intros [ _ Hg ] Hx Hy Hy' H H'. destruct (Hg x Hx) as [ y0 [ _ Hu ] ].
  exact (trans (sym (Hu y (mkAndS Hy H))) (Hu y' (mkAndS Hy' H'))).
Qed.

Lemma graph_of_node {a f : ZFSet} {c : ZFSet -> ZFSet} : node R a f c -> ZFgraph f (B a) W.
Proof.
  intro Hn. split.
  - intros p Hp. destruct (fstS (sndS (sndS Hn)) p Hp) as [ b [ Hb [ y [ Hpy Hy ] ] ] ].
    exists b. split. 1: exact Hb. exists y. split. 2: exact Hpy.
    apply in_W_iff. exists (c b). exact Hy.
  - intros b Hb. destruct (sndS (sndS (sndS Hn)) b Hb) as [ y Hy ].
    pose proof (sndS (node_lookup Hn Hy)) as Ry.
    exists y. split.
    + split. 2: exact Hy. apply in_W_iff. exists (c b). exact Ry.
    + intros y' [ _ Hy' ]. exact (R_fun Ry (sndS (node_lookup Hn Hy'))).
Qed.

Lemma W_out {w : ZFSet} : w ∈ W ->
  (∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f)).
Proof.
  intro H. apply in_W_iff in H. destruct H as [ t Ht ].
  destruct (R_inv Ht) as [ a [ f [ c [ Hn [ _ Hw ] ] ] ] ].
  exists a. split. 1: exact (fstS Hn). exists f. split. 2: exact Hw.
  exact (graph_of_node Hn).
Qed.

(** The code of the subtree at [b], by definite description. *)
Definition child_code (f b : ZFSet) : ZFSet :=
  ι { t ϵ 𝒫 Nd ∣ exS ZFSet (fun y => ZFpair b y ∈ f ∧ R t y) }.

Lemma child_code_spec {a f b : ZFSet} : ZFgraph f (B a) W -> b ∈ B a ->
  exS ZFSet (fun y => ZFpair b y ∈ f ∧ R (child_code f b) y).
Proof.
  intros Hg Hb.
  assert (Hd : child_code f b ∈ { t ϵ 𝒫 Nd ∣ exS ZFSet (fun y => ZFpair b y ∈ f ∧ R t y) }).
  { apply ZFindescr. destruct (sndS Hg b Hb) as [ y [ [ HyW Hy ] _ ] ].
    destruct (fstS (in_W_iff y) HyW) as [ t Ht ].
    exists t. split.
    - apply ZFincomp. split. 1: exact (R_code Ht). exists y. split; assumption.
    - intros t' Ht'. apply ZFincomp in Ht'. destruct Ht' as [ _ [ y' [ Hy' Ht' ] ] ].
      assert (Hy'W : y' ∈ W). { apply in_W_iff. exists t'. exact Ht'. }
      destruct (graph_unique Hg Hb HyW Hy'W Hy Hy'). exact (R_inj Ht Ht'). }
  apply ZFincomp in Hd. exact (sndS Hd).
Qed.

Lemma W_in {a f : ZFSet} : a ∈ A -> ZFgraph f (B a) W -> ZFpair a f ∈ W.
Proof.
  intros Ha Hg. apply in_W_iff. exists (mk a (child_code f)). apply R_intro.
  split. 1: exact Ha. split.
  - intros b Hb. destruct (child_code_spec Hg Hb) as [ y [ _ Hy ] ].
    exact (fstS (ZFinpower _ _) (R_code Hy)).
  - split.
    + intros p Hp. destruct (fstS Hg p Hp) as [ b [ Hb [ y [ HyW Hpy ] ] ] ].
      exists b. split. 1: exact Hb. exists y. split. 1: exact Hpy.
      destruct (child_code_spec Hg Hb) as [ y' [ Hy' Ry' ] ].
      assert (Hy'W : y' ∈ W). { apply in_W_iff. exists (child_code f b). exact Ry'. }
      destruct (sym Hpy).
      destruct (graph_unique Hg Hb Hy'W HyW Hy' Hp). exact Ry'.
    + intros b Hb. destruct (sndS Hg b Hb) as [ y [ [ _ Hy ] _ ] ]. exists y. exact Hy.
Qed.

Lemma W_ind (P : ZFSet -> SProp) :
  (forall a f, a ∈ A -> ZFgraph f (B a) W ->
     (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
  ∀ w ∈ W, P w.
Proof.
  intros Hind w Hw. apply in_W_iff in Hw. destruct Hw as [ t Ht ].
  refine (sndS (R_ind (fun t w => R t w ∧ P w) _ t w Ht)).
  intros a f c Hn.
  assert (HnR : node R a f c). { refine (node_mono _ Hn). intros t' w' H. exact (fstS H). }
  split. 1: exact (R_intro a f c HnR).
  apply Hind. 1: exact (fstS Hn). 1: exact (graph_of_node HnR).
  intros b y Hby. exact (sndS (sndS (node_lookup Hn Hby))).
Qed.

End Codes.

(** ** The W-type closure of the universes (formerly the axiom [ZFuniv_W]) *)

Theorem univ_W : forall n (A : ZFSet) (B : ZFSet -> ZFSet),
    A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) ->
    exS ZFSet (fun W =>
      W ∈ 𝕍 n ∧
      (forall w, w ∈ W ↔ (∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f))) ∧
      (forall P : ZFSet -> SProp,
         (forall a f, a ∈ A -> ZFgraph f (B a) W ->
            (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
         ∀ w ∈ W, P w)).
Proof.
  intros n A B HA HB. exists (W n A B). split. 1: exact (W_small n A B HA HB). split.
  - intro w. split.
    + exact (W_out n A B HA HB).
    + intros [ a [ Ha [ f [ Hg Hw ] ] ] ]. destruct (sym Hw). exact (W_in n A B HA HB Ha Hg).
  - exact (W_ind n A B HA HB).
Qed.

End UnivW.
