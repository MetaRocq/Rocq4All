(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelAccess ModelParamAcc.

(** * Joint accessibility from ONE family (run 278)

    A nested block [μY. Θ P Y] whose operator is, at every pair of small
    families [(P, Y)], a single-family operator [Ψ] applied to a JOINED
    family [J P Y] (the parameter [P] read as an extra member of the block,
    [Y] as the block itself), is jointly accessible ([JAcc]) as soon as [Ψ]
    is canonically accessible ([AccC]).  The supports are split by the
    occurrence encodings [eX]/[eY] of the join (decoded by [dX]/[dY]).
    [nest_join_acc] then gives, through [nest_param_acc], that
    [P ↦ μY. Θ P Y] is a container: the semantic side of reading
    [convSpec0] as a container in its parameter [typing] with the block
    check of its constructors run with [P] as a virtual member. *)

Module ModelNestJoin (Import Z : IZFU).
Module PA := ModelParamAcc.ModelParamAcc Z.
Import PA. Import PA.AC. Import PA.AC.L.
Set Default Goal Selector "!".

Section Join.
Context (n : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (Ψ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (J : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (eX eY dX dY : ZFSet -> ZFSet)
  (A : ZFSet) (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet).

(* Run 286: the occurrence encodings need only be inverse, and the two
   kinds disjoint, on the occurrences the join produces ([DX]/[SY]); the
   parameter side of the join may be guarded by a domain ([DX]). *)
Context (DX SY : ZFSet -> SProp).
Context (hΘ : forall X Y, TSp n X -> TSp n Y -> forall j, Θ X Y j ≡ Ψ (J X Y) j)
  (hJ : forall X Y, TSp n X -> TSp n Y -> TSp n (J X Y))
  (hJX : forall X Y o, DX o -> InT X o -> InT (J X Y) (eX o))
  (hJY : forall X Y o, SY o -> InT Y o -> InT (J X Y) (eY o))
  (hJinv : forall X Y o, InT (J X Y) o ->
     exS ZFSet (fun o' => o ≡ eX o' ∧ InT X o' ∧ DX o') ∨ exS ZFSet (fun o' => o ≡ eY o' ∧ InT Y o' ∧ SY o'))
  (hdX : forall o, DX o -> dX (eX o) ≡ o) (hdY : forall o, SY o -> dY (eY o) ≡ o)
  (hdisj : forall a b, DX a -> SY b -> eX a ≡ eY b -> FalseS)
  (hacc : AccC n Ψ A B g).

Definition jBX (j x : ZFSet) : ZFSet := { b ϵ B j x ∣ eX (dX (g j x b)) ≡ g j x b ∧ DX (dX (g j x b)) }.
Definition jBY (j x : ZFSet) : ZFSet := { b ϵ B j x ∣ eY (dY (g j x b)) ≡ g j x b ∧ SY (dY (g j x b)) }.
Definition jgX (j x b : ZFSet) : ZFSet := dX (g j x b).
Definition jgY (j x b : ZFSet) : ZFSet := dY (g j x b).

Lemma InT_eq X o o' : o ≡ o' -> InT X o -> InT X o'.
Proof. intros e h. exact (transpS (fun o => InT X o) e h). Qed.

Lemma jBX_sound X Y j x b : InT (J X Y) (g j x b) -> b ∈ jBX j x -> InT X (jgX j x b).
Proof.
  intros h hb. apply ZFincomp in hb. destruct hb as [_ [hsel hD]].
  destruct (hJinv X Y _ h) as [[o [e [ho hd]]]|[o [e [ho hd]]]].
  - unfold jgX. exact (InT_eq X o _ (sym (trans (fequal dX e) (hdX o hd))) ho).
  - destruct (hdisj _ _ hD hd (trans hsel e)).
Qed.

Lemma jBY_sound X Y j x b : InT (J X Y) (g j x b) -> b ∈ jBY j x -> InT Y (jgY j x b).
Proof.
  intros h hb. apply ZFincomp in hb. destruct hb as [_ [hsel hD]].
  destruct (hJinv X Y _ h) as [[o [e [ho hd]]]|[o [e [ho hd]]]].
  - destruct (hdisj _ _ hd hD (trans (sym e) (sym hsel))).
  - unfold jgY. exact (InT_eq Y o _ (sym (trans (fequal dY e) (hdY o hd))) ho).
Qed.

Lemma join_cover X Y j x b : InT (J X Y) (g j x b) -> b ∈ B j x ->
  (b ∈ jBX j x ∧ eX (jgX j x b) ≡ g j x b ∧ DX (jgX j x b))
  ∨ (b ∈ jBY j x ∧ eY (jgY j x b) ≡ g j x b ∧ SY (jgY j x b)).
Proof.
  intros h hb. destruct (hJinv X Y _ h) as [[o [e [ho hd]]]|[o [e [ho hd]]]].
  - assert (e1 : dX (g j x b) ≡ o) by exact (trans (fequal dX e) (hdX o hd)).
    assert (hsel : eX (dX (g j x b)) ≡ g j x b) by exact (trans (fequal eX e1) (sym e)).
    assert (hD : DX (dX (g j x b))) by exact (transpS DX (sym e1) hd).
    left. split; [apply ZFincomp; split; [exact hb|split; [exact hsel|exact hD]]|split; [exact hsel|exact hD]].
  - assert (e1 : dY (g j x b) ≡ o) by exact (trans (fequal dY e) (hdY o hd)).
    assert (hsel : eY (dY (g j x b)) ≡ g j x b) by exact (trans (fequal eY e1) (sym e)).
    assert (hD : SY (dY (g j x b))) by exact (transpS SY (sym e1) hd).
    right. split; [apply ZFincomp; split; [exact hb|split; [exact hsel|exact hD]]|split; [exact hsel|exact hD]].
Qed.

Lemma join_jacc : JAcc n Θ A A jBX jBY jgX jgY.
Proof.
  intros X Y hX hY j x hx.
  pose proof (transpS (fun z => x ∈ z) (hΘ X Y hX hY j) hx) as hx'.
  destruct (hacc j (J X Y) (hJ X Y hX hY) x hx') as [hB [hg hc]].
  split; [intros b hb; apply ZFincomp in hb; exact (hB b (fstS hb))|].
  split; [intros b hb; apply ZFincomp in hb; exact (hB b (fstS hb))|].
  split; [intros b hb; refine (jBX_sound X Y j x b _ hb); apply hg; apply ZFincomp in hb; exact (fstS hb)|].
  split; [intros b hb; refine (jBY_sound X Y j x b _ hb); apply hg; apply ZFincomp in hb; exact (fstS hb)|].
  intros X' Y' hX' hY' h1 h2.
  refine (transpS (fun z => x ∈ z) (sym (hΘ X' Y' hX' hY' j)) _).
  apply (hc (J X' Y') (hJ X' Y' hX' hY')). intros b hb.
  destruct (join_cover X Y j x b (hg b hb) hb) as [[hb' [e hD]]|[hb' [e hD]]].
  - exact (InT_eq _ _ _ e (hJX X' Y' _ hD (h1 b hb'))).
  - exact (InT_eq _ _ _ e (hJY X' Y' _ hD (h2 b hb'))).
Qed.

Lemma join_jmaps : Maps n Ψ -> JMaps n Θ.
Proof.
  intros hm X Y hX hY j.
  exact (transpS (fun z => z ∈ 𝕍 n) (sym (hΘ X Y hX hY j)) (hm _ (hJ X Y hX hY) j)).
Qed.

(** [P ↦ μY. Θ P Y] is a container. *)
Theorem nest_join_acc (hA : A ∈ 𝕍 n) : Maps n Ψ ->
  AccC n (Nest n Θ) (Paths n A A) (Bmu n Θ jBX jBY jgX jgY) (gmu n Θ jBX jBY jgX jgY)
  ∧ Mono n (Nest n Θ) ∧ Maps n (Nest n Θ) ∧ Paths n A A ∈ 𝕍 n
  ∧ TSp n (mu n (Nest n Θ)).
Proof.
  intros hm. exact (nest_param_acc n Θ A A hA hA jBX jBY jgX jgY (join_jmaps hm) join_jacc).
Qed.
End Join.

(** ** The tagged join (run 286)

    The join used for a virtual member: the codes tagged [0] read the
    block [Y], the codes [⟨tag 1; e⟩] read the parameter [X] at [e], on a
    domain [DomC] of such [e]. *)
Section JoinTag.
Context (n : nat) (Ψ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (DomC : ZFSet -> SProp)
  (A : ZFSet) (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hacc : AccC n Ψ A B g).

Definition Jt (X Y : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  { x ϵ Y c ∣ pfst c ≡ tag 0 } ∪ { x ϵ X (psnd c) ∣ c ≡ ⟨ tag 1 ; psnd c ⟩ ∧ DomC (psnd c) }.
Definition Θt (X Y : ZFSet -> ZFSet) : ZFSet -> ZFSet := Ψ (Jt X Y).
Definition eXt (o : ZFSet) : ZFSet := ⟨ ⟨ tag 1 ; pfst o ⟩ ; psnd o ⟩.
Definition dXt (o : ZFSet) : ZFSet := ⟨ psnd (pfst o) ; psnd o ⟩.
Definition DXt (o : ZFSet) : SProp := o ≡ ⟨ pfst o ; psnd o ⟩ ∧ DomC (pfst o).
Definition SYt (o : ZFSet) : SProp := pfst (pfst o) ≡ tag 0.

Lemma tag10 : tag 1 ≡ tag 0 -> FalseS.
Proof.
  intros e. exact (transpS (fun k => match k with 1 => TrueS | _ => FalseS end) (tag_inj _ _ e) ttS).
Qed.

Lemma Jt_small X Y : TSp n X -> TSp n Y -> TSp n (Jt X Y).
Proof.
  intros hX hY c. unfold Jt. apply setUnion_typing.
  - apply (ZFuniv_trans _ _ (𝒫 (Y c))); [apply ZFinpower; intros x hx; apply ZFincomp in hx; exact (fstS hx)|].
    exact (ZFuniv_power _ _ (hY c)).
  - apply (ZFuniv_trans _ _ (𝒫 (X (psnd c)))); [apply ZFinpower; intros x hx; apply ZFincomp in hx; exact (fstS hx)|].
    exact (ZFuniv_power _ _ (hX _)).
Qed.

Lemma Jt_X X Y o : DXt o -> InT X o -> InT (Jt X Y) (eXt o).
Proof.
  intros [_ hD] [i [y [e hy]]]. destruct (sym e). unfold eXt.
  assert (e1 : pfst ⟨ i ; y ⟩ ≡ i) by exact (pfst_pair i y).
  assert (e2 : psnd ⟨ i ; y ⟩ ≡ y) by exact (psnd_pair i y).
  exists ⟨ tag 1 ; pfst ⟨ i ; y ⟩ ⟩. exists (psnd ⟨ i ; y ⟩). split; [reflexivity|].
  unfold Jt. apply inSetUnion. right. apply ZFincomp.
  assert (e3 : psnd ⟨ tag 1 ; pfst ⟨ i ; y ⟩ ⟩ ≡ pfst ⟨ i ; y ⟩) by exact (psnd_pair _ _).
  split; [|split].
  - refine (transpS (fun z => psnd ⟨ i ; y ⟩ ∈ X z) (sym (trans e3 e1)) _).
    exact (transpS (fun z => z ∈ X i) (sym e2) hy).
  - exact (fequal (fun z => ⟨ tag 1 ; z ⟩) (sym e3)).
  - exact (transpS DomC (sym e3) hD).
Qed.

Lemma Jt_Y X Y o : SYt o -> InT Y o -> InT (Jt X Y) o.
Proof.
  intros hS [i [y [e hy]]]. destruct (sym e). exists i. exists y. split; [reflexivity|].
  apply inSetUnion. left. apply ZFincomp. split; [exact hy|].
  unfold SYt in hS. exact (trans (sym (fequal pfst (pfst_pair i y))) hS).
Qed.

Lemma Jt_inv X Y o : InT (Jt X Y) o ->
  exS ZFSet (fun o' => o ≡ eXt o' ∧ InT X o' ∧ DXt o') ∨ exS ZFSet (fun o' => o ≡ o' ∧ InT Y o' ∧ SYt o').
Proof.
  intros [c [x [e hx]]]. destruct (sym e). apply inSetUnion in hx. destruct hx as [hx|hx].
  - apply ZFincomp in hx. destruct hx as [hx hc]. right. exists ⟨ c ; x ⟩.
    split; [reflexivity|split; [exists c; exists x; split; [reflexivity|exact hx]|]].
    unfold SYt. exact (trans (fequal pfst (pfst_pair c x)) hc).
  - apply ZFincomp in hx. destruct hx as [hx [hc hD]]. left. exists ⟨ psnd c ; x ⟩.
    assert (e1 : pfst ⟨ psnd c ; x ⟩ ≡ psnd c) by exact (pfst_pair _ _).
    assert (e2 : psnd ⟨ psnd c ; x ⟩ ≡ x) by exact (psnd_pair _ _).
    split; [|split; [exists (psnd c); exists x; split; [reflexivity|exact hx]|split]].
    + unfold eXt. refine (fequal2 (fun a b => ⟨ a ; b ⟩) _ (sym e2)).
      exact (trans hc (fequal (fun z => ⟨ tag 1 ; z ⟩) (sym e1))).
    + exact (fequal2 (fun a b => ⟨ a ; b ⟩) (sym e1) (sym e2)).
    + exact (transpS DomC (sym e1) hD).
Qed.

Lemma Jt_dX o : DXt o -> dXt (eXt o) ≡ o.
Proof.
  intros [e _]. unfold dXt, eXt. refine (trans _ (sym e)).
  refine (fequal2 (fun a b => ⟨ a ; b ⟩) _ (psnd_pair _ _)).
  exact (trans (fequal psnd (pfst_pair _ _)) (psnd_pair _ _)).
Qed.

Lemma Jt_disj a b : DXt a -> SYt b -> eXt a ≡ b -> FalseS.
Proof.
  intros _ hS e. destruct e. apply tag10. unfold SYt, eXt in hS.
  exact (trans (sym (trans (fequal pfst (pfst_pair _ _)) (pfst_pair _ _))) hS).
Qed.

(** [P ↦ μY. Ψ (Jt P Y)] is a container. *)
Theorem nest_tag_acc (hA : A ∈ 𝕍 n) : Maps n Ψ ->
  AccC n (Nest n Θt) (Paths n A A)
    (Bmu n Θt (jBX eXt dXt B g DXt) (jBY (fun o => o) (fun o => o) B g SYt) (jgX dXt g) (jgY (fun o => o) g))
    (gmu n Θt (jBX eXt dXt B g DXt) (jBY (fun o => o) (fun o => o) B g SYt) (jgX dXt g) (jgY (fun o => o) g))
  ∧ Mono n (Nest n Θt) ∧ Maps n (Nest n Θt) ∧ Paths n A A ∈ 𝕍 n
  ∧ TSp n (mu n (Nest n Θt)).
Proof.
  exact (nest_join_acc n Θt Ψ Jt eXt (fun o => o) dXt (fun o => o) A B g DXt SYt
    (fun X Y _ _ j => eqS_refl _) Jt_small (fun X Y o => Jt_X X Y o) (fun X Y o => Jt_Y X Y o)
    (fun X Y o => Jt_inv X Y o) Jt_dX (fun o _ => eqS_refl _) Jt_disj hacc hA).
Qed.
End JoinTag.
End ModelNestJoin.
