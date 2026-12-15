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

Context (hΘ : forall X Y, TSp n X -> TSp n Y -> forall j, Θ X Y j ≡ Ψ (J X Y) j)
  (hJ : forall X Y, TSp n X -> TSp n Y -> TSp n (J X Y))
  (hJX : forall X Y o, InT X o -> InT (J X Y) (eX o))
  (hJY : forall X Y o, InT Y o -> InT (J X Y) (eY o))
  (hJinv : forall X Y o, InT (J X Y) o ->
     exS ZFSet (fun o' => o ≡ eX o' ∧ InT X o') ∨ exS ZFSet (fun o' => o ≡ eY o' ∧ InT Y o'))
  (hdX : forall o, dX (eX o) ≡ o) (hdY : forall o, dY (eY o) ≡ o)
  (hdisj : forall a b, eX a ≡ eY b -> FalseS)
  (hacc : AccC n Ψ A B g).

Definition jBX (j x : ZFSet) : ZFSet := { b ϵ B j x ∣ eX (dX (g j x b)) ≡ g j x b }.
Definition jBY (j x : ZFSet) : ZFSet := { b ϵ B j x ∣ eY (dY (g j x b)) ≡ g j x b }.
Definition jgX (j x b : ZFSet) : ZFSet := dX (g j x b).
Definition jgY (j x b : ZFSet) : ZFSet := dY (g j x b).

Lemma InT_eq X o o' : o ≡ o' -> InT X o -> InT X o'.
Proof. intros e h. exact (transpS (fun o => InT X o) e h). Qed.

Lemma jBX_sound X Y j x b : InT (J X Y) (g j x b) -> b ∈ jBX j x -> InT X (jgX j x b).
Proof.
  intros h hb. apply ZFincomp in hb. destruct hb as [_ hsel].
  destruct (hJinv X Y _ h) as [[o [e ho]]|[o [e ho]]].
  - unfold jgX. exact (InT_eq X o _ (sym (trans (fequal dX e) (hdX o))) ho).
  - destruct (hdisj _ _ (trans hsel e)).
Qed.

Lemma jBY_sound X Y j x b : InT (J X Y) (g j x b) -> b ∈ jBY j x -> InT Y (jgY j x b).
Proof.
  intros h hb. apply ZFincomp in hb. destruct hb as [_ hsel].
  destruct (hJinv X Y _ h) as [[o [e ho]]|[o [e ho]]].
  - destruct (hdisj _ _ (trans (sym e) (sym hsel))).
  - unfold jgY. exact (InT_eq Y o _ (sym (trans (fequal dY e) (hdY o))) ho).
Qed.

Lemma join_cover X Y j x b : InT (J X Y) (g j x b) -> b ∈ B j x ->
  (b ∈ jBX j x ∧ eX (jgX j x b) ≡ g j x b) ∨ (b ∈ jBY j x ∧ eY (jgY j x b) ≡ g j x b).
Proof.
  intros h hb. destruct (hJinv X Y _ h) as [[o [e ho]]|[o [e ho]]].
  - assert (hsel : eX (dX (g j x b)) ≡ g j x b).
    { exact (trans (fequal (fun z => eX (dX z)) e) (trans (fequal eX (hdX o)) (sym e))). }
    left. split; [apply ZFincomp; split; [exact hb|exact hsel]|exact hsel].
  - assert (hsel : eY (dY (g j x b)) ≡ g j x b).
    { exact (trans (fequal (fun z => eY (dY z)) e) (trans (fequal eY (hdY o)) (sym e))). }
    right. split; [apply ZFincomp; split; [exact hb|exact hsel]|exact hsel].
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
  destruct (join_cover X Y j x b (hg b hb) hb) as [[hb' e]|[hb' e]].
  - exact (InT_eq _ _ _ e (hJX X' Y' _ (h1 b hb'))).
  - exact (InT_eq _ _ _ e (hJY X' Y' _ (h2 b hb'))).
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
End ModelNestJoin.
