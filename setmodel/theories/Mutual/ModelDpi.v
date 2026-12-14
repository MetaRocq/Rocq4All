(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelConstSmall.

(** * Run 270, T1: function-typed delta arguments

    Run 269 (probe P2) found the six failing [convSpec0] fields stuck at
    the level checks of a block argument standing at a product domain.
    The diagnosis (run 270, probe P3): the comparison is [s0 ≤ S] in the
    right direction, on monomorphic constants (instance [[]]), but [s0]
    and the leaf sort [S] are only related through a third level:
    [s0 = L] and [S = L] are both global constraints.  The one-step check
    [lvl_leqcb] cannot chain them; [lvl_leqcb2] allows one intermediate
    universe (two constraints), with no fuel, and compares the last step
    structurally ([exleb], so [S ≤ S+1]).

    [dpig] is the product-domain acceptance of the run-269 patch
    ([design/r269/T3a-dpib.patch.txt]), parametrised by the level test
    and the block / free tests so it can live outside [ModelNestedAuto]. *)

Module ModelDpi (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelConstSmall.ModelConstSmall Z C.
Import L.
Set Default Goal Selector "!".

(** ** Two-step level bound *)

(** [lexleb u u0]: every non-[Set] expression of [u] is structurally
    below [u0] ([exleb]; [lsubb] asks membership). *)
Definition lexleb (u u0 : Universe.t) : bool := forallb (fun e => exleb e u0) (lexs u).
(** One constraint [u1 ≤ u2] (or [u1 = u2], either way) from [e], the
    other side bounded by [k]. *)
Definition cstr_domw (k : Universe.t -> Universe.t -> bool) (e : LevelExpr.t) (u0 : Universe.t) (c : UnivConstraint.t) : bool :=
  let '(u1, ct, u2) := c in
  if (if exleb e u1 then k u2 u0 else false) then true else
  (match ct with ConstraintType.Eq => if exleb e u2 then k u1 u0 else false | _ => false end).
Definition leqcx (φ : UnivConstraintSet.t) (u u0 : Universe.t) : bool :=
  forallb (fun e => if exleb e u0 then true else lex (cstr_domw lexleb e u0) (UnivConstraintSet.elements φ)) (lexs u).
(** Two constraints per expression: [leqcb] first, then one intermediate. *)
Definition leqcb2 (φ : UnivConstraintSet.t) (u u0 : Universe.t) : bool :=
  forallb (fun e => if edomb φ e u0 then true else lex (cstr_domw (leqcx φ) e u0) (UnivConstraintSet.elements φ)) (lexs u).
Definition lvl_leqcb2 (φ : UnivConstraintSet.t) (s s0 : sort) : bool :=
  if lvl_leqcb φ s s0 then true else
  match s, s0 with sType u, sType u0 => leqcb2 φ u u0 | _, _ => false end.

Lemma forall_lexs_val v (u u0 : Universe.t) (p : LevelExpr.t -> bool) :
  (forall e, p e -> val v e <= val v u0) -> forallb p (lexs u) -> val v u <= val v u0.
Proof.
  intros hp h. apply val_ge_caract. intros e he.
  destruct (e == (Level.lzero, 0)) eqn:he0.
  - apply eqb_eq in he0. subst e. cbn. lia.
  - apply hp. apply (proj1 (forallb_forall _ _) h).
    unfold lexs. apply filter_In. split; [|now rw he0].
    apply InA_In_eq. now apply LevelExprSet.elements_spec1.
Qed.

Lemma lexleb_val v u u0 : lexleb u u0 -> val v u <= val v u0.
Proof. apply forall_lexs_val. intros e. exact (exleb_val v e u0). Qed.

Lemma cstr_domw_sound v φ (k : Universe.t -> Universe.t -> bool) (hk : forall u u0 : Universe.t, k u u0 -> val v u <= val v u0) e (u0 : Universe.t) c :
  satisfies v φ -> UnivConstraintSet.In c φ -> cstr_domw k e u0 c -> val v e <= val v u0.
Proof.
  intros hs hc. destruct c as [[u1 ct] u2]. have hsat := hs _ hc. cbn.
  move/orP => [/andP [h1 h2]|h].
  - exact (Nat.le_trans _ _ _ (exleb_val v _ _ h1) (Nat.le_trans _ _ _ (sat0_le _ _ _ _ hsat) (hk _ _ h2))).
  - destruct ct; try discriminate. move/andP: h => [h1 h2].
    exact (Nat.le_trans _ _ _ (exleb_val v _ _ h1) (Nat.le_trans _ _ _ (sat0_ge _ _ _ hsat) (hk _ _ h2))).
Qed.

Lemma lex_cstr_sound v φ (k : Universe.t -> Universe.t -> bool) (hk : forall u u0 : Universe.t, k u u0 -> val v u <= val v u0) e (u0 : Universe.t) :
  satisfies v φ -> lex (cstr_domw k e u0) (UnivConstraintSet.elements φ) -> val v e <= val v u0.
Proof.
  intros hs h. rw lex_existsb in h. move/existsb_exists: h => [c [hin hc]].
  apply (cstr_domw_sound v φ k hk e u0 c hs); [|exact hc].
  apply UnivConstraintSet.elements_spec1. apply InA_In_eq. exact hin.
Qed.

Lemma leqcx_sound v φ u u0 : satisfies v φ -> leqcx φ u u0 -> val v u <= val v u0.
Proof.
  intros hs. apply forall_lexs_val. intros e. move/orP => [h|h]; [exact (exleb_val v _ _ h)|].
  exact (lex_cstr_sound v φ _ (fun a b => lexleb_val v a b) e u0 hs h).
Qed.

Lemma leqcb2_sound v φ u u0 : satisfies v φ -> leqcb2 φ u u0 -> val v u <= val v u0.
Proof.
  intros hs. apply forall_lexs_val. intros e. move/orP => [h|h]; [exact (edomb_sound v φ e u0 hs h)|].
  exact (lex_cstr_sound v φ _ (fun a b => leqcx_sound v φ a b hs) e u0 hs h).
Qed.

Lemma lvl_leqcb2_spec φ s s0 : lvl_leqcb2 φ s s0 ->
  forall v, satisfies v φ -> lvl v s <= lvl v s0.
Proof.
  move/orP => [h|h] v hs; [exact (lvl_leqcb_spec φ s s0 h v hs)|].
  destruct s as [| |u], s0 as [| |u0]; try discriminate.
  unfold lvl. cbn. exact (leqcb2_sound v φ _ _ hs h).
Qed.

(** ** Arguments at a product domain *)

Lemma lam_in_piV n A B f : (∀ a ∈ A, f a ∈ 𝕍 n) -> (∀ a ∈ A, f a ∈ B a) -> lam A f ∈ setPi n A B.
Proof.
  intros hV hf. pose proof (lam_in_arr n A f hV) as harr.
  apply ZFincomp. split; [exact harr|]. intros a ha.
  refine (transpS (fun x => x ∈ B a) _ (hf a ha)).
  refine (trans (sym (app_lam A f a ha)) _). exact (app_graph _ _ _ _ harr ha).
Qed.

Lemma lam_small' n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> lam A f ∈ 𝕍 n.
Proof.
  intros hA hf. exact (repl_in_univ n A (fun x => ⟨ x ; f x ⟩) hA
    (fun a ha => setMkPair_sorting (ZFuniv_trans _ _ _ ha hA) (hf a ha))).
Qed.

(** An argument [a] at the domain [D]: at a sort, a block argument whose
    level fits ([lev]); at [Π x : A. D'], a λ over the same domain [A],
    with [A] free of the block and small ([free]), the product level
    fitting, and the body accepted at [D']. *)
Fixpoint dpig (lev : sort -> bool) (blk free : term -> bool) (D a : term) : bool :=
  match D with
  | tSort s => if (if Sort.is_propositional s then false else lev s) then blk a else false
  | tProd _ s1 s2 A D' =>
    match a with
    | tLambda _ _ s2' A' _ b =>
      if Sort.is_propositional s2 then false else
      if Sort.is_propositional s2' then false else
      if eqb A' A then
        if free A then
          if lev (Sort.sort_of_product s1 s2) then dpig lev blk free D' b else false
        else false
      else false
    | _ => false
    end
  | _ => false
  end.

Lemma dpig_sound g w n (lev : sort -> bool) (blk free : term -> bool)
  (hlev : forall s, lev s -> n <= lvl w s)
  (hblk : forall γ a, blk a -> interp g w γ a ∈ 𝕍 n)
  (hfree : forall γ A, free A -> interp g w γ A ∈ 𝕍 n) :
  forall D γ a, dpig lev blk free D a -> interp g w γ a ∈ interp g w γ D ∧ interp g w γ a ∈ 𝕍 n.
Proof.
  intros D; induction D; intros γ a h; cbn [dpig] in h; try discriminate h.
  - lazymatch type of h with context [Sort.is_propositional ?s'] => rename s' into s end.
    destruct (Sort.is_propositional s) eqn:hp; [discriminate h|].
    destruct (lev s) eqn:hl; [|discriminate h].
    have hs := hblk γ a h. split; [|exact hs].
    have hle := hlev s hl. cbn [interp].
    destruct s; try discriminate hp. unfold interp_sort. unfold lvl in hle. cbn in hle |- *.
    exact (univ_le_incl hle _ hs).
  - destruct a; try discriminate h.
    destruct (Sort.is_propositional sB) eqn:hp2; [discriminate h|].
    destruct (Sort.is_propositional sB0) eqn:hp2'; [discriminate h|].
    destruct (eqb a1 D1) eqn:he; [|discriminate h].
    destruct (free D1) eqn:hf; [|discriminate h].
    destruct (lev (Sort.sort_of_product sA sB)) eqn:hl; [|discriminate h].
    have eA : a1 = D1 by (apply eqb_eq; exact he).
    subst a1.
    have hA := hfree γ D1 hf.
    assert (hb : forall x, interp g w (scons x γ) a3 ∈ interp g w (scons x γ) D2 ∧
      interp g w (scons x γ) a3 ∈ 𝕍 n).
    { intros x. exact (IHD2 (scons x γ) a3 h). }
    cbn [interp]. rw hp2 hp2'. split.
    + apply lam_in_piV.
      * intros x hx. exact (univ_le_incl (hlev _ hl) _ (sndS (hb x))).
      * intros x hx. exact (fstS (hb x)).
    + apply (lam_small' _ _ _ hA). intros x hx. exact (sndS (hb x)).
Qed.

End ModelDpi.
