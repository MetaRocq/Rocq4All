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
(** [UpA] wrappers are transparent for [interp]; arguments are often
    [UpA(λ…)]. *)
Fixpoint unupa (t : term) : term :=
  match t with tUpA _ _ f => unupa f | _ => t end.
Lemma interp_unupa g w γ t : interp g w γ (unupa t) = interp g w γ t.
Proof. induction t; try reflexivity. exact IHt2. Qed.

(* Run 281: a non-λ argument may be turned into a λ by [lam] (a δ/β
   normaliser whose result has the same value, [hlam] below). *)
Definition lamv (lam : term -> option term) (a : term) : option term :=
  match unupa a with tLambda _ _ _ _ _ _ => Some (unupa a) | _ => lam a end.

(* Run 274: [tUp] domains are read through (their value is the lifted type's). *)
Fixpoint dpig (lam : term -> option term) (lev : sort -> bool) (blk free : term -> bool) (D a : term) : bool :=
  match D with
  | tSort s => if (if Sort.is_propositional s then false else lev s) then blk a else false
  | tProd _ s1 s2 A D' =>
    match lamv lam a with
    | Some (tLambda _ _ s2' A' _ b) =>
      if Sort.is_propositional s2 then false else
      if Sort.is_propositional s2' then false else
      if eqb A' A then
        if free A then
          if lev (Sort.sort_of_product s1 s2) then dpig lam lev blk free D' b else false
        else false
      else false
    | _ => false
    end
  | tUp _ _ D' => dpig lam lev blk free D' a
  | _ => false
  end.

Lemma lamv_sound g w (lam : term -> option term)
  (hlam : forall γ a a', lam a = Some a' -> interp g w γ a ≡ interp g w γ a') :
  forall γ a a', lamv lam a = Some a' -> interp g w γ a ≡ interp g w γ a'.
Proof.
  intros γ a a' e. unfold lamv in e. destruct (unupa a) eqn:hu.
  all: try exact (hlam γ a a' e).
  injection e as <-. rw -hu (interp_unupa g w γ a). reflexivity.
Qed.

Lemma dpig_sound g w n (lam : term -> option term) (lev : sort -> bool) (blk free : term -> bool)
  (hlam : forall γ a a', lam a = Some a' -> interp g w γ a ≡ interp g w γ a')
  (hlev : forall s, lev s -> n <= lvl w s)
  (hblk : forall γ a, blk a -> interp g w γ a ∈ 𝕍 n)
  (hfree : forall γ A, free A -> interp g w γ A ∈ 𝕍 n) :
  forall D γ a, dpig lam lev blk free D a -> interp g w γ a ∈ interp g w γ D ∧ interp g w γ a ∈ 𝕍 n.
Proof.
  intros D; induction D; intros γ a h; cbn [dpig] in h; try discriminate h.
  (* Run 274: a lifted domain [tUp _ _ D'] has the value of [D']. *)
  all: try (lazymatch goal with |- context [interp _ _ _ (tUp _ _ ?X)] => cbn [interp];
    match goal with IH : forall γ a, _ -> interp _ _ _ a ∈ interp _ _ _ X ∧ _ |- _ => exact (IH γ a h) end end).
  - lazymatch type of h with context [Sort.is_propositional ?s'] => rename s' into s end.
    destruct (Sort.is_propositional s) eqn:hp; [discriminate h|].
    destruct (lev s) eqn:hl; [|discriminate h].
    have hs := hblk γ a h. split; [|exact hs].
    have hle := hlev s hl. cbn [interp].
    destruct s; try discriminate hp. unfold interp_sort. unfold lvl in hle. cbn in hle |- *.
    exact (univ_le_incl hle _ hs).
  - destruct (lamv lam a) as [a'|] eqn:hv; [|discriminate h].
    have ea := lamv_sound g w lam hlam γ a a' hv.
    lazymatch goal with |- _ ∈ ?Dv ∧ _ => enough (hh : interp g w γ a' ∈ Dv ∧ interp g w γ a' ∈ 𝕍 n) end.
    { split; [exact (transpS (fun z => z ∈ _) (sym ea) (fstS hh))|exact (transpS (fun z => z ∈ _) (sym ea) (sndS hh))]. }
    clear hv ea. rename a' into a0. clear a. rename a0 into a.
    destruct a; try discriminate h.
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

(** ** Run 270, T2: β with leftover arguments

    [bstk] reads an application spine down to a λ head keeping the
    annotated nodes ([stkn], innermost first, as [mkst]); [dbodyk] is
    [ModelConstSmall.dbody] except that once the body is no longer a λ,
    the remaining nodes are re-applied to the substituted body with their
    own annotations ([mkst]).  The semantic guard is [dguard] on the
    arguments, unchanged. *)
Definition snode (n : stkn) : term := let '(_, _, _, _, _, a) := n in a.
Definition snp (n : stkn) : bool := let '(_, _, sB, _, _, _) := n in negb (Sort.is_propositional sB).

Fixpoint bstk (t : term) (stk : list stkn) : option (term * list stkn) :=
  match t with
  | tApp na sA sB A B f a => if Sort.is_propositional sB then None else bstk f ((na, sA, sB, A, B, a) :: stk)
  | tLambda _ _ _ _ _ _ => match stk with [] => None | _ :: _ => Some (t, stk) end
  (* Run 273: through [tUp]/[tUpA] heads ([interp] ignores them). *)
  | tUp _ _ A => bstk A stk
  | tUpA _ _ f => bstk f stk
  | _ => None
  end.

Fixpoint dstk (t : term) (stk : list stkn) : option (kername * Instance.t * list stkn) :=
  match t with
  | tApp na sA sB A B f a => if Sort.is_propositional sB then None else dstk f ((na, sA, sB, A, B, a) :: stk)
  | tConst c u => Some (c, u, stk)
  (* Run 281: through [tUpA] heads ([interp] ignores them). *)
  | tUpA _ _ f => dstk f stk
  | _ => None
  end.

Fixpoint dbodyk (ab : term -> term -> bool) (stk : list stkn) (b : term) (σ : list term) : option term :=
  match stk with
  | [] => Some (subst σ 0 b)
  | (_, _, sB0, _, _, a) as n :: stk' =>
    match b with
    | tLambda _ _ sB D _ b' =>
      if Sort.is_propositional sB then None else if ab (subst σ 0 D) a then dbodyk ab stk' b' (a :: σ) else None
    | _ => if forallb snp stk then Some (mkst (subst σ 0 b) stk) else None
    end
  end.

Section Stk.
Context (w : valuation).

Lemma qapps_ext g γ l F F' : F ≡ F' -> qapps w g γ F l ≡ qapps w g γ F' l.
Proof. intros e. exact (fequal (fun F => qapps w g γ F l) e). Qed.

Lemma qapps_mkst g γ : forall stk h, forallb snp stk ->
  qapps w g γ (interp g w γ h) (map snode stk) ≡ interp g w γ (mkst h stk).
Proof.
  induction stk as [|[[[[[na sA] sB] A] B] a] stk IH]; intros h hs; [reflexivity|].
  cbn in hs. apply andb_prop in hs as [hs1 hs2]. cbn [map snode qapps mkst].
  refine (trans _ (IH _ hs2)). apply qapps_ext. cbn [interp].
  destruct (Sort.is_propositional sB); [discriminate hs1|reflexivity].
Qed.

Lemma bstk_sound g γ t : forall acc h stk, bstk t acc = Some (h, stk) ->
  qapps w g γ (interp g w γ t) (map snode acc) ≡ qapps w g γ (interp g w γ h) (map snode stk).
Proof.
  induction t; intros acc h' stk' e; cbn [bstk] in e; try discriminate e.
  all: try solve [match goal with IH : forall acc h stk, bstk ?u acc = Some (h, stk) -> _ |- _ => exact (IH _ _ _ e) end].
  - destruct acc; [discriminate e|]. injection e as <- <-. reflexivity.
  - destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|].
    refine (trans _ (IHt3 _ _ _ e)); cbn [interp qapps map snode]; rw hs; reflexivity.
Qed.

Lemma dstk_sound g γ t : forall acc c u stk, dstk t acc = Some (c, u, stk) ->
  qapps w g γ (interp g w γ t) (map snode acc) ≡ qapps w g γ (g.(g_const) c u w) (map snode stk).
Proof.
  induction t; intros acc c' u' stk' e; cbn [dstk] in e; try discriminate e.
  all: try solve [match goal with IH : forall acc c u stk, dstk ?f acc = Some (c, u, stk) -> _ |- _ => exact (IH _ _ _ _ e) end].
  all: lazymatch type of e with
  | Some _ = _ => injection e as <- <- <-; cbn [interp]; reflexivity
  | _ => destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|];
    refine (trans _ (IHt3 _ _ _ _ e)); cbn [interp qapps map snode]; rw hs; reflexivity
  end.
Qed.

Lemma dbodyk_eq ab g γ : forall stk b σ t' F, dbodyk ab stk b σ = Some t' -> dguard w g γ (map snode stk) b σ ->
  F ≡ interp g w γ (subst σ 0 b) -> qapps w g γ F (map snode stk) ≡ interp g w γ t'.
Proof.
  induction stk as [|[[[[[na sA] sB0] A] B] a] stk IH]; intros b σ t' F e hg eF.
  - injection e as <-. exact eF.
  - cbn [dbodyk] in e. destruct b.
    all: lazymatch type of e with
    | (if Sort.is_propositional _ then None else _) = _ => idtac
    | _ => destruct (forallb snp _) eqn:hs; [|discriminate e]; injection e as <-;
        refine (trans (qapps_ext g γ _ _ _ eF) _); exact (qapps_mkst g γ _ _ hs)
    end.
    destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|]. destruct (ab (subst σ 0 b1) a); [|discriminate e].
    destruct hg as [ha hg]. cbn [qapps map snode]. exact (IH _ _ _ _ e hg (dbody_step w g γ _ _ _ _ _ _ _ _ _ hs eF ha)).
Qed.

Lemma dbodyk_guard ab g γ : forall stk b σ t' F x, dbodyk ab stk b σ = Some t' ->
  F ≡ interp g w γ (subst σ 0 b) -> x ∈ qapps w g γ F (map snode stk) -> dguard w g γ (map snode stk) b σ.
Proof.
  induction stk as [|[[[[[na sA] sB0] A] B] a] stk IH]; intros b σ t' F x e eF hx; [exact ttS|].
  cbn [dbodyk] in e. destruct b; try exact ttS.
  destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|]. destruct (ab (subst σ 0 b1) a); [|discriminate e].
  cbn [qapps map snode] in hx. destruct (qapps_elem w g γ _ _ _ hx) as [y hy].
  assert (ha : interp g w γ a ∈ interp g w γ (subst σ 0 b1)).
  { refine (app_lam_dom (interp g w γ (subst σ 0 b1)) (fun x => interp g w (scons x γ) (subst σ 1 b3)) _ y _).
    have hy' := transpS (fun F => y ∈ app F _) eF hy. cbn [subst interp] in hy'. rw hs in hy'. exact hy'. }
  cbn [map snode dguard]. split; [exact ha|].
  exact (IH _ _ _ _ _ e (dbody_step w g γ _ _ _ _ _ _ _ _ _ hs eF ha) hx).
Qed.

(* Run 281: the guard from a sound argument check (no element needed). *)
Lemma dbodyk_guard_ab (ab : term -> term -> bool) g γ (hab : forall D a, ab D a -> interp g w γ a ∈ interp g w γ D) :
  forall stk b σ t', dbodyk ab stk b σ = Some t' -> dguard w g γ (map snode stk) b σ.
Proof.
  induction stk as [|[[[[[na sA] sB0] A] B] a] stk IH]; intros b σ t' e; [exact ttS|].
  cbn [dbodyk] in e. destruct b; try exact ttS.
  destruct (Sort.is_propositional sB); [discriminate e|]. destruct (ab (subst σ 0 b1) a) eqn:ha; [|discriminate e].
  split; [exact (hab _ a ha)|exact (IH _ _ _ e)].
Qed.

Lemma dguardk_transp ab g g' γ : forall stk b σ t', dbodyk ab stk b σ = Some t' ->
  (forall D a, ab D a -> interp g w γ a ∈ interp g w γ D -> interp g' w γ a ∈ interp g' w γ D) ->
  dguard w g γ (map snode stk) b σ -> dguard w g' γ (map snode stk) b σ.
Proof.
  induction stk as [|[[[[[na sA] sB0] A] B] a] stk IH]; intros b σ t' e hab hg; [exact ttS|].
  cbn [dbodyk] in e. destruct b; try exact ttS.
  destruct (Sort.is_propositional sB); [discriminate e|]. destruct (ab (subst σ 0 b1) a) eqn:ha; [|discriminate e].
  destruct hg as [h1 h2]. split; [exact (hab _ a ha h1)|exact (IH _ _ _ e hab h2)].
Qed.

End Stk.

(** ** Run 270, T2: block arguments that are unreduced applications

    A block argument at a sort may itself be a β-redex, e.g.
    [Up((λ x y. Up(typing ..)) #1 (Cterm3 #0))].  Its value is small
    without reducing it: an application of a small value is small
    ([app_small']), and a λ over a small closed domain with a small body
    is small.  [blkapp] reads such a term down to bodies accepted by
    [blk]. *)

Lemma app_small' n F a : F ∈ 𝕍 n -> app F a ∈ 𝕍 n.
Proof.
  intros hF.
  have h1 : ⋃ F ∈ 𝕍 n := union_in_univ n F hF (fun x hx => ZFuniv_trans _ _ _ hx hF).
  have h2 : ⋃ (⋃ F) ∈ 𝕍 n := union_in_univ n _ h1 (fun x hx => ZFuniv_trans _ _ _ hx h1).
  unfold app. apply union_in_univ; [exact (setComp_sorting n h2)|].
  intros b hb. apply ZFincomp in hb. exact (ZFuniv_trans _ _ _ (fstS hb) h2).
Qed.

(* Run 274: a partially applied family head [UpA(λ…λ. blk)] (its value
   is the value of its body) is accepted like the body. *)
Fixpoint blkapp (blk free : term -> bool) (t : term) : bool :=
  if blk t then true else
  match t with
  | tUp _ _ A => blkapp blk free A
  | tApp _ _ _ _ _ f _ => blkapp blk free f
  | tLambda _ _ _ A _ b => if free A then blkapp blk free b else false
  | tUpA _ _ f => blkapp blk free f
  | _ => false
  end.

Lemma blkapp_small g w n (blk free : term -> bool)
  (hblk : forall γ a, blk a -> interp g w γ a ∈ 𝕍 n)
  (hfree : forall γ A, free A -> interp g w γ A ∈ 𝕍 n) :
  forall t γ, blkapp blk free t -> interp g w γ t ∈ 𝕍 n.
Proof.
  intros t; induction t; intros γ h; cbn [blkapp] in h;
    (destruct (blk _) eqn:hb in h; [exact (hblk γ _ hb)|]); try discriminate h; cbn [interp].
  - exact (IHt γ h).
  - destruct (free t1) eqn:hf; [|discriminate h].
    destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|].
    apply (lam_small' _ _ _ (hfree γ t1 hf)). intros x _. exact (IHt3 _ h).
  - destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|].
    exact (app_small' _ _ _ (IHt3 γ h)).
  - exact (IHt2 γ h).
Qed.

(** Run 282: [dpig]/[blkapp] when the block-argument bound [hblk] holds
    only at small environments; the λ-domains being small, so are the
    environments the traversal extends to. *)
Lemma scons_small n x γ : x ∈ 𝕍 n -> (forall m, γ m ∈ 𝕍 n) -> forall m, scons x γ m ∈ 𝕍 n.
Proof. intros hx hγ [|m]; [exact hx|exact (hγ m)]. Qed.

Lemma blkapp_small_s g w n (blk free : term -> bool)
  (hblk : forall γ a, (forall m, γ m ∈ 𝕍 n) -> blk a -> interp g w γ a ∈ 𝕍 n)
  (hfree : forall γ A, free A -> interp g w γ A ∈ 𝕍 n) :
  forall t γ, (forall m, γ m ∈ 𝕍 n) -> blkapp blk free t -> interp g w γ t ∈ 𝕍 n.
Proof.
  intros t; induction t; intros γ hγ h; cbn [blkapp] in h;
    (destruct (blk _) eqn:hb in h; [exact (hblk γ _ hγ hb)|]); try discriminate h; cbn [interp].
  - exact (IHt γ hγ h).
  - destruct (free t1) eqn:hf; [|discriminate h].
    destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|].
    have hA := hfree γ t1 hf.
    apply (lam_small' _ _ _ hA). intros x hx. exact (IHt3 _ (scons_small n x γ (ZFuniv_trans _ _ _ hx hA) hγ) h).
  - destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|].
    exact (app_small' _ _ _ (IHt3 γ hγ h)).
  - exact (IHt2 γ hγ h).
Qed.

Lemma dpig_sound_s g w n (lam : term -> option term) (lev : sort -> bool) (blk free : term -> bool)
  (hlam : forall γ a a', lam a = Some a' -> interp g w γ a ≡ interp g w γ a')
  (hlev : forall s, lev s -> n <= lvl w s)
  (hblk : forall γ a, (forall m, γ m ∈ 𝕍 n) -> blk a -> interp g w γ a ∈ 𝕍 n)
  (hfree : forall γ A, free A -> interp g w γ A ∈ 𝕍 n) :
  forall D γ a, (forall m, γ m ∈ 𝕍 n) -> dpig lam lev blk free D a ->
  interp g w γ a ∈ interp g w γ D ∧ interp g w γ a ∈ 𝕍 n.
Proof.
  intros D; induction D; intros γ a hγ h; cbn [dpig] in h; try discriminate h.
  all: try (lazymatch goal with |- context [interp _ _ _ (tUp _ _ ?X)] => cbn [interp];
    match goal with IH : forall γ a, _ -> _ -> interp _ _ _ a ∈ interp _ _ _ X ∧ _ |- _ => exact (IH γ a hγ h) end end).
  - lazymatch type of h with context [Sort.is_propositional ?s'] => rename s' into s end.
    destruct (Sort.is_propositional s) eqn:hp; [discriminate h|].
    destruct (lev s) eqn:hl; [|discriminate h].
    have hs := hblk γ a hγ h. split; [|exact hs].
    have hle := hlev s hl. cbn [interp].
    destruct s; try discriminate hp. unfold interp_sort. unfold lvl in hle. cbn in hle |- *.
    exact (univ_le_incl hle _ hs).
  - destruct (lamv lam a) as [a'|] eqn:hv; [|discriminate h].
    have ea := lamv_sound g w lam hlam γ a a' hv.
    lazymatch goal with |- _ ∈ ?Dv ∧ _ => enough (hh : interp g w γ a' ∈ Dv ∧ interp g w γ a' ∈ 𝕍 n) end.
    { split; [exact (transpS (fun z => z ∈ _) (sym ea) (fstS hh))|exact (transpS (fun z => z ∈ _) (sym ea) (sndS hh))]. }
    clear hv ea. rename a' into a0. clear a. rename a0 into a.
    destruct a; try discriminate h.
    destruct (Sort.is_propositional sB) eqn:hp2; [discriminate h|].
    destruct (Sort.is_propositional sB0) eqn:hp2'; [discriminate h|].
    destruct (eqb a1 D1) eqn:he; [|discriminate h].
    destruct (free D1) eqn:hf; [|discriminate h].
    destruct (lev (Sort.sort_of_product sA sB)) eqn:hl; [|discriminate h].
    have eA : a1 = D1 by (apply eqb_eq; exact he).
    subst a1.
    have hA := hfree γ D1 hf.
    assert (hb : forall x, x ∈ interp g w γ D1 -> interp g w (scons x γ) a3 ∈ interp g w (scons x γ) D2 ∧
      interp g w (scons x γ) a3 ∈ 𝕍 n).
    { intros x hx. exact (IHD2 (scons x γ) a3 (scons_small n x γ (ZFuniv_trans _ _ _ hx hA) hγ) h). }
    cbn [interp]. rw hp2 hp2'. split.
    + apply lam_in_piV.
      * intros x hx. exact (univ_le_incl (hlev _ hl) _ (sndS (hb x hx))).
      * intros x hx. exact (fstS (hb x hx)).
    + apply (lam_small' _ _ _ hA). intros x hx. exact (sndS (hb x hx)).
Qed.

End ModelDpi.
