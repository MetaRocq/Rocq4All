(* Distributed under the terms of the MIT license. *)
(** * LazyIndex.v — the lazy front end's data structures (WP-B1)

    il2's [TransIndex.v] (C38) restated for [LazyFront]: the same
    definitions and lemmas, with il2's [TransSyntax] import replaced by
    the one function it took from there ([index_of]).

    - [arr]: a nat-indexed array built from a list (a [PositiveMap] trie
      keyed by [Pos.of_succ_nat]); [arr_get (arr_of l) n = nth_error l n]
      ([arr_get_of]), O(log n) per access.
    - [index]: the inverse of a list, a kername-keyed map ([EnvMap],
      an AVL tree) of buckets [(x, i)] in list order; [idx_find] returns
      the position of the first occurrence ([idx_find_of]).  The key is a
      hint (any function to [kername]): a collision only lengthens a
      bucket, the bucket is searched with the full equality.
    - [aset]: a set of the same shape ([aset_mem_add]).
    - [msort]: a merge sort (O(n log n) comparisons); a permutation
      ([msort_in]).
    - [ladd]: a deduplicated list with its membership set. *)

From Stdlib Require Import List Arith Lia PArith FMapPositive.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames EnvMap.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** The position of the first [eq]-match of [x] in [l] ([length l] if
    none); il2's [TransSyntax.index_of]. *)
Fixpoint index_of {A} (eq : A -> A -> bool) (x : A) (l : list A) : nat :=
  match l with [] => 0 | y :: l' => if eq x y then 0 else S (index_of eq x l') end.

(** ** Arrays *)

Definition arr (A : Type) : Type := PositiveMap.t A.

Fixpoint arr_fill {A} (m : arr A) (i : nat) (l : list A) : arr A :=
  match l with
  | [] => m
  | x :: l' => arr_fill (PositiveMap.add (Pos.of_succ_nat i) x m) (S i) l'
  end.

Definition arr_of {A} (l : list A) : arr A := arr_fill (PositiveMap.empty A) 0 l.

Definition arr_get {A} (a : arr A) (n : nat) : option A := PositiveMap.find (Pos.of_succ_nat n) a.

Lemma arr_get_fill {A} : forall (l : list A) m i n,
  arr_get (arr_fill m i l) n = if (i <=? n) && (n <? i + length l) then nth_error l (n - i) else arr_get m n.
Proof.
  induction l as [|x l IH]; intros m i n; cbn [arr_fill length].
  - destruct (i <=? n) eqn:E1, (n <? i + 0) eqn:E2; cbn; try reflexivity.
    apply Nat.leb_le in E1. apply Nat.ltb_lt in E2. lia.
  - rewrite IH. unfold arr_get. destruct (Nat.eq_dec n i) as [->|Hne].
    + rewrite PositiveMap.gss. replace (S i <=? i) with false by (symmetry; apply Nat.leb_gt; lia).
      replace (i <=? i) with true by (symmetry; apply Nat.leb_le; lia).
      replace (i <? i + S (length l)) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite Nat.sub_diag. reflexivity.
    + rewrite PositiveMap.gso by (intros E; apply SuccNat2Pos.inj in E; lia).
      destruct (Nat.leb_spec (S i) n), (Nat.ltb_spec n (S i + length l)), (Nat.leb_spec i n),
               (Nat.ltb_spec n (i + S (length l))); cbn; try lia; try reflexivity.
      replace (n - i) with (S (n - S i)) by lia. reflexivity.
Qed.

Lemma arr_get_of {A} : forall (l : list A) n, arr_get (arr_of l) n = nth_error l n.
Proof.
  intros l n. unfold arr_of. rewrite arr_get_fill. rewrite Nat.sub_0_r.
  destruct (Nat.ltb_spec n (0 + length l)); cbn.
  - reflexivity.
  - unfold arr_get. rewrite PositiveMap.gempty. symmetry. apply nth_error_None. lia.
Qed.

(** ** Kername-keyed buckets *)

Section Index.
Context {A : Type} (key : A -> kername) (eqa : A -> A -> bool) (Heq : forall a b, eqa a b = true <-> a = b).

Definition index : Type := @EnvMap.t (list (A * nat)).

Definition bucket (m : index) (k : kername) : list (A * nat) :=
  match EnvMap.lookup k m with Some b => b | None => [] end.

Fixpoint idx_fill (m : index) (i : nat) (l : list A) : index :=
  match l with
  | [] => m
  | x :: l' => let k := key x in idx_fill (EnvMap.add k (bucket m k ++ [(x, i)]) m) (S i) l'
  end.

Definition idx_of (l : list A) : index := idx_fill EnvMap.empty 0 l.

Fixpoint bfind (x : A) (b : list (A * nat)) : option nat :=
  match b with
  | [] => None
  | (y, i) :: b' => if eqa x y then Some i else bfind x b'
  end.

Definition idx_find (m : index) (x : A) : option nat := bfind x (bucket m (key x)).

Fixpoint enum (i : nat) (l : list A) : list (A * nat) :=
  match l with [] => [] | x :: l' => (x, i) :: enum (S i) l' end.

Lemma bucket_add : forall m k k' b, bucket (EnvMap.add k' b m) k = if eqb k k' then b else bucket m k.
Proof.
  intros m k k' b. unfold bucket. destruct (eqb_spec k k') as [->|Hne].
  - rewrite EnvMap.lookup_add. reflexivity.
  - rewrite EnvMap.lookup_add_other by exact Hne. reflexivity.
Qed.

Lemma bucket_fill : forall l m i k,
  bucket (idx_fill m i l) k = bucket m k ++ filter (fun p => eqb (key (fst p)) k) (enum i l).
Proof.
  induction l as [|x l IH]; intros m i k; cbn [idx_fill enum filter].
  - rewrite app_nil_r. reflexivity.
  - rewrite IH, bucket_add. cbn [fst]. destruct (eqb_spec k (key x)) as [->|Hne].
    + rewrite eqb_refl, <- app_assoc. reflexivity.
    + destruct (eqb_spec (key x) k); [congruence|]. reflexivity.
Qed.

Lemma bfind_app : forall x b1 b2, bfind x (b1 ++ b2) = match bfind x b1 with Some i => Some i | None => bfind x b2 end.
Proof.
  intros x b1 b2. induction b1 as [|[y i] b1 IH]; cbn; [reflexivity|]. destruct (eqa x y); [reflexivity|exact IH].
Qed.

Lemma bfind_filter : forall x k b, key x = k -> bfind x (filter (fun p => eqb (key (fst p)) k) b) = bfind x b.
Proof.
  intros x k b <-. induction b as [|[y i] b IH]; cbn; [reflexivity|].
  destruct (eqa x y) eqn:E.
  - apply Heq in E. subst y. rewrite eqb_refl. cbn. rewrite (proj2 (Heq x x) eq_refl). reflexivity.
  - destruct (eqb (key y) (key x)); cbn; [rewrite E|]; exact IH.
Qed.

Lemma bfind_enum : forall x l i, bfind x (enum i l) =
  if existsb (eqa x) l then Some (i + index_of eqa x l) else None.
Proof.
  intros x l. induction l as [|y l IH]; intros i; cbn; [reflexivity|].
  destruct (eqa x y); cbn; [f_equal; lia|]. rewrite IH. destruct (existsb (eqa x) l); [f_equal; lia|reflexivity].
Qed.

Lemma idx_find_of : forall l x, idx_find (idx_of l) x =
  if existsb (eqa x) l then Some (index_of eqa x l) else None.
Proof.
  intros l x. unfold idx_find, idx_of. rewrite bucket_fill.
  change (bucket EnvMap.empty (key x)) with (@nil (A * nat)). cbn [app]. rewrite bfind_filter, bfind_enum by reflexivity. reflexivity.
Qed.

(** Sets of the same shape. *)
Definition aset : Type := @EnvMap.t (list A).

Definition aset_mem (x : A) (s : aset) : bool :=
  match EnvMap.lookup (key x) s with Some b => existsb (eqa x) b | None => false end.

Definition aset_add (x : A) (s : aset) : aset :=
  let k := key x in
  EnvMap.add k (x :: match EnvMap.lookup k s with Some b => b | None => [] end) s.

Lemma aset_mem_add : forall x y s, aset_mem x (aset_add y s) = eqa x y || aset_mem x s.
Proof.
  intros x y s. unfold aset_mem, aset_add. destruct (eqb_spec (key x) (key y)) as [E|Hne].
  - rewrite E, EnvMap.lookup_add. cbn. destruct (EnvMap.lookup (key y) s); reflexivity.
  - rewrite EnvMap.lookup_add_other by exact Hne.
    destruct (eqa x y) eqn:Exy; [apply Heq in Exy; congruence|reflexivity].
Qed.

End Index.
Arguments aset A : clear implicits.
Arguments index A : clear implicits.

(** ** Merge sort *)

Section Sort.
Context {A : Type} (le : A -> A -> bool).

Fixpoint merge (l1 : list A) : list A -> list A :=
  match l1 with
  | [] => fun l2 => l2
  | x :: l1' =>
      fix merge_aux (l2 : list A) : list A :=
        match l2 with
        | [] => l1
        | y :: l2' => if le x y then x :: merge l1' l2 else y :: merge_aux l2'
        end
  end.

Fixpoint split_alt (l : list A) : list A * list A :=
  match l with
  | x :: y :: r => let (a, b) := split_alt r in (x :: a, y :: b)
  | _ => (l, [])
  end.

Fixpoint msort (fuel : nat) (l : list A) : list A :=
  match fuel with
  | O => l
  | S f =>
      match l with
      | [] | [_] => l
      | _ => let (a, b) := split_alt l in merge (msort f a) (msort f b)
      end
  end.

Lemma merge_in : forall l1 l2 x, In x (merge l1 l2) <-> In x l1 \/ In x l2.
Proof.
  induction l1 as [|x1 l1 IH1]; intros l2 x; cbn; [tauto|].
  induction l2 as [|y l2 IH2]; [cbn; tauto|].
  destruct (le x1 y); cbn.
  - rewrite IH1. cbn. tauto.
  - rewrite IH2. cbn. tauto.
Qed.

Lemma split_alt_in : forall l x, In x l <-> In x (fst (split_alt l)) \/ In x (snd (split_alt l)).
Proof.
  fix IH 1. intros [|y [|z r]] x; cbn; try tauto.
  specialize (IH r x). destruct (split_alt r) as [a b]. cbn in *. tauto.
Qed.

Lemma msort_in : forall f l x, In x (msort f l) <-> In x l.
Proof.
  induction f as [|f IH]; intros l x; cbn; [tauto|].
  destruct l as [|y [|z r]]; try tauto.
  pose proof (split_alt_in (y :: z :: r) x) as Hs.
  destruct (split_alt (y :: z :: r)) as [a b]. cbn [fst snd] in Hs.
  rewrite merge_in, IH, IH. tauto.
Qed.

End Sort.

(** ** Deduplicated lists: a list with its membership set *)

Section Dedup.
Context {A : Type} (key : A -> kername) (eqa : A -> A -> bool) (Heq : forall a b, eqa a b = true <-> a = b).

Definition ladd (x : A) (p : list A * aset A) : list A * aset A :=
  if aset_mem key eqa x (snd p) then p else (x :: fst p, aset_add key x (snd p)).

Definition linv (p : list A * aset A) : Prop := forall y, aset_mem key eqa y (snd p) = true <-> In y (fst p).

Lemma linv_empty : linv ([], EnvMap.empty).
Proof. intros y. cbn. split; [discriminate|intros []]. Qed.

Lemma ladd_inv : forall x p, linv p -> linv (ladd x p).
Proof.
  intros x [l s] H. unfold ladd. cbn. destruct (aset_mem key eqa x s) eqn:E; [exact H|].
  intros y. cbn. rewrite (aset_mem_add key eqa Heq), Bool.orb_true_iff, (H y), Heq. firstorder congruence.
Qed.

Lemma ladd_in : forall x p, linv p -> In x (fst (ladd x p)).
Proof.
  intros x [l s] H. unfold ladd. cbn. destruct (aset_mem key eqa x s) eqn:E; [apply (H x), E|left; reflexivity].
Qed.

Lemma ladd_mono : forall x y p, In y (fst p) -> In y (fst (ladd x p)).
Proof. intros x y [l s] H. unfold ladd. cbn. destruct (aset_mem key eqa x s); [exact H|right; exact H]. Qed.

End Dedup.
