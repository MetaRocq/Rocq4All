(* Distributed under the terms of the MIT license. *)
(** * LazyIndex.v — the lazy front end's data structures (WP-B1)

    il2's [TransIndex.v] (C38) restated for [LazyFront]: the same
    definitions and lemmas, with il2's [TransSyntax] import replaced by
    the one function it took from there ([index_of]).

    - [arr]: a [gidx]-indexed array built from a list (a [PositiveMap]
      trie keyed by the index itself; WP-GIDX: until then [nat] keys
      through [Pos.of_succ_nat], O(n) per access);
      [arr_get (arr_of l) g = nth_error l (gidx_to_nat g)] ([arr_get_of]),
      O(log g) per access.
    - [index]: the inverse of a list, a map keyed by the ident of a
      kername hint ([IdentMap], an AVL tree; WP-KP item 1a, below) of
      buckets [(x, i)] in list order ([i : gidx]); [idx_find] returns
      the position of the first occurrence ([idx_find_of]).  The key is a
      hint (any function to [kername]): a collision only lengthens a
      bucket, the bucket is searched with the full equality.
    - [aset]: a set of the same shape ([aset_mem_add]).
    - [msort]: a merge sort (O(n log n) comparisons); a permutation
      ([msort_in]).
    - [ladd]: a deduplicated list with its membership set. *)

From Stdlib Require Import List Arith Lia PArith FMapPositive.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From IL2 Require Import GIdx.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** The maps: keyed by the ident of the kernel name (WP-KP item 1a)

    [Kername.compare] (Kernames.v) compares the module path first: on the
    front end's keys, which mostly share their file
    ([Corelib.Init.Datatypes.{nat, bool, list, ...}]), every AVL node on
    a search path costs a full module path walk before the idents
    differ, and a hit walks it once more in the bucket's equality.  The
    maps below are keyed by the IDENT of the key ([IdentMap], an AVL tree
    over [StringOT]): the tree discriminates on the ident, usually at its
    first characters, and never walks a module path; the bucket's full
    equality [eqa] decides, as before (the key was already a hint: a
    collision, here two names with the same ident, only lengthens a
    bucket).  This is the plan's "ident-first order" with the module path
    left to the bucket, where the full equality walks it anyway. *)
Lemma imap_find_add {A} (m : IdentMap.t A) (k k' : ident) (b : A) :
  IdentMap.find k (IdentMap.add k' b m) = if eqb k k' then Some b else IdentMap.find k m.
Proof.
  destruct (eqb_spec k k') as [->|Hne].
  - apply IdentMapFact.F.add_eq_o. reflexivity.
  - apply IdentMapFact.F.add_neq_o. intros H. apply Hne. symmetry. exact H.
Qed.

(** The position of the first [eq]-match of [x] in [l] ([length l] if
    none); il2's [TransSyntax.index_of]. *)
Fixpoint index_of {A} (eq : A -> A -> bool) (x : A) (l : list A) : nat :=
  match l with [] => 0 | y :: l' => if eq x y then 0 else S (index_of eq x l') end.

(** ** Arrays *)

Definition arr (A : Type) : Type := PositiveMap.t A.

Fixpoint arr_fill {A} (m : arr A) (i : gidx) (l : list A) : arr A :=
  match l with
  | [] => m
  | x :: l' => arr_fill (PositiveMap.add i x m) (gidx_succ i) l'
  end.

Definition arr_of {A} (l : list A) : arr A := arr_fill (PositiveMap.empty A) gidx_first l.

Definition arr_get {A} (a : arr A) (g : gidx) : option A := PositiveMap.find g a.

Lemma arr_get_fill {A} : forall (l : list A) m i n,
  arr_get (arr_fill m i l) n =
  if (gidx_to_nat i <=? gidx_to_nat n) && (gidx_to_nat n <? gidx_to_nat i + length l)
  then nth_error l (gidx_to_nat n - gidx_to_nat i) else arr_get m n.
Proof.
  induction l as [|x l IH]; intros m i n; cbn [arr_fill length].
  - destruct (gidx_to_nat i <=? gidx_to_nat n) eqn:E1, (gidx_to_nat n <? gidx_to_nat i + 0) eqn:E2;
      cbn; try reflexivity.
    apply Nat.leb_le in E1. apply Nat.ltb_lt in E2. lia.
  - rewrite IH, gidx_to_nat_succ. unfold arr_get.
    destruct (Nat.eq_dec (gidx_to_nat n) (gidx_to_nat i)) as [E|Hne].
    + apply gidx_to_nat_inj in E. subst n. rewrite PositiveMap.gss.
      replace (S (gidx_to_nat i) <=? gidx_to_nat i) with false by (symmetry; apply Nat.leb_gt; lia).
      replace (gidx_to_nat i <=? gidx_to_nat i) with true by (symmetry; apply Nat.leb_le; lia).
      replace (gidx_to_nat i <? gidx_to_nat i + S (length l)) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite Nat.sub_diag. reflexivity.
    + rewrite PositiveMap.gso by (intros E; subst n; apply Hne; reflexivity).
      destruct (Nat.leb_spec (S (gidx_to_nat i)) (gidx_to_nat n)),
               (Nat.ltb_spec (gidx_to_nat n) (S (gidx_to_nat i) + length l)),
               (Nat.leb_spec (gidx_to_nat i) (gidx_to_nat n)),
               (Nat.ltb_spec (gidx_to_nat n) (gidx_to_nat i + S (length l))); cbn; try lia; try reflexivity.
      replace (gidx_to_nat n - gidx_to_nat i) with (S (gidx_to_nat n - S (gidx_to_nat i))) by lia. reflexivity.
Qed.

Lemma arr_get_of {A} : forall (l : list A) g, arr_get (arr_of l) g = nth_error l (gidx_to_nat g).
Proof.
  intros l n. unfold arr_of. rewrite arr_get_fill. rewrite gidx_to_nat_first, Nat.sub_0_r.
  destruct (Nat.ltb_spec (gidx_to_nat n) (0 + length l)); cbn.
  - reflexivity.
  - unfold arr_get. rewrite PositiveMap.gempty. symmetry. apply nth_error_None. lia.
Qed.

(** ** Kername-keyed buckets *)

Section Index.
Context {A : Type} (key : A -> kername) (eqa : A -> A -> bool) (Heq : forall a b, eqa a b = true <-> a = b).

Definition index : Type := IdentMap.t (list (A * gidx)).

Definition idx_empty : index := IdentMap.empty _.

Definition bucket (m : index) (k : ident) : list (A * gidx) :=
  match IdentMap.find k m with Some b => b | None => [] end.

Fixpoint idx_fill (m : index) (i : gidx) (l : list A) : index :=
  match l with
  | [] => m
  | x :: l' => let k := snd (key x) in idx_fill (IdentMap.add k (bucket m k ++ [(x, i)]) m) (gidx_succ i) l'
  end.

Definition idx_of (l : list A) : index := idx_fill idx_empty gidx_first l.

Fixpoint bfind (x : A) (b : list (A * gidx)) : option gidx :=
  match b with
  | [] => None
  | (y, i) :: b' => if eqa x y then Some i else bfind x b'
  end.

Definition idx_find (m : index) (x : A) : option gidx := bfind x (bucket m (snd (key x))).

Fixpoint enum (i : gidx) (l : list A) : list (A * gidx) :=
  match l with [] => [] | x :: l' => (x, i) :: enum (gidx_succ i) l' end.

Lemma bucket_add : forall m k k' b, bucket (IdentMap.add k' b m) k = if eqb k k' then b else bucket m k.
Proof.
  intros m k k' b. unfold bucket. rewrite imap_find_add. destruct (eqb k k'); reflexivity.
Qed.

Lemma bucket_fill : forall l m i k,
  bucket (idx_fill m i l) k = bucket m k ++ filter (fun p => eqb (snd (key (fst p))) k) (enum i l).
Proof.
  induction l as [|x l IH]; intros m i k; cbn [idx_fill enum filter].
  - rewrite app_nil_r. reflexivity.
  - rewrite IH, bucket_add. cbn [fst]. destruct (eqb_spec k (snd (key x))) as [->|Hne].
    + rewrite eqb_refl, <- app_assoc. reflexivity.
    + destruct (eqb_spec (snd (key x)) k); [congruence|]. reflexivity.
Qed.

Lemma bfind_app : forall x b1 b2, bfind x (b1 ++ b2) = match bfind x b1 with Some i => Some i | None => bfind x b2 end.
Proof.
  intros x b1 b2. induction b1 as [|[y i] b1 IH]; cbn; [reflexivity|]. destruct (eqa x y); [reflexivity|exact IH].
Qed.

Lemma bfind_filter : forall x k b, snd (key x) = k -> bfind x (filter (fun p => eqb (snd (key (fst p))) k) b) = bfind x b.
Proof.
  intros x k b <-. induction b as [|[y i] b IH]; cbn; [reflexivity|].
  destruct (eqa x y) eqn:E.
  - apply Heq in E. subst y. rewrite eqb_refl. cbn. rewrite (proj2 (Heq x x) eq_refl). reflexivity.
  - destruct (eqb (snd (key y)) (snd (key x))); cbn; [rewrite E|]; exact IH.
Qed.

Lemma bfind_enum : forall x l i, bfind x (enum i l) =
  if existsb (eqa x) l then Some (gidx_of_nat (gidx_to_nat i + index_of eqa x l)) else None.
Proof.
  intros x l. induction l as [|y l IH]; intros i; cbn; [reflexivity|].
  destruct (eqa x y); cbn.
  - rewrite Nat.add_0_r, gidx_of_to. reflexivity.
  - rewrite IH, gidx_to_nat_succ. destruct (existsb (eqa x) l); [|reflexivity].
    do 2 f_equal. lia.
Qed.

Lemma idx_find_of : forall l x, idx_find (idx_of l) x =
  if existsb (eqa x) l then Some (gidx_of_nat (index_of eqa x l)) else None.
Proof.
  intros l x. unfold idx_find, idx_of. rewrite bucket_fill.
  change (bucket idx_empty (snd (key x))) with (@nil (A * gidx)). cbn [app]. rewrite bfind_filter, bfind_enum by reflexivity. reflexivity.
Qed.

(** An index of a list numbered from [b] (E1: the foreign constructors,
    past the structural ones). *)
Lemma idx_find_fill : forall l b x, idx_find (idx_fill idx_empty b l) x =
  if existsb (eqa x) l then Some (gidx_of_nat (gidx_to_nat b + index_of eqa x l)) else None.
Proof.
  intros l b x. unfold idx_find. rewrite bucket_fill.
  change (bucket idx_empty (snd (key x))) with (@nil (A * gidx)). cbn [app]. rewrite bfind_filter, bfind_enum by reflexivity. reflexivity.
Qed.

(** Sets of the same shape. *)
Definition aset : Type := IdentMap.t (list A).

Definition aset_empty : aset := IdentMap.empty _.

Definition aset_mem (x : A) (s : aset) : bool :=
  match IdentMap.find (snd (key x)) s with Some b => existsb (eqa x) b | None => false end.

Definition aset_add (x : A) (s : aset) : aset :=
  let k := snd (key x) in
  IdentMap.add k (x :: match IdentMap.find k s with Some b => b | None => [] end) s.

Lemma aset_mem_add : forall x y s, aset_mem x (aset_add y s) = eqa x y || aset_mem x s.
Proof.
  intros x y s. unfold aset_mem, aset_add. rewrite imap_find_add.
  destruct (eqb_spec (snd (key x)) (snd (key y))) as [E|Hne].
  - rewrite E. cbn. destruct (IdentMap.find (snd (key y)) s); reflexivity.
  - destruct (eqa x y) eqn:Exy; [apply Heq in Exy; congruence|reflexivity].
Qed.

Lemma aset_mem_empty : forall x, aset_mem x aset_empty = false.
Proof. reflexivity. Qed.

End Index.
Arguments aset A : clear implicits.
Arguments index A : clear implicits.

(** ** Maps with a value per entry (E1: the front end's sweep)

    The [index] shape with a value per entry: buckets of [(x, v)] keyed
    by the ident of a kernel-name hint; [am_find] returns the value of the
    first entry equal to [x]; [am_add] puts a new entry in front of its
    bucket; [am_put] replaces a whole bucket (the sweep rewrites one
    bucket per declaration it resolves). *)
Section AMap.
Context {A B : Type} (key : A -> kername) (eqa : A -> A -> bool) (Heq : forall a b, eqa a b = true <-> a = b).

Definition amap : Type := IdentMap.t (list (A * B)).

Definition am_empty : amap := IdentMap.empty _.

Definition am_bucket (m : amap) (k : ident) : list (A * B) :=
  match IdentMap.find k m with Some b => b | None => [] end.

Fixpoint afind (x : A) (b : list (A * B)) : option B :=
  match b with
  | [] => None
  | (y, v) :: b' => if eqa x y then Some v else afind x b'
  end.

Definition am_find (m : amap) (x : A) : option B := afind x (am_bucket m (snd (key x))).

Definition am_add (m : amap) (x : A) (v : B) : amap :=
  let k := snd (key x) in IdentMap.add k ((x, v) :: am_bucket m k) m.

Definition am_put (m : amap) (k : ident) (b : list (A * B)) : amap := IdentMap.add k b m.

Lemma am_bucket_put m k k' b : am_bucket (am_put m k' b) k = if eqb k k' then b else am_bucket m k.
Proof. unfold am_bucket, am_put. rewrite imap_find_add. destruct (eqb k k'); reflexivity. Qed.

Lemma am_bucket_empty k : am_bucket am_empty k = [].
Proof. reflexivity. Qed.

Lemma am_find_empty x : am_find am_empty x = None.
Proof. reflexivity. Qed.

Lemma am_find_put m k b y :
  am_find (am_put m k b) y = if eqb (snd (key y)) k then afind y b else am_find m y.
Proof. unfold am_find. rewrite am_bucket_put. destruct (eqb (snd (key y)) k); reflexivity. Qed.

Lemma am_find_add m x v y : am_find (am_add m x v) y = if eqa y x then Some v else am_find m y.
Proof.
  unfold am_add. fold (am_put m (snd (key x)) ((x, v) :: am_bucket m (snd (key x)))).
  rewrite am_find_put. destruct (eqb_spec (snd (key y)) (snd (key x))) as [E|NE].
  - cbn [afind]. destruct (eqa y x); [reflexivity|]. unfold am_find. rewrite E. reflexivity.
  - destruct (eqa y x) eqn:Ey; [apply Heq in Ey; subst y; congruence|reflexivity].
Qed.

Lemma afind_in x b v : afind x b = Some v -> exists y, In (y, v) b /\ x = y.
Proof.
  induction b as [|[y w] b IH]; cbn; [discriminate|].
  destruct (eqa x y) eqn:E; [intros [= <-]; apply Heq in E; exists y; auto|].
  intros H. destruct (IH H) as (z & Hz & ->). eauto.
Qed.

Lemma afind_none x b : afind x b = None -> forall v, ~ In (x, v) b.
Proof.
  induction b as [|[y w] b IH]; cbn; [intros _ v []|].
  destruct (eqa x y) eqn:E; [discriminate|]. intros H v [E'|H'].
  - injection E' as -> ->. rewrite (proj2 (Heq x x) eq_refl) in E. discriminate.
  - exact (IH H v H').
Qed.

End AMap.
Arguments amap A B : clear implicits.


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

Lemma linv_empty : linv ([], aset_empty).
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
