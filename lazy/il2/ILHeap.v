(** * ILHeap.v — the IL heap as an abstract interface (DESIGN.md C38)

    The machine's heap is used only through [IL_HEAP]: a type of heaps
    over any object type, the empty heap, a read [get], a write [set] at
    any location, an allocation [alloc] at the frontier [next], and the
    laws below.  These laws are the *whole* specification: every proof of
    M1/M2 uses them and nothing else (checked by the alias
    [dune build @il2/theories/heapseal], which recompiles every proof
    file of [il2/theories] against [Module Heap : IL_HEAP := TreeHeap],
    an opaque sealing, and fails if a proof looks inside); and the
    extracted plugin realises exactly them by a persistent array
    (il2/src/extracted/rt/il2_heap.ml, trusted base, il2/extract/TRUSTED.md).

    Laws (locations are [positive]s):
    - [get_empty]: the empty heap holds nothing; [next_empty]: its
      frontier is [1];
    - [get_set_eq] / [get_set_neq]: a write is read back at its location
      and changes no other; [next_set]: it keeps the frontier;
    - [alloc_loc]: an allocation returns the frontier; [next_alloc]: and
      bumps it by one; [get_alloc_eq] / [get_alloc_neq]: the new heap
      holds the object at the returned location and is unchanged
      elsewhere.
    Freshness ("alloc returns a location nothing is stored at", "every
    stored location is below the frontier") is not a law of the
    operations ([set] may write anywhere) but an invariant of the heaps
    the machine builds ([ILAcycBase.hfresh], [ILInv.wfh_fresh]), proved
    from the laws.

    [TreeHeap] is the model: a positive trie ([tree], [tget], [tset])
    with a frontier counter, proving the laws (the interface is
    consistent), and ascribed transparently as [Heap] so that the
    [vm_compute] tests (ILMachineTest, ILReadbackTest, TransEndTest) run
    the machine inside Rocq.  The seal check replaces the line
    [Module Heap := TreeHeap.] below by the opaque ascription. *)

From Stdlib Require Import PArith.

Module Type IL_HEAP.
  Parameter heap : Type -> Type.
  Parameter empty : forall {A : Type}, heap A.
  Parameter get : forall {A : Type}, heap A -> positive -> option A.
  Parameter set : forall {A : Type}, heap A -> positive -> A -> heap A.
  Parameter alloc : forall {A : Type}, heap A -> A -> positive * heap A.
  Parameter next : forall {A : Type}, heap A -> positive.

  Parameter get_empty : forall A (l : positive), get (@empty A) l = None.
  Parameter next_empty : forall A, next (@empty A) = xH.
  Parameter get_set_eq : forall A (h : heap A) l o, get (set h l o) l = Some o.
  Parameter get_set_neq : forall A (h : heap A) l l' o, l <> l' -> get (set h l o) l' = get h l'.
  Parameter next_set : forall A (h : heap A) l o, next (set h l o) = next h.
  Parameter alloc_loc : forall A (h : heap A) o, fst (alloc h o) = next h.
  Parameter next_alloc : forall A (h : heap A) o, next (snd (alloc h o)) = Pos.succ (next h).
  Parameter get_alloc_eq : forall A (h : heap A) o, get (snd (alloc h o)) (next h) = Some o.
  Parameter get_alloc_neq : forall A (h : heap A) o l, l <> next h -> get (snd (alloc h o)) l = get h l.
End IL_HEAP.

(** ** The model: a positive trie (as [model/theories/Values.v]) *)

Section Tree.
  Variable A : Type.
  Inductive tree : Type :=
  | Leaf : tree
  | Node : tree -> option A -> tree -> tree.

  Fixpoint tget (p : positive) (t : tree) {struct t} : option A :=
    match t with
    | Leaf => None
    | Node l o r => match p with xH => o | xO p' => tget p' l | xI p' => tget p' r end
    end.

  Fixpoint tset (p : positive) (v : A) (t : tree) {struct p} : tree :=
    match p with
    | xH => match t with Leaf => Node Leaf (Some v) Leaf | Node l _ r => Node l (Some v) r end
    | xO p' => match t with Leaf => Node (tset p' v Leaf) None Leaf | Node l o r => Node (tset p' v l) o r end
    | xI p' => match t with Leaf => Node Leaf None (tset p' v Leaf) | Node l o r => Node l o (tset p' v r) end
    end.

  Lemma tget_tset_eq : forall p v t, tget p (tset p v t) = Some v.
  Proof. induction p; intros v t; destruct t; cbn; auto. Qed.

  Lemma tget_tset_neq : forall p q v t, p <> q -> tget q (tset p v t) = tget q t.
  Proof.
    induction p as [p IH|p IH|]; intros q v t Hne; destruct q as [q|q|]; destruct t; cbn;
      try reflexivity; try congruence; try (apply IH; congruence);
      try (destruct q; reflexivity).
  Qed.
End Tree.
Arguments Leaf {A}.
Arguments Node {A}.
Arguments tget {A}.
Arguments tset {A}.

Module TreeHeap <: IL_HEAP.
  Record heap_ (A : Type) : Type := mkheap { hmap : tree A ; hnext : positive }.
  Arguments mkheap {A}.
  Arguments hmap {A}.
  Arguments hnext {A}.
  Definition heap : Type -> Type := heap_.

  Definition empty {A : Type} : heap A := mkheap Leaf xH.
  Definition get {A : Type} (h : heap A) (l : positive) : option A := tget l (hmap h).
  Definition set {A : Type} (h : heap A) (l : positive) (o : A) : heap A :=
    mkheap (tset l o (hmap h)) (hnext h).
  Definition alloc {A : Type} (h : heap A) (o : A) : positive * heap A :=
    let l := hnext h in (l, mkheap (tset l o (hmap h)) (Pos.succ l)).
  Definition next {A : Type} (h : heap A) : positive := hnext h.

  Lemma get_empty : forall A (l : positive), get (@empty A) l = None.
  Proof. reflexivity. Qed.
  Lemma next_empty : forall A, next (@empty A) = xH.
  Proof. reflexivity. Qed.
  Lemma get_set_eq : forall A (h : heap A) l o, get (set h l o) l = Some o.
  Proof. intros. apply tget_tset_eq. Qed.
  Lemma get_set_neq : forall A (h : heap A) l l' o, l <> l' -> get (set h l o) l' = get h l'.
  Proof. intros. apply tget_tset_neq. assumption. Qed.
  Lemma next_set : forall A (h : heap A) l o, next (set h l o) = next h.
  Proof. reflexivity. Qed.
  Lemma alloc_loc : forall A (h : heap A) o, fst (alloc h o) = next h.
  Proof. reflexivity. Qed.
  Lemma next_alloc : forall A (h : heap A) o, next (snd (alloc h o)) = Pos.succ (next h).
  Proof. reflexivity. Qed.
  Lemma get_alloc_eq : forall A (h : heap A) o, get (snd (alloc h o)) (next h) = Some o.
  Proof. intros. apply tget_tset_eq. Qed.
  Lemma get_alloc_neq : forall A (h : heap A) o l, l <> next h -> get (snd (alloc h o)) l = get h l.
  Proof. intros A h o l H. apply tget_tset_neq. intros E. apply H. symmetry. exact E. Qed.
End TreeHeap.

(** The heap the machine uses.  [dune build @il2/theories/heapseal]
    recompiles the proofs with this line replaced by
    [Module Heap : IL_HEAP := TreeHeap.]; keep it verbatim. *)
Module Heap := TreeHeap.
