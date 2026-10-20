(** PROTOTYPE benchmark inputs (lazy port, WP-B2): a verbatim copy of
    proof-lazy-vm-compute/il2/bench/Defs.v at 726cc743 (its first comment
    follows), plus [ack] at the end. *)
(** Definitions of the benchmark rows (il2/bench/Bench.v): the proof-heavy
    and proof-free computations of bench/VerifiedProofHeavy.v (sections
    A–E, copied, without the VM plugin), sized for [lazy]. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Stdlib Require Import Vectors.Fin Vectors.VectorDef.
From Equations Require Import Equations.
Import ListNotations.

Set Equations Transparent.

Fixpoint le_0_t (n : nat) : 0 <= n :=
  match n with
  | 0 => le_n 0
  | S k => le_S 0 k (le_0_t k)
  end.

Fixpoint le_nS (n m : nat) (H : n <= m) {struct H} : S n <= S m :=
  match H in (_ <= k) return (S n <= S k) with
  | le_n _ => le_n (S n)
  | le_S _ k H' => le_S (S n) (S k) (le_nS n k H')
  end.

Fixpoint add_succ_r_t (n m : nat) : n + S m = S (n + m) :=
  match n with
  | 0 => eq_refl
  | S k => f_equal S (add_succ_r_t k m)
  end.

(** A. [Fin.t] / [Vector.t] with [lt] proofs *)
Fixpoint allfins (n : nat) : VectorDef.t (Fin.t n) n :=
  match n with
  | 0 => VectorDef.nil _
  | S k => VectorDef.cons _ Fin.F1 _ (VectorDef.map (fun f => Fin.FS f) (allfins k))
  end.

Fixpoint to_nat_t (m : nat) (f : Fin.t m) {struct f} : { i : nat | i < m } :=
  match f in Fin.t k return { i : nat | i < k } with
  | @Fin.F1 j => exist _ 0 (le_nS 0 j (le_0_t j))
  | @Fin.FS j p => let (i, H) := to_nat_t j p in exist _ (S i) (le_nS (S i) j H)
  end.

Fixpoint to_nat_p (m : nat) (f : Fin.t m) {struct f} : nat :=
  match f with
  | Fin.F1 => 0
  | Fin.FS p => S (to_nat_p _ p)
  end.

(** B. specification-carrying search *)
Fixpoint search (f : nat -> bool) (n : nat) : { i : nat | i <= n } :=
  match n with
  | 0 => exist _ 0 (le_n 0)
  | S n' =>
    let (i, H) := search f n' in
    if f i then exist _ i (le_S i n' H) else exist _ (S n') (le_n (S n'))
  end.

Fixpoint search_p (f : nat -> bool) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => let i := search_p f n' in if f i then i else S n'
  end.

Definition manyB (k n : nat) : list { i : nat | i <= n } :=
  List.map (fun j => search (fun x => Nat.eqb x j) n) (List.seq 0 k).
Definition manyB_p (k n : nat) : list nat :=
  List.map (fun j => search_p (fun x => Nat.eqb x j) n) (List.seq 0 k).

(** C1. Equations, well-founded recursion *)
Equations gcdE (a b : nat) : nat by wf a lt :=
  gcdE 0 b := b ;
  gcdE (S a') b := gcdE (Nat.modulo b (S a')) (S a').
Next Obligation. apply (Nat.mod_upper_bound b (S a')). discriminate. Defined.

Definition sum_gcd (k m : nat) : nat :=
  List.fold_left (fun acc i => acc + gcdE i m) (List.seq 1 k) 0.

(** C2. Equations, [eq_rect] transports *)
Equations vseq (n : nat) : VectorDef.t nat n :=
  vseq 0 := VectorDef.nil _ ;
  vseq (S k) := VectorDef.cons _ k _ (vseq k).

Equations vrev_app {A n m} (v : VectorDef.t A n) (acc : VectorDef.t A m)
  : VectorDef.t A (n + m) :=
  vrev_app VectorDef.nil acc := acc ;
  vrev_app (VectorDef.cons _ x _ v) acc :=
    eq_rect _ (VectorDef.t A) (vrev_app v (VectorDef.cons _ x _ acc)) _
            (add_succ_r_t _ _).

Definition revseq (n : nat) : VectorDef.t nat (n + 0) :=
  vrev_app (vseq n) (VectorDef.nil nat).

(** D. [Program Fixpoint] *)
#[local] Obligation Tactic := (intros; simpl in *; auto using le_n_S, le_S, le_n).

Program Fixpoint pfilter (f : nat -> bool) (l : list nat)
  : { l' : list nat | length l' <= length l } :=
  match l with
  | [] => []
  | x :: r => let (l', H) := pfilter f r in
              if f x then x :: l' else l'
  end.

Definition inputD (n : nat) : list nat :=
  List.map (fun i => Nat.modulo (i * 7) 10) (List.seq 0 n).

(** E2. a reflective decision procedure *)
Inductive form : Set :=
| FVar : nat -> form
| FNot : form -> form
| FAnd : form -> form -> form
| FOr  : form -> form -> form.

Fixpoint feval (env : nat -> bool) (f : form) : bool :=
  match f with
  | FVar n => env n
  | FNot a => negb (feval env a)
  | FAnd a b => andb (feval env a) (feval env b)
  | FOr a b => orb (feval env a) (feval env b)
  end.

Fixpoint mkform (k : nat) : form :=
  match k with
  | 0 => FVar 0
  | S j => FOr (FAnd (FVar (S j)) (FNot (FVar j))) (mkform j)
  end.

Definition rot1 (l : list bool) : list bool :=
  match l with [] => [] | x :: r => r ++ [x] end.

Fixpoint envs (n : nat) (l : list bool) : list (list bool) :=
  match n with
  | 0 => []
  | S j => l :: envs j (rot1 l)
  end.

Definition base (k : nat) : list bool :=
  List.map (fun i => Nat.eqb (Nat.modulo i 3) 0) (List.seq 0 (S k)).

Definition tauto (k n : nat) : bool :=
  List.forallb (fun bs => feval (fun i => List.nth i bs false) (mkform k))
    (envs n (base k)).

(** The functional-speed study's rows (NOTES-functional-speed.md §3; R7
    C42): Church numerals with their type argument, a dead argument, a
    shared let, an open term. *)
Definition church := forall X : Type, (X -> X) -> X -> X.
Definition cnum (n : nat) : church := fun X f x => Nat.iter n f x.
Definition cmul (a b : church) : church := fun X f => a X (b X f).
Definition cexp (a b : church) : church := fun X => b (X -> X) (a X).
Definition c2n (c : church) : nat := c nat S 0.
Definition K (a b : nat) : nat := a.
Fixpoint fact (n : nat) : nat := match n with 0 => 1 | S p => S p * fact p end.

(** WP-B2 additions: the plan's real terms (§5, WP-B2). *)
Fixpoint ack (m : nat) : nat -> nat :=
  match m with
  | 0 => S
  | S p => fix ackm (n : nat) : nat := match n with 0 => ack p 1 | S q => ack p (ackm q) end
  end.
