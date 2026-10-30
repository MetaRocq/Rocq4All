(* Distributed under the terms of the MIT license. *)
(** * GIdx.v — the indices of the global tables, in binary (WP-V7 step 7)

    An atom (a global slot of the machine), and every entry of the front
    end's tables, is numbered by a [gidx]: a [positive], numbering from
    [gidx_first = 1].  The machine's global table is a [ptrie] keyed by
    [positive] ([ILLazyMachine.gtab]), so a lookup indexes it directly
    (until WP-V7: [Pos.of_succ_nat] of a unary [nat], O(g) per lookup).
    No extraction directive: the extracted [positive] is Rocq's binary
    inductive.  [gidx_of_nat] is used only where a table is built, once per
    entry; [gidx_to_nat] only in proofs, which keep stating ranges in
    [nat] ([gidx_to_nat g < n]). *)
From Stdlib Require Import PArith List Lia.

Definition gidx : Set := positive.
Definition gidx_first : gidx := xH.
Definition gidx_succ : gidx -> gidx := Pos.succ.
Definition gidx_eqb : gidx -> gidx -> bool := Pos.eqb.
Definition gidx_ltb : gidx -> gidx -> bool := Pos.ltb.
Definition gidx_leb : gidx -> gidx -> bool := Pos.leb.
Definition gidx_of_nat (n : nat) : gidx := Pos.of_succ_nat n.
Definition gidx_to_nat (g : gidx) : nat := Nat.pred (Pos.to_nat g).

Lemma gidx_to_of n : gidx_to_nat (gidx_of_nat n) = n.
Proof. unfold gidx_to_nat, gidx_of_nat. rewrite SuccNat2Pos.id_succ. reflexivity. Qed.

Lemma gidx_of_to g : gidx_of_nat (gidx_to_nat g) = g.
Proof.
  unfold gidx_to_nat, gidx_of_nat. apply Pos2Nat.inj. rewrite SuccNat2Pos.id_succ.
  pose proof (Pos2Nat.is_pos g). lia.
Qed.

Lemma gidx_to_nat_inj g g' : gidx_to_nat g = gidx_to_nat g' -> g = g'.
Proof. intros e. rewrite <- (gidx_of_to g), <- (gidx_of_to g'), e. reflexivity. Qed.

Lemma gidx_to_nat_succ g : gidx_to_nat (gidx_succ g) = S (gidx_to_nat g).
Proof. unfold gidx_to_nat, gidx_succ. rewrite Pos2Nat.inj_succ. pose proof (Pos2Nat.is_pos g). lia. Qed.

Lemma gidx_to_nat_first : gidx_to_nat gidx_first = 0.
Proof. reflexivity. Qed.

Lemma gidx_eqb_spec g g' : gidx_eqb g g' = Nat.eqb (gidx_to_nat g) (gidx_to_nat g').
Proof.
  unfold gidx_eqb. destruct (Pos.eqb_spec g g') as [->|Hne]; [symmetry; apply PeanoNat.Nat.eqb_refl|].
  symmetry. apply PeanoNat.Nat.eqb_neq. intros e. apply Hne, gidx_to_nat_inj, e.
Qed.

Lemma gidx_ltb_spec g g' : gidx_ltb g g' = Nat.ltb (gidx_to_nat g) (gidx_to_nat g').
Proof.
  unfold gidx_ltb, gidx_to_nat. pose proof (Pos2Nat.is_pos g) as P1. pose proof (Pos2Nat.is_pos g') as P2.
  destruct (Pos.ltb_spec g g') as [H|H]; symmetry.
  - apply PeanoNat.Nat.ltb_lt. apply Pos2Nat.inj_lt in H. lia.
  - apply PeanoNat.Nat.ltb_ge. apply Pos2Nat.inj_le in H. lia.
Qed.

Lemma gidx_leb_spec g g' : gidx_leb g g' = Nat.leb (gidx_to_nat g) (gidx_to_nat g').
Proof.
  unfold gidx_leb, gidx_to_nat. pose proof (Pos2Nat.is_pos g) as P1. pose proof (Pos2Nat.is_pos g') as P2.
  destruct (Pos.leb_spec g g') as [H|H]; symmetry.
  - apply PeanoNat.Nat.leb_le. apply Pos2Nat.inj_le in H. lia.
  - apply PeanoNat.Nat.leb_gt. apply Pos2Nat.inj_lt in H. lia.
Qed.

Lemma gidx_of_nat_succ n : gidx_of_nat (S n) = gidx_succ (gidx_of_nat n).
Proof. reflexivity. Qed.

Lemma gidx_eqb_refl g : gidx_eqb g g = true.
Proof. apply Pos.eqb_refl. Qed.

Lemma gidx_eqb_eq g g' : gidx_eqb g g' = true <-> g = g'.
Proof. apply Pos.eqb_eq. Qed.

Lemma gidx_eqb_neq g g' : gidx_eqb g g' = false <-> g <> g'.
Proof. apply Pos.eqb_neq. Qed.

(** A table bound [gidx_of_nat ng] read in [nat]. *)
Lemma gidx_ltb_of_nat g ng : gidx_ltb g (gidx_of_nat ng) = Nat.ltb (gidx_to_nat g) ng.
Proof. rewrite gidx_ltb_spec, gidx_to_of. reflexivity. Qed.

(** The first [n] indices, in order, without converting from [nat]. *)
Fixpoint gidx_seq_from (g : gidx) (n : nat) : list gidx :=
  match n with 0 => nil | S n => cons g (gidx_seq_from (gidx_succ g) n) end.
Definition gidx_seq (n : nat) : list gidx := gidx_seq_from gidx_first n.

Lemma gidx_seq_from_spec : forall n k,
  gidx_seq_from (gidx_of_nat k) n = List.map gidx_of_nat (List.seq k n).
Proof.
  induction n as [|n IH]; intros k; [reflexivity|].
  cbn [gidx_seq_from List.seq List.map]. rewrite <- gidx_of_nat_succ, IH. reflexivity.
Qed.

Lemma gidx_seq_spec n : gidx_seq n = List.map gidx_of_nat (List.seq 0 n).
Proof. exact (gidx_seq_from_spec n 0). Qed.

Lemma forallb_ext {A} (f g : A -> bool) (l : list A) :
  (forall x, f x = g x) -> List.forallb f l = List.forallb g l.
Proof. intros H. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H, IH. reflexivity. Qed.

(** Offsets: a binder level is the atom [ng + k] past the table (the
    machine's fresh variables); [k] is small (a depth), so [gidx_add_nat]
    walks it, and [gidx_diff] reads it back with a binary subtraction. *)
Fixpoint gidx_add_nat (g : gidx) (k : nat) : gidx :=
  match k with 0 => g | S k => gidx_add_nat (gidx_succ g) k end.

Definition gidx_diff (g h : gidx) : nat := BinNat.N.to_nat (BinNat.N.sub (BinNums.Npos g) (BinNums.Npos h)).

Lemma gidx_to_nat_add g k : gidx_to_nat (gidx_add_nat g k) = gidx_to_nat g + k.
Proof.
  revert g. induction k as [|k IH]; intros g; cbn [gidx_add_nat]; [lia|].
  rewrite IH, gidx_to_nat_succ. lia.
Qed.

Lemma gidx_diff_spec g h : gidx_diff g h = gidx_to_nat g - gidx_to_nat h.
Proof.
  unfold gidx_diff, gidx_to_nat. rewrite Nnat.N2Nat.inj_sub. cbn [BinNat.N.to_nat].
  pose proof (Pos2Nat.is_pos g). pose proof (Pos2Nat.is_pos h). lia.
Qed.

Lemma gidx_seq_from_length : forall n g, length (gidx_seq_from g n) = n.
Proof. induction n as [|n IH]; intros g; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma gidx_seq_length n : length (gidx_seq n) = n.
Proof. apply gidx_seq_from_length. Qed.

Lemma In_gidx_seq g n : List.In g (gidx_seq n) <-> gidx_to_nat g < n.
Proof.
  rewrite gidx_seq_spec, List.in_map_iff. split.
  - intros (k & <- & Hk). apply List.in_seq in Hk. rewrite gidx_to_of. lia.
  - intros H. exists (gidx_to_nat g). rewrite gidx_of_to. split; [reflexivity|]. apply List.in_seq. lia.
Qed.
