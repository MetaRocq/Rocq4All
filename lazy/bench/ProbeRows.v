(** PROBE (lazy-value plan): a handful of B2's quoted rows, quoted here
    directly (the pattern of gen_rows.py / BenchRows.v) so that the
    in-Rocq feasibility probe (lazy/theories/ValueProbe.v) does not wait
    for the 2000-declaration rows of BenchRows.v.  Throwaway. *)
From Stdlib Require Import List NArith ZArith.
Import ListNotations.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.LazyBench Require Import BenchDefs BenchProblems.
From MetaRocq.Utils Require Import utils bytestring.
Open Scope nat_scope.

MetaRocq Quote Recursively Definition env_mul30 := (Nat.mul 30 30).
MetaRocq Quote Definition l_mul30 := (Nat.mul 30 30).
MetaRocq Quote Definition a_mul30 := (nat).
Definition row_mul30 : problem :=
  quoted_problem env_mul30.1 (inst 0 l_mul30 []%N) (quote_nat_N 900%N) a_mul30 (Some true).
Definition row_mul30_neq : problem :=
  quoted_problem env_mul30.1 (inst 0 l_mul30 []%N) (quote_nat_N 901%N) a_mul30 (Some false).

MetaRocq Quote Recursively Definition env_add200 := (Nat.add 200 200).
MetaRocq Quote Definition l_add200 := (Nat.add 200 200).
Definition row_add200 : problem :=
  quoted_problem env_add200.1 (inst 0 l_add200 []%N) (quote_nat_N 400%N) a_mul30 (Some true).

MetaRocq Quote Recursively Definition env_fact8 := (fact 8).
MetaRocq Quote Definition l_fact8 := (fact 8).
Definition row_fact8 : problem :=
  quoted_problem env_fact8.1 (inst 0 l_fact8 []%N) (quote_nat_N 40320%N) a_mul30 (Some true).

MetaRocq Quote Recursively Definition env_map200 := (List.map (Nat.add 1) (List.seq 0 200)).
MetaRocq Quote Definition l_map200 := (List.map (Nat.add 1) (List.seq 0 200)).
MetaRocq Quote Definition r_map200 := Eval vm_compute in (List.map (Nat.add 1) (List.seq 0 200)).
MetaRocq Quote Definition a_map200 := ltac:(let T := type of (List.map (Nat.add 1) (List.seq 0 200)) in exact T).
Definition row_map200 : problem :=
  quoted_problem env_map200.1 (inst 0 l_map200 []%N) r_map200 a_map200 (Some true).

MetaRocq Quote Recursively Definition env_rev10 := (List.rev [1;2;3;4;5;6;7;8;9;10]).
MetaRocq Quote Definition l_rev10 := (List.rev [1;2;3;4;5;6;7;8;9;10]).
MetaRocq Quote Definition r_rev10 := Eval vm_compute in (List.rev [1;2;3;4;5;6;7;8;9;10]).
MetaRocq Quote Definition a_rev10 := (list nat).
Definition row_rev10 : problem :=
  quoted_problem env_rev10.1 (inst 0 l_rev10 []%N) r_rev10 a_rev10 (Some true).

MetaRocq Quote Recursively Definition env_share_beta := ((fun x : nat => x + x) (fact 6)).
MetaRocq Quote Definition l_share_beta := ((fun x : nat => x + x) (fact 6)).
Definition row_share_beta : problem :=
  quoted_problem env_share_beta.1 (inst 0 l_share_beta []%N) (quote_nat_N 1440%N) a_mul30 (Some true).

(** The mr-style row with a real library environment: [String.of_kername]
    style constants are in BenchRows; here a small Z computation. *)
MetaRocq Quote Recursively Definition env_zmul := (Z.mul 12345 6789).
MetaRocq Quote Definition l_zmul := (Z.mul 12345 6789).
MetaRocq Quote Definition r_zmul := Eval vm_compute in (Z.mul 12345 6789).
MetaRocq Quote Definition a_zmul := (Z).
Definition row_zmul : problem :=
  quoted_problem env_zmul.1 (inst 0 l_zmul []%N) r_zmul a_zmul (Some true).

(** For the η probe: a closure applied to a fresh variable. *)
MetaRocq Quote Recursively Definition env_eta := (fun x : nat => Nat.add x 0).
MetaRocq Quote Definition l_eta := (fun x : nat => Nat.add x 0).
