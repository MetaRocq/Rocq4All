(** PROTOTYPE (WP-V1): the 2000-declaration rows inside Rocq ([vm_compute],
    unary fuel 2^16), as lp-B2's BenchRocq.v does for old/elazy: the old
    driver and V4's block on WP-V1's engine (lazy δ), and the load alone.
    Not part of any proof; run by hand (`rc.sh BenchValueRocq.v`), not by
    the Makefile. *)
From Stdlib Require Import List NArith.
From MetaRocq.LazyBench Require Import BenchProblems BenchRows BenchAll.
Definition F := Nat.pow 2 16.
Definition load_ok (p : problem) : bool := match v4_load_p 0 p F with Some _ => true | None => false end.
Goal True. try (timeout 600 (do 3 time "VM old mr_kername_eqb" (let x := eval vm_compute in (run_old row_mr_kername_eqb F) in idtac "VERDICT old mr_kername_eqb" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM evalue mr_kername_eqb" (let x := eval vm_compute in (run_v4 0 row_mr_kername_eqb F) in idtac "VERDICT evalue mr_kername_eqb" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM load mr_kername_eqb" (let x := eval vm_compute in (load_ok row_mr_kername_eqb) in idtac "VERDICT load mr_kername_eqb" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM old mr_lift" (let x := eval vm_compute in (run_old row_mr_lift F) in idtac "VERDICT old mr_lift" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM evalue mr_lift" (let x := eval vm_compute in (run_v4 0 row_mr_lift F) in idtac "VERDICT evalue mr_lift" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM old mr_subst" (let x := eval vm_compute in (run_old row_mr_subst F) in idtac "VERDICT old mr_subst" x))). Abort.
Goal True. try (timeout 600 (do 3 time "VM evalue mr_subst" (let x := eval vm_compute in (run_v4 0 row_mr_subst F) in idtac "VERDICT evalue mr_subst" x))). Abort.
