(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils BoundedRequestMachine.
From Partial Require Import Util PFix.
Module BoundedRequestMachineTests.
Definition response(_:nat):=nat.
Definition count(n:nat):orec nat response nat:=match n with
 |0=>o_ret 0|S previous=>o_rec previous(fun value=>o_ret(S value))end.
Example zero_work_declines:BoundedRequestMachine.execute count 0 0=None.
Proof. vm_compute;reflexivity. Qed.
Example nested_continuations:BoundedRequestMachine.execute count 9 4=Some 4.
Proof. vm_compute;reflexivity. Qed.
Example global_counter:BoundedRequestMachine.execute count 8 4=None.
Proof. vm_compute;reflexivity. Qed.
Definition fork(n:nat):orec nat response nat:=match n with
 |0=>o_ret 1|S previous=>o_rec previous(fun first=>o_rec previous(fun second=>o_ret(first+second)))end.
Example shared_tree_bounded:BoundedRequestMachine.execute fork 64 60=None.
Proof. vm_compute;reflexivity. Qed.
Definition guarded(_:nat):orec nat response nat:=o_grd hTrue(fun _=>o_ret 0).
Example guards_decline:BoundedRequestMachine.execute guarded 64 0=None.
Proof. vm_compute;reflexivity. Qed.
Definition optional(_:nat):orec nat(fun _=>option nat)(option nat):=o_ret None.
Example result_failure_is_a_value:BoundedRequestMachine.execute optional 1 0=Some None.
Proof. vm_compute;reflexivity. Qed.
Definition initial:=BoundedRequestMachine.current(count 4)BoundedRequestMachine.halt.
Example suspended_stack_resumes:
 match BoundedRequestMachine.run_slice count 4 initial with
 |BoundedRequestMachine.pending remaining=>BoundedRequestMachine.run count 5 remaining=Some 4
 |_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example guarded_stop_is_distinct:
 match BoundedRequestMachine.run_slice guarded 4
 (BoundedRequestMachine.current(guarded 0)BoundedRequestMachine.halt)with
 |BoundedRequestMachine.guarded_stop _=>True|_=>False end.
Proof. vm_compute;exact I. Qed.
End BoundedRequestMachineTests.
