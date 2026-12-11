(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory ModelSemanticConsistency.

(** * Parameterised consistency audits

    Only the underlying set theory and choice operator are selected here.
    Positivity, the guard and their correctness evidence remain quantified
    parameters of the theorems. No concrete recursion instance is imported.
    Inspect signatures as well as [Print Assumptions]: quantified contracts
    occur in signatures, rather than in the list of axioms. *)

Declare Module Z : SetTheory.IZFU.
Module ZC := SetTheory.NoChoice Z.
Module C := ModelSemanticConsistency.ModelSemanticConsistency Z ZC.

(** The same generic theorems over classical set theory. *)
Declare Module ZE : SetTheory.IZFU_EM.
Module ZEC := SetTheory.NoChoice ZE.
Module CE := ModelSemanticConsistency.ModelSemanticConsistency ZE ZEC.

(** The same generic theorems with a global choice operator. *)
Declare Module ZA : SetTheory.IZFU_AC.
Module ZAC := SetTheory.ChoiceOf ZA.
Module CA := ModelSemanticConsistency.ModelSemanticConsistency ZA ZAC.
