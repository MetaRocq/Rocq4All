(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory ModelTraceDataSound.

(** The quotient computations now discharge the quotient cases of the
    mutual typing and conversion induction directly. *)
Module ModelTraceQuotients (Z : IZFU) := ModelTraceDataSound.ModelTraceDataSound Z.
