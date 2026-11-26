(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory ModelTraceFunctions.
(** The original experiment names now re-export the checked model library. *)
Module AssafTraceProbe (Import Z : IZFU).
Include ModelTraceFunctions.ModelTraceFunctions Z.
End AssafTraceProbe.
