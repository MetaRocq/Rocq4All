From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.SetModelChecker Require Import CheckedConsistency CheckerExamples.
Declare Module Z : SetTheory.IZFU_EM.
Module C := CheckedConsistency.CheckedConsistencyEM Z.
Module E := CheckerExamples.CheckerExamplesEM Z.
Print Assumptions C.checked_global_env_consistent.
Print Assumptions C.checked_classical_consistentb_sound.
Print Assumptions E.classic_consistent.
