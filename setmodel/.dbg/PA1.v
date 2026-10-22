From MetaRocq.SetModel Require Import SetTheory CheckerConsistency.
Declare Module Z : SetTheory.IZFU.
Module C := CheckerConsistency.CheckerConsistency Z.
Print Assumptions C.wf_env_no_forall_P_P.
Print Assumptions C.wf_env_no_empty_constant.
