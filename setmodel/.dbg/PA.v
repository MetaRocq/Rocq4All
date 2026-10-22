From MetaRocq.SetModel Require Import SetTheory Consistency CheckerConsistency.
Declare Module Z : SetTheory.IZFU.
Module C := Consistency.Consistency Z.
Module K := CheckerConsistency.CheckerConsistency Z.
Print Assumptions C.sprop_consistency.
Print Assumptions C.prop_consistency.
Print Assumptions C.empty_inductive.
Print Assumptions K.wf_env_no_forall_P_P.
Print Assumptions K.wf_env_no_empty_constant.
