From MetaRocq.SetModel Require Import SetTheory Consistency CheckerConsistency.
Declare Module Z : SetTheory.IZFU_EM.
Module C := Consistency.ConsistencyEM Z.
Module K := CheckerConsistency.CheckerConsistencyEM Z.
Print Assumptions C.sprop_consistency.
Print Assumptions C.prop_consistency.
Print Assumptions C.empty_inductive.
Print Assumptions K.wf_env_no_forall_P_P.
Print Assumptions K.wf_env_no_empty_constant.
