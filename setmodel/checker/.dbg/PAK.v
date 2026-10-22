From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.SetModelChecker Require Import CheckedConsistency CheckedConsistencyTemplate CheckerExamples.
Declare Module Z : SetTheory.IZFU.
Module T := CheckedConsistencyTemplate.CheckedConsistencyTemplate Z.
Module E := CheckerExamples.CheckerExamples Z.
Print Assumptions T.CC.checked_global_env_consistent.
Print Assumptions T.CC.checked_env_consistent.
Print Assumptions T.CC.checked_consistentb_sound.
Print Assumptions T.CC.checked_env_no_forall_P_P_prop.
Print Assumptions T.CC.checked_env_no_forall_P_P_sprop.
Print Assumptions T.checked_raw_no_forall_P_P.
Print Assumptions T.checked_consistentb_raw.
Print Assumptions E.Acc_rect_consistent.
Print Assumptions E.nat_rect_sprop_consistent.
Print Assumptions E.Acc_rect_raw_consistent.
Print Assumptions E.use_pi_consistent.
Print Assumptions E.propext_consistent.
