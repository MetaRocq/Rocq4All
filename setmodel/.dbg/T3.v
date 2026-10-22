From MetaRocq.SetModel Require Import SetTheory Consistency.
Module Test (Z : SetTheory.IZFU).
Module C := Consistency.Consistency Z.
Print Assumptions C.prop_consistency.
Print Assumptions C.sprop_consistency.
Print Assumptions C.empty_inductive.
End Test.
