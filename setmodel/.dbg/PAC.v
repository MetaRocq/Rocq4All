From MetaRocq.SetModel Require Import SetTheory ModelAbsTyped.
Declare Module Z : SetTheory.IZFU.
Module C := ModelAbsTyped.ModelAbsTyped Z.
Print Assumptions C.pabs_app.
Print Assumptions C.branch_call_site.
Print Assumptions C.ih_entries_ok.
Print Assumptions C.pabs_case.
Print Assumptions C.pabs_fix.
