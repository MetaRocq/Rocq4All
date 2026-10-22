From MetaRocq.SetModel Require Import SetTheory ModelAbsTyped.
Declare Module Z : SetTheory.IZFU.
Module C := ModelAbsTyped.ModelAbsTyped Z.
Import C.
Arguments wfl_sat.
About wfl_sat.
About sat_ctx_ext.
About sat_ass_fix_context.
About nth_fix_bods.
About nth_fix_tys.
