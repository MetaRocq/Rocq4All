From MetaRocq.SetModel Require Import ModelFixSol.
Module Chk (Import Z : SetTheory.IZFU).
Module M := ModelFixSol.ModelFixSol Z.
Import M.
About sat_ctx_ext.
About all_empty_repeat.
About branch_call_site.
About PabsT.
About fix_prems_obligations_abs.
About tenvn_shift.
About ctx_env_after.
About sat_ass_app_intro.
About lift_context_ass.
End Chk.
