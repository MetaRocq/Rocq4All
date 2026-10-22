From MetaRocq.SetModel Require Import SetTheory ModelRelBlock.
Module M (Z : SetTheory.IZFU).
Module Import X := ModelRelBlock.ModelRelBlock Z.
About decomp.
About Child.
About wabs.
About blockΨ_inv.
About block_lfp_closed.
About blockΨ_mono.
About block_lfp_least.
About sub_in_univ.
About fib_lfp_params.
About fib_lfp.
End M.
