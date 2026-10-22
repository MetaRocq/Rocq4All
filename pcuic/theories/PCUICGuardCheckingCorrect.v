(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardCondition
     PCUICGuardCorrectProofs PCUICFixShapeInst PCUICFixShapeUnivSubst.
Import PCUICCumulativitySpec.GuardCheckingInstance.

(** * The selected guard satisfies the laws

    [guard_checking], the guard the flag [guard_mode] selects, satisfies
    [GuardCheckerCorrect] for every [checker_flags]: each law is proved by
    case on [guard_mode] in [PCUICGuardCorrectProofs.v], [PCUICFixShapeInst.v]
    and [PCUICFixShapeUnivSubst.v]. *)

Lemma guard_checking_correct {cf : checker_flags} : GuardCheckerCorrect.
Proof.
  constructor.
  - exact guard_term_reannotation_holds.
  - exact guard_environment_reannotation_holds.
  - exact checking_guard_extends.
  - exact checking_guard_complete.
  - intros cf' b Σ Γ Γ' mfix _. exact (guard_local_context b Σ Γ Γ' mfix).
  - exact checking_fix_guard_subst_instance.
  - exact checking_cofix_guard_subst_instance.
  - exact checking_fix_guard_inst.
  - exact checking_cofix_guard_inst.
  - exact checking_fix_guard_rename.
  - exact checking_cofix_guard_rename.
  - exact checking_obligations_lookups.
  - exact checking_fix_obligations_All_si.
  - exact checking_fix_obligations_All_inst.
  - exact checking_fix_obligations_All_rename.
Qed.

(** The guard and its laws as instances, for the files about this guard (the
    set model, examples, extraction).  Neither is global: the code generic in
    the guard must not resolve an open guard to this one. *)
Module GuardCheckingInstances.
  #[export] Existing Instances guard_checking guard_checking_correct.
End GuardCheckingInstances.
