(* Distributed under the terms of the MIT license. *)
(** Compatibility import for clients of the unchecked guard backend.
    Annotation transport is the hypothesis [GuardCheckerCorrect] (the two
    annotation laws, proved for the recursor-shaped guard:
    [PCUICGuardCondition.guard_checking_correct]), independently of
    the explicit acceptance assumption used by [unchecked_guard_checker]. *)
From MetaRocq.SafeChecker Require Export PCUICUncheckedGuard PCUICGuardAnnotationInterface.
