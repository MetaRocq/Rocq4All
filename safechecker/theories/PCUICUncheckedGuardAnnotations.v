(* Distributed under the terms of the MIT license. *)
(** Compatibility import for clients of the unchecked guard backend.
    Annotation transport is the hypothesis [GuardCheckerCorrect] (the two
    annotation laws; no instance, refuted for the recursor-shaped guard by
    [PCUICStructuralGuardTests.guard_annotation_laws_fail]), independently of
    the explicit acceptance assumption used by [unchecked_guard_checker]. *)
From MetaRocq.SafeChecker Require Export PCUICUncheckedGuard PCUICGuardAnnotationInterface.
