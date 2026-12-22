(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.

(** Reject recursive blocks in both passes of the declaration tests. *)
Definition always_reject_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ _ _ _ _ => false |}.
