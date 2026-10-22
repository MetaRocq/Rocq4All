(* Distributed under the terms of the MIT license. *)

(** Which guard condition [type_Fix] and [type_CoFix] use (MetaRocq reserved
    a [check_guard] flag here).  [GuardStructural]: the recursor-shaped guard
    with obligations of [PCUICGuardSpec]; [GuardNone]: every block accepted,
    no obligations, i.e. the kernel without a termination check.  The
    implementations are the table [PCUICGuardSpec.guard_impl_of]; adding a
    guard is a constructor here, a line there and its laws. *)
Inductive guard_choice := GuardStructural | GuardNone.

(** [use_sprop] selects exactly one propositional sort: [true] enables SProp
    and [false] enables proof-relevant Prop. Type universes are available in
    both modes. *)
Class checker_flags := {
  use_sprop : bool ;
  guard_mode : guard_choice
}.

Definition sprop_checker_flags : checker_flags :=
  {| use_sprop := true; guard_mode := GuardStructural |}.
Definition prop_checker_flags : checker_flags :=
  {| use_sprop := false; guard_mode := GuardStructural |}.

(** The same kernels without a guard condition: for checking developments
    whose termination their own kernel checked.  Consistency is claimed only
    at [GuardStructural]. *)
Definition unguarded_sprop_checker_flags : checker_flags :=
  {| use_sprop := true; guard_mode := GuardNone |}.
Definition unguarded_prop_checker_flags : checker_flags :=
  {| use_sprop := false; guard_mode := GuardNone |}.

Local Instance default_checker_flags : checker_flags := sprop_checker_flags.
Local Instance type_in_type : checker_flags := default_checker_flags.
Local Instance extraction_checker_flags : checker_flags := default_checker_flags.
