(* Distributed under the terms of the MIT license. *)

(** Select exactly one propositional sort: [true] enables SProp and [false]
    enables proof-relevant Prop. Type universes are available in both modes. *)
Class checker_flags := {
  use_sprop : bool;
  (** Whether typing and conversion admit explicit universe lifts. *)
  use_cumulativity : bool
}.

Definition sprop_checker_flags : checker_flags := {| use_sprop := true; use_cumulativity := true |}.
Definition prop_checker_flags : checker_flags := {| use_sprop := false; use_cumulativity := true |}.

Definition sprop_noncumulative_checker_flags : checker_flags :=
  {| use_sprop := true; use_cumulativity := false |}.
Definition prop_noncumulative_checker_flags : checker_flags :=
  {| use_sprop := false; use_cumulativity := false |}.

Local Instance default_checker_flags : checker_flags := sprop_checker_flags.
Local Instance type_in_type : checker_flags := default_checker_flags.
Local Instance extraction_checker_flags : checker_flags := default_checker_flags.
