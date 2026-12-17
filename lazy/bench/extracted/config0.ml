
type checker_flags =
  bool
  (* singleton inductive, whose constructor was Build_checker_flags *)

(** val sprop_checker_flags : checker_flags **)

let sprop_checker_flags =
  true

(** val default_checker_flags : checker_flags **)

let default_checker_flags =
  sprop_checker_flags
