(* Distributed under the terms of the MIT license. *)
(** The result depends only on immutable input syntax. Ephemeron keys permit
    entries to disappear when their syntax nodes are no longer reachable. *)
val canonical : Ast.term -> (unit -> bool) -> bool
val clear_canonical_cache : unit -> unit

(** Only the exact, reflexive closure/environment equality functions use this
    combinator. Physical identity proves their result true without traversing
    a shared captured environment. *)
val share_equality : 'a -> 'a -> (unit -> bool) -> bool

val term_equal : Ast.term -> Ast.term -> (unit -> bool) -> bool

(** Positive immutable-data identity witness; absence permits a decline. *)
val identical : 'a -> 'a -> bool
