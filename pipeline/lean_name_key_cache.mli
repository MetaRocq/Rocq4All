(* Distributed under the terms of the MIT license. *)
(** Bounded sharing of the immutable name's canonical rendered key.
    [compute] must return the reference key; this is a proof argument at the
    Rocq call site. A translation scope compares exact name components.
    Other callers use a weak cache keyed by physical identity. *)
val share : LeanQuotient.lean_name -> (unit -> Kernames.kername) -> Kernames.kername

(** Restore the caller's cache even after a nested or failed import. *)
val with_scope : (unit -> 'a) -> 'a
