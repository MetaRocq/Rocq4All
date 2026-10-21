
module CommutativeMonoid =
 struct
  type 'a rocq_IsCommMonoid = { zero : 'a; one : 'a; add : ('a -> 'a -> 'a) }

  (** val add : 'a1 rocq_IsCommMonoid -> 'a1 -> 'a1 -> 'a1 **)

  let add isCommMonoid =
    isCommMonoid.add
 end
