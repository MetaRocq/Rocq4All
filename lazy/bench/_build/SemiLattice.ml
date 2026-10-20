open MRClasses

module Semilattice =
 struct
  type ('carrier, 'incr) rocq_Semilattice = { zero : 'carrier;
                                              add : ('incr -> 'carrier ->
                                                    'carrier);
                                              join : ('carrier -> 'carrier ->
                                                     'carrier) }

  (** val add :
      'a2 CommutativeMonoid.rocq_IsCommMonoid -> ('a1, 'a2) rocq_Semilattice
      -> 'a2 -> 'a1 -> 'a1 **)

  let add _ semilattice =
    semilattice.add

  (** val join :
      'a2 CommutativeMonoid.rocq_IsCommMonoid -> ('a1, 'a2) rocq_Semilattice
      -> 'a1 -> 'a1 -> 'a1 **)

  let join _ semilattice =
    semilattice.join
 end
