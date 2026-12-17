open IntDef
open PrimFloat
open SpecFloat
open Uint63Axioms

val prec : int

val emax : int

val shift : int

module Z :
 sig
  val frexp : float -> float * int
 end

val rocq_Prim2SF : float -> spec_float
