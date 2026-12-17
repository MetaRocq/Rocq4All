open Datatypes
open PrimInt63

type float = Stdlib.Float.t

val abs : float -> float

val eqb : float -> float -> bool

val ltb : float -> float -> bool

val div : float -> float -> float

val normfr_mantissa : float -> int

val frshiftexp : float -> float * int

val infinity : float

val one : float

val zero : float

val is_nan : float -> bool

val is_zero : float -> bool

val is_infinity : float -> bool

val get_sign : float -> bool
