open Datatypes
open PrimInt63

type float = Stdlib.Float.t

(** val abs : float -> float **)

let abs = (fun (x : float) -> abs_float x)

(** val eqb : float -> float -> bool **)

let eqb = (fun (x : float) (y : float) -> x = y)

(** val ltb : float -> float -> bool **)

let ltb = (fun (x : float) (y : float) -> x < y)

(** val div : float -> float -> float **)

let div = (fun (x : float) (y : float) -> x /. y)

(** val normfr_mantissa : float -> int **)

let normfr_mantissa = (fun _ -> failwith "PrimFloat.normfr_mantissa")

(** val frshiftexp : float -> float * int **)

let frshiftexp = (fun _ -> failwith "PrimFloat.frshiftexp")

(** val infinity : float **)

let infinity =
  (Float64.of_float (infinity))

(** val one : float **)

let one =
  (Float64.of_float (0x1p+0))

(** val zero : float **)

let zero =
  (Float64.of_float (0x0p+0))

(** val is_nan : float -> bool **)

let is_nan f =
  negb (eqb f f)

(** val is_zero : float -> bool **)

let is_zero f =
  eqb f zero

(** val is_infinity : float -> bool **)

let is_infinity f =
  eqb (abs f) infinity

(** val get_sign : float -> bool **)

let get_sign f =
  let f0 = if is_zero f then div one f else f in ltb f0 zero
