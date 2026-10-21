open Datatypes
open IntDef

type spec_float =
| S754_zero of bool
| S754_infinity of bool
| S754_nan
| S754_finite of bool * int * int

val emin : int -> int -> int

val fexp : int -> int -> int -> int

val digits2_pos : int -> int

val rocq_Zdigits2 : int -> int

val iter_pos : ('a1 -> 'a1) -> int -> 'a1 -> 'a1

type location =
| Rocq_loc_Exact
| Rocq_loc_Inexact of comparison

type shr_record = { shr_m : int; shr_r : bool; shr_s : bool }

val shr_1 : shr_record -> shr_record

val shr_record_of_loc : int -> location -> shr_record

val shr : shr_record -> int -> int -> shr_record * int

val shr_fexp : int -> int -> int -> int -> location -> shr_record * int
