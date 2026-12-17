open Datatypes
open IntDef

type spec_float =
| S754_zero of bool
| S754_infinity of bool
| S754_nan
| S754_finite of bool * int * int

(** val emin : int -> int -> int **)

let emin prec emax =
  Z.sub (Z.sub ((fun p->1+2*p) 1) emax) prec

(** val fexp : int -> int -> int -> int **)

let fexp prec emax e =
  Z.max (Z.sub e prec) (emin prec emax)

(** val digits2_pos : int -> int **)

let rec digits2_pos n =
  (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
    (fun p -> Stdlib.Int.succ (digits2_pos p))
    (fun p -> Stdlib.Int.succ (digits2_pos p))
    (fun _ -> 1)
    n

(** val rocq_Zdigits2 : int -> int **)

let rocq_Zdigits2 n =
  (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
    (fun _ -> n)
    (fun p -> (digits2_pos p))
    (fun p -> (digits2_pos p))
    n

(** val iter_pos : ('a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

let rec iter_pos f n x =
  (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
    (fun n' -> iter_pos f n' (iter_pos f n' (f x)))
    (fun n' -> iter_pos f n' (iter_pos f n' x))
    (fun _ -> f x)
    n

type location =
| Rocq_loc_Exact
| Rocq_loc_Inexact of comparison

type shr_record = { shr_m : int; shr_r : bool; shr_s : bool }

(** val shr_1 : shr_record -> shr_record **)

let shr_1 mrs =
  let { shr_m = m; shr_r = r; shr_s = s } = mrs in
  let s0 = (||) r s in
  ((fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
     (fun _ -> { shr_m = 0; shr_r = false; shr_s = s0 })
     (fun p0 ->
     (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
       (fun p -> { shr_m = p; shr_r = true; shr_s = s0 })
       (fun p -> { shr_m = p; shr_r = false; shr_s = s0 })
       (fun _ -> { shr_m = 0; shr_r = true; shr_s = s0 })
       p0)
     (fun p0 ->
     (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
       (fun p -> { shr_m = ((~-) p); shr_r = true; shr_s = s0 })
       (fun p -> { shr_m = ((~-) p); shr_r = false; shr_s = s0 })
       (fun _ -> { shr_m = 0; shr_r = true; shr_s = s0 })
       p0)
     m)

(** val shr_record_of_loc : int -> location -> shr_record **)

let shr_record_of_loc m = function
| Rocq_loc_Exact -> { shr_m = m; shr_r = false; shr_s = false }
| Rocq_loc_Inexact c ->
  (match c with
   | Eq -> { shr_m = m; shr_r = true; shr_s = false }
   | Lt -> { shr_m = m; shr_r = false; shr_s = true }
   | Gt -> { shr_m = m; shr_r = true; shr_s = true })

(** val shr : shr_record -> int -> int -> shr_record * int **)

let shr mrs e n =
  (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
    (fun _ -> (mrs, e))
    (fun p -> ((iter_pos shr_1 p mrs), (Z.add e n)))
    (fun _ -> (mrs, e))
    n

(** val shr_fexp :
    int -> int -> int -> int -> location -> shr_record * int **)

let shr_fexp prec emax m e l =
  shr (shr_record_of_loc m l) e
    (Z.sub (fexp prec emax (Z.add (rocq_Zdigits2 m) e)) e)
