open IntDef
open PrimFloat
open SpecFloat
open Uint63Axioms

(** val prec : int **)

let prec =
  ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p)
    1)))))

(** val emax : int **)

let emax =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1))))))))))

(** val shift : int **)

let shift =
  ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) 1)))))))))))

module Z =
 struct
  (** val frexp : float -> float * int **)

  let frexp f =
    let (m, se) = frshiftexp f in (m, (Z.sub (to_Z se) shift))
 end

(** val rocq_Prim2SF : float -> spec_float **)

let rocq_Prim2SF f =
  if is_nan f
  then S754_nan
  else if PrimFloat.is_zero f
       then S754_zero (get_sign f)
       else if is_infinity f
            then S754_infinity (get_sign f)
            else let (r, exp) = Z.frexp f in
                 let e = IntDef.Z.sub exp prec in
                 let (shr, e') =
                   shr_fexp prec emax (to_Z (normfr_mantissa r)) e
                     Rocq_loc_Exact
                 in
                 ((fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
                    (fun _ -> S754_zero false)
                    (fun p -> S754_finite ((get_sign f), p, e'))
                    (fun _ -> S754_zero false)
                    shr.shr_m)
