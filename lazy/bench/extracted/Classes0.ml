
type __ = Obj.t

type 'a rocq_NoConfusionPackage =
| Build_NoConfusionPackage

type 'a dec_eq = bool

type 'a rocq_EqDec = 'a -> 'a -> bool

(** val eq_dec : 'a1 rocq_EqDec -> 'a1 -> 'a1 -> bool **)

let eq_dec eqDec =
  eqDec

type 'a rocq_EqDecPoint = 'a -> bool

(** val eq_dec_point : 'a1 -> 'a1 rocq_EqDecPoint -> 'a1 -> bool **)

let eq_dec_point _ eqDecPoint =
  eqDecPoint

(** val rocq_EqDec_EqDecPoint :
    'a1 rocq_EqDec -> 'a1 -> 'a1 rocq_EqDecPoint **)

let rocq_EqDec_EqDecPoint =
  eq_dec

type 'a rocq_FunctionalInduction =
  __
  (* singleton inductive, whose constructor was Build_FunctionalInduction *)
