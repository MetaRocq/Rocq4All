open Classes0
open Datatypes

val reflectProp_reflect : bool -> reflect

type 'a rocq_ReflectEq =
  'a -> 'a -> bool
  (* singleton inductive, whose constructor was Build_ReflectEq *)

val eqb_specT : 'a1 rocq_ReflectEq -> 'a1 -> 'a1 -> reflect

val rocq_ReflectEq_EqDec : 'a1 rocq_ReflectEq -> 'a1 rocq_EqDec

val eq_dec_to_bool : 'a1 rocq_EqDec -> 'a1 -> 'a1 -> bool

val rocq_EqDec_ReflectEq : 'a1 rocq_EqDec -> 'a1 rocq_ReflectEq

val eq_option : ('a1 -> 'a1 -> bool) -> 'a1 option -> 'a1 option -> bool

val eqb_list : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val reflect_list : 'a1 rocq_ReflectEq -> 'a1 list rocq_ReflectEq

val reflect_nat : int rocq_ReflectEq

val eq_prod :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1 * 'a2) -> ('a1 * 'a2)
  -> bool

val reflect_prod :
  'a1 rocq_ReflectEq -> 'a2 rocq_ReflectEq -> ('a1 * 'a2) rocq_ReflectEq
