open Classes0

val bool_eqdec : bool -> bool -> bool dec_eq

val bool_EqDec : bool rocq_EqDec

val nat_eqdec : int -> int -> int dec_eq

val nat_EqDec : int rocq_EqDec

val prod_eqdec : 'a1 rocq_EqDec -> 'a2 rocq_EqDec -> ('a1 * 'a2) rocq_EqDec

val list_eqdec : 'a1 rocq_EqDec -> 'a1 list rocq_EqDec
