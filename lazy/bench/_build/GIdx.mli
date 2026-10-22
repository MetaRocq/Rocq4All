open BinNat
open BinPos

type gidx = int

val gidx_first : gidx

val gidx_succ : gidx -> gidx

val gidx_eqb : gidx -> gidx -> bool

val gidx_ltb : gidx -> gidx -> bool

val gidx_leb : gidx -> gidx -> bool

val gidx_of_nat : int -> gidx

val gidx_seq_from : gidx -> int -> gidx list

val gidx_seq : int -> gidx list

val gidx_add_nat : gidx -> int -> gidx

val gidx_diff : gidx -> gidx -> int
