open BasicAst
open IL
open List0

type readings = { cr_ind : (int -> int); cr_c : (int -> int);
                  pr_ind : (int -> int); pr_npars : (int -> int);
                  pr_arg : (int -> int) }

type flags = { f_beta : bool; f_zeta : bool; f_iota : bool; f_fix : bool;
               f_delta : (int -> bool); f_proj : (int -> bool) }

val iassum : (aname * il option) list -> int

val itele_binder : int -> il -> aname option

val rel_ok_binder : aname option -> bool

val fd_rel_ok : (((aname * il) * int) * il) -> bool

val fix_rel_ok : (((aname * il) * int) * il) list -> int -> bool
