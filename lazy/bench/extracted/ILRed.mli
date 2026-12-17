open BasicAst
open GIdx
open IL
open List0

type readings = { cr_ind : (gidx -> gidx); cr_c : (gidx -> int);
                  pr_ind : (gidx -> gidx); pr_npars : (gidx -> int);
                  pr_arg : (gidx -> int) }

type flags = { f_beta : bool; f_zeta : bool; f_iota : bool; f_fix : bool;
               f_delta : (gidx -> bool); f_proj : (gidx -> bool) }

val iassum : (aname * il option) list -> int

val itele_binder : int -> il -> aname option

val rel_ok_binder : aname option -> bool

val fd_rel_ok : (((aname * il) * int) * il) -> bool

val fix_rel_ok : (((aname * il) * int) * il) list -> int -> bool
