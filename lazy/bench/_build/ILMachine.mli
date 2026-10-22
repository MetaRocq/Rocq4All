open BasicAst
open Datatypes
open IL
open ILRed
open List0

type mreadings = { mr_rd : readings; mr_npars : (int -> int);
                   mr_arity : (int -> int) }

val is_lam : il -> bool

val inth : int -> 'a1 list -> 'a1 option

val has_let : (aname * il option) list -> bool
