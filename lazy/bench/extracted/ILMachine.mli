open BasicAst
open Datatypes
open GIdx
open IL
open ILRed
open List0

type mreadings = { mr_rd : readings; mr_shape : (gidx -> int * int) }

val is_lam : il -> bool

val inth : int -> 'a1 list -> 'a1 option

val has_let : (aname * il option) list -> bool
