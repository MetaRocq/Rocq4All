open Ast0
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open List0
open Nat0
open ValueInstance
open ValueView

val memb_at : lazy_prog -> int -> leaf -> bool

val icode : vprog -> int -> int -> term -> il

val vinject : vprog -> int -> tvalue list -> term -> tvalue option
