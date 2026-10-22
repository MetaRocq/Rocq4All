
module Pos :
 sig
  val succ : int -> int

  val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1
 end
