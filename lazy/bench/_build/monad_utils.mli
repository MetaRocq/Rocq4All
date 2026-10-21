
type __ = Obj.t

type 'm rocq_Monad = { ret : (__ -> __ -> 'm);
                       bind : (__ -> __ -> 'm -> (__ -> 'm) -> 'm) }

val ret : 'a1 rocq_Monad -> 'a2 -> 'a1

val bind : 'a1 rocq_Monad -> 'a1 -> ('a2 -> 'a1) -> 'a1

val option_monad : __ option rocq_Monad

val monad_map : 'a1 rocq_Monad -> ('a2 -> 'a1) -> 'a2 list -> 'a1
