open MRReflect

type __ = Obj.t

type ('a, 'p) on_some_or_none = __

val option_default : ('a1 -> 'a2) -> 'a1 option -> 'a2 -> 'a2

val map_option_out : 'a1 option list -> 'a1 list option

val reflect_option_default :
  ('a1 -> bool) -> ('a1 -> 'a2 reflectT) -> 'a1 option -> __ reflectT
