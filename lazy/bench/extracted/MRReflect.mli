
type __ = Obj.t

type 'a reflectT =
| ReflectT of 'a
| ReflectF

val equiv_reflectT : bool -> (__ -> 'a1) -> 'a1 reflectT

val reflectT_pred : ('a1 -> bool) -> 'a1 -> __ reflectT
