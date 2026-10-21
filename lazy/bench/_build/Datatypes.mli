
type __ = Obj.t

type reflect =
| ReflectT
| ReflectF

val xorb : bool -> bool -> bool

val negb : bool -> bool

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

type ('a, 'b) sum =
| Rocq_inl of 'a
| Rocq_inr of 'b

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val rocq_CompOpp : comparison -> comparison

type rocq_CompareSpecT =
| CompEqT
| CompLtT
| CompGtT

val rocq_CompareSpec2Type : comparison -> rocq_CompareSpecT

type 'a rocq_CompSpecT = rocq_CompareSpecT

val rocq_CompSpec2Type : 'a1 -> 'a1 -> comparison -> 'a1 rocq_CompSpecT

val id : __ -> __
