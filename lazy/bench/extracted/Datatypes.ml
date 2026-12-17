
type __ = Obj.t

type reflect =
| ReflectT
| ReflectF

(** val xorb : bool -> bool -> bool **)

let xorb b1 b2 =
  if b1 then if b2 then false else true else b2

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

type ('a, 'b) sum =
| Rocq_inl of 'a
| Rocq_inr of 'b

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

(** val rocq_CompOpp : comparison -> comparison **)

let rocq_CompOpp = function
| Eq -> Eq
| Lt -> Gt
| Gt -> Lt

type rocq_CompareSpecT =
| CompEqT
| CompLtT
| CompGtT

(** val rocq_CompareSpec2Type : comparison -> rocq_CompareSpecT **)

let rocq_CompareSpec2Type = function
| Eq -> CompEqT
| Lt -> CompLtT
| Gt -> CompGtT

type 'a rocq_CompSpecT = rocq_CompareSpecT

(** val rocq_CompSpec2Type :
    'a1 -> 'a1 -> comparison -> 'a1 rocq_CompSpecT **)

let rocq_CompSpec2Type _ _ =
  rocq_CompareSpec2Type

(** val id : __ -> __ **)

let id x =
  x
