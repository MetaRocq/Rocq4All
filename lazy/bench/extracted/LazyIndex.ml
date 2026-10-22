open Datatypes
open FMapPositive
open Kernames
open List0

type 'a arr = 'a PositiveMap.t

(** val arr_fill : 'a1 arr -> int -> 'a1 list -> 'a1 arr **)

let rec arr_fill m i = function
| [] -> m
| x :: l' ->
  arr_fill (PositiveMap.add (Stdlib.Int.succ i) x m) (Stdlib.Int.succ i) l'

(** val arr_of : 'a1 list -> 'a1 arr **)

let arr_of l =
  arr_fill PositiveMap.empty 0 l

(** val arr_get : 'a1 arr -> int -> 'a1 option **)

let arr_get a n =
  PositiveMap.find (Stdlib.Int.succ n) a

type 'a index = ('a * int) list IdentMap.t

(** val idx_empty : 'a1 index **)

let idx_empty =
  IdentMap.empty

(** val bucket : 'a1 index -> ident -> ('a1 * int) list **)

let bucket m k =
  match IdentMap.find k m with
  | Some b -> b
  | None -> []

(** val idx_fill :
    ('a1 -> kername) -> 'a1 index -> int -> 'a1 list -> 'a1 index **)

let rec idx_fill key m i = function
| [] -> m
| x :: l' ->
  let k = snd (key x) in
  idx_fill key (IdentMap.add k (app (bucket m k) ((x, i) :: [])) m)
    (Stdlib.Int.succ i) l'

(** val idx_of : ('a1 -> kername) -> 'a1 list -> 'a1 index **)

let idx_of key l =
  idx_fill key idx_empty 0 l

(** val bfind :
    ('a1 -> 'a1 -> bool) -> 'a1 -> ('a1 * int) list -> int option **)

let rec bfind eqa x = function
| [] -> None
| p :: b' -> let (y, i) = p in if eqa x y then Some i else bfind eqa x b'

(** val idx_find :
    ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> int option **)

let idx_find key eqa m x =
  bfind eqa x (bucket m (snd (key x)))

type 'a aset = 'a list IdentMap.t

(** val aset_empty : 'a1 aset **)

let aset_empty =
  IdentMap.empty

(** val aset_mem :
    ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 aset -> bool **)

let aset_mem key eqa x s =
  match IdentMap.find (snd (key x)) s with
  | Some b -> existsb (eqa x) b
  | None -> false

(** val aset_add : ('a1 -> kername) -> 'a1 -> 'a1 aset -> 'a1 aset **)

let aset_add key x s =
  let k = snd (key x) in
  IdentMap.add k
    (x :: (match IdentMap.find k s with
           | Some b -> b
           | None -> []))
    s

(** val ladd :
    ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 -> ('a1 list * 'a1 aset)
    -> 'a1 list * 'a1 aset **)

let ladd key eqa x p =
  if aset_mem key eqa x (snd p)
  then p
  else ((x :: (fst p)), (aset_add key x (snd p)))
