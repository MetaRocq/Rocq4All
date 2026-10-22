open Datatypes
open FMapPositive
open GIdx
open Kernames
open List0

type 'a arr = 'a PositiveMap.t

val arr_fill : 'a1 arr -> gidx -> 'a1 list -> 'a1 arr

val arr_of : 'a1 list -> 'a1 arr

val arr_get : 'a1 arr -> gidx -> 'a1 option

type 'a index = ('a * gidx) list IdentMap.t

val idx_empty : 'a1 index

val bucket : 'a1 index -> ident -> ('a1 * gidx) list

val idx_fill : ('a1 -> kername) -> 'a1 index -> gidx -> 'a1 list -> 'a1 index

val idx_of : ('a1 -> kername) -> 'a1 list -> 'a1 index

val bfind : ('a1 -> 'a1 -> bool) -> 'a1 -> ('a1 * gidx) list -> gidx option

val idx_find :
  ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> gidx option

type 'a aset = 'a list IdentMap.t

val aset_empty : 'a1 aset

val aset_mem :
  ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 aset -> bool

val aset_add : ('a1 -> kername) -> 'a1 -> 'a1 aset -> 'a1 aset

val ladd :
  ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 -> ('a1 list * 'a1 aset) ->
  'a1 list * 'a1 aset
