open Datatypes
open List0

type __ = Obj.t

type ('a, 'p) rocq_All =
| All_nil
| All_cons of 'a * 'a list * 'p * ('a, 'p) rocq_All

type ('a, 'p) rocq_Alli =
| Alli_nil
| Alli_cons of 'a * 'a list * 'p * ('a, 'p) rocq_Alli

type ('a, 'b, 'r) rocq_All2 =
| All2_nil
| All2_cons of 'a * 'b * 'a list * 'b list * 'r * ('a, 'b, 'r) rocq_All2

val forallb2 : ('a1 -> 'a2 -> bool) -> 'a1 list -> 'a2 list -> bool

val rocq_Forall_All : 'a1 list -> ('a1, __) rocq_All

val forallb_All : ('a1 -> bool) -> 'a1 list -> ('a1, __) rocq_All

val rocq_All2_impl :
  'a1 list -> 'a2 list -> ('a1, 'a2, 'a3) rocq_All2 -> ('a1 -> 'a2 -> 'a3 ->
  'a4) -> ('a1, 'a2, 'a4) rocq_All2

val rocq_All_impl :
  'a1 list -> ('a1, 'a2) rocq_All -> ('a1 -> 'a2 -> 'a3) -> ('a1, 'a3)
  rocq_All

val rocq_Alli_impl :
  'a1 list -> int -> ('a1, 'a2) rocq_Alli -> (int -> 'a1 -> 'a2 -> 'a3) ->
  ('a1, 'a3) rocq_Alli

val rocq_All_map :
  ('a1 -> 'a2) -> 'a1 list -> ('a1, 'a3) rocq_All -> ('a2, 'a3) rocq_All

val rocq_All_map_inv :
  ('a1 -> 'a2) -> 'a1 list -> ('a2, 'a3) rocq_All -> ('a1, 'a3) rocq_All

val rocq_Alli_app :
  int -> 'a1 list -> 'a1 list -> ('a1, 'a2) rocq_Alli -> ('a1, 'a2)
  rocq_Alli * ('a1, 'a2) rocq_Alli

val rocq_Alli_nth_error :
  int -> 'a1 list -> int -> 'a1 -> ('a1, 'a2) rocq_Alli -> 'a2

val forall_nth_error_Alli :
  int -> 'a1 list -> (int -> 'a1 -> __ -> 'a2) -> ('a1, 'a2) rocq_Alli

val rocq_Alli_app_inv :
  'a1 list -> 'a1 list -> int -> ('a1, 'a2) rocq_Alli -> ('a1, 'a2) rocq_Alli
  -> ('a1, 'a2) rocq_Alli

val rocq_Alli_rev_nth_error :
  'a1 list -> int -> 'a1 -> ('a1, 'a2) rocq_Alli -> 'a2

type size = int

val rocq_All_prod :
  'a1 list -> ('a1, 'a2) rocq_All -> ('a1, 'a3) rocq_All -> ('a1, 'a2 * 'a3)
  rocq_All

type ('a, 'p) rocq_All_fold =
| All_fold_nil
| All_fold_cons of 'a * 'a list * ('a, 'p) rocq_All_fold * 'p

type ('a, 'p) rocq_All2_fold =
| All2_fold_nil
| All2_fold_cons of 'a * 'a * 'a list * 'a list * ('a, 'p) rocq_All2_fold * 'p

type ('a, 'b, 'p) rocq_All_over = 'p
