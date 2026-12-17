open BasicAst
open Datatypes
open GIdx
open IL
open ILMachine
open ILRed
open List0
open ListDef
open Nat0

type tvalue =
| Tclos of il * tvalue list
| Tpap of tvalue * tvalue list * bool
| Tfix of (((aname * il) * int) * il) list * tvalue list * int
| Tthunk of ((gidx option * il) * tvalue list) * tvalue Thunk.Thunk.thunk
| Tblock of gidx * int * il * tvalue list * tvalue list
| Tprod of aname * tvalue * tvalue
| Taccu of tatom * tvalue list
| Tbot
and tatom =
| TAid of gidx
| TActor of gidx
| TAclos of tvalue
| TAlet of aname * il * il * il * tvalue list
| TAfix of tvalue * tvalue
| TAproj of gidx * tvalue
| TAswitch of cinfo * il list * il * tvalue
   * ((aname * il option) list * il) list * tvalue list
| TAapp of tvalue

val force_val : tvalue -> tvalue

val tis_ctor : tvalue -> bool

val tctor_r : tvalue -> gidx

val len_is : 'a1 list -> int -> bool

val len_sum_is : 'a1 list -> int -> int -> bool

val sum_len_is : int -> 'a1 list -> int -> int -> bool

val ctor_n_is : tvalue -> int -> int -> bool

val tfix_env_from :
  (((aname * il) * int) * il) list -> tvalue list -> int -> tvalue list

val tnest_arity : il -> int

val tnest_body : il -> il

val app_head : il -> il

val tblock_pars : int -> il -> il list

val spine_len_is : il -> int -> int -> bool

val treplace : int -> 'a1 -> 'a1 list -> 'a1 list

type 'a ptrie =
| PLeaf
| PNode of 'a ptrie * 'a option * 'a ptrie

val pt_get : 'a1 ptrie -> int -> 'a1 option

val pt_set : 'a1 ptrie -> int -> 'a1 -> 'a1 ptrie

type gtab = tvalue ptrie

val gget : gtab -> gidx -> tvalue option

val gset : gtab -> gidx -> tvalue -> gtab

val is_bot : tvalue -> bool

val ctor_head : il -> gidx option

val botthunk : il -> tvalue list -> tvalue

val botthunks : il list -> tvalue list -> tvalue list

val bind_ctx_bot :
  tvalue list -> (aname * il option) list -> tvalue list -> tvalue list

val tpars_closed : il -> int -> bool

val tblock_env : il -> int -> tvalue list -> tvalue list

val trd : mreadings -> readings

val iota_br :
  flags -> mreadings -> cinfo -> ((aname * il option) list * il) list ->
  tvalue -> ((aname * il option) list * il) option

val proj_fires : flags -> mreadings -> gidx -> tvalue -> bool

val eval :
  flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue list ->
  tvalue

val mkthunk : flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue

val mkthunks :
  flags -> mreadings -> int -> gtab -> il list -> tvalue list -> tvalue list

val apply :
  flags -> mreadings -> int -> gtab -> tvalue -> tvalue list -> tvalue

val whnf : flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue

val tlink_slot :
  flags -> mreadings -> (gidx -> il) -> int -> gtab -> gidx -> tvalue

val tlink : flags -> mreadings -> (gidx -> il) -> int -> int -> gtab
