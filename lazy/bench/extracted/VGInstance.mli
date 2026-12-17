open Ast0
open Datatypes
open GIdx
open IL
open ILLazyMachine
open ILMachine
open ILRed
open LazyEngine
open LazyFront
open List0
open ListDef
open Nat0
open Universes0
open ValueDeclCache
open ValueDepth
open ValueOrigin

val vlink : flags -> int -> lazy_prog -> gtab

val vsusp0 : flags -> mreadings -> int -> gtab -> il -> tvalue

type vprog = { vp_P : lazy_prog; vp_decls : Env.global_declarations;
               vp_ctx : Env.context; vp_fuel : int; vp_goal : term;
               vp_delta : bool; vp_Gon : gtab; vp_G : gtab; vp_dc : dcache }

val vF : vprog -> flags

val goal_of : term list -> term

val vsthunk : vprog -> il -> tvalue

val il_spine : il -> il list -> il list

val undelay : bool -> il -> il

val goal_codes : term list -> il -> il list

val vload :
  bool -> int -> Env.global_declarations -> Env.context -> term list ->
  (vprog * tvalue list) option

val vtbd : vprog -> int -> tables

val vfresh : vprog -> int -> tvalue

val vwhnf' : int -> vprog -> tvalue -> tvalue option

val vdec : vprog -> int -> tvalue -> term option
