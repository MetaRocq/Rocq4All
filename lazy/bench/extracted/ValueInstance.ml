open Ast0
open Datatypes
open IL
open ILLazyMachine
open LazyEngine
open LazyFront
open ListDef
open Nat0
open Universes0
open ValueDepth
open ValueOrigin

type vprog = { vp_P : lazy_prog; vp_decls : Env.global_declarations;
               vp_ctx : Env.context; vp_fuel : int; vp_goal : term }

(** val goal_of : term list -> term **)

let goal_of ts = match ts with
| [] -> Rocq_tSort Sort.type0
| _ :: _ -> Rocq_tApp ((Rocq_tSort Sort.type0), ts)

(** val vcode : lazy_prog -> Env.global_declarations -> term -> il **)

let vcode p d t =
  trans_at (Obj.magic d) p.lp_tb (front_level (Obj.magic d)) lazy_policy 0
    (Obj.magic t)

(** val vlink : int -> lazy_prog -> gtab **)

let vlink n p =
  tlink p.lp_F p.lp_mr p.lp_gcode p.lp_ng n

(** val vthunk : int -> lazy_prog -> il -> tvalue **)

let vthunk n p c =
  Tthunk (((None, c), []),
    ((fun f -> lazy (f ())) (fun _ -> whnf p.lp_F p.lp_mr n (vlink n p) c [])))

(** val vload :
    int -> Env.global_declarations -> Env.context -> term list ->
    (vprog * tvalue list) option **)

let vload n d _UU0393_ ts =
  match reduce_front n (Obj.magic d) _UU0393_ (Obj.magic goal_of ts) with
  | Some p ->
    Some ({ vp_P = p; vp_decls = d; vp_ctx = _UU0393_; vp_fuel = n; vp_goal =
      (goal_of ts) }, (map (fun t -> vthunk n p (vcode p d t)) ts))
  | None -> None

(** val vtbd : vprog -> int -> tables **)

let vtbd p d =
  tb_at p.vp_P.lp_tb p.vp_P.lp_ng (sub d (length p.vp_ctx))

(** val vfresh : vprog -> int -> tvalue **)

let vfresh p d =
  Taccu ((TAid ((+) p.vp_P.lp_ng (sub d (length p.vp_ctx)))), [])

(** val vwhnf' : int -> vprog -> tvalue -> tvalue option **)

let vwhnf' n _ v =
  vwhnf true n v

(** val vdec : vprog -> int -> tvalue -> term option **)

let vdec p d v =
  vdecode (vtbd p) d v
