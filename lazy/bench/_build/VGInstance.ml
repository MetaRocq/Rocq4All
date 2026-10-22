open Ast0
open Datatypes
open IL
open ILLazyMachine
open ILRed
open LazyEngine
open LazyFront
open ListDef
open Nat0
open Universes0
open ValueDepth
open ValueOrigin

type vprog = { vp_P : lazy_prog; vp_decls : Env.global_declarations;
               vp_ctx : Env.context; vp_fuel : int; vp_goal : term;
               vp_delta : bool }

(** val vF : vprog -> flags **)

let vF p =
  if p.vp_delta then p.vp_P.lp_F else nodelta p.vp_P.lp_F

(** val goal_of : term list -> term **)

let goal_of ts = match ts with
| [] -> Rocq_tSort Sort.type0
| _ :: _ -> Rocq_tApp ((Rocq_tSort Sort.type0), ts)

(** val vcode : lazy_prog -> Env.global_declarations -> term -> il **)

let vcode p d t =
  trans_at (Obj.magic d) p.lp_tb (front_level (Obj.magic d)) lazy_policy 0
    (Obj.magic t)

(** val vlink : flags -> int -> lazy_prog -> gtab **)

let vlink f n p =
  tlink f p.lp_mr p.lp_gcode p.lp_ng n

(** val vthunk : flags -> int -> lazy_prog -> il -> tvalue **)

let vthunk f n p c =
  Tthunk (((None, c), []),
    ((fun f -> lazy (f ())) (fun _ -> whnf f p.lp_mr n (vlink f n p) c [])))

(** val vload :
    bool -> int -> Env.global_declarations -> Env.context -> term list ->
    (vprog * tvalue list) option **)

let vload delta n d _UU0393_ ts =
  match reduce_front n (Obj.magic d) _UU0393_ (Obj.magic goal_of ts) with
  | Some p0 ->
    let p = { vp_P = p0; vp_decls = d; vp_ctx = _UU0393_; vp_fuel = n;
      vp_goal = (goal_of ts); vp_delta = delta }
    in
    Some (p, (map (fun t -> vthunk (vF p) n p0 (vcode p0 d t)) ts))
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
