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

(** val vlink : flags -> int -> lazy_prog -> gtab **)

let vlink f n p =
  tlink f p.lp_mr p.lp_gcode p.lp_ng n

(** val vsusp0 : flags -> mreadings -> int -> gtab -> il -> tvalue **)

let vsusp0 f mr n g c =
  Tthunk (((None, c), []),
    ((fun f -> lazy (f ())) (fun _ -> whnf f mr n g c [])))

type vprog = { vp_P : lazy_prog; vp_decls : Env.global_declarations;
               vp_ctx : Env.context; vp_fuel : int; vp_goal : term;
               vp_delta : bool; vp_Gon : gtab; vp_G : gtab; vp_dc : dcache }

(** val vF : vprog -> flags **)

let vF p =
  if p.vp_delta then p.vp_P.lp_F else nodelta p.vp_P.lp_F

(** val goal_of : term list -> term **)

let goal_of ts = match ts with
| [] -> Rocq_tSort Sort.type0
| _ :: _ -> Rocq_tApp ((Rocq_tSort Sort.type0), ts)

(** val vsthunk : vprog -> il -> tvalue **)

let vsthunk p c =
  Tthunk (((None, c), []),
    ((fun f -> lazy (f ())) (fun _ ->
      whnf (vF p) p.vp_P.lp_mr p.vp_fuel p.vp_G c [])))

(** val il_spine : il -> il list -> il list **)

let rec il_spine c acc =
  match c with
  | Iapp (f, a) -> il_spine f (a :: acc)
  | _ -> acc

(** val undelay : bool -> il -> il **)

let undelay b c =
  if b then (match c with
             | Ithunk p -> p
             | _ -> c) else c

(** val goal_codes : term list -> il -> il list **)

let goal_codes ts code =
  map (fun tc -> undelay (lazy_policy (fst (Obj.magic tc))) (snd tc))
    (combine ts (il_spine code []))

(** val vload :
    bool -> int -> Env.global_declarations -> Env.context -> term list ->
    (vprog * tvalue list) option **)

let vload delta n d _UU0393_ ts =
  match reduce_front n (Obj.magic d) _UU0393_ (Obj.magic goal_of ts) with
  | Some p0 ->
    let p = { vp_P = p0; vp_decls = d; vp_ctx = _UU0393_; vp_fuel = n;
      vp_goal = (goal_of ts); vp_delta = delta; vp_Gon =
      (vlink p0.lp_F n p0); vp_G =
      (vlink (if delta then p0.lp_F else nodelta p0.lp_F) n p0); vp_dc =
      (dc_build (Obj.magic d) p0
        (vsusp0 (if delta then p0.lp_F else nodelta p0.lp_F) p0.lp_mr n
          (vlink (if delta then p0.lp_F else nodelta p0.lp_F) n p0))) }
    in
    Some (p, (map (vsthunk p) (goal_codes ts p0.lp_code)))
  | None -> None

(** val vtbd : vprog -> int -> tables **)

let vtbd p d =
  tb_at p.vp_P.lp_tb p.vp_P.lp_ngi (sub d (length p.vp_ctx))

(** val vfresh : vprog -> int -> tvalue **)

let vfresh p d =
  Taccu ((TAid (gidx_add_nat p.vp_P.lp_ngi (sub d (length p.vp_ctx)))), [])

(** val vwhnf' : int -> vprog -> tvalue -> tvalue option **)

let vwhnf' n _ v =
  vwhnf true n v

(** val vdec : vprog -> int -> tvalue -> term option **)

let vdec p d v =
  vdecode (vtbd p) d v
