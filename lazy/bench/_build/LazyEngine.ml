open All_Forall
open Ast0
open BasicAst
open Classes0
open ILLazyMachine
open Kernames
open LazyFront
open LazyReadback
open MROption
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module E = Env

(** val reduce_front :
    int -> E.global_declarations -> E.context -> T.term -> lazy_prog option **)

let reduce_front n _UU03a3_ _UU0393_ raw =
  lazy_front (front_bound n) (Obj.magic _UU03a3_) _UU0393_ (Obj.magic raw)

(** val reduce_run : int -> lazy_prog -> tvalue **)

let reduce_run n p =
  let f = p.lp_F in
  let g = tlink f p.lp_mr p.lp_gcode p.lp_ng n in
  whnf f p.lp_mr n g p.lp_code []

(** val reduce_readback : lazy_prog -> tvalue -> T.term option **)

let reduce_readback p v =
  if is_bot v
  then None
  else (match trbw v with
        | Some u -> Some (Obj.magic il_to_tterm p.lp_tb 0 u)
        | None -> None)

(** val reduce :
    int -> E.global_declarations -> E.context -> T.term -> T.term option **)

let reduce n _UU03a3_ _UU0393_ raw =
  match reduce_front n _UU03a3_ _UU0393_ raw with
  | Some p -> reduce_readback p (reduce_run n p)
  | None -> None
