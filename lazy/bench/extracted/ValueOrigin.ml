open Ast0
open ILLazyMachine
open ILRed
open LazyFront
open LazyReadback

(** val nodelta : flags -> flags **)

let nodelta f =
  { f_beta = f.f_beta; f_zeta = f.f_zeta; f_iota = f.f_iota; f_fix = f.f_fix;
    f_delta = (fun _ -> false); f_proj = f.f_proj }

(** val vdecode : (int -> tables) -> int -> tvalue -> term option **)

let vdecode tbd d v =
  match trbw v with
  | Some x -> Some (Obj.magic il_to_tterm (tbd d) 0 x)
  | None -> None

(** val vwhnf : bool -> int -> tvalue -> tvalue option **)

let vwhnf _ _ v =
  let w = force_val v in if is_bot w then None else Some w
