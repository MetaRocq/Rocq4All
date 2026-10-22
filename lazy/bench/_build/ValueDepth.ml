open LazyFront
open Nat0

(** val tb_at : tables -> int -> int -> tables **)

let tb_at t ng k =
  { tb_atom = (fun a ->
    match a with
    | AHyp j ->
      if (fun (n : int) (m : int) -> n < m) j k
      then (+) ng (sub (sub k (Stdlib.Int.succ 0)) j)
      else t.tb_atom (AHyp (sub j k))
    | _ -> t.tb_atom a); tb_ctor = t.tb_ctor; tb_ind = t.tb_ind; tb_inst =
    t.tb_inst; tb_proj = t.tb_proj; tb_atom_of = (fun g ->
    if (fun (n : int) (m : int) -> n < m) g ng
    then (match t.tb_atom_of g with
          | AHyp j -> AHyp ((+) j k)
          | x -> x)
    else AHyp (sub (sub k (Stdlib.Int.succ 0)) (sub g ng))); tb_ctor_of =
    t.tb_ctor_of; tb_ind_of = t.tb_ind_of; tb_inst_of = t.tb_inst_of;
    tb_proj_of = t.tb_proj_of }
