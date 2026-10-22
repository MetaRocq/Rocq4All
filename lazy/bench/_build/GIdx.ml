open BinNat
open BinPos

type gidx = int

(** val gidx_first : gidx **)

let gidx_first =
  1

(** val gidx_succ : gidx -> gidx **)

let gidx_succ =
  Pos.succ

(** val gidx_eqb : gidx -> gidx -> bool **)

let gidx_eqb =
  (fun (p : int) (q : int) -> p = q)

(** val gidx_ltb : gidx -> gidx -> bool **)

let gidx_ltb =
  Pos.ltb

(** val gidx_leb : gidx -> gidx -> bool **)

let gidx_leb =
  Pos.leb

(** val gidx_of_nat : int -> gidx **)

let gidx_of_nat =
  Stdlib.Int.succ

(** val gidx_seq_from : gidx -> int -> gidx list **)

let rec gidx_seq_from g n =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> [])
    (fun n0 -> g :: (gidx_seq_from (gidx_succ g) n0))
    n

(** val gidx_seq : int -> gidx list **)

let gidx_seq n =
  gidx_seq_from gidx_first n

(** val gidx_add_nat : gidx -> int -> gidx **)

let rec gidx_add_nat g k =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> g)
    (fun k0 -> gidx_add_nat (gidx_succ g) k0)
    k

(** val gidx_diff : gidx -> gidx -> int **)

let gidx_diff g h =
  N.to_nat (N.sub g h)
