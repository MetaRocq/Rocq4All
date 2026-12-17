open Datatypes
open Kernames

(** val kernel_oracle : (kername, int) sum -> (kername, int) sum -> bool **)

let kernel_oracle k1 k2 =
  match k1 with
  | Rocq_inl _ -> false
  | Rocq_inr _ -> (match k2 with
                   | Rocq_inl _ -> true
                   | Rocq_inr _ -> false)
