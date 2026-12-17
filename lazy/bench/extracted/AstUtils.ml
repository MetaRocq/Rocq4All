open Ast0

(** val decompose_app : term -> term * term list **)

let decompose_app t = match t with
| Rocq_tApp (f, l) -> (f, l)
| _ -> (t, [])
