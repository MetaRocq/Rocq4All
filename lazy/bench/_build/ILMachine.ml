open BasicAst
open Datatypes
open IL
open ILRed
open List0

type mreadings = { mr_rd : readings; mr_npars : (int -> int);
                   mr_arity : (int -> int) }

(** val is_lam : il -> bool **)

let is_lam = function
| Ilam (_, _, _) -> true
| _ -> false

(** val inth : int -> 'a1 list -> 'a1 option **)

let rec inth n l =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> match l with
              | [] -> None
              | x :: _ -> Some x)
    (fun n' -> match l with
               | [] -> None
               | _ :: tl -> inth n' tl)
    n

(** val has_let : (aname * il option) list -> bool **)

let has_let ctx =
  existsb (fun d -> match snd d with
                    | Some _ -> true
                    | None -> false) ctx
