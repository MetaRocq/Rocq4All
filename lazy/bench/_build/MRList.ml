
(** val mapi_rec : (int -> 'a1 -> 'a2) -> 'a1 list -> int -> 'a2 list **)

let rec mapi_rec f l n =
  match l with
  | [] -> []
  | hd :: tl -> (f n hd) :: (mapi_rec f tl (Stdlib.Int.succ n))

(** val mapi : (int -> 'a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let mapi f l =
  mapi_rec f l 0
