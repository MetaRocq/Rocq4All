
type int = Stdlib.Int.t

(** val rocq_lsr : int -> int -> int **)

let rocq_lsr = (fun (x : int) (y : int) -> x lsr y)

(** val rocq_land : int -> int -> int **)

let rocq_land = (fun (x : int) (y : int) -> x land y)

(** val eqb : int -> int -> bool **)

let eqb = (fun (x : int) (y : int) -> x = y)
