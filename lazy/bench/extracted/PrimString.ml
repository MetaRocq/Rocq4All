open Datatypes

type string = Stdlib.String.t

(** val compare : string -> string -> comparison **)

let compare = (fun _ _ -> failwith "PrimString.compare")
