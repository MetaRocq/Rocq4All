open Datatypes
open PosDef

module N =
 struct
  (** val sub : int -> int -> int **)

  let sub = (fun (n : int) (m : int) -> if n <= m then 0 else n - m)

  (** val compare : int -> int -> comparison **)

  let compare = (fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)

  (** val to_nat : int -> int **)

  let to_nat a =
    (fun f0 fp n -> if n=0 then (f0[@inlined]) () else (fp[@inlined]) n)
      (fun _ -> 0)
      (fun p -> Pos.to_nat p)
      a
 end
