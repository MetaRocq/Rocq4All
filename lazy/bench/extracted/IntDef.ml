open Datatypes
open PosDef

module Z =
 struct
  (** val double : int -> int **)

  let double x =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> 0)
      (fun p -> ((fun p->2*p) p))
      (fun p -> (~-) ((fun p->2*p) p))
      x

  (** val succ_double : int -> int **)

  let succ_double x =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> 1)
      (fun p -> ((fun p->1+2*p) p))
      (fun p -> (~-) (Pos.pred_double p))
      x

  (** val pred_double : int -> int **)

  let pred_double x =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> (~-) 1)
      (fun p -> (Pos.pred_double p))
      (fun p -> (~-) ((fun p->1+2*p) p))
      x

  (** val pos_sub : int -> int -> int **)

  let rec pos_sub x y =
    (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
        (fun q -> double (pos_sub p q))
        (fun q -> succ_double (pos_sub p q))
        (fun _ -> ((fun p->2*p) p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
        (fun q -> pred_double (pos_sub p q))
        (fun q -> double (pos_sub p q))
        (fun _ -> (Pos.pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
        (fun q -> (~-) ((fun p->2*p) q))
        (fun q -> (~-) (Pos.pred_double q))
        (fun _ -> 0)
        y)
      x

  (** val add : int -> int -> int **)

  let add x y =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> y)
      (fun x' ->
      (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
        (fun _ -> x)
        (fun y' -> ((+) x' y'))
        (fun y' -> pos_sub x' y')
        y)
      (fun x' ->
      (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
        (fun _ -> x)
        (fun y' -> pos_sub y' x')
        (fun y' -> (~-) ((+) x' y'))
        y)
      x

  (** val opp : int -> int **)

  let opp x =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> 0)
      (fun x0 -> (~-) x0)
      (fun x0 -> x0)
      x

  (** val sub : int -> int -> int **)

  let sub m n =
    add m (opp n)

  (** val compare : int -> int -> comparison **)

  let compare x y =
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ ->
      (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
        (fun _ -> Eq)
        (fun _ -> Lt)
        (fun _ -> Gt)
        y)
      (fun x' ->
      (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
        (fun _ -> Gt)
        (fun y' -> Pos.compare x' y')
        (fun _ -> Gt)
        y)
      (fun x' ->
      (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
        (fun _ -> Lt)
        (fun _ -> Lt)
        (fun y' -> rocq_CompOpp (Pos.compare x' y'))
        y)
      x

  (** val max : int -> int -> int **)

  let max n m =
    match compare n m with
    | Lt -> m
    | _ -> n
 end
