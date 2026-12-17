open Classes0

(** val positive_eqdec : int -> int -> int dec_eq **)

let rec positive_eqdec p y =
  (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
    (fun p0 ->
    (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
      (fun p1 -> positive_eqdec p0 p1)
      (fun _ -> false)
      (fun _ -> false)
      y)
    (fun p0 ->
    (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
      (fun _ -> false)
      (fun p1 -> positive_eqdec p0 p1)
      (fun _ -> false)
      y)
    (fun _ ->
    (fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
      (fun _ -> false)
      (fun _ -> false)
      (fun _ -> true)
      y)
    p

(** val positive_EqDec : int rocq_EqDec **)

let positive_EqDec =
  positive_eqdec

(** val rocq_Z_eqdec : int -> int -> int dec_eq **)

let rocq_Z_eqdec x y =
  (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
    (fun _ ->
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> true)
      (fun _ -> false)
      (fun _ -> false)
      y)
    (fun p ->
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> false)
      (fun p0 ->
      eq_dec_point p (rocq_EqDec_EqDecPoint positive_EqDec p) p0)
      (fun _ -> false)
      y)
    (fun p ->
    (fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))
      (fun _ -> false)
      (fun _ -> false)
      (fun p0 -> eq_dec_point p (rocq_EqDec_EqDecPoint positive_EqDec p) p0)
      y)
    x

(** val rocq_Z_EqDec : int rocq_EqDec **)

let rocq_Z_EqDec =
  rocq_Z_eqdec

(** val inspect : 'a1 -> 'a1 **)

let inspect x =
  x
