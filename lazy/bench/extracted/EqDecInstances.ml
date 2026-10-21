open Classes0

(** val bool_eqdec : bool -> bool -> bool dec_eq **)

let bool_eqdec x y =
  if x then if y then true else false else if y then false else true

(** val bool_EqDec : bool rocq_EqDec **)

let bool_EqDec =
  bool_eqdec

(** val nat_eqdec : int -> int -> int dec_eq **)

let rec nat_eqdec n y =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ ->
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> true)
      (fun _ -> false)
      y)
    (fun n0 ->
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> false)
      (fun n1 -> nat_eqdec n0 n1)
      y)
    n

(** val nat_EqDec : int rocq_EqDec **)

let nat_EqDec =
  nat_eqdec

(** val prod_eqdec :
    'a1 rocq_EqDec -> 'a2 rocq_EqDec -> ('a1 * 'a2) rocq_EqDec **)

let prod_eqdec h h0 x y =
  let (a, b) = x in
  let (a0, b0) = y in
  if eq_dec_point a (rocq_EqDec_EqDecPoint h a) a0
  then eq_dec_point b (rocq_EqDec_EqDecPoint h0 b) b0
  else false

(** val list_eqdec : 'a1 rocq_EqDec -> 'a1 list rocq_EqDec **)

let rec list_eqdec h x y =
  match x with
  | [] -> (match y with
           | [] -> true
           | _ :: _ -> false)
  | a :: l0 ->
    (match y with
     | [] -> false
     | a0 :: l ->
       if eq_dec_point a (rocq_EqDec_EqDecPoint h a) a0
       then list_eqdec h l0 l
       else false)
