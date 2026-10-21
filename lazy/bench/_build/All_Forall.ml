open Datatypes
open List0

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type ('a, 'p) rocq_All =
| All_nil
| All_cons of 'a * 'a list * 'p * ('a, 'p) rocq_All

type ('a, 'p) rocq_Alli =
| Alli_nil
| Alli_cons of 'a * 'a list * 'p * ('a, 'p) rocq_Alli

type ('a, 'b, 'r) rocq_All2 =
| All2_nil
| All2_cons of 'a * 'b * 'a list * 'b list * 'r * ('a, 'b, 'r) rocq_All2

(** val forallb2 : ('a1 -> 'a2 -> bool) -> 'a1 list -> 'a2 list -> bool **)

let rec forallb2 f l l' =
  match l with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | hd :: tl ->
    (match l' with
     | [] -> false
     | hd' :: tl' -> (&&) (f hd hd') (forallb2 f tl tl'))

(** val rocq_Forall_All : 'a1 list -> ('a1, __) rocq_All **)

let rec rocq_Forall_All = function
| [] -> All_nil
| a :: l0 -> All_cons (a, l0, __, (rocq_Forall_All l0))

(** val forallb_All : ('a1 -> bool) -> 'a1 list -> ('a1, __) rocq_All **)

let forallb_All _ =
  rocq_Forall_All

(** val rocq_All2_impl :
    'a1 list -> 'a2 list -> ('a1, 'a2, 'a3) rocq_All2 -> ('a1 -> 'a2 -> 'a3
    -> 'a4) -> ('a1, 'a2, 'a4) rocq_All2 **)

let rec rocq_All2_impl _ _ a x =
  match a with
  | All2_nil -> All2_nil
  | All2_cons (x0, y, l1, l', r, a0) ->
    All2_cons (x0, y, l1, l', (x x0 y r), (rocq_All2_impl l1 l' a0 x))

(** val rocq_All_impl :
    'a1 list -> ('a1, 'a2) rocq_All -> ('a1 -> 'a2 -> 'a3) -> ('a1, 'a3)
    rocq_All **)

let rec rocq_All_impl _ a x =
  match a with
  | All_nil -> All_nil
  | All_cons (x0, l0, p, a0) ->
    All_cons (x0, l0, (x x0 p), (rocq_All_impl l0 a0 x))

(** val rocq_Alli_impl :
    'a1 list -> int -> ('a1, 'a2) rocq_Alli -> (int -> 'a1 -> 'a2 -> 'a3) ->
    ('a1, 'a3) rocq_Alli **)

let rec rocq_Alli_impl _ n x x0 =
  match x with
  | Alli_nil -> Alli_nil
  | Alli_cons (hd, tl, p, a0) ->
    Alli_cons (hd, tl, (x0 n hd p),
      (rocq_Alli_impl tl (Stdlib.Int.succ n) a0 x0))

(** val rocq_All_map :
    ('a1 -> 'a2) -> 'a1 list -> ('a1, 'a3) rocq_All -> ('a2, 'a3) rocq_All **)

let rec rocq_All_map f _ = function
| All_nil -> All_nil
| All_cons (x0, l0, p, a0) ->
  All_cons ((f x0),
    (let rec map = function
     | [] -> []
     | a :: l1 -> (f a) :: (map l1)
     in map l0),
    p, (rocq_All_map f l0 a0))

(** val rocq_All_map_inv :
    ('a1 -> 'a2) -> 'a1 list -> ('a2, 'a3) rocq_All -> ('a1, 'a3) rocq_All **)

let rec rocq_All_map_inv f l hf =
  match l with
  | [] ->
    (match hf with
     | All_nil -> All_nil
     | All_cons (_, _, _, _) -> assert false (* absurd case *))
  | a :: l0 ->
    (match hf with
     | All_nil -> assert false (* absurd case *)
     | All_cons (_, _, x, x0) ->
       All_cons (a, l0, x, (rocq_All_map_inv f l0 x0)))

(** val rocq_Alli_app :
    int -> 'a1 list -> 'a1 list -> ('a1, 'a2) rocq_Alli -> ('a1, 'a2)
    rocq_Alli * ('a1, 'a2) rocq_Alli **)

let rec rocq_Alli_app n l l' =
  match l with
  | [] -> (fun h -> (Alli_nil, h))
  | a :: l0 ->
    let iHl = fun x x0 -> rocq_Alli_app x l0 x0 in
    (fun h ->
    match h with
    | Alli_nil -> assert false (* absurd case *)
    | Alli_cons (_, _, x, x0) ->
      ((Alli_cons (a, l0, x,
        (let n0 = Stdlib.Int.succ n in let (x1, _) = iHl n0 l' x0 in x1))),
        (let n0 = Stdlib.Int.succ n in let (_, x1) = iHl n0 l' x0 in x1)))

(** val rocq_Alli_nth_error :
    int -> 'a1 list -> int -> 'a1 -> ('a1, 'a2) rocq_Alli -> 'a2 **)

let rec rocq_Alli_nth_error k _ i x = function
| Alli_nil ->
  ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
     (fun _ -> assert false (* absurd case *))
     (fun _ -> assert false (* absurd case *))
     i)
| Alli_cons (_, tl, p, a0) ->
  ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
     (fun _ -> p)
     (fun n -> rocq_Alli_nth_error (Stdlib.Int.succ k) tl n x a0)
     i)

(** val forall_nth_error_Alli :
    int -> 'a1 list -> (int -> 'a1 -> __ -> 'a2) -> ('a1, 'a2) rocq_Alli **)

let rec forall_nth_error_Alli k l h =
  match l with
  | [] -> Alli_nil
  | a :: l0 ->
    Alli_cons (a, l0, (h 0 a __),
      (forall_nth_error_Alli (Stdlib.Int.succ k) l0 (fun i x _ ->
        h (Stdlib.Int.succ i) x __)))

(** val rocq_Alli_app_inv :
    'a1 list -> 'a1 list -> int -> ('a1, 'a2) rocq_Alli -> ('a1, 'a2)
    rocq_Alli -> ('a1, 'a2) rocq_Alli **)

let rec rocq_Alli_app_inv _ l' n x x0 =
  match x with
  | Alli_nil -> x0
  | Alli_cons (hd, tl, p, a0) ->
    let iHX = rocq_Alli_app_inv tl l' (Stdlib.Int.succ n) a0 x0 in
    Alli_cons (hd, (app tl l'), p, iHX)

(** val rocq_Alli_rev_nth_error :
    'a1 list -> int -> 'a1 -> ('a1, 'a2) rocq_Alli -> 'a2 **)

let rocq_Alli_rev_nth_error l n x x0 =
  let rec f l0 n0 x1 x2 =
    match l0 with
    | [] -> (fun _ -> assert false (* absurd case *))
    | a :: l1 ->
      let _UU2017__UU2017_top_assumption_UU2017_ =
        rocq_Alli_app 0 (rev l1) (a :: []) x2
      in
      let _UU2017_evar_0_UU2017_ = fun alll alla ->
        match alla with
        | Alli_nil -> assert false (* absurd case *)
        | Alli_cons (_, _, x3, _) ->
          ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
             (fun _ -> x3)
             (fun n1 -> f l1 n1 x1 alll __)
             n0)
      in
      (fun _ ->
      let (a0, b) = _UU2017__UU2017_top_assumption_UU2017_ in
      _UU2017_evar_0_UU2017_ a0 b)
  in f l n x x0 __

type size = int

(** val rocq_All_prod :
    'a1 list -> ('a1, 'a2) rocq_All -> ('a1, 'a3) rocq_All -> ('a1,
    'a2 * 'a3) rocq_All **)

let rec rocq_All_prod _ a h2 =
  match a with
  | All_nil -> All_nil
  | All_cons (x, l0, p, a0) ->
    (match h2 with
     | All_nil -> assert false (* absurd case *)
     | All_cons (_, _, x0, x1) ->
       let iHh1 = rocq_All_prod l0 a0 x1 in All_cons (x, l0, (p, x0), iHh1))

type ('a, 'p) rocq_All_fold =
| All_fold_nil
| All_fold_cons of 'a * 'a list * ('a, 'p) rocq_All_fold * 'p

type ('a, 'p) rocq_All2_fold =
| All2_fold_nil
| All2_fold_cons of 'a * 'a * 'a list * 'a list * ('a, 'p) rocq_All2_fold * 'p

type ('a, 'b, 'p) rocq_All_over = 'p
