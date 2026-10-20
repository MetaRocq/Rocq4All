open BasicAst
open Datatypes
open List0
open ListDef
open Nat0

type cinfo = { ci_ind_i : int; ci_npar_i : int; ci_rel_i : relevance;
               ci_inst_i : int; ci_pnames : aname list }

type il =
| Irel of int
| Iatom of int
| Iprod of aname * il * il
| Ilam of aname * il * il
| Ilet of aname * il * il * il
| Iapp of il * il
| Ictor of int
| Icase of cinfo * il list * il * il * ((aname * il option) list * il) list
| Iproj of int * il
| Ifix of (((aname * il) * int) * il) list * int
| Ithunk of il
| Iforce of il

(** val fd_name : (((aname * il) * int) * il) -> aname **)

let fd_name = function
| (p, _) -> let (p0, _) = p in let (na, _) = p0 in na

(** val fd_type : (((aname * il) * int) * il) -> il **)

let fd_type = function
| (p, _) -> let (p0, _) = p in let (_, ty) = p0 in ty

(** val fd_rarg : (((aname * il) * int) * il) -> int **)

let fd_rarg = function
| (p, _) -> let (_, ra) = p in ra

(** val fd_body : (((aname * il) * int) * il) -> il **)

let fd_body = function
| (_, b) -> b

(** val isubst : il list -> int -> il -> il **)

let rec isubst s k = function
| Irel n ->
  if (fun (n : int) (m : int) -> n <= m) k n
  then (match nth_error s (sub n k) with
        | Some u -> u
        | None -> Irel (sub n (length s)))
  else Irel n
| Iprod (na, a, b) ->
  Iprod (na, (isubst s k a), (isubst s (Stdlib.Int.succ k) b))
| Ilam (na, a, b) ->
  Ilam (na, (isubst s k a), (isubst s (Stdlib.Int.succ k) b))
| Ilet (na, d, a, b) ->
  Ilet (na, (isubst s k d), (isubst s k a), (isubst s (Stdlib.Int.succ k) b))
| Iapp (f, a) -> Iapp ((isubst s k f), (isubst s k a))
| Icase (ci, pars, pr, c, brs) ->
  Icase (ci, (map (isubst s k) pars),
    (isubst s ((+) (length ci.ci_pnames) k) pr), (isubst s k c),
    (map (fun br -> ((fst br),
      (isubst s ((+) (length (fst br)) k) (snd br)))) brs))
| Iproj (p, c) -> Iproj (p, (isubst s k c))
| Ifix (mfix, i) ->
  Ifix
    ((map (fun d ->
       let (y, b) = d in
       let (y0, ra) = y in
       let (na, ty) = y0 in
       (((na, (isubst s k ty)), ra), (isubst s ((+) (length mfix) k) b)))
       mfix),
    i)
| Ithunk p -> Ithunk (isubst s k p)
| Iforce p -> Iforce (isubst s k p)
| x -> x

(** val iclosed : int -> il -> bool **)

let rec iclosed k = function
| Irel n -> (fun (n : int) (m : int) -> n < m) n k
| Iprod (_, a, b) -> (&&) (iclosed k a) (iclosed (Stdlib.Int.succ k) b)
| Ilam (_, a, b) -> (&&) (iclosed k a) (iclosed (Stdlib.Int.succ k) b)
| Ilet (_, d, a, b) ->
  (&&) ((&&) (iclosed k d) (iclosed k a)) (iclosed (Stdlib.Int.succ k) b)
| Iapp (f, a) -> (&&) (iclosed k f) (iclosed k a)
| Icase (ci, pars, pr, c, brs) ->
  (&&)
    ((&&)
      ((&&) (forallb (iclosed k) pars)
        (iclosed ((+) (length ci.ci_pnames) k) pr))
      (iclosed k c))
    (forallb (fun br ->
      (&&)
        (let rec ctxc = function
         | [] -> true
         | p :: ctx' ->
           let (_, o) = p in
           (match o with
            | Some b ->
              (&&) (ctxc ctx') (iclosed ((+) (length ctx') (length pars)) b)
            | None -> ctxc ctx')
         in ctxc (fst br))
        (iclosed ((+) (length (fst br)) k) (snd br)))
      brs)
| Iproj (_, c) -> iclosed k c
| Ifix (mfix, _) ->
  forallb (fun d ->
    let (y, b) = d in
    let (y0, _) = y in
    let (_, ty) = y0 in (&&) (iclosed k ty) (iclosed ((+) (length mfix) k) b))
    mfix
| Ithunk p -> iclosed k p
| Iforce p -> iclosed k p
| _ -> true

(** val strip : il -> il **)

let rec strip = function
| Iprod (na, a, b) -> Iprod (na, (strip a), (strip b))
| Ilam (na, a, b) -> Ilam (na, (strip a), (strip b))
| Ilet (na, d, a, b) -> Ilet (na, (strip d), (strip a), (strip b))
| Iapp (f, a) -> Iapp ((strip f), (strip a))
| Icase (ci, pars, pr, c, brs) ->
  Icase (ci, (map strip pars), (strip pr), (strip c),
    (map (fun br ->
      ((map (fun d -> ((fst d), (option_map strip (snd d)))) (fst br)),
      (strip (snd br)))) brs))
| Iproj (p, c) -> Iproj (p, (strip c))
| Ifix (mfix, i) ->
  Ifix
    ((map (fun d ->
       let (y, b) = d in
       let (y0, ra) = y in
       let (na, ty) = y0 in (((na, (strip ty)), ra), (strip b))) mfix),
    i)
| Ithunk p -> strip p
| Iforce p -> strip p
| x -> x

(** val mkIApps : il -> il list -> il **)

let rec mkIApps f = function
| [] -> f
| a :: args' -> mkIApps (Iapp (f, a)) args'

(** val spine_acc : il -> il list -> il * il list **)

let rec spine_acc t acc =
  match t with
  | Iapp (f, a) -> spine_acc f (a :: acc)
  | _ -> (t, acc)

(** val spine : il -> il * il list **)

let spine t =
  spine_acc t []

(** val fvs : int -> il -> int list **)

let rec fvs k = function
| Irel n ->
  if (fun (n : int) (m : int) -> n < m) n k then [] else (sub n k) :: []
| Iprod (_, a, b) -> app (fvs k a) (fvs (Stdlib.Int.succ k) b)
| Ilam (_, a, b) -> app (fvs k a) (fvs (Stdlib.Int.succ k) b)
| Ilet (_, d, a, b) ->
  app (fvs k d) (app (fvs k a) (fvs (Stdlib.Int.succ k) b))
| Iapp (f, a) -> app (fvs k f) (fvs k a)
| Icase (ci, pars, pr, c, brs) ->
  app (flat_map (fvs k) pars)
    (app (fvs ((+) (length ci.ci_pnames) k) pr)
      (app (fvs k c)
        (flat_map (fun br -> fvs ((+) (length (fst br)) k) (snd br)) brs)))
| Iproj (_, c) -> fvs k c
| Ifix (mfix, _) ->
  flat_map (fun d ->
    app (fvs k (fd_type d)) (fvs ((+) (length mfix) k) (fd_body d))) mfix
| Ithunk p -> fvs k p
| Iforce p -> fvs k p
| _ -> []

(** val atoms_of : il -> int list **)

let rec atoms_of = function
| Iatom g -> g :: []
| Iprod (_, a, b) -> app (atoms_of a) (atoms_of b)
| Ilam (_, a, b) -> app (atoms_of a) (atoms_of b)
| Ilet (_, d, a, b) -> app (atoms_of d) (app (atoms_of a) (atoms_of b))
| Iapp (f, a) -> app (atoms_of f) (atoms_of a)
| Icase (_, pars, pr, c, brs) ->
  app (flat_map atoms_of pars)
    (app (atoms_of pr)
      (app (atoms_of c)
        (flat_map (fun br ->
          app
            (flat_map (fun d ->
              match snd d with
              | Some b -> atoms_of b
              | None -> []) (fst br))
            (atoms_of (snd br)))
          brs)))
| Iproj (_, c) -> atoms_of c
| Ifix (mfix, _) ->
  flat_map (fun d -> app (atoms_of (fd_type d)) (atoms_of (fd_body d))) mfix
| Ithunk p -> atoms_of p
| Iforce p -> atoms_of p
| _ -> []

(** val itele_ok : int -> il -> bool **)

let rec itele_ok k = function
| Iprod (_, _, b) ->
  ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
     (fun _ -> true)
     (fun k0 -> itele_ok k0 b)
     k)
| Ilet (_, _, _, b) -> itele_ok k b
| Ithunk p -> itele_ok k p
| Iforce p -> itele_ok k p
| _ -> false

(** val fd_tele_ok : (((aname * il) * int) * il) -> bool **)

let fd_tele_ok d =
  itele_ok (fd_rarg d) (fd_type d)

(** val fix_hdr_ok : (((aname * il) * int) * il) list -> int -> bool **)

let fix_hdr_ok mfix i =
  (&&) ((fun (n : int) (m : int) -> n < m) i (length mfix))
    (forallb fd_tele_ok mfix)

(** val ifix_ok : il -> bool **)

let rec ifix_ok = function
| Iprod (_, a, b) -> (&&) (ifix_ok a) (ifix_ok b)
| Ilam (_, a, b) -> (&&) (ifix_ok a) (ifix_ok b)
| Ilet (_, d, a, b) -> (&&) ((&&) (ifix_ok d) (ifix_ok a)) (ifix_ok b)
| Iapp (f, a) -> (&&) (ifix_ok f) (ifix_ok a)
| Icase (_, pars, pr, c, brs) ->
  (&&) ((&&) ((&&) (forallb ifix_ok pars) (ifix_ok pr)) (ifix_ok c))
    (forallb (fun br ->
      (&&)
        (forallb (fun d ->
          match snd d with
          | Some b -> ifix_ok b
          | None -> true) (fst br))
        (ifix_ok (snd br)))
      brs)
| Iproj (_, c) -> ifix_ok c
| Ifix (mfix, i) ->
  (&&) (fix_hdr_ok mfix i)
    (forallb (fun d -> (&&) (ifix_ok (fd_type d)) (ifix_ok (fd_body d))) mfix)
| Ithunk p -> ifix_ok p
| Iforce p -> ifix_ok p
| _ -> true

(** val iscoped : int -> int -> il -> bool **)

let iscoped ng n t =
  (&&) ((&&) (iclosed n t) (ifix_ok t))
    (forallb (fun g -> (fun (n : int) (m : int) -> n < m) g ng) (atoms_of t))
