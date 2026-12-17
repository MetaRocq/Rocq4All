open BasicAst
open GIdx
open IL
open List0

type readings = { cr_ind : (gidx -> gidx); cr_c : (gidx -> int);
                  pr_ind : (gidx -> gidx); pr_npars : (gidx -> int);
                  pr_arg : (gidx -> int) }

type flags = { f_beta : bool; f_zeta : bool; f_iota : bool; f_fix : bool;
               f_delta : (gidx -> bool); f_proj : (gidx -> bool) }

(** val iassum : (aname * il option) list -> int **)

let rec iassum = function
| [] -> 0
| p :: ctx' ->
  let (_, o) = p in
  (match o with
   | Some _ -> iassum ctx'
   | None -> Stdlib.Int.succ (iassum ctx'))

(** val itele_binder : int -> il -> aname option **)

let rec itele_binder k = function
| Iprod (na, _, b) ->
  ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
     (fun _ -> Some na)
     (fun k0 -> itele_binder k0 b)
     k)
| Ilet (_, _, _, b) -> itele_binder k b
| Ithunk p -> itele_binder k p
| Iforce p -> itele_binder k p
| _ -> None

(** val rel_ok_binder : aname option -> bool **)

let rel_ok_binder = function
| Some na ->
  (match na.binder_relevance with
   | Relevant -> true
   | Irrelevant -> false)
| None -> false

(** val fd_rel_ok : (((aname * il) * int) * il) -> bool **)

let fd_rel_ok d =
  rel_ok_binder (itele_binder (fd_rarg d) (fd_type d))

(** val fix_rel_ok : (((aname * il) * int) * il) list -> int -> bool **)

let fix_rel_ok mfix i =
  match nth_error mfix i with
  | Some d -> fd_rel_ok d
  | None -> false
