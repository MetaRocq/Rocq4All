open IL
open ILLazyMachine
open ILMachine
open LazyFront
open LazyReadback
open List0
open VGInstance
open VGWhnf
open ValueUnfold
open ValueWhnf

(** val vunf : int -> vprog -> tvalue -> tvalue option **)

let vunf n p v =
  unf p.vp_P.lp_F p.vp_P.lp_F p.vp_P.lp_mr p.vp_Gon n p.vp_Gon v

(** val tlam : tvalue -> bool **)

let tlam v =
  match trbw v with
  | Some i -> (match i with
               | Ilam (_, _, _) -> true
               | _ -> false)
  | None -> false

(** val vdef : tvalue -> bool **)

let rec vdef = function
| Tclos (_, rho) -> forallb vdef rho
| Tpap (f, args, _) -> (&&) (forallb vdef args) (vdef f)
| Tfix (_, rho, _) -> forallb vdef rho
| Tthunk (p, _) ->
  let (p0, e) = p in
  let (o, _) = p0 in (match o with
                      | Some _ -> true
                      | None -> forallb vdef e)
| Tblock (_, _, _, prho, fs) -> (&&) (forallb vdef prho) (forallb vdef fs)
| Tprod (_, vA, vB) ->
  (&&) (vdef vA)
    (match vB with
     | Tclos (t, rho) -> if is_lam t then forallb vdef rho else tlam vB
     | _ -> tlam vB)
| Taccu (a, args) -> (&&) (vdef_atom a) (forallb vdef args)
| Tbot -> false

(** val vdef_atom : tatom -> bool **)

and vdef_atom = function
| TAclos v -> vdef v
| TAlet (_, _, _, _, rho) -> forallb vdef rho
| TAfix (r, fp) -> (&&) (vdef r) (vdef fp)
| TAproj (_, v) -> vdef v
| TAswitch (_, _, _, v, _, rho) -> (&&) (vdef v) (forallb vdef rho)
| TAapp v -> vdef v
| _ -> true

(** val vspine_ok : tvalue -> bool **)

let rec vspine_ok = function
| Taccu (t, _) ->
  (match t with
   | TAfix (r, fp) -> (match fp with
                       | Tbot -> false
                       | _ -> vspine_ok r)
   | TAproj (_, c) -> vspine_ok c
   | TAswitch (_, _, _, c, _, _) -> vspine_ok c
   | _ -> true)
| Tbot -> false
| _ -> true

(** val vexit_ok : vprog -> tvalue -> bool **)

let vexit_ok p w =
  (&&) (vspine_ok w)
    (if vcofix_possible p.vp_P.lp_tb p.vp_P.lp_ngi w then vdef w else true)

(** val vul : int -> int -> vprog -> tvalue -> tvalue option **)

let rec vul k n p v =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun k0 ->
    match vunf n p v with
    | Some w -> if is_bot w then None else vul k0 n p w
    | None ->
      (match VGWhnf.vwhnfc n p v with
       | Some w' ->
         (match vunf n p w' with
          | Some w2 -> if is_bot w2 then None else vul k0 n p w2
          | None -> if vexit_ok p w' then Some w' else None)
       | None -> None))
    k

(** val vunfold1 : int -> vprog -> tvalue -> tvalue option option **)

let vunfold1 n p v =
  match vunf n p v with
  | Some w ->
    if is_bot w
    then None
    else (match vul n n p w with
          | Some w' -> Some (Some w')
          | None -> None)
  | None -> Some None
