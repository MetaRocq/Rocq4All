open BasicAst
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open LazyReadback
open List0
open ValueCofix
open ValueInstance

(** val vatom_cofix : tables -> int -> int -> bool **)

let vatom_cofix tc ng g =
  (&&) ((fun (n : int) (m : int) -> n < m) g ng)
    (match tc.tb_atom_of g with
     | ACofix (_, _) -> true
     | _ -> false)

(** val vhead_cofix : tables -> int -> tvalue -> bool **)

let vhead_cofix tc ng = function
| Tclos (i, _) -> (match i with
                   | Ilam (_, _, _) -> false
                   | _ -> true)
| Tpap (_, _, _) -> true
| Tthunk (p, _) ->
  let (p0, _) = p in
  let (o, _) = p0 in
  (match o with
   | Some g -> vatom_cofix tc ng g
   | None -> true)
| Taccu (t, _) ->
  (match t with
   | TAid g -> vatom_cofix tc ng g
   | TActor _ -> false
   | TAproj (_, _) -> false
   | TAswitch (_, _, _, _, _, _) -> false
   | _ -> true)
| _ -> false

(** val vrarg_at : (((aname * il) * int) * il) list -> int -> int -> bool **)

let vrarg_at mfix i n =
  match nth_error mfix i with
  | Some d -> (fun (n : int) (m : int) -> n = m) (fd_rarg d) n
  | None -> true

(** val vcofix_possible : tables -> int -> tvalue -> bool **)

let rec vcofix_possible tc ng = function
| Tclos (i, _) -> (match i with
                   | Ilam (_, _, _) -> false
                   | _ -> true)
| Tpap (t, _, _) ->
  (match t with
   | Tclos (i, _) -> (match i with
                      | Ilam (_, _, _) -> false
                      | _ -> true)
   | _ -> true)
| Tthunk (p, _) ->
  let (p0, _) = p in
  let (o, _) = p0 in (match o with
                      | Some _ -> false
                      | None -> true)
| Taccu (a, _) ->
  (match a with
   | TAid _ -> false
   | TActor _ -> false
   | TAfix (r, fp) ->
     (match fp with
      | Tpap (t, fargs, _) ->
        (match t with
         | Tfix (mfix, _, i) ->
           if vrarg_at mfix i (length fargs)
           then vcofix_possible tc ng r
           else true
         | _ -> true)
      | Tfix (mfix, _, i) ->
        if vrarg_at mfix i 0 then vcofix_possible tc ng r else true
      | _ -> true)
   | TAproj (_, c) -> (||) (vhead_cofix tc ng c) (vcofix_possible tc ng c)
   | TAswitch (_, _, _, c, _, _) -> vcofix_possible tc ng c
   | _ -> true)
| _ -> false

(** val vthunkc : vprog -> il -> tvalue **)

let vthunkc =
  vsthunk

(** val vstep_rb : vprog -> tvalue -> tvalue option option **)

let vstep_rb p w =
  match trbw w with
  | Some x ->
    (match credex p.vp_P.lp_tb p.vp_P.lp_ng x with
     | Some x' ->
       let w' = force_val (vthunkc p x') in
       if is_bot w' then None else Some (Some w')
     | None -> Some None)
  | None -> Some None

(** val vstep : vprog -> tvalue -> tvalue option option **)

let vstep p w =
  if vcofix_possible p.vp_P.lp_tb p.vp_P.lp_ng w
  then vstep_rb p w
  else Some None

(** val vloop : int -> vprog -> tvalue -> tvalue option **)

let rec vloop k p w =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> None)
    (fun k0 ->
    match vstep p w with
    | Some o -> (match o with
                 | Some w' -> vloop k0 p w'
                 | None -> Some w)
    | None -> None)
    k

(** val vwhnfc : int -> vprog -> tvalue -> tvalue option **)

let vwhnfc n p v =
  match vwhnf' n p v with
  | Some w -> vloop (Stdlib.Int.succ n) p w
  | None -> None

(** val vunfold1c : int -> vprog -> tvalue -> tvalue option option **)

let vunfold1c _ _ _ =
  Some None
