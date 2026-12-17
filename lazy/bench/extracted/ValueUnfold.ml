open Datatypes
open GIdx
open IL
open ILLazyMachine
open ILMachine
open ILRed

(** val bget : gtab -> gidx -> tvalue **)

let bget bt g =
  match gget bt g with
  | Some s -> force_val s
  | None -> Tbot

(** val unf :
    flags -> flags -> mreadings -> gtab -> int -> gtab -> tvalue -> tvalue
    option **)

let rec unf f f' mr bt n g = function
| Tthunk (_, th) -> Some (Lazy.force th)
| Taccu (t, args) ->
  (match t with
   | TAid g0 ->
     if f.f_delta g0
     then Some (force_val (apply f' mr n g (bget bt g0) args))
     else None
   | TAfix (r, t0) ->
     (match t0 with
      | Tpap (fn, pre, b) ->
        if b
        then (match unf f f' mr bt n g r with
              | Some r' ->
                if is_bot r'
                then Some Tbot
                else Some
                       (force_val (apply f' mr n g fn (app pre (r' :: args))))
              | None -> None)
        else None
      | _ -> None)
   | TAproj (p, sc) ->
     (match unf f f' mr bt n g sc with
      | Some sc' ->
        if is_bot sc'
        then Some Tbot
        else Some
               (force_val
                 (eval f' mr n g (Iproj (p, (Irel 0))) (sc' :: []) args))
      | None -> None)
   | TAswitch (ci, pars, pr, sc, brs, env) ->
     (match unf f f' mr bt n g sc with
      | Some sc' ->
        if is_bot sc'
        then Some Tbot
        else Some
               (force_val
                 (eval f' mr n g (Icase (ci, pars, pr, (Irel (length env)),
                   brs)) (app env (sc' :: [])) args))
      | None -> None)
   | _ -> None)
| _ -> None
