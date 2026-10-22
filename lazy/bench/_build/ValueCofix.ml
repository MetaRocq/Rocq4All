open All_Forall
open Ast0
open BasicAst
open Classes0
open Datatypes
open IL
open ILRed
open Kernames
open LazyFront
open List0
open ListDef
open MROption
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module B = TemplateBasicAst

(** val strip_ilams : int -> il -> il option **)

let rec strip_ilams k t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> Some t0)
    (fun k0 -> match t0 with
               | Ilam (_, _, b) -> strip_ilams k0 b
               | _ -> None)
    k

(** val ccomps : tables -> (aname * int) list -> il list -> il list **)

let ccomps tc meta enc =
  map (fun j -> mkIApps (Iatom (tc.tb_atom (ACofix (meta, j)))) enc)
    (seq 0 (length meta))

(** val cofix_unfold : tables -> int -> il -> il option **)

let cofix_unfold tc ng c =
  let (h, cargs) = spine c in
  (match h with
   | Iatom g ->
     if (fun (n : int) (m : int) -> n < m) g ng
     then (match tc.tb_atom_of g with
           | ACofix (meta, i) ->
             let k = length meta in
             if (fun (n : int) (m : int) -> n <= m)
                  (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) k)
                  (length cargs)
             then let enc =
                    firstn (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) k)
                      cargs
                  in
                  (match nth_error enc (Stdlib.Int.succ
                           (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) i)) with
                   | Some hb ->
                     (match strip_ilams k hb with
                      | Some b ->
                        Some
                          (mkIApps (isubst (rev (ccomps tc meta enc)) 0 b)
                            (skipn
                              (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) k)
                              cargs))
                      | None -> None)
                   | None -> None)
             else None
           | _ -> None)
     else None
   | _ -> None)

(** val frozen_ci : tables -> cinfo -> bool **)

let frozen_ci tc ci =
  snd (tc.tb_ind_of ci.ci_ind_i)

(** val credex : tables -> int -> il -> il option **)

let rec credex tc ng = function
| Iapp (f, a) ->
  let (h, fargs) = spine f in
  (match h with
   | Ifix (mfix, i) ->
     if fix_rel_ok mfix i
     then (match nth_error mfix i with
           | Some d ->
             if (fun (n : int) (m : int) -> n = m) (length fargs) (fd_rarg d)
             then option_map (fun x0 -> Iapp (f, x0)) (credex tc ng a)
             else if (fun (n : int) (m : int) -> n < m) (fd_rarg d)
                       (length fargs)
                  then option_map (fun f' -> Iapp (f', a)) (credex tc ng f)
                  else None
           | None -> None)
     else None
   | _ -> option_map (fun f' -> Iapp (f', a)) (credex tc ng f))
| Icase (ci, pars, pr, c, brs) ->
  if frozen_ci tc ci
  then None
  else option_map (fun c' -> Icase (ci, pars, pr, c', brs)) (credex tc ng c)
| Iproj (p, c) ->
  (match cofix_unfold tc ng c with
   | Some c' -> Some (Iproj (p, c'))
   | None -> option_map (fun x0 -> Iproj (p, x0)) (credex tc ng c))
| _ -> None
