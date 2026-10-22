open Ast0
open Datatypes
open IL
open ILLazyMachine
open ILRed
open Kernames
open LazyFront
open List0
open ValueDeclCache
open ValueInject
open ValueInstance
open ValueSpec
open ValueView

(** val hnum : hdl -> int **)

let hnum = function
| HdCtor r -> ( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) r
| HdAtom g -> Stdlib.Int.succ (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) g)

(** val vhandle : vprog -> tvalue -> hdl option **)

let rec vhandle p = function
| Tblock (r, _, _, _, _) -> Some (HdCtor r)
| Taccu (a, _) ->
  (match a with
   | TAid g ->
     if (fun (n : int) (m : int) -> n <= m) p.vp_P.lp_ng g
     then None
     else (match p.vp_P.lp_tb.tb_atom_of g with
           | AConst (_, _) -> Some (HdAtom g)
           | AInd (_, _) -> Some (HdAtom g)
           | _ -> None)
   | TActor r -> Some (HdCtor r)
   | TAclos w -> vhandle p w
   | TAlet (_, _, _, _, _) -> None
   | TAfix (r, fp) ->
     (match fp with
      | Tpap (t, _, b) ->
        (match t with
         | Tfix (mfix, _, i) ->
           if b
           then if fix_rel_ok mfix i then vhandle p r else None
           else vhandle p r
         | _ -> vhandle p r)
      | _ -> vhandle p r)
   | TAproj (_, w) -> vhandle p w
   | TAswitch (ci, _, _, w, _, _) -> if frozen p ci then None else vhandle p w
   | TAapp w -> vhandle p w)
| _ -> None

(** val dsusp : vprog -> il -> tvalue **)

let dsusp p c =
  vsusp p c []

(** val dentry_of : vprog -> hdl -> dentry **)

let dentry_of p h =
  dc_entry p.vp_dc (mk_entry (Obj.magic p.vp_decls) p.vp_P (dsusp p)) h

(** val dc_use : vprog -> dcode -> int -> tvalue list -> tvalue option **)

let dc_use p dc d env =
  let (t, oc) = dc in
  (match oc with
   | Some p0 ->
     let (p1, s) = p0 in
     let (k, c) = p1 in
     if (fun (n : int) (m : int) -> n = m) (length env) k
     then Some (match env with
                | [] -> s
                | _ :: _ -> vsusp p c env)
     else vinject p d env (Obj.magic t)
   | None -> vinject p d env (Obj.magic t))

(** val vlookup : vprog -> kername -> Env.global_decl option **)

let vlookup p c =
  Obj.magic dc_lookup p.vp_dc p.vp_decls c

(** val vdecl_of : vprog -> tvalue -> (int * Env.global_decl) option **)

let vdecl_of p w =
  match vhandle p w with
  | Some h ->
    option_map (fun d -> ((hnum h), (Obj.magic d))) (de_decl (dentry_of p h))
  | None -> None

(** val vtele : vprog -> tvalue dref -> Env.context option **)

let vtele p = function
| DCtor w ->
  (match vhandle p w with
   | Some h ->
     (match h with
      | HdCtor _ -> option_map fst (de_tel (dentry_of p h))
      | HdAtom _ -> None)
   | None -> None)
| DInd w ->
  (match vhandle p w with
   | Some h ->
     (match h with
      | HdCtor _ -> None
      | HdAtom _ -> option_map fst (de_tel (dentry_of p h)))
   | None -> None)
| DRec w ->
  (match vhandle p w with
   | Some h ->
     (match h with
      | HdCtor _ -> None
      | HdAtom _ -> option_map fst (de_rec (dentry_of p h)))
   | None -> None)
| _ -> None

(** val dcodes_at :
    (Env.context * dcode list) option -> int -> dcode option **)

let dcodes_at cs j =
  match cs with
  | Some p -> let (_, l) = p in nth_error l j
  | None -> None

(** val vdcode : vprog -> tvalue dref -> int -> dcode option **)

let vdcode p r j =
  match r with
  | DCtor w ->
    (match vhandle p w with
     | Some h ->
       (match h with
        | HdCtor _ -> dcodes_at (de_tel (dentry_of p h)) j
        | HdAtom _ -> None)
     | None -> None)
  | DInd w ->
    (match vhandle p w with
     | Some h ->
       (match h with
        | HdCtor _ -> None
        | HdAtom _ -> dcodes_at (de_tel (dentry_of p h)) j)
     | None -> None)
  | DRec w ->
    (match vhandle p w with
     | Some h ->
       (match h with
        | HdCtor _ -> None
        | HdAtom _ -> dcodes_at (de_rec (dentry_of p h)) j)
     | None -> None)
  | DConstTy w ->
    (match vhandle p w with
     | Some h ->
       (match h with
        | HdCtor _ -> None
        | HdAtom _ ->
          ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
             (fun _ -> de_ty (dentry_of p h))
             (fun _ -> None)
             j))
     | None -> None)
  | DProjTy (w, p0) ->
    (match vhandle p w with
     | Some h ->
       (match h with
        | HdCtor _ -> None
        | HdAtom _ ->
          ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
             (fun _ -> nth_error (de_projs (dentry_of p h)) p0)
             (fun _ -> None)
             j))
     | None -> None)

(** val vdinject :
    vprog -> tvalue dref -> int -> int -> tvalue list -> tvalue option **)

let vdinject p r j d env =
  match vdcode p r j with
  | Some dc -> dc_use p dc d env
  | None -> None
