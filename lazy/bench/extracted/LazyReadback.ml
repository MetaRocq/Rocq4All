open All_Forall
open Ast0
open BasicAst
open Byte
open Classes0
open Datatypes
open GIdx
open IL
open ILDecode
open ILLazyMachine
open Kernames
open LazyFront
open List0
open ListDef
open MROption
open Nat0
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module B = TemplateBasicAst

(** val drop_lams : int -> il -> il **)

let rec drop_lams k t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> t0)
    (fun k0 -> match t0 with
               | Ilam (_, _, b) -> drop_lams k0 b
               | _ -> t0)
    k

(** val fix_env_dec :
    (((aname * il) * int) * il) list -> il list -> il list **)

let fix_env_dec mfix es =
  let rec go k =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> es)
      (fun k' -> (dsubst es 0 (Ifix (mfix, k'))) :: (go k'))
      k
  in go (length mfix)

(** val trbw : tvalue -> il option **)

let rec trbw v =
  let trbws0 =
    let rec trbws0 = function
    | [] -> Some []
    | v0 :: vs' ->
      (match trbw v0 with
       | Some t0 ->
         (match trbws0 vs' with
          | Some ts -> Some (t0 :: ts)
          | None -> None)
       | None -> None)
    in trbws0
  in
  (match v with
   | Tclos (t0, rho) ->
     (match trbws0 rho with
      | Some es -> Some (dsubst es 0 t0)
      | None -> None)
   | Tpap (f, args, skip) ->
     (match trbws0 args with
      | Some ts ->
        (match f with
         | Tclos (t0, rho) ->
           if skip
           then (match trbw f with
                 | Some tf -> Some (mkIApps tf ts)
                 | None -> None)
           else (match trbws0 rho with
                 | Some es ->
                   if (fun (n : int) (m : int) -> n < m) (length args)
                        (tnest_arity t0)
                   then Some
                          (dsubst (app (rev ts) es) 0
                            (drop_lams (length args) t0))
                   else (match trbw f with
                         | Some tf -> Some (mkIApps tf ts)
                         | None -> None)
                 | None -> None)
         | Tfix (mfix, rho, i) ->
           if skip
           then (match trbws0 rho with
                 | Some es ->
                   (match nth_error mfix i with
                    | Some d ->
                      if (&&)
                           ((fun (n : int) (m : int) -> n < m) (fd_rarg d)
                             (length args))
                           ((fun (n : int) (m : int) -> n < m) (length args)
                             (tnest_arity (fd_body d)))
                      then Some
                             (dsubst (app (rev ts) (fix_env_dec mfix es)) 0
                               (drop_lams (length args) (fd_body d)))
                      else (match trbw f with
                            | Some tf -> Some (mkIApps tf ts)
                            | None -> None)
                    | None ->
                      (match trbw f with
                       | Some tf -> Some (mkIApps tf ts)
                       | None -> None))
                 | None -> None)
           else (match trbw f with
                 | Some tf -> Some (mkIApps tf ts)
                 | None -> None)
         | _ ->
           (match trbw f with
            | Some tf -> Some (mkIApps tf ts)
            | None -> None))
      | None -> None)
   | Tfix (mfix, rho, i) ->
     (match trbws0 rho with
      | Some es -> Some (dsubst es 0 (Ifix (mfix, i)))
      | None -> None)
   | Tthunk (p0, _) ->
     let (p1, e) = p0 in
     let (o, p) = p1 in
     (match o with
      | Some g -> Some (Iatom g)
      | None ->
        (match trbws0 e with
         | Some es -> Some (dsubst es 0 p)
         | None -> None))
   | Tblock (r, np, bt, prho, fs) ->
     (match trbws0 prho with
      | Some es ->
        (match trbws0 fs with
         | Some ts ->
           Some
             (mkIApps (Ictor r)
               (app (map (dsubst es 0) (tblock_pars np bt)) ts))
         | None -> None)
      | None -> None)
   | Tprod (na, vA, vB) ->
     (match trbw vA with
      | Some tA ->
        (match trbw vB with
         | Some tB ->
           (match tB with
            | Ilam (_, _, b') -> Some (Iprod (na, tA, b'))
            | _ -> None)
         | None -> None)
      | None -> None)
   | Taccu (a, args) ->
     (match trbw_atom a with
      | Some ta ->
        (match trbws0 args with
         | Some ts -> Some (mkIApps ta ts)
         | None -> None)
      | None -> None)
   | Tbot -> None)

(** val trbw_atom : tatom -> il option **)

and trbw_atom a =
  let trbws0 =
    let rec trbws0 = function
    | [] -> Some []
    | v :: vs' ->
      (match trbw v with
       | Some t0 ->
         (match trbws0 vs' with
          | Some ts -> Some (t0 :: ts)
          | None -> None)
       | None -> None)
    in trbws0
  in
  (match a with
   | TAid g -> Some (Iatom g)
   | TActor r -> Some (Ictor r)
   | TAclos v -> trbw v
   | TAlet (na, d, a0, b, rho) ->
     (match trbws0 rho with
      | Some es -> Some (dsubst es 0 (Ilet (na, d, a0, b)))
      | None -> None)
   | TAfix (r, fp) ->
     (match trbw r with
      | Some tr ->
        (match match fp with
               | Tpap (f, args, _) ->
                 (match trbw f with
                  | Some tf ->
                    (match trbws0 args with
                     | Some ts -> Some (mkIApps tf ts)
                     | None -> None)
                  | None -> None)
               | _ -> trbw fp with
         | Some tfp -> Some (Iapp (tfp, tr))
         | None -> None)
      | None -> None)
   | TAproj (p, v) ->
     (match trbw v with
      | Some t0 -> Some (Iproj (p, t0))
      | None -> None)
   | TAswitch (ci, pars, pr, v, brs, rho) ->
     (match trbw v with
      | Some tv ->
        (match trbws0 rho with
         | Some es -> Some (switch_term es ci pars pr tv brs)
         | None -> None)
      | None -> None)
   | TAapp v -> trbw v)

(** val trbws : tvalue list -> il list option **)

let rec trbws = function
| [] -> Some []
| v :: vs' ->
  (match trbw v with
   | Some t0 ->
     (match trbws vs' with
      | Some ts -> Some (t0 :: ts)
      | None -> None)
   | None -> None)

(** val lazy_marker : T.term **)

let lazy_marker =
  T.Rocq_tVar (String.String (Rocq_x23, (String.String (Rocq_x6c,
    (String.String (Rocq_x61, (String.String (Rocq_x7a, (String.String
    (Rocq_x79, String.EmptyString))))))))))

(** val atom_term : int -> latom -> T.term **)

let atom_term d = function
| AHyp j -> T.Rocq_tRel ((+) j d)
| ASort s -> T.Rocq_tSort s
| AConst (c, u) -> T.Rocq_tConst (c, u)
| AInd (i, u) -> T.Rocq_tInd (i, u)
| _ -> lazy_marker

(** val strip_lams : int -> T.term -> T.term **)

let rec strip_lams k t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> t0)
    (fun k0 ->
    match t0 with
    | T.Rocq_tLambda (_, _, b) -> strip_lams k0 b
    | _ -> t0)
    k

(** val cofix_comps :
    int -> (aname * int) list -> T.term list -> (T.term B.mfixpoint * T.term
    list) option **)

let rec cofix_comps n meta args =
  match meta with
  | [] -> Some ([], args)
  | p :: meta' ->
    let (na, ra) = p in
    (match args with
     | [] -> None
     | ty :: l ->
       (match l with
        | [] -> None
        | body :: args' ->
          (match cofix_comps n meta' args' with
           | Some p0 ->
             let (ds, rest) = p0 in
             Some (({ B.dname = na; B.dtype = ty; B.dbody =
             (strip_lams n body); B.rarg = ra } :: ds), rest)
           | None -> None)))

(** val cofix_term : (aname * int) list -> int -> T.term list -> T.term **)

let cofix_term meta i args =
  match cofix_comps (length meta) meta args with
  | Some p ->
    let (mfix, rest) = p in
    T.mkApps (T.Rocq_tCoFix ((Obj.magic mfix), i)) rest
  | None -> T.mkApps lazy_marker args

(** val app_term :
    tables -> int -> gidx option -> T.term -> T.term list -> T.term **)

let app_term tb d h th args =
  match h with
  | Some g ->
    (match tb.tb_atom_of g with
     | ACofix (meta, i) -> cofix_term meta i args
     | x -> T.mkApps (atom_term d x) args)
  | None -> T.mkApps th args

(** val atom_head : il -> gidx option **)

let atom_head = function
| Iatom g -> Some g
| _ -> None

(** val case_term :
    tables -> cinfo -> T.term list -> T.term -> T.term -> T.term T.branch
    list -> T.term **)

let case_term tb ci pars pr c brs =
  let (u, o) = tb.tb_inst_of ci.ci_inst_i in
  let (params, inv) =
    match o with
    | Some m ->
      let n = sub (length pars) m in ((firstn n pars), (Some (skipn n pars)))
    | None -> (pars, None)
  in
  T.Rocq_tCase ({ ci_ind = (fst (tb.tb_ind_of ci.ci_ind_i)); ci_npar =
  ci.ci_npar_i; ci_relevance = ci.ci_rel_i }, { T.puinst = u; T.pparams =
  params; T.pcontext = ci.ci_pnames; T.preturn = pr; T.pinvert = inv }, c,
  brs)

(** val il_to_tterm : tables -> int -> il -> T.term **)

let rec il_to_tterm tb d = function
| Irel n -> T.Rocq_tRel n
| Iatom g -> atom_term d (tb.tb_atom_of g)
| Iprod (na, a, b) ->
  T.Rocq_tProd (na, (il_to_tterm tb d a),
    (il_to_tterm tb (Stdlib.Int.succ d) b))
| Ilam (na, a, b) ->
  T.Rocq_tLambda (na, (il_to_tterm tb d a),
    (il_to_tterm tb (Stdlib.Int.succ d) b))
| Ilet (na, b, a, t0) ->
  T.Rocq_tLetIn (na, (il_to_tterm tb d b), (il_to_tterm tb d a),
    (il_to_tterm tb (Stdlib.Int.succ d) t0))
| Iapp (f, a) ->
  let rec spine t0 acc =
    match t0 with
    | Iapp (f', a') -> spine f' ((il_to_tterm tb d a') :: acc)
    | _ -> app_term tb d (atom_head t0) (il_to_tterm tb d t0) acc
  in spine f ((il_to_tterm tb d a) :: [])
| Ictor r ->
  let (p, u) = tb.tb_ctor_of r in
  let (i, k) = p in T.Rocq_tConstruct (i, k, u)
| Icase (ci, pars, pr, c, brs) ->
  case_term tb ci (map (il_to_tterm tb d) pars)
    (il_to_tterm tb ((+) (length ci.ci_pnames) d) pr) (il_to_tterm tb d c)
    (map (fun br -> { T.bcontext = (map fst (fst br)); T.bbody =
      (il_to_tterm tb ((+) (length (fst br)) d) (snd br)) }) brs)
| Iproj (q, c) -> T.Rocq_tProj ((tb.tb_proj_of q), (il_to_tterm tb d c))
| Ifix (mfix, i) ->
  T.Rocq_tFix
    ((map (fun df ->
       let (y, b) = df in
       let (y0, ra) = y in
       let (na, ty) = y0 in
       Obj.magic { B.dname = na; B.dtype = (il_to_tterm tb d ty); B.dbody =
         (il_to_tterm tb ((+) (length mfix) d) b); B.rarg = ra })
       mfix),
    i)
| Ithunk p -> il_to_tterm tb d p
| Iforce p -> il_to_tterm tb d p
