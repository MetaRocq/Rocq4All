open All_Forall
open BasicAst
open Byte
open Classes0
open Datatypes
open EqDecInstances
open Kernames
open List0
open ListDef
open MROption
open Nat0
open PrimFloat
open PrimInt63
open PrimString
open ReflectEq
open TemplateBasicAst
open Universes0
open Bytestring

type 'term predicate = { puinst : Instance.t; pparams : 'term list;
                         pcontext : aname list; preturn : 'term;
                         pinvert : 'term list option }

(** val puinst : 'a1 predicate -> Instance.t **)

let puinst p =
  p.puinst

(** val pparams : 'a1 predicate -> 'a1 list **)

let pparams p =
  p.pparams

(** val pcontext : 'a1 predicate -> aname list **)

let pcontext p =
  p.pcontext

(** val preturn : 'a1 predicate -> 'a1 **)

let preturn p =
  p.preturn

(** val pinvert : 'a1 predicate -> 'a1 list option **)

let pinvert p =
  p.pinvert

(** val rocq_NoConfusionPackage_predicate :
    'a1 predicate rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_predicate =
  Build_NoConfusionPackage

(** val predicate_eq_dec : 'a1 rocq_EqDec -> 'a1 predicate rocq_EqDec **)

let predicate_eq_dec dec x y =
  let { puinst = puinst0; pparams = pparams0; pcontext = pcontext0; preturn =
    preturn0; pinvert = pinvert0 } = x
  in
  let { puinst = puinst1; pparams = pparams1; pcontext = pcontext1; preturn =
    preturn1; pinvert = pinvert1 } = y
  in
  let s =
    eq_dec (rocq_ReflectEq_EqDec (reflect_list Universe.reflect_eq)) puinst0
      puinst1
  in
  if s
  then let s0 = eq_dec (list_eqdec dec) pparams0 pparams1 in
       if s0
       then let s1 = eq_dec (list_eqdec anqme_eqdec) pcontext0 pcontext1 in
            if s1
            then let s2 = dec preturn0 preturn1 in
                 if s2
                 then (match pinvert0 with
                       | Some l ->
                         (match pinvert1 with
                          | Some l0 -> eq_dec (list_eqdec dec) l l0
                          | None -> false)
                       | None ->
                         (match pinvert1 with
                          | Some _ -> false
                          | None -> true))
                 else false
            else false
       else false
  else false

(** val string_of_predicate :
    ('a1 -> String.t) -> 'a1 predicate -> String.t **)

let string_of_predicate f p =
  String.append (String.String (Rocq_x28, String.EmptyString))
    (String.append (String.String (Rocq_x28, String.EmptyString))
      (String.append
        (String.concat (String.String (Rocq_x2c, String.EmptyString))
          (map f p.pparams))
        (String.append (String.String (Rocq_x29, String.EmptyString))
          (String.append (String.String (Rocq_x2c, String.EmptyString))
            (String.append (string_of_universe_instance p.puinst)
              (String.append (String.String (Rocq_x2c, (String.String
                (Rocq_x28, String.EmptyString))))
                (String.append
                  (String.concat (String.String (Rocq_x2c,
                    String.EmptyString))
                    (map
                      (let f0 = fun b -> b.binder_name in
                       fun x -> string_of_name (f0 x))
                      p.pcontext))
                  (String.append (String.String (Rocq_x29,
                    String.EmptyString))
                    (String.append (String.String (Rocq_x2c,
                      String.EmptyString))
                      (String.append (f p.preturn) (String.String (Rocq_x29,
                        String.EmptyString))))))))))))

(** val test_predicate :
    (Instance.t -> bool) -> ('a1 -> bool) -> ('a1 -> bool) -> 'a1 predicate
    -> bool **)

let test_predicate instf paramf preturnf p =
  (&&)
    ((&&) ((&&) (instf p.puinst) (forallb paramf p.pparams))
      (preturnf p.preturn))
    (option_default (forallb paramf) p.pinvert true)

(** val eqb_predicate :
    (Instance.t -> Instance.t -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1
    predicate -> 'a1 predicate -> bool **)

let eqb_predicate eqb_univ_instance eqterm p p' =
  (&&)
    ((&&)
      ((&&)
        ((&&) (forallb2 eqterm p.pparams p'.pparams)
          (eqb_univ_instance p.puinst p'.puinst))
        (forallb2 eqb_binder_annot p.pcontext p'.pcontext))
      (eqterm p.preturn p'.preturn))
    (match p.pinvert with
     | Some l ->
       (match p'.pinvert with
        | Some l' -> forallb2 eqterm l l'
        | None -> false)
     | None -> (match p'.pinvert with
                | Some _ -> false
                | None -> true))

(** val map_predicate :
    (Instance.t -> Instance.t) -> ('a1 -> 'a2) -> ('a1 -> 'a2) -> 'a1
    predicate -> 'a2 predicate **)

let map_predicate uf paramf preturnf p =
  { puinst = (uf p.puinst); pparams = (map paramf p.pparams); pcontext =
    p.pcontext; preturn = (preturnf p.preturn); pinvert =
    (option_map (map paramf) p.pinvert) }

type ('term, 'pparams, 'preturn) tCasePredProp =
  ('term, 'pparams) rocq_All * ('preturn * ('term list, ('term, 'pparams)
  rocq_All) on_some_or_none)

(** val map_predicate_k :
    (Instance.t -> Instance.t) -> (int -> 'a1 -> 'a1) -> int -> 'a1 predicate
    -> 'a1 predicate **)

let map_predicate_k uf f k p =
  { puinst = (uf p.puinst); pparams = (map (f k) p.pparams); pcontext =
    p.pcontext; preturn = (f ((+) (length p.pcontext) k) p.preturn);
    pinvert = (option_map (map (f k)) p.pinvert) }

(** val test_predicate_k :
    (Instance.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 predicate ->
    bool **)

let test_predicate_k instp p k pred =
  (&&)
    ((&&) ((&&) (instp pred.puinst) (forallb (p k) pred.pparams))
      (p ((+) (length pred.pcontext) k) pred.preturn))
    (option_default (forallb (p k)) pred.pinvert true)

type 'term branch = { bcontext : aname list; bbody : 'term }

(** val bcontext : 'a1 branch -> aname list **)

let bcontext b =
  b.bcontext

(** val bbody : 'a1 branch -> 'a1 **)

let bbody b =
  b.bbody

(** val rocq_NoConfusionPackage_branch :
    'a1 branch rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_branch =
  Build_NoConfusionPackage

(** val branch_eq_dec : 'a1 rocq_EqDec -> 'a1 branch rocq_EqDec **)

let branch_eq_dec x x0 y =
  let { bcontext = bcontext0; bbody = bbody0 } = x0 in
  let { bcontext = bcontext1; bbody = bbody1 } = y in
  if eq_dec_point bcontext0
       (rocq_EqDec_EqDecPoint (list_eqdec anqme_eqdec) bcontext0) bcontext1
  then eq_dec_point bbody0 (rocq_EqDec_EqDecPoint x bbody0) bbody1
  else false

(** val string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t **)

let string_of_branch f b =
  String.append (String.String (Rocq_x28, (String.String (Rocq_x5b,
    String.EmptyString))))
    (String.append
      (String.concat (String.String (Rocq_x2c, String.EmptyString))
        (map
          (let f0 = fun b0 -> b0.binder_name in fun x -> string_of_name (f0 x))
          b.bcontext))
      (String.append (String.String (Rocq_x5d, (String.String (Rocq_x2c,
        (String.String (Rocq_x20, String.EmptyString))))))
        (String.append (f b.bbody) (String.String (Rocq_x29,
          String.EmptyString)))))

(** val pretty_string_of_branch :
    ('a1 -> String.t) -> 'a1 branch -> String.t **)

let pretty_string_of_branch f b =
  String.append
    (String.concat (String.String (Rocq_x20, String.EmptyString))
      (map
        (let f0 = fun b0 -> b0.binder_name in fun x -> string_of_name (f0 x))
        b.bcontext))
    (String.append (String.String (Rocq_x20, (String.String (Rocq_x3d,
      (String.String (Rocq_x3e, (String.String (Rocq_x20,
      String.EmptyString)))))))) (f b.bbody))

(** val test_branch : ('a1 -> bool) -> 'a1 branch -> bool **)

let test_branch bodyf b =
  bodyf b.bbody

(** val map_branch : ('a1 -> 'a2) -> 'a1 branch -> 'a2 branch **)

let map_branch bbodyf b =
  { bcontext = b.bcontext; bbody = (bbodyf b.bbody) }

(** val map_branches : ('a1 -> 'a2) -> 'a1 branch list -> 'a2 branch list **)

let map_branches f l =
  map (map_branch f) l

type term =
| Rocq_tRel of int
| Rocq_tVar of ident
| Rocq_tEvar of int * term list
| Rocq_tSort of Sort.t
| Rocq_tCast of term * cast_kind * term
| Rocq_tProd of aname * term * term
| Rocq_tLambda of aname * term * term
| Rocq_tLetIn of aname * term * term * term
| Rocq_tApp of term * term list
| Rocq_tConst of kername * Instance.t
| Rocq_tInd of inductive * Instance.t
| Rocq_tConstruct of inductive * int * Instance.t
| Rocq_tCase of case_info * term predicate * term * term branch list
| Rocq_tProj of projection * term
| Rocq_tFix of term mfixpoint * int
| Rocq_tCoFix of term mfixpoint * int
| Rocq_tInt of int
| Rocq_tFloat of float
| Rocq_tString of string
| Rocq_tArray of Universe.t * term list * term * term

(** val term_rect :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (term -> 'a1 -> cast_kind -> term -> 'a1 -> 'a1) -> (aname ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> (aname -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 ->
    'a1) -> (term -> 'a1 -> term list -> 'a1) -> (kername -> Instance.t ->
    'a1) -> (inductive -> Instance.t -> 'a1) -> (inductive -> int ->
    Instance.t -> 'a1) -> (case_info -> term predicate -> term -> 'a1 -> term
    branch list -> 'a1) -> (projection -> term -> 'a1 -> 'a1) -> (term
    mfixpoint -> int -> 'a1) -> (term mfixpoint -> int -> 'a1) -> (int ->
    'a1) -> (float -> 'a1) -> (string -> 'a1) -> (Universe.t -> term list ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> term -> 'a1 **)

let rec term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray = function
| Rocq_tRel n -> tRel n
| Rocq_tVar id0 -> tVar id0
| Rocq_tEvar (ev, args) -> tEvar ev args
| Rocq_tSort s -> tSort s
| Rocq_tCast (t1, kind, v) ->
  tCast t1
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray t1)
    kind v
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray v)
| Rocq_tProd (na, ty, body) ->
  tProd na ty
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray ty)
    body
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tLambda (na, ty, body) ->
  tLambda na ty
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray ty)
    body
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tLetIn (na, def, def_ty, body) ->
  tLetIn na def
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray def)
    def_ty
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      def_ty)
    body
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tApp (f, args) ->
  tApp f
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray f)
    args
| Rocq_tConst (c, u) -> tConst c u
| Rocq_tInd (ind, u) -> tInd ind u
| Rocq_tConstruct (ind, idx, u) -> tConstruct ind idx u
| Rocq_tCase (ci, type_info, discr, branches) ->
  tCase ci type_info discr
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      discr)
    branches
| Rocq_tProj (proj, t1) ->
  tProj proj t1
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray t1)
| Rocq_tFix (mfix, idx) -> tFix mfix idx
| Rocq_tCoFix (mfix, idx) -> tCoFix mfix idx
| Rocq_tInt i -> tInt i
| Rocq_tFloat f -> tFloat f
| Rocq_tString s -> tString s
| Rocq_tArray (u, arr, default, type0) ->
  tArray u arr default
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      default)
    type0
    (term_rect tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      type0)

(** val term_rec :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (term -> 'a1 -> cast_kind -> term -> 'a1 -> 'a1) -> (aname ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> (aname -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 ->
    'a1) -> (term -> 'a1 -> term list -> 'a1) -> (kername -> Instance.t ->
    'a1) -> (inductive -> Instance.t -> 'a1) -> (inductive -> int ->
    Instance.t -> 'a1) -> (case_info -> term predicate -> term -> 'a1 -> term
    branch list -> 'a1) -> (projection -> term -> 'a1 -> 'a1) -> (term
    mfixpoint -> int -> 'a1) -> (term mfixpoint -> int -> 'a1) -> (int ->
    'a1) -> (float -> 'a1) -> (string -> 'a1) -> (Universe.t -> term list ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> term -> 'a1 **)

let rec term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray = function
| Rocq_tRel n -> tRel n
| Rocq_tVar id0 -> tVar id0
| Rocq_tEvar (ev, args) -> tEvar ev args
| Rocq_tSort s -> tSort s
| Rocq_tCast (t1, kind, v) ->
  tCast t1
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray t1)
    kind v
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray v)
| Rocq_tProd (na, ty, body) ->
  tProd na ty
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray ty)
    body
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tLambda (na, ty, body) ->
  tLambda na ty
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray ty)
    body
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tLetIn (na, def, def_ty, body) ->
  tLetIn na def
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray def)
    def_ty
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      def_ty)
    body
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray body)
| Rocq_tApp (f, args) ->
  tApp f
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray f)
    args
| Rocq_tConst (c, u) -> tConst c u
| Rocq_tInd (ind, u) -> tInd ind u
| Rocq_tConstruct (ind, idx, u) -> tConstruct ind idx u
| Rocq_tCase (ci, type_info, discr, branches) ->
  tCase ci type_info discr
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      discr)
    branches
| Rocq_tProj (proj, t1) ->
  tProj proj t1
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray t1)
| Rocq_tFix (mfix, idx) -> tFix mfix idx
| Rocq_tCoFix (mfix, idx) -> tCoFix mfix idx
| Rocq_tInt i -> tInt i
| Rocq_tFloat f -> tFloat f
| Rocq_tString s -> tString s
| Rocq_tArray (u, arr, default, type0) ->
  tArray u arr default
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      default)
    type0
    (term_rec tRel tVar tEvar tSort tCast tProd tLambda tLetIn tApp tConst
      tInd tConstruct tCase tProj tFix tCoFix tInt tFloat tString tArray
      type0)

(** val hole : term **)

let hole =
  Rocq_tEvar (fresh_evar_id, [])

(** val mkApps : term -> term list -> term **)

let mkApps t0 us = match us with
| [] -> t0
| _ :: _ ->
  (match t0 with
   | Rocq_tApp (f, args) -> Rocq_tApp (f, (app args us))
   | _ -> Rocq_tApp (t0, us))

(** val lift : int -> int -> term -> term **)

let rec lift n k t0 = match t0 with
| Rocq_tRel i ->
  Rocq_tRel (if (fun (n : int) (m : int) -> n <= m) k i then (+) n i else i)
| Rocq_tEvar (ev, args) -> Rocq_tEvar (ev, (map (lift n k) args))
| Rocq_tCast (c, kind, t1) -> Rocq_tCast ((lift n k c), kind, (lift n k t1))
| Rocq_tProd (na, a, b) ->
  Rocq_tProd (na, (lift n k a), (lift n (Stdlib.Int.succ k) b))
| Rocq_tLambda (na, t1, m) ->
  Rocq_tLambda (na, (lift n k t1), (lift n (Stdlib.Int.succ k) m))
| Rocq_tLetIn (na, b, t1, b') ->
  Rocq_tLetIn (na, (lift n k b), (lift n k t1),
    (lift n (Stdlib.Int.succ k) b'))
| Rocq_tApp (u, v) -> Rocq_tApp ((lift n k u), (map (lift n k) v))
| Rocq_tCase (ind, p, c, brs) ->
  let k' = (+) (length p.pcontext) k in
  let p' = map_predicate (Obj.magic id) (lift n k) (lift n k') p in
  let brs' =
    map (fun b -> map_branch (lift n ((+) (length b.bcontext) k)) b) brs
  in
  Rocq_tCase (ind, p', (lift n k c), brs')
| Rocq_tProj (p, c) -> Rocq_tProj (p, (lift n k c))
| Rocq_tFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (lift n k) (lift n k')) mfix in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (lift n k) (lift n k')) mfix in
  Rocq_tCoFix (mfix', idx)
| Rocq_tArray (u, arr, def, ty) ->
  Rocq_tArray (u, (map (lift n k) arr), (lift n k def), (lift n k ty))
| _ -> t0

(** val subst : term list -> int -> term -> term **)

let rec subst s k u = match u with
| Rocq_tRel n ->
  if (fun (n : int) (m : int) -> n <= m) k n
  then (match nth_error s (sub n k) with
        | Some b -> lift k 0 b
        | None -> Rocq_tRel (sub n (length s)))
  else Rocq_tRel n
| Rocq_tEvar (ev, args) -> Rocq_tEvar (ev, (map (subst s k) args))
| Rocq_tCast (c, kind, ty) -> Rocq_tCast ((subst s k c), kind, (subst s k ty))
| Rocq_tProd (na, a, b) ->
  Rocq_tProd (na, (subst s k a), (subst s (Stdlib.Int.succ k) b))
| Rocq_tLambda (na, t0, m) ->
  Rocq_tLambda (na, (subst s k t0), (subst s (Stdlib.Int.succ k) m))
| Rocq_tLetIn (na, b, ty, b') ->
  Rocq_tLetIn (na, (subst s k b), (subst s k ty),
    (subst s (Stdlib.Int.succ k) b'))
| Rocq_tApp (u0, v) -> mkApps (subst s k u0) (map (subst s k) v)
| Rocq_tCase (ind, p, c, brs) ->
  let k' = (+) (length p.pcontext) k in
  let p' = map_predicate (Obj.magic id) (subst s k) (subst s k') p in
  let brs' =
    map (fun b -> map_branch (subst s ((+) (length b.bcontext) k)) b) brs
  in
  Rocq_tCase (ind, p', (subst s k c), brs')
| Rocq_tProj (p, c) -> Rocq_tProj (p, (subst s k c))
| Rocq_tFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (subst s k) (subst s k')) mfix in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (subst s k) (subst s k')) mfix in
  Rocq_tCoFix (mfix', idx)
| Rocq_tArray (u0, arr, def, ty) ->
  Rocq_tArray (u0, (map (subst s k) arr), (subst s k def), (subst s k ty))
| _ -> u

(** val subst1 : term -> int -> term -> term **)

let subst1 t0 k u =
  subst (t0 :: []) k u

(** val closedn : int -> term -> bool **)

let rec closedn k = function
| Rocq_tRel i -> (fun (n : int) (m : int) -> n < m) i k
| Rocq_tEvar (_, args) -> forallb (closedn k) args
| Rocq_tCast (c, _, t1) -> (&&) (closedn k c) (closedn k t1)
| Rocq_tProd (_, t1, m) -> (&&) (closedn k t1) (closedn (Stdlib.Int.succ k) m)
| Rocq_tLambda (_, t1, m) ->
  (&&) (closedn k t1) (closedn (Stdlib.Int.succ k) m)
| Rocq_tLetIn (_, b, t1, b') ->
  (&&) ((&&) (closedn k b) (closedn k t1)) (closedn (Stdlib.Int.succ k) b')
| Rocq_tApp (u, v) -> (&&) (closedn k u) (forallb (closedn k) v)
| Rocq_tCase (_, p, c, brs) ->
  let k' = (+) (length p.pcontext) k in
  let p' = test_predicate (fun _ -> true) (closedn k) (closedn k') p in
  let brs' =
    forallb (fun b -> test_branch (closedn ((+) (length b.bcontext) k)) b) brs
  in
  (&&) ((&&) p' (closedn k c)) brs'
| Rocq_tProj (_, c) -> closedn k c
| Rocq_tFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (closedn k) (closedn k')) mfix
| Rocq_tCoFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (closedn k) (closedn k')) mfix
| Rocq_tArray (_, arr, def, ty) ->
  (&&) ((&&) (forallb (closedn k) arr) (closedn k def)) (closedn k ty)
| _ -> true

(** val noccur_between : int -> int -> term -> bool **)

let rec noccur_between k n = function
| Rocq_tRel i ->
  (||) ((fun (n : int) (m : int) -> n < m) i k)
    ((fun (n : int) (m : int) -> n <= m) ((+) k n) i)
| Rocq_tEvar (_, args) -> forallb (noccur_between k n) args
| Rocq_tCast (c, _, t1) -> (&&) (noccur_between k n c) (noccur_between k n t1)
| Rocq_tProd (_, t1, m) ->
  (&&) (noccur_between k n t1) (noccur_between (Stdlib.Int.succ k) n m)
| Rocq_tLambda (_, t1, m) ->
  (&&) (noccur_between k n t1) (noccur_between (Stdlib.Int.succ k) n m)
| Rocq_tLetIn (_, b, t1, b') ->
  (&&) ((&&) (noccur_between k n b) (noccur_between k n t1))
    (noccur_between (Stdlib.Int.succ k) n b')
| Rocq_tApp (u, v) ->
  (&&) (noccur_between k n u) (forallb (noccur_between k n) v)
| Rocq_tCase (_, p, c, brs) ->
  let k' = (+) (length p.pcontext) k in
  let p' =
    test_predicate (fun _ -> true) (noccur_between k n) (noccur_between k' n)
      p
  in
  let brs' =
    forallb (fun b ->
      test_branch (let k0 = (+) (length b.bcontext) k in noccur_between k0 n)
        b)
      brs
  in
  (&&) ((&&) p' (noccur_between k n c)) brs'
| Rocq_tProj (_, c) -> noccur_between k n c
| Rocq_tFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
| Rocq_tCoFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
| Rocq_tArray (_, arr, def, ty) ->
  (&&) ((&&) (forallb (noccur_between k n) arr) (noccur_between k n def))
    (noccur_between k n ty)
| _ -> true

(** val subst_instance_constr : Instance.t -> term -> term **)

let rec subst_instance_constr u c = match c with
| Rocq_tEvar (ev, args) ->
  Rocq_tEvar (ev, (map (subst_instance_constr u) args))
| Rocq_tSort s -> Rocq_tSort (subst_instance_sort u s)
| Rocq_tCast (c0, kind, ty) ->
  Rocq_tCast ((subst_instance_constr u c0), kind,
    (subst_instance_constr u ty))
| Rocq_tProd (na, a, b) ->
  Rocq_tProd (na, (subst_instance_constr u a), (subst_instance_constr u b))
| Rocq_tLambda (na, t0, m) ->
  Rocq_tLambda (na, (subst_instance_constr u t0), (subst_instance_constr u m))
| Rocq_tLetIn (na, b, ty, b') ->
  Rocq_tLetIn (na, (subst_instance_constr u b), (subst_instance_constr u ty),
    (subst_instance_constr u b'))
| Rocq_tApp (f, v) ->
  Rocq_tApp ((subst_instance_constr u f), (map (subst_instance_constr u) v))
| Rocq_tConst (c0, u') -> Rocq_tConst (c0, (subst_instance_instance u u'))
| Rocq_tInd (i, u') -> Rocq_tInd (i, (subst_instance_instance u u'))
| Rocq_tConstruct (ind, k, u') ->
  Rocq_tConstruct (ind, k, (subst_instance_instance u u'))
| Rocq_tCase (ind, p, c0, brs) ->
  let p' =
    map_predicate (subst_instance_instance u) (subst_instance_constr u)
      (subst_instance_constr u) p
  in
  let brs' = map (map_branch (subst_instance_constr u)) brs in
  Rocq_tCase (ind, p', (subst_instance_constr u c0), brs')
| Rocq_tProj (p, c0) -> Rocq_tProj (p, (subst_instance_constr u c0))
| Rocq_tFix (mfix, idx) ->
  let mfix' =
    map (map_def (subst_instance_constr u) (subst_instance_constr u)) mfix
  in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let mfix' =
    map (map_def (subst_instance_constr u) (subst_instance_constr u)) mfix
  in
  Rocq_tCoFix (mfix', idx)
| Rocq_tArray (u', arr, def, ty) ->
  Rocq_tArray ((subst_instance_universe u u'),
    (map (subst_instance_constr u) arr), (subst_instance_constr u def),
    (subst_instance_constr u ty))
| _ -> c

(** val closedu : int -> term -> bool **)

let rec closedu k = function
| Rocq_tEvar (_, args) -> forallb (closedu k) args
| Rocq_tSort univ -> closedu_sort k univ
| Rocq_tCast (c, _, t1) -> (&&) (closedu k c) (closedu k t1)
| Rocq_tProd (_, t1, m) -> (&&) (closedu k t1) (closedu k m)
| Rocq_tLambda (_, t1, m) -> (&&) (closedu k t1) (closedu k m)
| Rocq_tLetIn (_, b, t1, b') ->
  (&&) ((&&) (closedu k b) (closedu k t1)) (closedu k b')
| Rocq_tApp (u, v) -> (&&) (closedu k u) (forallb (closedu k) v)
| Rocq_tConst (_, u) -> closedu_instance k u
| Rocq_tInd (_, u) -> closedu_instance k u
| Rocq_tConstruct (_, _, u) -> closedu_instance k u
| Rocq_tCase (_, p, c, brs) ->
  let p' = test_predicate (closedu_instance k) (closedu k) (closedu k) p in
  let brs' = forallb (test_branch (closedu k)) brs in
  (&&) ((&&) p' (closedu k c)) brs'
| Rocq_tProj (_, c) -> closedu k c
| Rocq_tFix (mfix, _) -> forallb (test_def (closedu k) (closedu k)) mfix
| Rocq_tCoFix (mfix, _) -> forallb (test_def (closedu k) (closedu k)) mfix
| Rocq_tArray (u, arr, def, ty) ->
  (&&)
    ((&&) ((&&) (closedu_universe k u) (forallb (closedu k) arr))
      (closedu k def))
    (closedu k ty)
| _ -> true

module Env =
 struct
  type context_decl = term TemplateBasicAst.context_decl

  type context = context_decl list

  (** val vass : aname -> term -> context_decl **)

  let vass na a =
    { decl_name = na; decl_body = None; decl_type = a }

  (** val vdef : aname -> term -> term -> context_decl **)

  let vdef na b a =
    { decl_name = na; decl_body = (Some b); decl_type = a }

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : term list; cstr_type : term;
                            cstr_arity : int }

  (** val cstr_name : constructor_body -> ident **)

  let cstr_name c =
    c.cstr_name

  (** val cstr_args : constructor_body -> context **)

  let cstr_args c =
    c.cstr_args

  (** val cstr_indices : constructor_body -> term list **)

  let cstr_indices c =
    c.cstr_indices

  (** val cstr_type : constructor_body -> term **)

  let cstr_type c =
    c.cstr_type

  (** val cstr_arity : constructor_body -> int **)

  let cstr_arity c =
    c.cstr_arity

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : term }

  (** val proj_name : projection_body -> ident **)

  let proj_name p =
    p.proj_name

  (** val proj_relevance : projection_body -> relevance **)

  let proj_relevance p =
    p.proj_relevance

  (** val proj_type : projection_body -> term **)

  let proj_type p =
    p.proj_type

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : term;
                              ind_kelim : allowed_eliminations;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  (** val ind_name : one_inductive_body -> ident **)

  let ind_name o =
    o.ind_name

  (** val ind_indices : one_inductive_body -> context **)

  let ind_indices o =
    o.ind_indices

  (** val ind_sort : one_inductive_body -> Sort.t **)

  let ind_sort o =
    o.ind_sort

  (** val ind_type : one_inductive_body -> term **)

  let ind_type o =
    o.ind_type

  (** val ind_kelim : one_inductive_body -> allowed_eliminations **)

  let ind_kelim o =
    o.ind_kelim

  (** val ind_ctors : one_inductive_body -> constructor_body list **)

  let ind_ctors o =
    o.ind_ctors

  (** val ind_projs : one_inductive_body -> projection_body list **)

  let ind_projs o =
    o.ind_projs

  (** val ind_relevance : one_inductive_body -> relevance **)

  let ind_relevance o =
    o.ind_relevance

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  (** val ind_finite : mutual_inductive_body -> recursivity_kind **)

  let ind_finite m =
    m.ind_finite

  (** val ind_npars : mutual_inductive_body -> int **)

  let ind_npars m =
    m.ind_npars

  (** val ind_params : mutual_inductive_body -> context **)

  let ind_params m =
    m.ind_params

  (** val ind_bodies : mutual_inductive_body -> one_inductive_body list **)

  let ind_bodies m =
    m.ind_bodies

  (** val ind_universes : mutual_inductive_body -> universes_decl **)

  let ind_universes m =
    m.ind_universes

  (** val ind_variance : mutual_inductive_body -> Variance.t list option **)

  let ind_variance m =
    m.ind_variance

  type constant_body = { cst_type : term; cst_body : term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  (** val cst_type : constant_body -> term **)

  let cst_type c =
    c.cst_type

  (** val cst_body : constant_body -> term option **)

  let cst_body c =
    c.cst_body

  (** val cst_universes : constant_body -> universes_decl **)

  let cst_universes c =
    c.cst_universes

  (** val cst_relevance : constant_body -> relevance **)

  let cst_relevance c =
    c.cst_relevance

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  (** val global_decl_rect :
      (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
      -> 'a1 **)

  let global_decl_rect constantDecl inductiveDecl = function
  | ConstantDecl c -> constantDecl c
  | InductiveDecl m -> inductiveDecl m

  (** val global_decl_rec :
      (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
      -> 'a1 **)

  let global_decl_rec constantDecl inductiveDecl = function
  | ConstantDecl c -> constantDecl c
  | InductiveDecl m -> inductiveDecl m

  (** val rocq_NoConfusionPackage_global_decl :
      global_decl rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_global_decl =
    Build_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Environment.Retroknowledge.t }

  (** val universes : global_env -> ContextSet.t **)

  let universes g =
    g.universes

  (** val declarations : global_env -> global_declarations **)

  let declarations g =
    g.declarations

  (** val retroknowledge : global_env -> Environment.Retroknowledge.t **)

  let retroknowledge g =
    g.retroknowledge

  (** val empty_global_env : global_env **)

  let empty_global_env =
    { universes = ContextSet.empty; declarations = []; retroknowledge =
      Environment.Retroknowledge.empty }

  type global_env_ext = global_env * universes_decl

  type program = global_env * term
 end

(** val tDummy : term **)

let tDummy =
  Rocq_tVar String.EmptyString

(** val mkApp : term -> term -> term **)

let mkApp t0 u =
  mkApps t0 (u :: [])

(** val isApp : term -> bool **)

let isApp = function
| Rocq_tApp (_, _) -> true
| _ -> false

(** val isLambda : term -> bool **)

let isLambda = function
| Rocq_tLambda (_, _, _) -> true
| _ -> false

type parameter_entry = { parameter_entry_type : term;
                         parameter_entry_universes : universes_entry }

(** val parameter_entry_type : parameter_entry -> term **)

let parameter_entry_type p =
  p.parameter_entry_type

(** val parameter_entry_universes : parameter_entry -> universes_entry **)

let parameter_entry_universes p =
  p.parameter_entry_universes

type definition_entry = { definition_entry_type : term option;
                          definition_entry_body : term;
                          definition_entry_universes : universes_entry;
                          definition_entry_opaque : bool }

(** val definition_entry_type : definition_entry -> term option **)

let definition_entry_type d =
  d.definition_entry_type

(** val definition_entry_body : definition_entry -> term **)

let definition_entry_body d =
  d.definition_entry_body

(** val definition_entry_universes : definition_entry -> universes_entry **)

let definition_entry_universes d =
  d.definition_entry_universes

(** val definition_entry_opaque : definition_entry -> bool **)

let definition_entry_opaque d =
  d.definition_entry_opaque

type constant_entry =
| ParameterEntry of parameter_entry
| DefinitionEntry of definition_entry

(** val constant_entry_rect :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1 **)

let constant_entry_rect parameterEntry definitionEntry = function
| ParameterEntry p -> parameterEntry p
| DefinitionEntry def -> definitionEntry def

(** val constant_entry_rec :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1 **)

let constant_entry_rec parameterEntry definitionEntry = function
| ParameterEntry p -> parameterEntry p
| DefinitionEntry def -> definitionEntry def

type one_inductive_entry = { mind_entry_typename : ident;
                             mind_entry_arity : term;
                             mind_entry_consnames : ident list;
                             mind_entry_lc : term list }

(** val mind_entry_typename : one_inductive_entry -> ident **)

let mind_entry_typename o =
  o.mind_entry_typename

(** val mind_entry_arity : one_inductive_entry -> term **)

let mind_entry_arity o =
  o.mind_entry_arity

(** val mind_entry_consnames : one_inductive_entry -> ident list **)

let mind_entry_consnames o =
  o.mind_entry_consnames

(** val mind_entry_lc : one_inductive_entry -> term list **)

let mind_entry_lc o =
  o.mind_entry_lc

type mutual_inductive_entry = { mind_entry_record : ident option option;
                                mind_entry_finite : recursivity_kind;
                                mind_entry_params : Env.context;
                                mind_entry_inds : one_inductive_entry list;
                                mind_entry_universes : universes_entry;
                                mind_entry_template : bool;
                                mind_entry_variance : Variance.t option list
                                                      option;
                                mind_entry_private : bool option }

(** val mind_entry_record : mutual_inductive_entry -> ident option option **)

let mind_entry_record m =
  m.mind_entry_record

(** val mind_entry_finite : mutual_inductive_entry -> recursivity_kind **)

let mind_entry_finite m =
  m.mind_entry_finite

(** val mind_entry_params : mutual_inductive_entry -> Env.context **)

let mind_entry_params m =
  m.mind_entry_params

(** val mind_entry_inds :
    mutual_inductive_entry -> one_inductive_entry list **)

let mind_entry_inds m =
  m.mind_entry_inds

(** val mind_entry_universes : mutual_inductive_entry -> universes_entry **)

let mind_entry_universes m =
  m.mind_entry_universes

(** val mind_entry_template : mutual_inductive_entry -> bool **)

let mind_entry_template m =
  m.mind_entry_template

(** val mind_entry_variance :
    mutual_inductive_entry -> Variance.t option list option **)

let mind_entry_variance m =
  m.mind_entry_variance

(** val mind_entry_private : mutual_inductive_entry -> bool option **)

let mind_entry_private m =
  m.mind_entry_private
