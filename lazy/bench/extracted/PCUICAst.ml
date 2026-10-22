open All_Forall
open BasicAst
open Byte
open CRelationClasses
open Classes0
open Datatypes
open EnvironmentTyping
open Kernames
open List0
open ListDef
open MRList
open MRProd
open MRReflect
open Nat0
open PCUICPrimitive
open Primitive
open Reflect
open ReflectEq
open Signature
open Specif
open UnivConstraintType
open Universes0
open Bytestring
open Config0

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type 'term app_annot_ = { aa_name : aname; aa_sdom : Sort.t;
                          aa_scod : Sort.t; aa_dom : 'term; aa_cod : 
                          'term; aa_arg : 'term }

(** val aa_name : 'a1 app_annot_ -> aname **)

let aa_name a =
  a.aa_name

(** val aa_sdom : 'a1 app_annot_ -> Sort.t **)

let aa_sdom a =
  a.aa_sdom

(** val aa_scod : 'a1 app_annot_ -> Sort.t **)

let aa_scod a =
  a.aa_scod

(** val aa_dom : 'a1 app_annot_ -> 'a1 **)

let aa_dom a =
  a.aa_dom

(** val aa_cod : 'a1 app_annot_ -> 'a1 **)

let aa_cod a =
  a.aa_cod

(** val aa_arg : 'a1 app_annot_ -> 'a1 **)

let aa_arg a =
  a.aa_arg

(** val rocq_NoConfusionPackage_app_annot_ :
    'a1 app_annot_ rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_app_annot_ =
  Build_NoConfusionPackage

(** val map_annot_k :
    (int -> 'a1 -> 'a2) -> int -> 'a1 app_annot_ -> 'a2 app_annot_ **)

let map_annot_k f k a =
  { aa_name = a.aa_name; aa_sdom = a.aa_sdom; aa_scod = a.aa_scod; aa_dom =
    (f k a.aa_dom); aa_cod = (f (Stdlib.Int.succ k) a.aa_cod); aa_arg =
    (f k a.aa_arg) }

(** val map_annot_su :
    (Sort.t -> Sort.t) -> ('a1 -> 'a2) -> 'a1 app_annot_ -> 'a2 app_annot_ **)

let map_annot_su fs f a =
  { aa_name = a.aa_name; aa_sdom = (fs a.aa_sdom); aa_scod = (fs a.aa_scod);
    aa_dom = (f a.aa_dom); aa_cod = (f a.aa_cod); aa_arg = (f a.aa_arg) }

(** val test_annot_k :
    (int -> 'a1 -> bool) -> int -> 'a1 app_annot_ -> bool **)

let test_annot_k f k a =
  (&&) ((&&) (f k a.aa_dom) (f (Stdlib.Int.succ k) a.aa_cod)) (f k a.aa_arg)

(** val test_annot_ku :
    (int -> Sort.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 app_annot_
    -> bool **)

let test_annot_ku fs f k a =
  (&&)
    ((&&) ((&&) ((&&) (fs k a.aa_sdom) (fs k a.aa_scod)) (f k a.aa_dom))
      (f k a.aa_cod))
    (f k a.aa_arg)

type 'term predicate = { pparams : 'term list; pindices : 'term list;
                         psort : Sort.t; puinst : Instance.t;
                         pcontext : (Sort.t, 'term) context_decl list;
                         preturn : 'term }

(** val pparams : 'a1 predicate -> 'a1 list **)

let pparams p =
  p.pparams

(** val pindices : 'a1 predicate -> 'a1 list **)

let pindices p =
  p.pindices

(** val psort : 'a1 predicate -> Sort.t **)

let psort p =
  p.psort

(** val puinst : 'a1 predicate -> Instance.t **)

let puinst p =
  p.puinst

(** val pcontext : 'a1 predicate -> (Sort.t, 'a1) context_decl list **)

let pcontext p =
  p.pcontext

(** val preturn : 'a1 predicate -> 'a1 **)

let preturn p =
  p.preturn

(** val rocq_NoConfusionPackage_predicate :
    'a1 predicate rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_predicate =
  Build_NoConfusionPackage

(** val map_predicate :
    (Instance.t -> Instance.t) -> (Sort.t -> Sort.t) -> ('a1 -> 'a2) -> ('a1
    -> 'a2) -> ((Sort.t, 'a1) context_decl list -> (Sort.t, 'a2) context_decl
    list) -> 'a1 predicate -> 'a2 predicate **)

let map_predicate uf sortf paramf preturnf pcontextf p =
  { pparams = (map paramf p.pparams); pindices = (map paramf p.pindices);
    psort = (sortf p.psort); puinst = (uf p.puinst); pcontext =
    (pcontextf p.pcontext); preturn = (preturnf p.preturn) }

(** val shiftf : (int -> 'a1 -> 'a2) -> int -> int -> 'a1 -> 'a2 **)

let shiftf f k k' =
  f ((+) k' k)

(** val map_predicate_k :
    (Instance.t -> Instance.t) -> (int -> 'a1 -> 'a1) -> int -> 'a1 predicate
    -> 'a1 predicate **)

let map_predicate_k uf f k p =
  { pparams = (map (f k) p.pparams); pindices = (map (f k) p.pindices);
    psort = p.psort; puinst = (uf p.puinst); pcontext = p.pcontext; preturn =
    (f ((+) (length p.pcontext) k) p.preturn) }

(** val test_predicate :
    (Instance.t -> bool) -> ('a1 -> bool) -> 'a1 predicate -> bool **)

let test_predicate instp p pred =
  (&&)
    ((&&)
      ((&&) ((&&) (instp pred.puinst) (forallb p pred.pparams))
        (forallb p pred.pindices))
      (test_context p pred.pcontext))
    (p pred.preturn)

(** val test_predicate_k :
    (Instance.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 predicate ->
    bool **)

let test_predicate_k instp p k pred =
  (&&)
    ((&&)
      ((&&) ((&&) (instp pred.puinst) (forallb (p k) pred.pparams))
        (forallb (p k) pred.pindices))
      (test_context_k p (length pred.pparams) pred.pcontext))
    (p ((+) (length pred.pcontext) k) pred.preturn)

(** val test_predicate_ku :
    (int -> Instance.t -> bool) -> (int -> Sort.t -> bool) -> (int -> 'a1 ->
    bool) -> int -> 'a1 predicate -> bool **)

let test_predicate_ku instp sortp p k pred =
  (&&)
    ((&&)
      ((&&)
        ((&&) ((&&) (instp k pred.puinst) (sortp k pred.psort))
          (forallb (p k) pred.pparams))
        (forallb (p k) pred.pindices))
      (test_context (p (length pred.puinst)) pred.pcontext))
    (p k pred.preturn)

type 'term branch = { bcontext : (Sort.t, 'term) context_decl list;
                      bbody : 'term }

(** val bcontext : 'a1 branch -> (Sort.t, 'a1) context_decl list **)

let bcontext b =
  b.bcontext

(** val bbody : 'a1 branch -> 'a1 **)

let bbody b =
  b.bbody

(** val rocq_NoConfusionPackage_branch :
    'a1 branch rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_branch =
  Build_NoConfusionPackage

(** val string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t **)

let string_of_branch f b =
  String.append (String.String (Rocq_x28, (String.String (Rocq_x5b,
    String.EmptyString))))
    (String.append
      (String.concat (String.String (Rocq_x2c, String.EmptyString))
        (map
          (let g0 =
             let f0 = fun b0 -> b0.binder_name in
             (fun x -> string_of_name (f0 x))
           in
           let f0 = fun c -> c.decl_name in (fun x -> g0 (f0 x)))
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
        (let g0 =
           let f0 = fun b0 -> b0.binder_name in
           (fun x -> string_of_name (f0 x))
         in
         let f0 = fun c -> c.decl_name in (fun x -> g0 (f0 x)))
        b.bcontext))
    (String.append (String.String (Rocq_x20, (String.String (Rocq_x3d,
      (String.String (Rocq_x3e, (String.String (Rocq_x20,
      String.EmptyString)))))))) (f b.bbody))

(** val test_branch : ('a1 -> bool) -> ('a1 -> bool) -> 'a1 branch -> bool **)

let test_branch pctx p b =
  (&&) (test_context pctx b.bcontext) (p b.bbody)

(** val test_branch_k :
    'a1 predicate -> (int -> 'a1 -> bool) -> int -> 'a1 branch -> bool **)

let test_branch_k pred p k b =
  (&&) (test_context_k p (length pred.pparams) b.bcontext)
    (p ((+) (length b.bcontext) k) b.bbody)

(** val map_branch :
    ('a1 -> 'a2) -> ((Sort.t, 'a1) context_decl list -> (Sort.t, 'a2)
    context_decl list) -> 'a1 branch -> 'a2 branch **)

let map_branch f g b =
  { bcontext = (g b.bcontext); bbody = (f b.bbody) }

(** val map_branches :
    ('a1 -> 'a2) -> ((Sort.t, 'a1) context_decl list -> (Sort.t, 'a2)
    context_decl list) -> 'a1 branch list -> 'a2 branch list **)

let map_branches f h l =
  map (map_branch f h) l

(** val map_branch_k :
    (int -> 'a1 -> 'a2) -> ((Sort.t, 'a1) context_decl list -> (Sort.t, 'a2)
    context_decl list) -> int -> 'a1 branch -> 'a2 branch **)

let map_branch_k f g k b =
  { bcontext = (g b.bcontext); bbody =
    (f ((+) (length b.bcontext) k) b.bbody) }

module Rocq__1 = struct
 type term =
 | Rocq_tRel of int
 | Rocq_tVar of ident
 | Rocq_tEvar of int * term list
 | Rocq_tSort of Sort.t
 | Rocq_tProd of aname * Sort.t * Sort.t * term * term
 | Rocq_tLambda of aname * Sort.t * Sort.t * term * term * term
 | Rocq_tLetIn of aname * Sort.t * term * term * term * term
 | Rocq_tApp of aname * Sort.t * Sort.t * term * term * term * term
 | Rocq_tConst of kername * Instance.t
 | Rocq_tInd of inductive * Instance.t * term list
 | Rocq_tConstruct of inductive * int * Instance.t * term list
 | Rocq_tCase of case_info * term predicate * term * term branch list
 | Rocq_tProj of projection * Instance.t * term list * Sort.t * term
 | Rocq_tFix of (Sort.t, term) mfixpoint * int
 | Rocq_tCoFix of (Sort.t, term) mfixpoint * int
 | Rocq_tPrim of term prim_val
end
include Rocq__1

(** val term_rect :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> 'a1)
    -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> term -> 'a1 -> 'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1
    -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 -> 'a1) -> (kername ->
    Instance.t -> 'a1) -> (inductive -> Instance.t -> term list -> 'a1) ->
    (inductive -> int -> Instance.t -> term list -> 'a1) -> (case_info ->
    term predicate -> term -> 'a1 -> term branch list -> 'a1) -> (projection
    -> Instance.t -> term list -> Sort.t -> term -> 'a1 -> 'a1) -> ((Sort.t,
    term) mfixpoint -> int -> 'a1) -> ((Sort.t, term) mfixpoint -> int ->
    'a1) -> (term prim_val -> 'a1) -> term -> 'a1 **)

let rec term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim = function
| Rocq_tRel n -> tRel0 n
| Rocq_tVar i -> tVar i
| Rocq_tEvar (n, l) -> tEvar n l
| Rocq_tSort u -> tSort0 u
| Rocq_tProd (na, sA, sB, a, b) ->
  tProd0 na sA sB a
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
| Rocq_tLambda (na, sA, sB, a, b, t1) ->
  tLambda0 na sA sB a
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    t1
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t1)
| Rocq_tLetIn (na, sB, b, b0, t1, t2) ->
  tLetIn0 na sB b
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    b0
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b0)
    t1
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t1)
    t2
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t2)
| Rocq_tApp (na, sA, sB, a, b, u, v) ->
  tApp na sA sB a
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    u
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim u)
    v
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim v)
| Rocq_tConst (k, ui) -> tConst k ui
| Rocq_tInd (ind, ui, args) -> tInd0 ind ui args
| Rocq_tConstruct (ind, n, ui, args) -> tConstruct ind n ui args
| Rocq_tCase (indn, p, c, brs) ->
  tCase indn p c
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim c)
    brs
| Rocq_tProj (p, ui, params, s, c) ->
  tProj0 p ui params s c
    (term_rect tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim c)
| Rocq_tFix (mfix, idx) -> tFix mfix idx
| Rocq_tCoFix (mfix, idx) -> tCoFix mfix idx
| Rocq_tPrim prim -> tPrim prim

(** val term_rec :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> 'a1)
    -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> term -> 'a1 -> 'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1
    -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 -> 'a1) -> (kername ->
    Instance.t -> 'a1) -> (inductive -> Instance.t -> term list -> 'a1) ->
    (inductive -> int -> Instance.t -> term list -> 'a1) -> (case_info ->
    term predicate -> term -> 'a1 -> term branch list -> 'a1) -> (projection
    -> Instance.t -> term list -> Sort.t -> term -> 'a1 -> 'a1) -> ((Sort.t,
    term) mfixpoint -> int -> 'a1) -> ((Sort.t, term) mfixpoint -> int ->
    'a1) -> (term prim_val -> 'a1) -> term -> 'a1 **)

let rec term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim = function
| Rocq_tRel n -> tRel0 n
| Rocq_tVar i -> tVar i
| Rocq_tEvar (n, l) -> tEvar n l
| Rocq_tSort u -> tSort0 u
| Rocq_tProd (na, sA, sB, a, b) ->
  tProd0 na sA sB a
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
| Rocq_tLambda (na, sA, sB, a, b, t1) ->
  tLambda0 na sA sB a
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    t1
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t1)
| Rocq_tLetIn (na, sB, b, b0, t1, t2) ->
  tLetIn0 na sB b
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    b0
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b0)
    t1
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t1)
    t2
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim t2)
| Rocq_tApp (na, sA, sB, a, b, u, v) ->
  tApp na sA sB a
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim a)
    b
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim b)
    u
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim u)
    v
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim v)
| Rocq_tConst (k, ui) -> tConst k ui
| Rocq_tInd (ind, ui, args) -> tInd0 ind ui args
| Rocq_tConstruct (ind, n, ui, args) -> tConstruct ind n ui args
| Rocq_tCase (indn, p, c, brs) ->
  tCase indn p c
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim c)
    brs
| Rocq_tProj (p, ui, params, s, c) ->
  tProj0 p ui params s c
    (term_rec tRel0 tVar tEvar tSort0 tProd0 tLambda0 tLetIn0 tApp tConst
      tInd0 tConstruct tCase tProj0 tFix tCoFix tPrim c)
| Rocq_tFix (mfix, idx) -> tFix mfix idx
| Rocq_tCoFix (mfix, idx) -> tCoFix mfix idx
| Rocq_tPrim prim -> tPrim prim

(** val rocq_NoConfusionPackage_term : term rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_term =
  Build_NoConfusionPackage

(** val mkApp : term app_annot_ -> term -> term **)

let mkApp u t0 =
  Rocq_tApp (u.aa_name, u.aa_sdom, u.aa_scod, u.aa_dom, u.aa_cod, t0,
    u.aa_arg)

(** val mkApps : term -> term app_annot_ list -> term **)

let rec mkApps t0 = function
| [] -> t0
| u :: us0 -> mkApps (mkApp u t0) us0

(** val isApp : term -> bool **)

let isApp = function
| Rocq_tApp (_, _, _, _, _, _, _) -> true
| _ -> false

(** val isLambda : term -> bool **)

let isLambda = function
| Rocq_tLambda (_, _, _, _, _, _) -> true
| _ -> false

(** val lift : int -> int -> term -> term **)

let rec lift n k t0 = match t0 with
| Rocq_tRel i ->
  Rocq_tRel (if (fun (n : int) (m : int) -> n <= m) k i then (+) n i else i)
| Rocq_tEvar (ev, args) -> Rocq_tEvar (ev, (map (lift n k) args))
| Rocq_tProd (na, sA, sB, a, b) ->
  Rocq_tProd (na, sA, sB, (lift n k a), (lift n (Stdlib.Int.succ k) b))
| Rocq_tLambda (na, sA, sB, t1, c, m) ->
  Rocq_tLambda (na, sA, sB, (lift n k t1), (lift n (Stdlib.Int.succ k) c),
    (lift n (Stdlib.Int.succ k) m))
| Rocq_tLetIn (na, sB, b, t1, b', t2) ->
  Rocq_tLetIn (na, sB, (lift n k b), (lift n k t1),
    (lift n (Stdlib.Int.succ k) b'), (lift n (Stdlib.Int.succ k) t2))
| Rocq_tApp (na, sA, sB, a, b, u, v) ->
  Rocq_tApp (na, sA, sB, (lift n k a), (lift n (Stdlib.Int.succ k) b),
    (lift n k u), (lift n k v))
| Rocq_tInd (ind, ui, args) -> Rocq_tInd (ind, ui, (map (lift n k) args))
| Rocq_tConstruct (ind, c, ui, args) ->
  Rocq_tConstruct (ind, c, ui, (map (lift n k) args))
| Rocq_tCase (ind, p, c, brs) ->
  let p' = map_predicate_k (Obj.magic id) (lift n) k p in
  let brs' = map (map_branch_k (lift n) (Obj.magic id) k) brs in
  Rocq_tCase (ind, p', (lift n k c), brs')
| Rocq_tProj (p, ui, pars, s, c) ->
  Rocq_tProj (p, ui, (map (lift n k) pars), s, (lift n k c))
| Rocq_tFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (lift n k) (lift n k')) mfix in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (lift n k) (lift n k')) mfix in
  Rocq_tCoFix (mfix', idx)
| Rocq_tPrim p -> Rocq_tPrim (mapu_prim (Obj.magic id) (lift n k) p)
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
| Rocq_tProd (na, sA, sB, a, b) ->
  Rocq_tProd (na, sA, sB, (subst s k a), (subst s (Stdlib.Int.succ k) b))
| Rocq_tLambda (na, sA, sB, t0, c, m) ->
  Rocq_tLambda (na, sA, sB, (subst s k t0), (subst s (Stdlib.Int.succ k) c),
    (subst s (Stdlib.Int.succ k) m))
| Rocq_tLetIn (na, sB, b, ty, b', t0) ->
  Rocq_tLetIn (na, sB, (subst s k b), (subst s k ty),
    (subst s (Stdlib.Int.succ k) b'), (subst s (Stdlib.Int.succ k) t0))
| Rocq_tApp (na, sA, sB, a, b, u0, v) ->
  Rocq_tApp (na, sA, sB, (subst s k a), (subst s (Stdlib.Int.succ k) b),
    (subst s k u0), (subst s k v))
| Rocq_tInd (ind, ui, args) -> Rocq_tInd (ind, ui, (map (subst s k) args))
| Rocq_tConstruct (ind, c, ui, args) ->
  Rocq_tConstruct (ind, c, ui, (map (subst s k) args))
| Rocq_tCase (ind, p, c, brs) ->
  let p' = map_predicate_k (Obj.magic id) (subst s) k p in
  let brs' = map (map_branch_k (subst s) (Obj.magic id) k) brs in
  Rocq_tCase (ind, p', (subst s k c), brs')
| Rocq_tProj (p, ui, pars, sp, c) ->
  Rocq_tProj (p, ui, (map (subst s k) pars), sp, (subst s k c))
| Rocq_tFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (subst s k) (subst s k')) mfix in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let k' = (+) (length mfix) k in
  let mfix' = map (map_def (subst s k) (subst s k')) mfix in
  Rocq_tCoFix (mfix', idx)
| Rocq_tPrim p -> Rocq_tPrim (mapu_prim (Obj.magic id) (subst s k) p)
| _ -> u

(** val subst1 : term -> int -> term -> term **)

let subst1 t0 k u =
  subst (t0 :: []) k u

(** val closedn : int -> term -> bool **)

let rec closedn k = function
| Rocq_tRel i -> (fun (n : int) (m : int) -> n < m) i k
| Rocq_tEvar (_, args) -> forallb (closedn k) args
| Rocq_tProd (_, _, _, t1, m) ->
  (&&) (closedn k t1) (closedn (Stdlib.Int.succ k) m)
| Rocq_tLambda (_, _, _, t1, c, m) ->
  (&&) ((&&) (closedn k t1) (closedn (Stdlib.Int.succ k) c))
    (closedn (Stdlib.Int.succ k) m)
| Rocq_tLetIn (_, _, b, t1, b', t2) ->
  (&&)
    ((&&) ((&&) (closedn k b) (closedn k t1))
      (closedn (Stdlib.Int.succ k) b'))
    (closedn (Stdlib.Int.succ k) t2)
| Rocq_tApp (_, _, _, a, b, u, v) ->
  (&&)
    ((&&) ((&&) (closedn k a) (closedn (Stdlib.Int.succ k) b)) (closedn k u))
    (closedn k v)
| Rocq_tInd (_, _, args) -> forallb (closedn k) args
| Rocq_tConstruct (_, _, _, args) -> forallb (closedn k) args
| Rocq_tCase (_, p, c, brs) ->
  let p' = test_predicate_k (fun _ -> true) closedn k p in
  let brs' = forallb (test_branch_k p closedn k) brs in
  (&&) ((&&) p' (closedn k c)) brs'
| Rocq_tProj (_, _, pars, _, c) ->
  (&&) (forallb (closedn k) pars) (closedn k c)
| Rocq_tFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (closedn k) (closedn k')) mfix
| Rocq_tCoFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (closedn k) (closedn k')) mfix
| Rocq_tPrim p -> test_prim (closedn k) p
| _ -> true

(** val test_context_nlict :
    (term -> bool) -> (Sort.t, term) context_decl list -> bool **)

let rec test_context_nlict test = function
| [] -> true
| d :: bcontext1 ->
  (&&) ((&&) (test_context_nlict test bcontext1) (test d.decl_type))
    (match d.decl_body with
     | Some _ -> false
     | None -> true)

(** val test_branch_nlict : (term -> bool) -> term branch -> bool **)

let test_branch_nlict test b =
  (&&) (test_context_nlict test b.bcontext) (test b.bbody)

(** val test_branches_nlict : (term -> bool) -> term branch list -> bool **)

let test_branches_nlict test brs =
  forallb (test_branch_nlict test) brs

(** val nlict : term -> bool **)

let rec nlict = function
| Rocq_tEvar (_, args) -> forallb nlict args
| Rocq_tProd (_, _, _, t1, m) -> (&&) (nlict t1) (nlict m)
| Rocq_tLambda (_, _, _, t1, c, m) ->
  (&&) ((&&) (nlict t1) (nlict c)) (nlict m)
| Rocq_tLetIn (_, _, b, t1, b', t2) ->
  (&&) ((&&) ((&&) (nlict b) (nlict t1)) (nlict b')) (nlict t2)
| Rocq_tApp (_, _, _, a, b, u, v) ->
  (&&) ((&&) ((&&) (nlict a) (nlict b)) (nlict u)) (nlict v)
| Rocq_tInd (_, _, args) -> forallb nlict args
| Rocq_tConstruct (_, _, _, args) -> forallb nlict args
| Rocq_tCase (_, p, c, brs) ->
  let p' = test_predicate_k (fun _ -> true) (fun _ -> nlict) 0 p in
  let brs' = test_branches_nlict nlict brs in (&&) ((&&) p' (nlict c)) brs'
| Rocq_tProj (_, _, pars, _, c) -> (&&) (forallb nlict pars) (nlict c)
| Rocq_tFix (mfix, _) -> forallb (test_def nlict nlict) mfix
| Rocq_tCoFix (mfix, _) -> forallb (test_def nlict nlict) mfix
| Rocq_tPrim p -> test_prim nlict p
| _ -> true

(** val noccur_between : int -> int -> term -> bool **)

let rec noccur_between k n = function
| Rocq_tRel i ->
  (||) ((fun (n : int) (m : int) -> n < m) i k)
    ((fun (n : int) (m : int) -> n <= m) ((+) k n) i)
| Rocq_tEvar (_, args) -> forallb (noccur_between k n) args
| Rocq_tProd (_, _, _, t1, m) ->
  (&&) (noccur_between k n t1) (noccur_between (Stdlib.Int.succ k) n m)
| Rocq_tLambda (_, _, _, t1, c, m) ->
  (&&)
    ((&&) (noccur_between k n t1) (noccur_between (Stdlib.Int.succ k) n c))
    (noccur_between (Stdlib.Int.succ k) n m)
| Rocq_tLetIn (_, _, b, t1, b', t2) ->
  (&&)
    ((&&) ((&&) (noccur_between k n b) (noccur_between k n t1))
      (noccur_between (Stdlib.Int.succ k) n b'))
    (noccur_between (Stdlib.Int.succ k) n t2)
| Rocq_tApp (_, _, _, a, b, u, v) ->
  (&&)
    ((&&)
      ((&&) (noccur_between k n a) (noccur_between (Stdlib.Int.succ k) n b))
      (noccur_between k n u))
    (noccur_between k n v)
| Rocq_tInd (_, _, args) -> forallb (noccur_between k n) args
| Rocq_tConstruct (_, _, _, args) -> forallb (noccur_between k n) args
| Rocq_tCase (_, p, c, brs) ->
  let p' =
    test_predicate_k (fun _ -> true) (fun k' -> noccur_between k' n) k p
  in
  let brs' = forallb (test_branch_k p (fun k0 -> noccur_between k0 n) k) brs
  in
  (&&) ((&&) p' (noccur_between k n c)) brs'
| Rocq_tProj (_, _, pars, _, c) ->
  (&&) (forallb (noccur_between k n) pars) (noccur_between k n c)
| Rocq_tFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
| Rocq_tCoFix (mfix, _) ->
  let k' = (+) (length mfix) k in
  forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
| Rocq_tPrim p -> test_prim (noccur_between k n) p
| _ -> true

(** val subst_instance_constr : term rocq_UnivSubst **)

let rec subst_instance_constr u c = match c with
| Rocq_tEvar (ev, args) ->
  Rocq_tEvar (ev, (map (subst_instance_constr u) args))
| Rocq_tSort s -> Rocq_tSort (subst_instance_sort u s)
| Rocq_tProd (na, sA, sB, a, b) ->
  Rocq_tProd (na, (subst_instance_sort u sA), (subst_instance_sort u sB),
    (subst_instance_constr u a), (subst_instance_constr u b))
| Rocq_tLambda (na, sA, sB, t0, c0, m) ->
  Rocq_tLambda (na, (subst_instance_sort u sA), (subst_instance_sort u sB),
    (subst_instance_constr u t0), (subst_instance_constr u c0),
    (subst_instance_constr u m))
| Rocq_tLetIn (na, sB, b, ty, b', t0) ->
  Rocq_tLetIn (na, (subst_instance_sort u sB), (subst_instance_constr u b),
    (subst_instance_constr u ty), (subst_instance_constr u b'),
    (subst_instance_constr u t0))
| Rocq_tApp (na, sA, sB, a, b, f, v) ->
  Rocq_tApp (na, (subst_instance_sort u sA), (subst_instance_sort u sB),
    (subst_instance_constr u a), (subst_instance_constr u b),
    (subst_instance_constr u f), (subst_instance_constr u v))
| Rocq_tConst (c0, u') -> Rocq_tConst (c0, (subst_instance_instance u u'))
| Rocq_tInd (i, u', args) ->
  Rocq_tInd (i, (subst_instance_instance u u'),
    (map (subst_instance_constr u) args))
| Rocq_tConstruct (ind, k, u', args) ->
  Rocq_tConstruct (ind, k, (subst_instance_instance u u'),
    (map (subst_instance_constr u) args))
| Rocq_tCase (ind, p, c0, brs) ->
  let p' =
    map_predicate (subst_instance_instance u) (subst_instance_sort u)
      (subst_instance_constr u) (subst_instance_constr u) (Obj.magic id) p
  in
  let brs' = map (map_branch (subst_instance_constr u) (Obj.magic id)) brs in
  Rocq_tCase (ind, p', (subst_instance_constr u c0), brs')
| Rocq_tProj (p, ui, pars, s, c0) ->
  Rocq_tProj (p, (subst_instance_instance u ui),
    (map (subst_instance_constr u) pars), (subst_instance_sort u s),
    (subst_instance_constr u c0))
| Rocq_tFix (mfix, idx) ->
  let mfix' =
    map
      (map_def_su (subst_instance_sort u) (subst_instance_constr u)
        (subst_instance_constr u))
      mfix
  in
  Rocq_tFix (mfix', idx)
| Rocq_tCoFix (mfix, idx) ->
  let mfix' =
    map
      (map_def_su (subst_instance_sort u) (subst_instance_constr u)
        (subst_instance_constr u))
      mfix
  in
  Rocq_tCoFix (mfix', idx)
| Rocq_tPrim p ->
  Rocq_tPrim
    (mapu_prim (subst_instance_universe u) (subst_instance_constr u) p)
| _ -> c

(** val subst_instance_annot : term app_annot_ rocq_UnivSubst **)

let subst_instance_annot u =
  map_annot_su (subst_instance_sort u) (subst_instance_constr u)

(** val closedu : int -> term -> bool **)

let rec closedu k = function
| Rocq_tEvar (_, args) -> forallb (closedu k) args
| Rocq_tSort s -> closedu_sort k s
| Rocq_tProd (_, sA, sB, t1, m) ->
  (&&) ((&&) ((&&) (closedu_sort k sA) (closedu_sort k sB)) (closedu k t1))
    (closedu k m)
| Rocq_tLambda (_, sA, sB, t1, c, m) ->
  (&&)
    ((&&)
      ((&&) ((&&) (closedu_sort k sA) (closedu_sort k sB)) (closedu k t1))
      (closedu k c))
    (closedu k m)
| Rocq_tLetIn (_, sB, b, t1, b', t2) ->
  (&&)
    ((&&) ((&&) ((&&) (closedu_sort k sB) (closedu k b)) (closedu k t1))
      (closedu k b'))
    (closedu k t2)
| Rocq_tApp (_, sA, sB, a, b, u, v) ->
  (&&)
    ((&&)
      ((&&)
        ((&&) ((&&) (closedu_sort k sA) (closedu_sort k sB)) (closedu k a))
        (closedu k b))
      (closedu k u))
    (closedu k v)
| Rocq_tConst (_, u) -> closedu_instance k u
| Rocq_tInd (_, u, args) ->
  (&&) (closedu_instance k u) (forallb (closedu k) args)
| Rocq_tConstruct (_, _, u, args) ->
  (&&) (closedu_instance k u) (forallb (closedu k) args)
| Rocq_tCase (_, p, c, brs) ->
  let p' = test_predicate_ku closedu_instance closedu_sort closedu k p in
  let brs' = forallb (test_branch (closedu (length p.puinst)) (closedu k)) brs
  in
  (&&) ((&&) p' (closedu k c)) brs'
| Rocq_tProj (_, ui, pars, s, c) ->
  (&&)
    ((&&) ((&&) (closedu_instance k ui) (closedu_sort k s))
      (forallb (closedu k) pars))
    (closedu k c)
| Rocq_tFix (mfix, _) ->
  forallb (fun d ->
    (&&) (closedu_sort k d.dsort) (test_def (closedu k) (closedu k) d)) mfix
| Rocq_tCoFix (mfix, _) ->
  forallb (fun d ->
    (&&) (closedu_sort k d.dsort) (test_def (closedu k) (closedu k) d)) mfix
| Rocq_tPrim p -> test_primu (closedu_universe k) (closedu k) p
| _ -> true

(** val no_ind_occ : kername -> term -> bool **)

let rec no_ind_occ kn = function
| Rocq_tEvar (_, args) -> forallb (no_ind_occ kn) args
| Rocq_tProd (_, _, _, a, b) -> (&&) (no_ind_occ kn a) (no_ind_occ kn b)
| Rocq_tLambda (_, _, _, a, _, t1) ->
  (&&) (no_ind_occ kn a) (no_ind_occ kn t1)
| Rocq_tLetIn (_, _, b, b0, t1, _) ->
  (&&) ((&&) (no_ind_occ kn b) (no_ind_occ kn b0)) (no_ind_occ kn t1)
| Rocq_tApp (_, _, _, _, _, u, v) -> (&&) (no_ind_occ kn u) (no_ind_occ kn v)
| Rocq_tInd (ind, _, args) ->
  (&&) (negb (Kername.reflect_kername kn ind.inductive_mind))
    (forallb (no_ind_occ kn) args)
| Rocq_tConstruct (ind, _, _, args) ->
  (&&) (negb (Kername.reflect_kername kn ind.inductive_mind))
    (forallb (no_ind_occ kn) args)
| Rocq_tCase (ci, p, c, brs) ->
  (&&)
    ((&&)
      ((&&)
        ((&&) (negb (Kername.reflect_kername kn ci.ci_ind.inductive_mind))
          (forallb (no_ind_occ kn) p.pparams))
        (no_ind_occ kn p.preturn))
      (no_ind_occ kn c))
    (forallb (fun b -> no_ind_occ kn b.bbody) brs)
| Rocq_tProj (p, _, _, _, c) ->
  (&&) (negb (Kername.reflect_kername kn p.proj_ind.inductive_mind))
    (no_ind_occ kn c)
| Rocq_tFix (mfix, _) ->
  forallb (test_def (no_ind_occ kn) (no_ind_occ kn)) mfix
| Rocq_tCoFix (mfix, _) ->
  forallb (test_def (no_ind_occ kn) (no_ind_occ kn)) mfix
| Rocq_tPrim p -> test_prim (no_ind_occ kn) p
| _ -> true

module PCUICTerm =
 struct
  type term = Rocq__1.term

  type app_annot = Rocq__1.term app_annot_

  (** val mk_app_annot :
      aname -> Sort.t -> Sort.t -> term -> term -> term -> term app_annot_ **)

  let mk_app_annot x x0 x1 x2 x3 x4 =
    { aa_name = x; aa_sdom = x0; aa_scod = x1; aa_dom = x2; aa_cod = x3;
      aa_arg = x4 }

  (** val aa_arg : term app_annot_ -> term **)

  let aa_arg a =
    a.aa_arg

  (** val map_annot_k :
      (int -> term -> term) -> int -> term app_annot_ -> term app_annot_ **)

  let map_annot_k =
    map_annot_k

  (** val test_annot_k :
      (int -> term -> bool) -> int -> term app_annot_ -> bool **)

  let test_annot_k =
    test_annot_k

  (** val subst_instance_annot : app_annot rocq_UnivSubst **)

  let subst_instance_annot =
    subst_instance_annot

  (** val tRel : int -> Rocq__1.term **)

  let tRel x =
    Rocq_tRel x

  (** val tSort : Sort.t -> Rocq__1.term **)

  let tSort x =
    Rocq_tSort x

  (** val tProd :
      aname -> Sort.t -> Sort.t -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term **)

  let tProd x x0 x1 x2 x3 =
    Rocq_tProd (x, x0, x1, x2, x3)

  (** val tLambda :
      aname -> Sort.t -> Sort.t -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term -> Rocq__1.term **)

  let tLambda x x0 x1 x2 x3 x4 =
    Rocq_tLambda (x, x0, x1, x2, x3, x4)

  (** val tLetIn :
      aname -> Sort.t -> Rocq__1.term -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term -> Rocq__1.term **)

  let tLetIn x x0 x1 x2 x3 x4 =
    Rocq_tLetIn (x, x0, x1, x2, x3, x4)

  (** val tInd :
      inductive -> Instance.t -> Rocq__1.term list -> Rocq__1.term **)

  let tInd x x0 x1 =
    Rocq_tInd (x, x0, x1)

  (** val tProj :
      projection -> Instance.t -> Rocq__1.term list -> Sort.t -> Rocq__1.term
      -> Rocq__1.term **)

  let tProj x x0 x1 x2 x3 =
    Rocq_tProj (x, x0, x1, x2, x3)

  (** val mkApps :
      Rocq__1.term -> Rocq__1.term app_annot_ list -> Rocq__1.term **)

  let mkApps =
    mkApps

  (** val lift : int -> int -> Rocq__1.term -> Rocq__1.term **)

  let lift =
    lift

  (** val subst : Rocq__1.term list -> int -> Rocq__1.term -> Rocq__1.term **)

  let subst =
    subst

  (** val closedn : int -> Rocq__1.term -> bool **)

  let closedn =
    closedn

  (** val noccur_between : int -> int -> Rocq__1.term -> bool **)

  let noccur_between =
    noccur_between

  (** val no_ind_occ : kername -> Rocq__1.term -> bool **)

  let no_ind_occ =
    no_ind_occ

  (** val subst_instance_constr : term rocq_UnivSubst **)

  let subst_instance_constr =
    subst_instance subst_instance_constr
 end

module PCUICEnvironment = Environment.Environment(PCUICTerm)

(** val destArity :
    (Sort.t, term) context_decl list -> term -> ((Sort.t, term) context_decl
    list * Sort.t) option **)

let rec destArity _UU0393_ = function
| Rocq_tSort s -> Some (_UU0393_, s)
| Rocq_tProd (na, sA, _, a, b) ->
  destArity (snoc _UU0393_ (PCUICEnvironment.vass na sA a)) b
| Rocq_tLetIn (na, sB, b, b0, t1, _) ->
  destArity (snoc _UU0393_ (PCUICEnvironment.vdef na sB b b0)) t1
| _ -> None

(** val type_of_constructor :
    PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.constructor_body -> (inductive * int) -> Instance.t ->
    term **)

let type_of_constructor _ cdecl _ u =
  subst_instance subst_instance_constr u (PCUICEnvironment.cstr_type cdecl)

module PCUICTermUtils =
 struct
  (** val destArity :
      (Sort.t, term) context_decl list -> term -> ((Sort.t, term)
      context_decl list * Sort.t) option **)

  let destArity =
    destArity
 end

module PCUICEnvTyping = EnvTyping(PCUICTerm)(PCUICEnvironment)(PCUICTermUtils)

module PCUICConversion =
 Conversion(PCUICTerm)(PCUICEnvironment)(PCUICTermUtils)(PCUICEnvTyping)

(** val context_reflect :
    term rocq_ReflectEq -> (Sort.t, term) context_decl list rocq_ReflectEq **)

let context_reflect h =
  reflect_list (eq_decl_reflect (Sort.reflect_eq_sort Universe.reflect_eq) h)

(** val string_of_predicate :
    ('a1 -> String.t) -> 'a1 predicate -> String.t **)

let string_of_predicate f p =
  String.append (String.String (Rocq_x28, String.EmptyString))
    (String.append (String.String (Rocq_x28, String.EmptyString))
      (String.append
        (String.concat (String.String (Rocq_x2c, String.EmptyString))
          (map f p.pparams))
        (String.append (String.String (Rocq_x29, String.EmptyString))
          (String.append (String.String (Rocq_x2c, (String.String (Rocq_x28,
            String.EmptyString))))
            (String.append
              (String.concat (String.String (Rocq_x2c, String.EmptyString))
                (map f p.pindices))
              (String.append (String.String (Rocq_x29, String.EmptyString))
                (String.append (String.String (Rocq_x2c, String.EmptyString))
                  (String.append (string_of_universe_instance p.puinst)
                    (String.append (String.String (Rocq_x2c, (String.String
                      (Rocq_x28, String.EmptyString))))
                      (String.append
                        (String.concat (String.String (Rocq_x2c,
                          String.EmptyString))
                          (map
                            (let g0 =
                               let f0 = fun b -> b.binder_name in
                               (fun x -> string_of_name (f0 x))
                             in
                             let f0 = fun c -> c.decl_name in
                             (fun x -> g0 (f0 x)))
                            p.pcontext))
                        (String.append (String.String (Rocq_x29,
                          String.EmptyString))
                          (String.append (String.String (Rocq_x2c,
                            String.EmptyString))
                            (String.append (f p.preturn) (String.String
                              (Rocq_x29, String.EmptyString)))))))))))))))

(** val eqb_app_annot_gen :
    (Sort.t -> Sort.t -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1 app_annot_ ->
    'a1 app_annot_ -> bool **)

let eqb_app_annot_gen eqsort eqterm a a' =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (reflect_aname a.aa_name a'.aa_name)
            (eqsort a.aa_sdom a'.aa_sdom))
          (eqsort a.aa_scod a'.aa_scod))
        (eqterm a.aa_dom a'.aa_dom))
      (eqterm a.aa_cod a'.aa_cod))
    (eqterm a.aa_arg a'.aa_arg)

(** val eqb_predicate_gen :
    (Instance.t -> Instance.t -> bool) -> (Sort.t -> Sort.t -> bool) ->
    ((Sort.t, term) context_decl -> (Sort.t, term) context_decl -> bool) ->
    (term -> term -> bool) -> term predicate -> term predicate -> bool **)

let eqb_predicate_gen eqb_univ_instance eqsort eqdecl eqterm p p' =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (forallb2 eqterm p.pparams p'.pparams)
            (forallb2 eqterm p.pindices p'.pindices))
          (eqsort p.psort p'.psort))
        (eqb_univ_instance p.puinst p'.puinst))
      (forallb2 eqdecl p.pcontext p'.pcontext))
    (eqterm p.preturn p'.preturn)

(** val eqb_predicate :
    (term -> term -> bool) -> term predicate -> term predicate -> bool **)

let eqb_predicate eqterm p p' =
  eqb_predicate_gen (reflect_list Universe.reflect_eq)
    (Sort.reflect_eq_sort Universe.reflect_eq)
    (eqb_context_decl (Sort.reflect_eq_sort Universe.reflect_eq) eqterm)
    eqterm p p'

type ('term, 'p) on_annot = 'p * ('p * 'p)

type ('term, 'p) on_annot_k = 'p * ('p * 'p)

type 'p tCasePredProp_k =
  (term, 'p) rocq_All * ((term, 'p) rocq_All * ((Sort.t, term, 'p)
  onctx_k * 'p))

type ('term, 'pparams, 'preturn) tCasePredProp =
  ('term, 'pparams) rocq_All * (('term, 'pparams) rocq_All * (((Sort.t,
  'term) context_decl, (Sort.t, 'term, 'pparams) ondecl) rocq_All * 'preturn))

(** val test_prim_primProp :
    ('a1 -> bool) -> 'a1 prim_val -> ('a1, __) tPrimProp **)

let test_prim_primProp p = function
| Rocq_existT (_, p1) ->
  (match p1 with
   | Rocq_primArrayModel a ->
     let _UU2017_evar_0_UU2017_ = fun _ _ -> (__, (__,
       (forallb_All p a.array_value)))
     in
     Obj.magic _UU2017_evar_0_UU2017_ __ __
   | _ -> Obj.magic ())

(** val tPrimProp_impl :
    'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1 -> 'a2 -> 'a3) -> ('a1, 'a3)
    tPrimProp **)

let tPrimProp_impl p hp hpq =
  let Rocq_existT (_, p0) = p in
  (match p0 with
   | Rocq_primArrayModel a ->
     let (a0, b) = Obj.magic hp in
     let (a1, b0) = b in
     Obj.magic ((hpq a.array_type a0), ((hpq a.array_default a1),
       (rocq_All_impl a.array_value b0 hpq)))
   | _ -> hp)

(** val tPrimProp_prod :
    'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a3) tPrimProp -> ('a1,
    'a2 * 'a3) tPrimProp **)

let tPrimProp_prod p h h0 =
  let Rocq_existT (_, p0) = p in
  (match p0 with
   | Rocq_primArrayModel a ->
     let (a0, b) = Obj.magic h in
     let (a1, b0) = Obj.magic h0 in
     let (a2, b1) = b in
     let (a3, b2) = b0 in
     Obj.magic ((a0, a1), ((a2, a3), (rocq_All_prod a.array_value b1 b2)))
   | _ -> h0)

(** val primProp_map :
    ('a1 -> 'a1) -> 'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a2)
    tPrimProp **)

let primProp_map f p h =
  let Rocq_existT (_, p0) = p in
  (match p0 with
   | Rocq_primArrayModel a ->
     let (a0, b) = Obj.magic h in
     let (a1, b0) = b in
     Obj.magic (a0, (a1, (rocq_All_map f a.array_value b0)))
   | _ -> h)

(** val primProp_map_inv :
    ('a1 -> 'a1) -> 'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a2)
    tPrimProp **)

let primProp_map_inv f p h =
  let Rocq_existT (_, p0) = p in
  (match p0 with
   | Rocq_primArrayModel a ->
     let (a0, b) = Obj.magic h in
     let (a1, b0) = b in
     Obj.magic (a0, (a1, (rocq_All_map_inv f a.array_value b0)))
   | _ -> h)

type ('a, 'p) tCaseBrsProp =
  ('a branch, ((Sort.t, 'a) context_decl, (Sort.t, 'a, 'p) ondecl)
  rocq_All * 'p) rocq_All

type 'p tCaseBrsProp_k =
  (term branch, (Sort.t, term, 'p) onctx_k * 'p) rocq_All

(** val onctx_k_rev :
    int -> PCUICEnvironment.context -> ((Sort.t, term, 'a1) onctx_k,
    ((Sort.t, term) context_decl, (Sort.t, term, 'a1) ondecl) rocq_Alli) iffT **)

let onctx_k_rev _ ctx =
  ((fun hi ->
    forall_nth_error_Alli 0 (rev ctx) (fun i x _ ->
      rocq_Alli_nth_error 0 ctx (sub (length ctx) (Stdlib.Int.succ i)) x hi)),
    (fun hi ->
    forall_nth_error_Alli 0 ctx (fun i x _ ->
      rocq_Alli_rev_nth_error ctx i x hi)))

(** val onctx_k_shift :
    int -> PCUICEnvironment.context -> (Sort.t, term, 'a1) onctx_k ->
    (Sort.t, term, 'a1) onctx_k **)

let onctx_k_shift k ctx hi =
  let x = let (x, _) = onctx_k_rev k ctx in x in
  let hi0 = x hi in
  let (_, x0) = onctx_k_rev 0 ctx in
  x0 (rocq_Alli_impl (rev ctx) 0 hi0 (fun _ _ x1 -> x1))

(** val onctx_k_P :
    (int -> term -> bool) -> int -> PCUICEnvironment.context -> (int -> term
    -> 'a1 reflectT) -> (Sort.t, term, 'a1) onctx_k reflectT **)

let onctx_k_P p k ctx hP =
  equiv_reflectT (test_context_k p k ctx) (fun _ ->
    let (_, x) = onctx_k_rev k ctx in
    x
      (let rec f = function
       | [] -> Alli_nil
       | a :: l0 ->
         rocq_Alli_app_inv (rev l0) (a :: []) 0 (f l0) (Alli_cons (a, [],
           (elimT (test_decl (p ((+) (length l0) k)) a)
             (ondeclP (p ((+) (length l0) k)) a (hP ((+) (length l0) k)))),
           Alli_nil))
       in f ctx))

module PCUICLookup = Lookup(PCUICTerm)(PCUICEnvironment)

(** val lookup_constant_gen :
    (kername -> PCUICEnvironment.global_decl option) -> kername ->
    PCUICEnvironment.constant_body option **)

let lookup_constant_gen lookup kn =
  match lookup kn with
  | Some g ->
    (match g with
     | PCUICEnvironment.ConstantDecl d -> Some d
     | PCUICEnvironment.InductiveDecl _ -> None)
  | None -> None

(** val lookup_constant :
    PCUICEnvironment.global_env -> kername -> PCUICEnvironment.constant_body
    option **)

let lookup_constant _UU03a3_ =
  lookup_constant_gen (PCUICEnvironment.lookup_env _UU03a3_)

(** val lookup_minductive_gen :
    (kername -> PCUICEnvironment.global_decl option) -> kername ->
    PCUICEnvironment.mutual_inductive_body option **)

let lookup_minductive_gen lookup mind =
  match lookup mind with
  | Some g ->
    (match g with
     | PCUICEnvironment.ConstantDecl _ -> None
     | PCUICEnvironment.InductiveDecl decl -> Some decl)
  | None -> None

(** val lookup_minductive :
    PCUICEnvironment.global_env -> kername ->
    PCUICEnvironment.mutual_inductive_body option **)

let lookup_minductive _UU03a3_ =
  lookup_minductive_gen (PCUICEnvironment.lookup_env _UU03a3_)

(** val lookup_inductive_gen :
    (kername -> PCUICEnvironment.global_decl option) -> inductive ->
    (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
    option **)

let lookup_inductive_gen lookup ind =
  match lookup_minductive_gen lookup ind.inductive_mind with
  | Some mdecl ->
    (match nth_error (PCUICEnvironment.ind_bodies mdecl) ind.inductive_ind with
     | Some idecl -> Some (mdecl, idecl)
     | None -> None)
  | None -> None

(** val lookup_inductive :
    PCUICEnvironment.global_env -> inductive ->
    (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
    option **)

let lookup_inductive _UU03a3_ =
  lookup_inductive_gen (PCUICEnvironment.lookup_env _UU03a3_)

(** val lookup_constructor_gen :
    (kername -> PCUICEnvironment.global_decl option) -> inductive -> int ->
    ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
    option **)

let lookup_constructor_gen lookup ind k =
  match lookup_inductive_gen lookup ind with
  | Some p ->
    let (mdecl, idecl) = p in
    (match nth_error (PCUICEnvironment.ind_ctors idecl) k with
     | Some cdecl -> Some ((mdecl, idecl), cdecl)
     | None -> None)
  | None -> None

(** val lookup_constructor :
    PCUICEnvironment.global_env -> inductive -> int ->
    ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
    option **)

let lookup_constructor _UU03a3_ =
  lookup_constructor_gen (PCUICEnvironment.lookup_env _UU03a3_)

(** val lookup_projection_gen :
    (kername -> PCUICEnvironment.global_decl option) -> projection ->
    (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
    option **)

let lookup_projection_gen lookup p =
  match lookup_constructor_gen lookup p.proj_ind 0 with
  | Some p0 ->
    let (p1, cdecl) = p0 in
    let (mdecl, idecl) = p1 in
    (match nth_error (PCUICEnvironment.ind_projs idecl) p.proj_arg with
     | Some pdecl -> Some (((mdecl, idecl), cdecl), pdecl)
     | None -> None)
  | None -> None

(** val lookup_projection :
    PCUICEnvironment.global_env -> projection ->
    (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
    option **)

let lookup_projection _UU03a3_ =
  lookup_projection_gen (PCUICEnvironment.lookup_env _UU03a3_)

(** val on_udecl_decl :
    (universes_decl -> 'a1) -> PCUICEnvironment.global_decl -> 'a1 **)

let on_udecl_decl f = function
| PCUICEnvironment.ConstantDecl cb -> f (PCUICEnvironment.cst_universes cb)
| PCUICEnvironment.InductiveDecl mb -> f (PCUICEnvironment.ind_universes mb)

(** val universes_decl_of_decl :
    PCUICEnvironment.global_decl -> universes_decl **)

let universes_decl_of_decl =
  on_udecl_decl (fun x -> x)

(** val global_levels : ContextSet.t -> LevelSet.t **)

let global_levels univs =
  LevelSet.union (ContextSet.levels univs)
    (LevelSet.singleton Level.Rocq_lzero)

(** val global_constraints :
    PCUICEnvironment.global_env -> UnivConstraintSet.t **)

let global_constraints _UU03a3_ =
  snd (PCUICEnvironment.universes _UU03a3_)

(** val global_uctx : PCUICEnvironment.global_env -> ContextSet.t **)

let global_uctx _UU03a3_ =
  ((global_levels (PCUICEnvironment.universes _UU03a3_)),
    (global_constraints _UU03a3_))

(** val global_ext_levels : PCUICEnvironment.global_env_ext -> LevelSet.t **)

let global_ext_levels _UU03a3_ =
  LevelSet.union (levels_of_udecl (snd _UU03a3_))
    (global_levels (PCUICEnvironment.universes (fst _UU03a3_)))

(** val global_ext_constraints :
    PCUICEnvironment.global_env_ext -> UnivConstraintSet.t **)

let global_ext_constraints _UU03a3_ =
  UnivConstraintSet.union (constraints_of_udecl (snd _UU03a3_))
    (global_constraints (fst _UU03a3_))

(** val global_ext_uctx : PCUICEnvironment.global_env_ext -> ContextSet.t **)

let global_ext_uctx _UU03a3_ =
  ((global_ext_levels _UU03a3_), (global_ext_constraints _UU03a3_))

(** val wf_universe_dec :
    PCUICEnvironment.global_env_ext -> Universe.t -> bool **)

let rec wf_universe_dec _UU03a3_ = function
| [] -> true
| a :: l0 ->
  if wf_universe_dec _UU03a3_ l0
  then LevelSetProp.rocq_In_dec (LevelExpr.get_level a)
         (global_ext_levels _UU03a3_)
  else false

(** val wf_sort_dec :
    checker_flags -> PCUICEnvironment.global_env_ext -> Sort.t -> bool **)

let wf_sort_dec h _UU03a3_ = function
| Sort.Rocq_sSProp -> if h then true else false
| Sort.Rocq_sProp -> if h then false else true
| Sort.Rocq_sType t0 -> wf_universe_dec _UU03a3_ t0

(** val declared_ind_declared_constructors :
    checker_flags -> PCUICEnvironment.global_env -> inductive ->
    PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.one_inductive_body ->
    (PCUICEnvironment.constructor_body, __) rocq_Alli **)

let declared_ind_declared_constructors =
  PCUICLookup.declared_ind_declared_constructors

(** val rocq_NoConfusionPackage_global_decl :
    PCUICEnvironment.global_decl rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_global_decl =
  Build_NoConfusionPackage

module PCUICGlobalMaps =
 GlobalMaps(PCUICTerm)(PCUICEnvironment)(PCUICTermUtils)(PCUICEnvTyping)(PCUICConversion)(PCUICLookup)

type 'positivityReduction positivity_red = 'positivityReduction

type 'p on_context = 'p PCUICEnvTyping.rocq_All_local_env

type 'p type_local_ctx = __

type 'p sorts_local_ctx = __

type 'p on_type = 'p

type 'p on_type_rel = 'p

(** val univs_ext_constraints :
    UnivConstraintSet.t -> universes_decl -> UnivConstraintSet.t **)

let univs_ext_constraints univs _UU03c6_ =
  UnivConstraintSet.union (constraints_of_udecl _UU03c6_) univs

(** val ind_realargs : PCUICEnvironment.one_inductive_body -> int **)

let ind_realargs o =
  match destArity [] (PCUICEnvironment.ind_type o) with
  | Some p ->
    let (ctx, _) = p in length (PCUICEnvironment.smash_context [] ctx)
  | None -> 0

(** val abstract_ind_instance :
    PCUICEnvironment.mutual_inductive_body -> Instance.t **)

let abstract_ind_instance mdecl =
  Instance.of_level_instance
    (abstract_instance (PCUICEnvironment.ind_universes mdecl))

(** val no_block_occ : kername -> PCUICEnvironment.context -> term -> bool **)

let no_block_occ kn _UU0393_ t0 =
  (&&) (closedn (length _UU0393_) t0) (no_ind_occ kn t0)

type 'positivity_reduction positive_cstr_arg = 'positivity_reduction PCUICGlobalMaps.positive_cstr_arg =
| Rocq_pos_arg_closed of term
| Rocq_pos_arg_concl of term list * inductive
   * PCUICEnvironment.one_inductive_body * (term, __) rocq_All
| Rocq_pos_arg_let of aname * Sort.t * term * term * term * term
   * 'positivity_reduction positive_cstr_arg
| Rocq_pos_arg_ass of aname * Sort.t * Sort.t * term * term
   * 'positivity_reduction positive_cstr_arg
| Rocq_pos_arg_red of term * term * 'positivity_reduction positivity_red
   * 'positivity_reduction positive_cstr_arg

(** val positive_cstr_arg_rect :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list -> inductive
    -> PCUICEnvironment.one_inductive_body -> __ -> (term, __) rocq_All -> __
    -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term
    -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term ->
    __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (PCUICEnvironment.context
    -> term -> term -> 'a1 positivity_red -> 'a1 positive_cstr_arg -> 'a2 ->
    'a2) -> PCUICEnvironment.context -> term -> 'a1 positive_cstr_arg -> 'a2 **)

let rec positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl pos_arg_let pos_arg_ass pos_arg_red _UU0393_ _ = function
| Rocq_pos_arg_closed ty -> pos_arg_closed _UU0393_ ty __
| Rocq_pos_arg_concl (l, ind, idecl, a) ->
  pos_arg_concl _UU0393_ l ind idecl __ a __
| Rocq_pos_arg_let (na, s, b, ty, ty', t0, p0) ->
  pos_arg_let _UU0393_ na s b ty ty' t0 p0
    (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red _UU0393_ (subst (b :: []) 0 ty') p0)
| Rocq_pos_arg_ass (na, sA, sB, ty, ty', p0) ->
  pos_arg_ass _UU0393_ na sA sB ty ty' __ p0
    (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red
      ((PCUICEnvironment.vass na sA ty) :: _UU0393_) ty' p0)
| Rocq_pos_arg_red (ty, ty', p0, p1) ->
  pos_arg_red _UU0393_ ty ty' p0 p1
    (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red _UU0393_ ty' p1)

(** val positive_cstr_arg_rec :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list -> inductive
    -> PCUICEnvironment.one_inductive_body -> __ -> (term, __) rocq_All -> __
    -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term
    -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term ->
    __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (PCUICEnvironment.context
    -> term -> term -> 'a1 positivity_red -> 'a1 positive_cstr_arg -> 'a2 ->
    'a2) -> PCUICEnvironment.context -> term -> 'a1 positive_cstr_arg -> 'a2 **)

let rec positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl pos_arg_let pos_arg_ass pos_arg_red _UU0393_ _ = function
| Rocq_pos_arg_closed ty -> pos_arg_closed _UU0393_ ty __
| Rocq_pos_arg_concl (l, ind, idecl, a) ->
  pos_arg_concl _UU0393_ l ind idecl __ a __
| Rocq_pos_arg_let (na, s, b, ty, ty', t0, p0) ->
  pos_arg_let _UU0393_ na s b ty ty' t0 p0
    (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red _UU0393_ (subst (b :: []) 0 ty') p0)
| Rocq_pos_arg_ass (na, sA, sB, ty, ty', p0) ->
  pos_arg_ass _UU0393_ na sA sB ty ty' __ p0
    (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red
      ((PCUICEnvironment.vass na sA ty) :: _UU0393_) ty' p0)
| Rocq_pos_arg_red (ty, ty', p0, p1) ->
  pos_arg_red _UU0393_ ty ty' p0 p1
    (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
      pos_arg_let pos_arg_ass pos_arg_red _UU0393_ ty' p1)

type 'positivity_reduction positive_cstr = 'positivity_reduction PCUICGlobalMaps.positive_cstr =
| Rocq_pos_concl of term list * (term, __) rocq_All
| Rocq_pos_let of aname * Sort.t * term * term * term * term
   * 'positivity_reduction positive_cstr
| Rocq_pos_ass of aname * Sort.t * Sort.t * term * term
   * 'positivity_reduction positive_cstr_arg
   * 'positivity_reduction positive_cstr

(** val positive_cstr_rect :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term ->
    term -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (PCUICEnvironment.context ->
    aname -> Sort.t -> Sort.t -> term -> term -> 'a1 positive_cstr_arg -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term -> 'a1
    positive_cstr -> 'a2 **)

let rec positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass _UU0393_ _ = function
| Rocq_pos_concl (l, a) -> pos_concl _UU0393_ l a
| Rocq_pos_let (na, s, b, ty, ty', t0, p0) ->
  pos_let _UU0393_ na s b ty ty' t0 p0
    (positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
      _UU0393_ (subst (b :: []) 0 ty') p0)
| Rocq_pos_ass (na, sA, sB, ty, ty', p0, p1) ->
  pos_ass _UU0393_ na sA sB ty ty' p0 p1
    (positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
      ((PCUICEnvironment.vass na sA ty) :: _UU0393_) ty' p1)

(** val positive_cstr_rec :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term ->
    term -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (PCUICEnvironment.context ->
    aname -> Sort.t -> Sort.t -> term -> term -> 'a1 positive_cstr_arg -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term -> 'a1
    positive_cstr -> 'a2 **)

let rec positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass _UU0393_ _ = function
| Rocq_pos_concl (l, a) -> pos_concl _UU0393_ l a
| Rocq_pos_let (na, s, b, ty, ty', t0, p0) ->
  pos_let _UU0393_ na s b ty ty' t0 p0
    (positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass _UU0393_
      (subst (b :: []) 0 ty') p0)
| Rocq_pos_ass (na, sA, sB, ty, ty', p0, p1) ->
  pos_ass _UU0393_ na sA sB ty ty' p0 p1
    (positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
      ((PCUICEnvironment.vass na sA ty) :: _UU0393_) ty' p1)

(** val lift_level : int -> Level.t_ -> Level.t_ **)

let lift_level n l = match l with
| Level.Rocq_lvar k -> Level.Rocq_lvar ((+) n k)
| _ -> l

(** val on_fst : ('a1 -> 'a1) -> ('a1 * 'a2) -> 'a1 * 'a2 **)

let on_fst f x =
  ((f (fst x)), (snd x))

(** val lift_universe : int -> Universe.t -> Universe.t **)

let lift_universe n u =
  Universe.map (on_fst (lift_level n)) u

(** val lift_instance : int -> Universe.t list -> Universe.t list **)

let lift_instance n l =
  map (lift_universe n) l

(** val lift_constraint :
    int -> ((Universe.t * ConstraintType.t) * Universe.t) ->
    (Universe.t * ConstraintType.t) * Universe.t **)

let lift_constraint n = function
| (p, l') ->
  let (l, r) = p in (((lift_universe n l), r), (lift_universe n l'))

(** val lift_constraints :
    int -> UnivConstraintSet.t -> UnivConstraintSet.t **)

let lift_constraints n cstrs =
  UnivConstraintSet.fold (fun elt acc ->
    UnivConstraintSet.add (lift_constraint n elt) acc) cstrs
    UnivConstraintSet.empty

(** val level_var_instance : int -> name list -> LevelInstance.t **)

let level_var_instance n inst =
  mapi_rec (fun i _ -> Level.Rocq_lvar i) inst n

(** val cstr_concl :
    kername -> PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.constructor_body -> term **)

let cstr_concl kn mdecl i cdecl =
  Rocq_tInd ({ inductive_mind = kn; inductive_ind = i },
    (abstract_ind_instance mdecl),
    (app
      (PCUICEnvironment.to_extended_list_k
        (PCUICEnvironment.ind_params mdecl)
        (length (PCUICEnvironment.cstr_args cdecl)))
      (PCUICEnvironment.cstr_indices cdecl)))

type ('positivity_reduction, 'p) on_constructor = ('positivity_reduction, 'p) PCUICGlobalMaps.on_constructor = { 
on_ctype : 'p on_type_rel; on_cargs : 'p sorts_local_ctx;
on_cindices : 'p PCUICEnvTyping.ctx_inst;
on_ctype_positive : 'positivity_reduction positive_cstr }

(** val on_ctype :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 on_type_rel **)

let on_ctype _ _ _ _ _ _ _ _ o =
  o.on_ctype

(** val on_cargs :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 sorts_local_ctx **)

let on_cargs _ _ _ _ _ _ _ _ o =
  o.on_cargs

(** val on_cindices :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 PCUICEnvTyping.ctx_inst **)

let on_cindices _ _ _ _ _ _ _ _ o =
  o.on_cindices

(** val on_ctype_positive :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a1 positive_cstr **)

let on_ctype_positive _ _ _ _ _ _ _ _ o =
  o.on_ctype_positive

type ('positivity_reduction, 'p) on_constructors =
  (PCUICEnvironment.constructor_body, Sort.t list, ('positivity_reduction,
  'p) on_constructor) rocq_All2

type on_projections =
  (PCUICEnvironment.projection_body, __) rocq_Alli
  (* singleton inductive, whose constructor was Build_on_projections *)

(** val on_projs :
    PCUICEnvironment.mutual_inductive_body -> kername -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> on_projections ->
    (PCUICEnvironment.projection_body, __) rocq_Alli **)

let on_projs _ _ _ _ _ _ o =
  o

type constructor_univs = Sort.t list

(** val constructor_fields_are_proofs :
    PCUICEnvironment.constructor_body -> bool **)

let constructor_fields_are_proofs cd =
  forallb (fun d ->
    match d.decl_body with
    | Some _ -> true
    | None ->
      (match d.decl_name.binder_relevance with
       | Relevant -> false
       | Irrelevant -> true))
    (PCUICEnvironment.cstr_args cd)

(** val elim_sort_sprop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations **)

let elim_sort_sprop_ind _ = function
| [] -> IntoAny
| s :: l ->
  (match l with
   | [] -> if forallb Sort.is_sprop s then IntoAny else IntoSProp
   | _ :: _ -> IntoSProp)

(** val elim_sort_prop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations **)

let elim_sort_prop_ind _ = function
| [] -> IntoAny
| s :: l ->
  (match l with
   | [] -> if forallb Sort.is_propositional s then IntoAny else IntoProp
   | _ :: _ -> IntoProp)

type check_ind_sorts = __ * __

type ('positivity_reduction, 'p) on_ind_body = ('positivity_reduction, 'p) PCUICGlobalMaps.on_ind_body = { 
onArity : 'p on_type_rel; ind_cunivs : constructor_univs list;
onConstructors : ('positivity_reduction, 'p) on_constructors;
onProjections : __; ind_sorts : check_ind_sorts }

(** val onArity :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> 'a2
    on_type_rel **)

let onArity _ _ _ _ _ o =
  o.onArity

(** val ind_cunivs :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
    constructor_univs list **)

let ind_cunivs _ _ _ _ _ o =
  o.ind_cunivs

(** val onConstructors :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> ('a1,
    'a2) on_constructors **)

let onConstructors _ _ _ _ _ o =
  o.onConstructors

(** val onProjections :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> __ **)

let onProjections _ _ _ _ _ o =
  o.onProjections

(** val ind_sorts :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
    check_ind_sorts **)

let ind_sorts _ _ _ _ _ o =
  o.ind_sorts

type ('positivity_reduction, 'p) on_inductive = ('positivity_reduction, 'p) PCUICGlobalMaps.on_inductive = { 
onInductives : (PCUICEnvironment.one_inductive_body, ('positivity_reduction,
               'p) on_ind_body) rocq_Alli;
onParams : 'p on_context }

(** val onInductives :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive ->
    (PCUICEnvironment.one_inductive_body, ('a1, 'a2) on_ind_body) rocq_Alli **)

let onInductives _ _ _ o =
  o.onInductives

(** val onParams :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive -> 'a2
    on_context **)

let onParams _ _ _ o =
  o.onParams

type 'p on_constant_decl = 'p

type ('positivity_reduction, 'p) on_global_decl = __

type ('positivity_reduction, 'p) on_global_decls_data =
  ('positivity_reduction, 'p) on_global_decl
  (* singleton inductive, whose constructor was Build_on_global_decls_data *)

(** val udecl :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data ->
    universes_decl **)

let udecl _ _ _ _ d _ =
  PCUICLookup.universes_decl_of_decl d

(** val on_global_decl_d :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data -> ('a1,
    'a2) on_global_decl **)

let on_global_decl_d _ _ _ _ _ o =
  o

type ('positivity_reduction, 'p) on_global_decls = ('positivity_reduction, 'p) PCUICGlobalMaps.on_global_decls =
| Rocq_globenv_nil
| Rocq_globenv_decl of PCUICEnvironment.global_declarations * kername
   * PCUICEnvironment.global_decl
   * ('positivity_reduction, 'p) on_global_decls
   * ('positivity_reduction, 'p) on_global_decls_data

(** val on_global_decls_rect :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
    ('a1, 'a2) on_global_decls_data -> 'a3) ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3 **)

let rec on_global_decls_rect univs retro globenv_nil globenv_decl _ = function
| Rocq_globenv_nil -> globenv_nil
| Rocq_globenv_decl (_UU03a3_, kn, d, o0, o1) ->
  globenv_decl _UU03a3_ kn d o0
    (on_global_decls_rect univs retro globenv_nil globenv_decl _UU03a3_ o0) o1

(** val on_global_decls_rec :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
    ('a1, 'a2) on_global_decls_data -> 'a3) ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3 **)

let rec on_global_decls_rec univs retro globenv_nil globenv_decl _ = function
| Rocq_globenv_nil -> globenv_nil
| Rocq_globenv_decl (_UU03a3_, kn, d, o0, o1) ->
  globenv_decl _UU03a3_ kn d o0
    (on_global_decls_rec univs retro globenv_nil globenv_decl _UU03a3_ o0) o1

type ('positivity_reduction, 'p) on_global_decls_sig =
  ('positivity_reduction, 'p) on_global_decls

(** val on_global_decls_sig_pack :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls ->
    PCUICEnvironment.global_declarations * ('a1, 'a2) on_global_decls **)

let on_global_decls_sig_pack _ _ x on_global_decls_var =
  x,on_global_decls_var

(** val on_global_decls_Signature :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> (('a1, 'a2) on_global_decls,
    PCUICEnvironment.global_declarations, ('a1, 'a2) on_global_decls_sig)
    rocq_Signature **)

let on_global_decls_Signature _ _ x on_global_decls_var =
  x,on_global_decls_var

type ('positivity_reduction, 'p) on_global_env =
  __ * ('positivity_reduction, 'p) on_global_decls

type ('positivity_reduction, 'p) on_global_env_ext =
  ('positivity_reduction, 'p) on_global_env * __

(** val on_global_env_ext_empty_ext :
    checker_flags -> PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env
    -> ('a1, 'a2) on_global_env_ext **)

let on_global_env_ext_empty_ext cf g x =
  Obj.magic PCUICGlobalMaps.on_global_env_ext_empty_ext cf g x

(** val type_local_ctx_impl_gen :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t -> __ list
    -> (__, __ type_local_ctx) sigT -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
    type_local_ctx) rocq_All -> 'a1 type_local_ctx **)

let type_local_ctx_impl_gen =
  PCUICGlobalMaps.type_local_ctx_impl_gen

(** val type_local_ctx_impl :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
    PCUICEnvironment.context -> Sort.t -> 'a1 type_local_ctx ->
    (PCUICEnvironment.context -> PCUICEnvironment.judgment -> 'a1 -> 'a2) ->
    'a2 type_local_ctx **)

let type_local_ctx_impl =
  PCUICGlobalMaps.type_local_ctx_impl

(** val sorts_local_ctx_impl_gen :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
    PCUICEnvironment.context -> Sort.t list -> __ list -> (__, __
    sorts_local_ctx) sigT -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
    sorts_local_ctx) rocq_All -> 'a1 sorts_local_ctx **)

let sorts_local_ctx_impl_gen =
  PCUICGlobalMaps.sorts_local_ctx_impl_gen

(** val sorts_local_ctx_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t list ->
    'a1 sorts_local_ctx -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a1 -> 'a2) -> 'a2 sorts_local_ctx **)

let sorts_local_ctx_impl =
  PCUICGlobalMaps.sorts_local_ctx_impl

(** val positive_cstr_arg_red_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    kername -> PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term ->
    term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
    positive_cstr_arg -> 'a1 positive_cstr_arg **)

let positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl _UU0393_ t0 x x0 =
  Obj.magic PCUICGlobalMaps.positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn
    mdecl _UU0393_ t0 x x0

(** val positive_cstr_red_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    kername -> PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term ->
    term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1 positive_cstr ->
    'a1 positive_cstr **)

let positive_cstr_red_impl _UU03a3_ _UU03a3_' kn mdecl i _UU0393_ t0 x x0 =
  Obj.magic PCUICGlobalMaps.positive_cstr_red_impl _UU03a3_ _UU03a3_' kn
    mdecl i _UU0393_ t0 x x0

(** val on_global_decl_impl_full :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> 'a2 -> 'a3) ->
    (PCUICEnvironment.context -> term -> term -> 'a1 positivity_red -> 'a1
    positivity_red) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3) on_global_decl **)

let on_global_decl_impl_full =
  PCUICGlobalMaps.on_global_decl_impl_full

(** val on_global_decl_impl_only_config :
    (PCUICEnvironment.global_env * universes_decl) -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
    'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
    'a3) on_global_decl **)

let on_global_decl_impl_only_config _UU03a3_ kn d x x0 x1 x2 =
  PCUICGlobalMaps.on_global_decl_impl_only_config _UU03a3_ kn d (Obj.magic x)
    (Obj.magic x0) (Obj.magic x1) x2

(** val on_global_decl_impl_simple :
    (PCUICEnvironment.global_env * universes_decl) -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
    'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
    'a3) on_global_decl **)

let on_global_decl_impl_simple _UU03a3_ kn d x x0 x1 x2 =
  PCUICGlobalMaps.on_global_decl_impl_simple _UU03a3_ kn d (Obj.magic x)
    (Obj.magic x0) (Obj.magic x1) x2

(** val rocq_Alli_map_gen :
    ('a1 -> 'a2) -> int -> 'a1 list -> ('a1, 'a3) rocq_Alli -> ('a2, 'a3)
    rocq_Alli **)

let rocq_Alli_map_gen =
  PCUICGlobalMaps.rocq_Alli_map_gen

(** val on_global_decl_arities_decl :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_decl ->
    ('a1, 'a3) on_global_decl **)

let on_global_decl_arities_decl =
  PCUICGlobalMaps.on_global_decl_arities_decl

(** val on_global_env_impl_config :
    ((PCUICEnvironment.global_env * universes_decl) ->
    PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
    PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
    on_global_env **)

let on_global_env_impl_config x _UU03a3_ x0 =
  Obj.magic PCUICGlobalMaps.on_global_env_impl_config x _UU03a3_ x0

(** val on_global_env_impl :
    ((PCUICEnvironment.global_env * universes_decl) ->
    PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
    PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
    on_global_env **)

let on_global_env_impl x _UU03a3_ x0 =
  Obj.magic PCUICGlobalMaps.on_global_env_impl x _UU03a3_ x0

(** val lookup_on_global_env :
    PCUICEnvironment.global_env -> kername -> PCUICEnvironment.global_decl ->
    ('a1, 'a2) on_global_env -> (PCUICEnvironment.global_env_ext, ('a1, 'a2)
    on_global_env * (PCUICEnvironment.strictly_extends_decls * ('a1, 'a2)
    on_global_decl)) sigT **)

let lookup_on_global_env _UU03a3_ c decl x =
  Obj.magic PCUICGlobalMaps.lookup_on_global_env _UU03a3_ c decl x

type parameter_entry = { parameter_entry_type : term;
                         parameter_entry_universes : universes_decl }

(** val parameter_entry_type : parameter_entry -> term **)

let parameter_entry_type p =
  p.parameter_entry_type

(** val parameter_entry_universes : parameter_entry -> universes_decl **)

let parameter_entry_universes p =
  p.parameter_entry_universes

type definition_entry = { definition_entry_type : term;
                          definition_entry_body : term;
                          definition_entry_universes : universes_decl;
                          definition_entry_opaque : bool }

(** val definition_entry_type : definition_entry -> term **)

let definition_entry_type d =
  d.definition_entry_type

(** val definition_entry_body : definition_entry -> term **)

let definition_entry_body d =
  d.definition_entry_body

(** val definition_entry_universes : definition_entry -> universes_decl **)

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
| DefinitionEntry def0 -> definitionEntry def0

(** val constant_entry_rec :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1 **)

let constant_entry_rec parameterEntry definitionEntry = function
| ParameterEntry p -> parameterEntry p
| DefinitionEntry def0 -> definitionEntry def0

(** val rocq_NoConfusionPackage_parameter_entry :
    parameter_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_parameter_entry =
  Build_NoConfusionPackage

(** val rocq_NoConfusionPackage_definition_entry :
    definition_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_definition_entry =
  Build_NoConfusionPackage

(** val rocq_NoConfusionPackage_constant_entry :
    constant_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_constant_entry =
  Build_NoConfusionPackage

type local_entry =
| LocalDef of term
| LocalAssum of term

(** val local_entry_rect :
    (term -> 'a1) -> (term -> 'a1) -> local_entry -> 'a1 **)

let local_entry_rect localDef localAssum = function
| LocalDef t0 -> localDef t0
| LocalAssum t0 -> localAssum t0

(** val local_entry_rec :
    (term -> 'a1) -> (term -> 'a1) -> local_entry -> 'a1 **)

let local_entry_rec localDef localAssum = function
| LocalDef t0 -> localDef t0
| LocalAssum t0 -> localAssum t0

type one_inductive_entry = { mind_entry_typename : ident;
                             mind_entry_arity : term;
                             mind_entry_template : bool;
                             mind_entry_consnames : ident list;
                             mind_entry_lc : term list }

(** val mind_entry_typename : one_inductive_entry -> ident **)

let mind_entry_typename o =
  o.mind_entry_typename

(** val mind_entry_arity : one_inductive_entry -> term **)

let mind_entry_arity o =
  o.mind_entry_arity

(** val mind_entry_template : one_inductive_entry -> bool **)

let mind_entry_template o =
  o.mind_entry_template

(** val mind_entry_consnames : one_inductive_entry -> ident list **)

let mind_entry_consnames o =
  o.mind_entry_consnames

(** val mind_entry_lc : one_inductive_entry -> term list **)

let mind_entry_lc o =
  o.mind_entry_lc

type mutual_inductive_entry = { mind_entry_record : ident option option;
                                mind_entry_finite : recursivity_kind;
                                mind_entry_params : PCUICEnvironment.context;
                                mind_entry_inds : one_inductive_entry list;
                                mind_entry_universes : universes_decl;
                                mind_entry_private : bool option }

(** val mind_entry_record : mutual_inductive_entry -> ident option option **)

let mind_entry_record m =
  m.mind_entry_record

(** val mind_entry_finite : mutual_inductive_entry -> recursivity_kind **)

let mind_entry_finite m =
  m.mind_entry_finite

(** val mind_entry_params :
    mutual_inductive_entry -> PCUICEnvironment.context **)

let mind_entry_params m =
  m.mind_entry_params

(** val mind_entry_inds :
    mutual_inductive_entry -> one_inductive_entry list **)

let mind_entry_inds m =
  m.mind_entry_inds

(** val mind_entry_universes : mutual_inductive_entry -> universes_decl **)

let mind_entry_universes m =
  m.mind_entry_universes

(** val mind_entry_private : mutual_inductive_entry -> bool option **)

let mind_entry_private m =
  m.mind_entry_private

(** val rocq_NoConfusionPackage_local_entry :
    local_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_local_entry =
  Build_NoConfusionPackage

(** val rocq_NoConfusionPackage_one_inductive_entry :
    one_inductive_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_one_inductive_entry =
  Build_NoConfusionPackage

(** val rocq_NoConfusionPackage_mutual_inductive_entry :
    mutual_inductive_entry rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_mutual_inductive_entry =
  Build_NoConfusionPackage
