open All_Forall
open Byte
open Classes0
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open MROption
open MRReflect
open ReflectEq
open Bytestring

type __ = Obj.t

type name =
| Rocq_nAnon
| Rocq_nNamed of ident

(** val name_eqdec : name -> name -> name dec_eq **)

let name_eqdec x y =
  match x with
  | Rocq_nAnon -> (match y with
                   | Rocq_nAnon -> true
                   | Rocq_nNamed _ -> false)
  | Rocq_nNamed i ->
    (match y with
     | Rocq_nAnon -> false
     | Rocq_nNamed i0 ->
       eq_dec_point i
         (rocq_EqDec_EqDecPoint
           (rocq_ReflectEq_EqDec IdentOT.reflect_eq_string) i)
         i0)

(** val name_EqDec : name rocq_EqDec **)

let name_EqDec =
  name_eqdec

type relevance =
| Relevant
| Irrelevant

(** val relevance_eqdec : relevance -> relevance -> relevance dec_eq **)

let relevance_eqdec x y =
  match x with
  | Relevant -> (match y with
                 | Relevant -> true
                 | Irrelevant -> false)
  | Irrelevant -> (match y with
                   | Relevant -> false
                   | Irrelevant -> true)

(** val relevance_EqDec : relevance rocq_EqDec **)

let relevance_EqDec =
  relevance_eqdec

type 'a binder_annot = { binder_name : 'a; binder_relevance : relevance }

(** val eqdec_binder_annot : 'a1 rocq_EqDec -> 'a1 binder_annot rocq_EqDec **)

let eqdec_binder_annot e x y =
  let { binder_name = binder_name0; binder_relevance = binder_relevance0 } = x
  in
  let { binder_name = binder_name1; binder_relevance = binder_relevance1 } = y
  in
  if eq_dec_point binder_name0 (rocq_EqDec_EqDecPoint e binder_name0)
       binder_name1
  then eq_dec_point binder_relevance0
         (rocq_EqDec_EqDecPoint relevance_EqDec binder_relevance0)
         binder_relevance1
  else false

type aname = name binder_annot

(** val anqme_eqdec : aname rocq_EqDec **)

let anqme_eqdec =
  eqdec_binder_annot name_EqDec

(** val eqb_binder_annot : 'a1 binder_annot -> 'a1 binder_annot -> bool **)

let eqb_binder_annot b b' =
  if eq_dec relevance_EqDec b.binder_relevance b'.binder_relevance
  then true
  else false

(** val string_of_name : name -> String.t **)

let string_of_name = function
| Rocq_nAnon -> String.String (Rocq_x5f, String.EmptyString)
| Rocq_nNamed n -> n

(** val string_of_relevance : relevance -> String.t **)

let string_of_relevance = function
| Relevant ->
  String.String (Rocq_x52, (String.String (Rocq_x65, (String.String
    (Rocq_x6c, (String.String (Rocq_x65, (String.String (Rocq_x76,
    (String.String (Rocq_x61, (String.String (Rocq_x6e, (String.String
    (Rocq_x74, String.EmptyString)))))))))))))))
| Irrelevant ->
  String.String (Rocq_x49, (String.String (Rocq_x72, (String.String
    (Rocq_x72, (String.String (Rocq_x65, (String.String (Rocq_x6c,
    (String.String (Rocq_x65, (String.String (Rocq_x76, (String.String
    (Rocq_x61, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    String.EmptyString)))))))))))))))))))

type cast_kind =
| VmCast
| NativeCast
| Cast

type case_info = { ci_ind : inductive; ci_npar : int; ci_relevance : relevance }

type recursivity_kind =
| Finite
| CoFinite
| BiFinite

type conv_pb =
| Conv
| Cumul

(** val fresh_evar_id : int **)

let fresh_evar_id =
  0

type ('sort, 'term) def = { dname : aname; dtype : 'term; dbody : 'term;
                            rarg : int; dsort : 'sort }

(** val map_def :
    ('a2 -> 'a3) -> ('a2 -> 'a3) -> ('a1, 'a2) def -> ('a1, 'a3) def **)

let map_def tyf bodyf d =
  { dname = d.dname; dtype = (tyf d.dtype); dbody = (bodyf d.dbody); rarg =
    d.rarg; dsort = d.dsort }

(** val map_def_su :
    ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a3 -> 'a4) -> ('a1, 'a3) def -> ('a2,
    'a4) def **)

let map_def_su fs tyf bodyf d =
  { dname = d.dname; dtype = (tyf d.dtype); dbody = (bodyf d.dbody); rarg =
    d.rarg; dsort = (fs d.dsort) }

type ('sort, 'term) mfixpoint = ('sort, 'term) def list

(** val test_def :
    ('a2 -> bool) -> ('a2 -> bool) -> ('a1, 'a2) def -> bool **)

let test_def tyf bodyf d =
  (&&) (tyf d.dtype) (bodyf d.dbody)

type ('universe, 'term) judgment_ = { j_term : 'term option; j_typ : 
                                      'term; j_univ : 'universe option;
                                      j_rel : relevance option }

type ('sort, 'term) context_decl = { decl_name : aname;
                                     decl_body : 'term option;
                                     decl_type : 'term; decl_sort : 'sort }

(** val map_decl :
    ('a2 -> 'a3) -> ('a1, 'a2) context_decl -> ('a1, 'a3) context_decl **)

let map_decl f d =
  { decl_name = d.decl_name; decl_body = (option_map f d.decl_body);
    decl_type = (f d.decl_type); decl_sort = d.decl_sort }

(** val map_decl_su :
    ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a1, 'a3) context_decl -> ('a2, 'a4)
    context_decl **)

let map_decl_su fs f d =
  { decl_name = d.decl_name; decl_body = (option_map f d.decl_body);
    decl_type = (f d.decl_type); decl_sort = (fs d.decl_sort) }

(** val map_context_su :
    ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a1, 'a3) context_decl list -> ('a2,
    'a4) context_decl list **)

let map_context_su fs f c =
  map (map_decl_su fs f) c

(** val test_decl : ('a2 -> bool) -> ('a1, 'a2) context_decl -> bool **)

let test_decl f d =
  (&&) (option_default f d.decl_body true) (f d.decl_type)

(** val snoc : 'a1 list -> 'a1 -> 'a1 list **)

let snoc _UU0393_ d =
  d :: _UU0393_

(** val app_context : 'a1 list -> 'a1 list -> 'a1 list **)

let app_context _UU0393_ _UU0393_' =
  app _UU0393_' _UU0393_

type ('sort, 'a, 'p) ondecl = __ * 'p

(** val test_context :
    ('a2 -> bool) -> ('a1, 'a2) context_decl list -> bool **)

let rec test_context f = function
| [] -> true
| d :: _UU0393_ -> (&&) (test_context f _UU0393_) (test_decl f d)

(** val test_context_k :
    (int -> 'a2 -> bool) -> int -> ('a1, 'a2) context_decl list -> bool **)

let rec test_context_k f k = function
| [] -> true
| d :: _UU0393_ ->
  (&&) (test_context_k f k _UU0393_)
    (test_decl (f ((+) (length _UU0393_) k)) d)

type ('sort, 'term, 'p) onctx_k =
  (('sort, 'term) context_decl, ('sort, 'term, 'p) ondecl) rocq_Alli

(** val ondeclP :
    ('a2 -> bool) -> ('a1, 'a2) context_decl -> ('a2 -> 'a3 reflectT) ->
    ('a1, 'a2, 'a3) ondecl reflectT **)

let ondeclP p d hr =
  let { decl_name = _; decl_body = decl_body0; decl_type = decl_type0;
    decl_sort = _ } = d
  in
  let r = hr decl_type0 in
  (match r with
   | ReflectT p0 ->
     let r0 = reflect_option_default p hr decl_body0 in
     (match r0 with
      | ReflectT o -> ReflectT (o, p0)
      | ReflectF -> ReflectF)
   | ReflectF -> ReflectF)

(** val fold_context_k :
    (int -> 'a2 -> 'a3) -> ('a1, 'a2) context_decl list -> ('a1, 'a3)
    context_decl list **)

let fold_context_k f _UU0393_ =
  rev (mapi (fun k' decl -> map_decl (f k') decl) (rev _UU0393_))
