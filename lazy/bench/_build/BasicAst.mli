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

val name_eqdec : name -> name -> name dec_eq

val name_EqDec : name rocq_EqDec

type relevance =
| Relevant
| Irrelevant

val relevance_eqdec : relevance -> relevance -> relevance dec_eq

val relevance_EqDec : relevance rocq_EqDec

type 'a binder_annot = { binder_name : 'a; binder_relevance : relevance }

val eqdec_binder_annot : 'a1 rocq_EqDec -> 'a1 binder_annot rocq_EqDec

type aname = name binder_annot

val anqme_eqdec : aname rocq_EqDec

val eqb_binder_annot : 'a1 binder_annot -> 'a1 binder_annot -> bool

val string_of_name : name -> String.t

val string_of_relevance : relevance -> String.t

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

val fresh_evar_id : int

type ('sort, 'term) def = { dname : aname; dtype : 'term; dbody : 'term;
                            rarg : int; dsort : 'sort }

val map_def : ('a2 -> 'a3) -> ('a2 -> 'a3) -> ('a1, 'a2) def -> ('a1, 'a3) def

val map_def_su :
  ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a3 -> 'a4) -> ('a1, 'a3) def -> ('a2,
  'a4) def

type ('sort, 'term) mfixpoint = ('sort, 'term) def list

val test_def : ('a2 -> bool) -> ('a2 -> bool) -> ('a1, 'a2) def -> bool

type ('universe, 'term) judgment_ = { j_term : 'term option; j_typ : 
                                      'term; j_univ : 'universe option;
                                      j_rel : relevance option }

type ('sort, 'term) context_decl = { decl_name : aname;
                                     decl_body : 'term option;
                                     decl_type : 'term; decl_sort : 'sort }

val map_decl :
  ('a2 -> 'a3) -> ('a1, 'a2) context_decl -> ('a1, 'a3) context_decl

val map_decl_su :
  ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a1, 'a3) context_decl -> ('a2, 'a4)
  context_decl

val map_context_su :
  ('a1 -> 'a2) -> ('a3 -> 'a4) -> ('a1, 'a3) context_decl list -> ('a2, 'a4)
  context_decl list

val test_decl : ('a2 -> bool) -> ('a1, 'a2) context_decl -> bool

val snoc : 'a1 list -> 'a1 -> 'a1 list

val app_context : 'a1 list -> 'a1 list -> 'a1 list

type ('sort, 'a, 'p) ondecl = __ * 'p

val test_context : ('a2 -> bool) -> ('a1, 'a2) context_decl list -> bool

val test_context_k :
  (int -> 'a2 -> bool) -> int -> ('a1, 'a2) context_decl list -> bool

type ('sort, 'term, 'p) onctx_k =
  (('sort, 'term) context_decl, ('sort, 'term, 'p) ondecl) rocq_Alli

val ondeclP :
  ('a2 -> bool) -> ('a1, 'a2) context_decl -> ('a2 -> 'a3 reflectT) -> ('a1,
  'a2, 'a3) ondecl reflectT

val fold_context_k :
  (int -> 'a2 -> 'a3) -> ('a1, 'a2) context_decl list -> ('a1, 'a3)
  context_decl list
