open BasicAst
open Byte
open Classes0
open Datatypes
open EqDecInstances
open ListDef
open MRString
open Bytestring

type 'term def = { dname : aname; dtype : 'term; dbody : 'term; rarg : int }

(** val dname : 'a1 def -> aname **)

let dname d =
  d.dname

(** val dtype : 'a1 def -> 'a1 **)

let dtype d =
  d.dtype

(** val dbody : 'a1 def -> 'a1 **)

let dbody d =
  d.dbody

(** val rarg : 'a1 def -> int **)

let rarg d =
  d.rarg

(** val rocq_NoConfusionPackage_def : 'a1 def rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_def =
  Build_NoConfusionPackage

(** val def_eq_dec : 'a1 rocq_EqDec -> 'a1 def rocq_EqDec **)

let def_eq_dec x x0 y =
  let { dname = dname0; dtype = dtype0; dbody = dbody0; rarg = rarg0 } = x0 in
  let { dname = dname1; dtype = dtype1; dbody = dbody1; rarg = rarg1 } = y in
  if eq_dec_point dname0 (rocq_EqDec_EqDecPoint anqme_eqdec dname0) dname1
  then if eq_dec_point dtype0 (rocq_EqDec_EqDecPoint x dtype0) dtype1
       then if eq_dec_point dbody0 (rocq_EqDec_EqDecPoint x dbody0) dbody1
            then eq_dec_point rarg0 (rocq_EqDec_EqDecPoint nat_EqDec rarg0)
                   rarg1
            else false
       else false
  else false

(** val string_of_def : ('a1 -> String.t) -> 'a1 def -> String.t **)

let string_of_def f def0 =
  String.append (String.String (Rocq_x28, String.EmptyString))
    (String.append (string_of_name def0.dname.binder_name)
      (String.append (String.String (Rocq_x2c, String.EmptyString))
        (String.append (string_of_relevance def0.dname.binder_relevance)
          (String.append (String.String (Rocq_x2c, String.EmptyString))
            (String.append (f def0.dtype)
              (String.append (String.String (Rocq_x2c, String.EmptyString))
                (String.append (f def0.dbody)
                  (String.append (String.String (Rocq_x2c,
                    String.EmptyString))
                    (String.append (string_of_nat def0.rarg) (String.String
                      (Rocq_x29, String.EmptyString)))))))))))

(** val print_def :
    ('a1 -> String.t) -> ('a1 -> String.t) -> 'a1 def -> String.t **)

let print_def f g def0 =
  String.append (string_of_name def0.dname.binder_name)
    (String.append (String.String (Rocq_x20, (String.String (Rocq_x7b,
      (String.String (Rocq_x20, (String.String (Rocq_x73, (String.String
      (Rocq_x74, (String.String (Rocq_x72, (String.String (Rocq_x75,
      (String.String (Rocq_x63, (String.String (Rocq_x74, (String.String
      (Rocq_x20, String.EmptyString))))))))))))))))))))
      (String.append (string_of_nat def0.rarg)
        (String.append (String.String (Rocq_x20, (String.String (Rocq_x7d,
          String.EmptyString))))
          (String.append (String.String (Rocq_x20, (String.String (Rocq_x3a,
            (String.String (Rocq_x20, String.EmptyString))))))
            (String.append (f def0.dtype)
              (String.append (String.String (Rocq_x20, (String.String
                (Rocq_x3a, (String.String (Rocq_x3d, (String.String
                (Rocq_x20, String.EmptyString))))))))
                (String.append nl (g def0.dbody))))))))

(** val map_def : ('a1 -> 'a2) -> ('a1 -> 'a2) -> 'a1 def -> 'a2 def **)

let map_def tyf bodyf d =
  { dname = d.dname; dtype = (tyf d.dtype); dbody = (bodyf d.dbody); rarg =
    d.rarg }

type 'term mfixpoint = 'term def list

(** val test_def : ('a1 -> bool) -> ('a1 -> bool) -> 'a1 def -> bool **)

let test_def tyf bodyf d =
  (&&) (tyf d.dtype) (bodyf d.dbody)

type 'term context_decl = { decl_name : aname; decl_body : 'term option;
                            decl_type : 'term }

(** val decl_name : 'a1 context_decl -> aname **)

let decl_name c =
  c.decl_name

(** val decl_body : 'a1 context_decl -> 'a1 option **)

let decl_body c =
  c.decl_body

(** val decl_type : 'a1 context_decl -> 'a1 **)

let decl_type c =
  c.decl_type

(** val rocq_NoConfusionPackage_context_decl :
    'a1 context_decl rocq_NoConfusionPackage **)

let rocq_NoConfusionPackage_context_decl =
  Build_NoConfusionPackage

(** val map_decl : ('a1 -> 'a2) -> 'a1 context_decl -> 'a2 context_decl **)

let map_decl f d =
  { decl_name = d.decl_name; decl_body = (option_map f d.decl_body);
    decl_type = (f d.decl_type) }

(** val map_context :
    ('a1 -> 'a2) -> 'a1 context_decl list -> 'a2 context_decl list **)

let map_context f _UU0393_ =
  map (map_decl f) _UU0393_

(** val forget_types : 'a1 context_decl list -> aname list **)

let forget_types _UU0393_ =
  map (fun c -> c.decl_name) _UU0393_
