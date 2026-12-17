open BasicAst
open Byte
open Classes0
open Datatypes
open EqDecInstances
open ListDef
open MRString
open Bytestring

type 'term def = { dname : aname; dtype : 'term; dbody : 'term; rarg : int }

val dname : 'a1 def -> aname

val dtype : 'a1 def -> 'a1

val dbody : 'a1 def -> 'a1

val rarg : 'a1 def -> int

val rocq_NoConfusionPackage_def : 'a1 def rocq_NoConfusionPackage

val def_eq_dec : 'a1 rocq_EqDec -> 'a1 def rocq_EqDec

val string_of_def : ('a1 -> String.t) -> 'a1 def -> String.t

val print_def : ('a1 -> String.t) -> ('a1 -> String.t) -> 'a1 def -> String.t

val map_def : ('a1 -> 'a2) -> ('a1 -> 'a2) -> 'a1 def -> 'a2 def

type 'term mfixpoint = 'term def list

val test_def : ('a1 -> bool) -> ('a1 -> bool) -> 'a1 def -> bool

type 'term context_decl = { decl_name : aname; decl_body : 'term option;
                            decl_type : 'term }

val decl_name : 'a1 context_decl -> aname

val decl_body : 'a1 context_decl -> 'a1 option

val decl_type : 'a1 context_decl -> 'a1

val rocq_NoConfusionPackage_context_decl :
  'a1 context_decl rocq_NoConfusionPackage

val map_decl : ('a1 -> 'a2) -> 'a1 context_decl -> 'a2 context_decl

val map_context :
  ('a1 -> 'a2) -> 'a1 context_decl list -> 'a2 context_decl list

val forget_types : 'a1 context_decl list -> aname list
