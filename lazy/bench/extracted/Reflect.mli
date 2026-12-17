open BasicAst
open Classes0
open EqDecInstances
open FloatOps
open Kernames
open MRPrelude
open PrimFloat
open PrimInt63
open ReflectEq
open SpecFloat

val reflect_prim_int : int rocq_ReflectEq

val spec_float_eqdec : spec_float -> spec_float -> spec_float dec_eq

val spec_float_EqDec : spec_float rocq_EqDec

val reflect_prim_float : float rocq_ReflectEq

val eq_name : name -> name -> bool

val reflect_name : name rocq_ReflectEq

val eq_relevance : relevance -> relevance -> bool

val reflect_relevance : relevance rocq_ReflectEq

val eq_aname : name binder_annot -> name binder_annot -> bool

val reflect_aname : aname rocq_ReflectEq

val eq_cast_kind : cast_kind -> cast_kind -> bool

val reflect_cast_kind : cast_kind rocq_ReflectEq

val eqb_case_info : case_info -> case_info -> bool

val reflect_case_info : case_info rocq_ReflectEq

val eqb_context_decl :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) context_decl ->
  ('a1, 'a2) context_decl -> bool

val eq_decl_reflect :
  'a1 rocq_ReflectEq -> 'a2 rocq_ReflectEq -> ('a1, 'a2) context_decl
  rocq_ReflectEq
