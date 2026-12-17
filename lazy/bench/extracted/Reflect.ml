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

(** val reflect_prim_int : int rocq_ReflectEq **)

let reflect_prim_int =
  eqb

(** val spec_float_eqdec : spec_float -> spec_float -> spec_float dec_eq **)

let spec_float_eqdec x y =
  match x with
  | S754_zero s ->
    (match y with
     | S754_zero s0 -> eq_dec_point s (rocq_EqDec_EqDecPoint bool_EqDec s) s0
     | _ -> false)
  | S754_infinity s ->
    (match y with
     | S754_infinity s0 ->
       eq_dec_point s (rocq_EqDec_EqDecPoint bool_EqDec s) s0
     | _ -> false)
  | S754_nan -> (match y with
                 | S754_nan -> true
                 | _ -> false)
  | S754_finite (s, m, e) ->
    (match y with
     | S754_finite (s0, m0, e0) ->
       if eq_dec_point s (rocq_EqDec_EqDecPoint bool_EqDec s) s0
       then if eq_dec_point m (rocq_EqDec_EqDecPoint positive_EqDec m) m0
            then eq_dec_point e (rocq_EqDec_EqDecPoint rocq_Z_EqDec e) e0
            else false
       else false
     | _ -> false)

(** val spec_float_EqDec : spec_float rocq_EqDec **)

let spec_float_EqDec =
  spec_float_eqdec

(** val reflect_prim_float : float rocq_ReflectEq **)

let reflect_prim_float x y =
  rocq_EqDec_ReflectEq spec_float_EqDec (rocq_Prim2SF x) (rocq_Prim2SF y)

(** val eq_name : name -> name -> bool **)

let eq_name na nb =
  match na with
  | Rocq_nAnon -> (match nb with
                   | Rocq_nAnon -> true
                   | Rocq_nNamed _ -> false)
  | Rocq_nNamed a ->
    (match nb with
     | Rocq_nAnon -> false
     | Rocq_nNamed b -> IdentOT.reflect_eq_string a b)

(** val reflect_name : name rocq_ReflectEq **)

let reflect_name =
  eq_name

(** val eq_relevance : relevance -> relevance -> bool **)

let eq_relevance r r' =
  match r with
  | Relevant -> (match r' with
                 | Relevant -> true
                 | Irrelevant -> false)
  | Irrelevant -> (match r' with
                   | Relevant -> false
                   | Irrelevant -> true)

(** val reflect_relevance : relevance rocq_ReflectEq **)

let reflect_relevance =
  eq_relevance

(** val eq_aname : name binder_annot -> name binder_annot -> bool **)

let eq_aname na nb =
  (&&) (reflect_name na.binder_name nb.binder_name)
    (reflect_relevance na.binder_relevance nb.binder_relevance)

(** val reflect_aname : aname rocq_ReflectEq **)

let reflect_aname =
  eq_aname

(** val eq_cast_kind : cast_kind -> cast_kind -> bool **)

let eq_cast_kind c c' =
  match c with
  | VmCast -> (match c' with
               | VmCast -> true
               | _ -> false)
  | NativeCast -> (match c' with
                   | NativeCast -> true
                   | _ -> false)
  | Cast -> (match c' with
             | Cast -> true
             | _ -> false)

(** val reflect_cast_kind : cast_kind rocq_ReflectEq **)

let reflect_cast_kind =
  eq_cast_kind

(** val eqb_case_info : case_info -> case_info -> bool **)

let eqb_case_info ci ci' =
  let { ci_ind = ci_ind0; ci_npar = ci_npar0; ci_relevance =
    ci_relevance0 } = ci
  in
  let { ci_ind = ci_ind'; ci_npar = ci_npar'; ci_relevance =
    ci_relevance' } = ci'
  in
  (&&)
    ((&&) (reflect_eq_inductive ci_ind0 ci_ind')
      (reflect_nat ci_npar0 ci_npar'))
    (reflect_relevance ci_relevance0 ci_relevance')

(** val reflect_case_info : case_info rocq_ReflectEq **)

let reflect_case_info =
  eqb_case_info

(** val eqb_context_decl :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) context_decl
    -> ('a1, 'a2) context_decl -> bool **)

let eqb_context_decl eqsort eqterm x y =
  let { decl_name = na; decl_body = b; decl_type = ty; decl_sort = s } = x in
  let { decl_name = na'; decl_body = b'; decl_type = ty'; decl_sort = s' } = y
  in
  (&&)
    ((&&) ((&&) (reflect_aname na na') (eq_option eqterm b b'))
      (eqterm ty ty'))
    (eqsort s s')

(** val eq_decl_reflect :
    'a1 rocq_ReflectEq -> 'a2 rocq_ReflectEq -> ('a1, 'a2) context_decl
    rocq_ReflectEq **)

let eq_decl_reflect =
  eqb_context_decl
