open Datatypes
open List0
open ListDef
open PrimFloat
open PrimInt63
open PrimString
open Primitive
open ReflectEq
open Specif
open Universes0

type __ = Obj.t

type 'term array_model = { array_universe : Universe.t; array_type : 
                           'term; array_default : 'term;
                           array_value : 'term list }

type 'term prim_model =
| Rocq_primIntModel of int
| Rocq_primFloatModel of float
| Rocq_primStringModel of string
| Rocq_primArrayModel of 'term array_model

type 'term prim_val = (prim_tag, 'term prim_model) sigT

val reflect_eq_pstring : string rocq_ReflectEq

type ('term, 'p) tPrimProp = __

val mapu_array_model :
  (Universe.t -> Universe.t) -> ('a1 -> 'a2) -> 'a1 array_model -> 'a2
  array_model

val mapu_prim :
  (Universe.t -> Universe.t) -> ('a1 -> 'a2) -> 'a1 prim_val -> 'a2 prim_val

val test_prim : ('a1 -> bool) -> 'a1 prim_val -> bool

val test_primu : (Universe.t -> bool) -> ('a1 -> bool) -> 'a1 prim_val -> bool
