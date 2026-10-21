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

(** val reflect_eq_pstring : string rocq_ReflectEq **)

let reflect_eq_pstring s1 s2 =
  let filtered_var = compare s1 s2 in
  (match filtered_var with
   | Eq -> true
   | _ -> false)

type ('term, 'p) tPrimProp = __

(** val mapu_array_model :
    (Universe.t -> Universe.t) -> ('a1 -> 'a2) -> 'a1 array_model -> 'a2
    array_model **)

let mapu_array_model fl f ar =
  { array_universe = (fl ar.array_universe); array_type = (f ar.array_type);
    array_default = (f ar.array_default); array_value =
    (map f ar.array_value) }

(** val mapu_prim :
    (Universe.t -> Universe.t) -> ('a1 -> 'a2) -> 'a1 prim_val -> 'a2 prim_val **)

let mapu_prim f g = function
| Rocq_existT (x, p0) ->
  (match x with
   | Rocq_primInt ->
     (match p0 with
      | Rocq_primIntModel i ->
        Rocq_existT (Rocq_primInt, (Rocq_primIntModel i))
      | _ -> assert false (* absurd case *))
   | Rocq_primFloat ->
     (match p0 with
      | Rocq_primFloatModel f0 ->
        Rocq_existT (Rocq_primFloat, (Rocq_primFloatModel f0))
      | _ -> assert false (* absurd case *))
   | Rocq_primString ->
     (match p0 with
      | Rocq_primStringModel s ->
        Rocq_existT (Rocq_primString, (Rocq_primStringModel s))
      | _ -> assert false (* absurd case *))
   | Rocq_primArray ->
     (match p0 with
      | Rocq_primArrayModel a ->
        Rocq_existT (Rocq_primArray, (Rocq_primArrayModel
          (mapu_array_model f g a)))
      | _ -> assert false (* absurd case *)))

(** val test_prim : ('a1 -> bool) -> 'a1 prim_val -> bool **)

let test_prim p = function
| Rocq_existT (x, p1) ->
  (match x with
   | Rocq_primArray ->
     (match p1 with
      | Rocq_primArrayModel a ->
        (&&) ((&&) (forallb p a.array_value) (p a.array_default))
          (p a.array_type)
      | _ -> assert false (* absurd case *))
   | _ -> true)

(** val test_primu :
    (Universe.t -> bool) -> ('a1 -> bool) -> 'a1 prim_val -> bool **)

let test_primu p t0 = function
| Rocq_existT (x, p1) ->
  (match x with
   | Rocq_primArray ->
     (match p1 with
      | Rocq_primArrayModel a ->
        (&&)
          ((&&) ((&&) (p a.array_universe) (forallb t0 a.array_value))
            (t0 a.array_default))
          (t0 a.array_type)
      | _ -> assert false (* absurd case *))
   | _ -> true)
