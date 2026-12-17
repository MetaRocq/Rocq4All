open Classes0
open Datatypes
open FMapAVL
open Int0
open MRCompare
open MSetAVL
open OrderedType0
open OrdersAlt
open PeanoNat
open ReflectEq
open Bytestring

type __ = Obj.t

type ident = String.t

type dirpath = ident list

module IdentOT = StringOT

module IdentOTOrig = Backport_OT(IdentOT)

module IdentMap = FMapAVL.Make(IdentOTOrig)

module DirPathOT = ListOrderedType(IdentOT)

type modpath =
| MPfile of dirpath
| MPbound of dirpath * ident * int
| MPdot of modpath * ident

type kername = modpath * ident

module ModPathComp =
 struct
  (** val mpbound_compare :
      DirPathOT.t -> String.t -> int -> DirPathOT.t -> String.t -> int ->
      comparison **)

  let mpbound_compare dp id k dp' id' k' =
    match DirPathOT.compare dp dp' with
    | Eq ->
      (match IdentOT.compare id id' with
       | Eq -> Nat.compare k k'
       | x -> x)
    | x -> x

  (** val compare : modpath -> modpath -> comparison **)

  let rec compare mp mp' =
    match mp with
    | MPfile dp ->
      (match mp' with
       | MPfile dp' -> DirPathOT.compare dp dp'
       | _ -> Gt)
    | MPbound (dp, id, k) ->
      (match mp' with
       | MPfile _ -> Lt
       | MPbound (dp', id', k') -> mpbound_compare dp id k dp' id' k'
       | MPdot (_, _) -> Gt)
    | MPdot (mp0, id) ->
      (match mp' with
       | MPdot (mp'0, id') ->
         (match compare mp0 mp'0 with
          | Eq -> IdentOT.compare id id'
          | x -> x)
       | _ -> Lt)
 end

module KernameComp =
 struct
  type t = kername

  (** val compare :
      (modpath * String.t) -> (modpath * String.t) -> comparison **)

  let compare kn kn' =
    let (mp, id) = kn in
    let (mp', id') = kn' in
    (match ModPathComp.compare mp mp' with
     | Eq -> IdentOT.compare id id'
     | x -> x)
 end

module Kername =
 struct
  type t = kername

  (** val compare :
      (modpath * String.t) -> (modpath * String.t) -> comparison **)

  let compare kn kn' =
    let (mp, id) = kn in
    let (mp', id') = kn' in
    (match ModPathComp.compare mp mp' with
     | Eq -> IdentOT.compare id id'
     | x -> x)

  module OT = OrderedTypeAlt.OrderedType_from_Alt(KernameComp)

  (** val eqb : (modpath * String.t) -> (modpath * String.t) -> bool **)

  let eqb kn kn' =
    match compare kn kn' with
    | Eq -> true
    | _ -> false

  (** val reflect_kername : kername rocq_ReflectEq **)

  let reflect_kername =
    eqb

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    eq_dec (rocq_ReflectEq_EqDec reflect_kername)
 end

module KernameMap = FMapAVL.Make(Kername.OT)

module KernameSet = Make(Kername)

type inductive = { inductive_mind : kername; inductive_ind : int }

(** val eq_inductive_def : inductive -> inductive -> bool **)

let eq_inductive_def i i' =
  let { inductive_mind = i0; inductive_ind = n } = i in
  let { inductive_mind = i'0; inductive_ind = n' } = i' in
  reflect_prod Kername.reflect_kername reflect_nat (i0, n) (i'0, n')

(** val reflect_eq_inductive : inductive rocq_ReflectEq **)

let reflect_eq_inductive =
  eq_inductive_def

type projection = { proj_ind : inductive; proj_npars : int; proj_arg : int }

(** val eq_projection : projection -> projection -> bool **)

let eq_projection p p' =
  reflect_prod (reflect_prod reflect_eq_inductive reflect_nat) reflect_nat
    ((p.proj_ind, p.proj_npars), p.proj_arg) ((p'.proj_ind, p'.proj_npars),
    p'.proj_arg)

(** val reflect_eq_projection : projection rocq_ReflectEq **)

let reflect_eq_projection =
  eq_projection
