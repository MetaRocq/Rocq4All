open Byte
open Classes0
open Datatypes
open ReflectEq

module String =
 struct
  type t =
  | EmptyString
  | String of byte * t

  (** val append : t -> t -> t **)

  let rec append x y =
    match x with
    | EmptyString -> y
    | String (x0, xs) -> String (x0, (append xs y))

  (** val eqb : t -> t -> bool **)

  let rec eqb = (let rec eq a b = a == b || (match a, b with
     | EmptyString, EmptyString -> true
     | String (x, xs), String (y, ys) -> x == y && eq xs ys
     | _, _ -> false) in eq)

  (** val compare : t -> t -> comparison **)

  let rec compare = (let rec cmp xs ys = if xs == ys then Eq else match xs, ys with
     | EmptyString, EmptyString -> Eq | EmptyString, _ -> Lt | _, EmptyString -> Gt
     | String (x, xs0), String (y, ys0) -> (match ByteCompare.compare x y with Eq -> cmp xs0 ys0 | c -> c)
   in cmp)

  (** val concat : t -> t list -> t **)

  let rec concat sep = function
  | [] -> EmptyString
  | s0 :: xs ->
    (match xs with
     | [] -> s0
     | _ :: _ -> append s0 (append sep (concat sep xs)))
 end

module StringOT =
 struct
  type t = String.t

  (** val compare : String.t -> String.t -> comparison **)

  let compare =
    String.compare

  (** val reflect_eq_string : t rocq_ReflectEq **)

  let reflect_eq_string =
    String.eqb

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    eq_dec (rocq_ReflectEq_EqDec reflect_eq_string)
 end
