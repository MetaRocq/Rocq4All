open Byte
open Decimal
open PeanoNat
open Bytestring

(** val nl : String.t **)

let nl =
  String.String (Rocq_x0a, String.EmptyString)

(** val string_of_list_aux :
    ('a1 -> String.t) -> String.t -> 'a1 list -> String.t **)

let rec string_of_list_aux f sep = function
| [] -> String.EmptyString
| a :: l0 ->
  (match l0 with
   | [] -> f a
   | _ :: _ ->
     String.append (f a) (String.append sep (string_of_list_aux f sep l0)))

(** val string_of_list : ('a1 -> String.t) -> 'a1 list -> String.t **)

let string_of_list f l =
  String.append (String.String (Rocq_x5b, String.EmptyString))
    (String.append
      (string_of_list_aux f (String.String (Rocq_x2c, String.EmptyString)) l)
      (String.String (Rocq_x5d, String.EmptyString)))

(** val string_of_uint : uint -> String.t **)

let rec string_of_uint = function
| Nil -> String.EmptyString
| D0 n0 -> String.String (Rocq_x30, (string_of_uint n0))
| D1 n0 -> String.String (Rocq_x31, (string_of_uint n0))
| D2 n0 -> String.String (Rocq_x32, (string_of_uint n0))
| D3 n0 -> String.String (Rocq_x33, (string_of_uint n0))
| D4 n0 -> String.String (Rocq_x34, (string_of_uint n0))
| D5 n0 -> String.String (Rocq_x35, (string_of_uint n0))
| D6 n0 -> String.String (Rocq_x36, (string_of_uint n0))
| D7 n0 -> String.String (Rocq_x37, (string_of_uint n0))
| D8 n0 -> String.String (Rocq_x38, (string_of_uint n0))
| D9 n0 -> String.String (Rocq_x39, (string_of_uint n0))

(** val string_of_nat : int -> String.t **)

let string_of_nat n =
  string_of_uint (Nat.to_uint n)
