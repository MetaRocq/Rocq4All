open Byte
open Decimal
open PeanoNat
open Bytestring

val nl : String.t

val string_of_list_aux : ('a1 -> String.t) -> String.t -> 'a1 list -> String.t

val string_of_list : ('a1 -> String.t) -> 'a1 list -> String.t

val string_of_uint : uint -> String.t

val string_of_nat : int -> String.t
