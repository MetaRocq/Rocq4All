open Decimal
open Hexadecimal
open Number

val sub : int -> int -> int

val tail_add : int -> int -> int

val tail_addmul : int -> int -> int -> int

val tail_mul : int -> int -> int

val of_uint_acc : Decimal.uint -> int -> int

val of_uint : Decimal.uint -> int

val of_hex_uint_acc : Hexadecimal.uint -> int -> int

val of_hex_uint : Hexadecimal.uint -> int

val of_num_uint : uint -> int

module NumberNotations :
 sig
 end
