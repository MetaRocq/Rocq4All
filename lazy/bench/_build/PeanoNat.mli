open Datatypes
open Decimal

type __ = Obj.t

module Nat :
 sig
  val pred : int -> int

  val sub : int -> int -> int

  val compare : int -> int -> comparison

  val even : int -> bool

  val to_little_uint : int -> uint -> uint

  val to_uint : int -> uint

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int

  val gcd : int -> int -> int

  module Private_OrderTac :
   sig
    module IsTotal :
     sig
     end

    module Tac :
     sig
     end
   end

  module Private_Tac :
   sig
   end

  module Private_Dec :
   sig
    val max_case_strong :
      int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__ ->
      'a1) -> 'a1

    val max_case :
      int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1

    val max_dec : int -> int -> bool

    val min_case_strong :
      int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__ ->
      'a1) -> 'a1

    val min_case :
      int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1

    val min_dec : int -> int -> bool
   end

  module Private_Parity :
   sig
   end

  module type PrivateBitwiseSpec =
   sig
   end

  module PrivateImplementsBitwiseSpec :
   PrivateBitwiseSpec

  module Private_NZPow :
   sig
   end

  module Private_NZSqrt :
   sig
   end

  module Private_NZGcdProp :
   sig
   end

  module Private_NDivProp :
   sig
    module Private_NZDiv :
     sig
     end
   end

  module Div0 :
   sig
   end

  module Private_NLcmProp :
   sig
    val lcm : int -> int -> int
   end

  module Lcm0 :
   sig
   end

  type rocq_EvenT = int

  type rocq_OddT = int

  val rocq_EvenT_0 : rocq_EvenT

  val rocq_EvenT_2 : int -> rocq_EvenT -> rocq_EvenT

  val rocq_OddT_1 : rocq_OddT

  val rocq_OddT_2 : int -> rocq_OddT -> rocq_OddT

  val rocq_EvenT_S_OddT : int -> rocq_EvenT -> rocq_OddT

  val rocq_OddT_S_EvenT : int -> rocq_OddT -> rocq_EvenT

  val even_EvenT : int -> rocq_EvenT

  val odd_OddT : int -> rocq_OddT

  val rocq_Even_EvenT : int -> rocq_EvenT

  val rocq_Odd_OddT : int -> rocq_OddT

  val rocq_EvenT_OddT_dec : int -> (rocq_EvenT, rocq_OddT) sum

  val rocq_OddT_EvenT_rect :
    (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1 ->
    'a2) -> int -> rocq_OddT -> 'a1

  val rocq_EvenT_OddT_rect :
    (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1 ->
    'a2) -> int -> rocq_EvenT -> 'a2
 end
