open Datatypes
open Decimal

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module Nat =
 struct
  (** val pred : int -> int **)

  let pred = (fun (n : int) -> if n <= 0 then 0 else n - 1)

  (** val sub : int -> int -> int **)

  let rec sub = (fun (n : int) (m : int) -> if n <= m then 0 else n - m)

  (** val compare : int -> int -> comparison **)

  let rec compare = (fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)

  (** val even : int -> bool **)

  let rec even n =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> true)
      (fun n0 ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> false)
        (fun n' -> even n')
        n0)
      n

  (** val to_little_uint : int -> uint -> uint **)

  let rec to_little_uint n acc =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> acc)
      (fun n0 -> to_little_uint n0 (Little.succ acc))
      n

  (** val to_uint : int -> uint **)

  let to_uint n =
    rev (to_little_uint n (D0 Nil))

  (** val divmod : int -> int -> int -> int -> int * int **)

  let rec divmod x y q u =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> (q, u))
      (fun x' ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> divmod x' y (Stdlib.Int.succ q) y)
        (fun u' -> divmod x' y q u')
        u)
      x

  (** val div : int -> int -> int **)

  let div x y =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> y)
      (fun y' -> fst (divmod x y' 0 y'))
      y

  (** val modulo : int -> int -> int **)

  let modulo x y =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> x)
      (fun y' -> sub y' (snd (divmod x y' 0 y')))
      y

  (** val gcd : int -> int -> int **)

  let rec gcd a b =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> b)
      (fun a' -> gcd (modulo b (Stdlib.Int.succ a')) (Stdlib.Int.succ a'))
      a

  module Private_OrderTac =
   struct
    module IsTotal =
     struct
     end

    module Tac =
     struct
     end
   end

  module Private_Tac =
   struct
   end

  module Private_Dec =
   struct
    (** val max_case_strong :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__
        -> 'a1) -> 'a1 **)

    let max_case_strong n m compat hl hr =
      let c = rocq_CompSpec2Type n m (compare n m) in
      (match c with
       | CompGtT ->
         compat n ((fun (n : int) (m : int) -> if n >= m then n else m) n m)
           __ (hl __)
       | _ ->
         compat m ((fun (n : int) (m : int) -> if n >= m then n else m) n m)
           __ (hr __))

    (** val max_case :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1 **)

    let max_case n m x x0 x1 =
      max_case_strong n m x (fun _ -> x0) (fun _ -> x1)

    (** val max_dec : int -> int -> bool **)

    let max_dec n m =
      max_case n m (fun _ _ _ h0 -> h0) true false

    (** val min_case_strong :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__
        -> 'a1) -> 'a1 **)

    let min_case_strong n m compat hl hr =
      let c = rocq_CompSpec2Type n m (compare n m) in
      (match c with
       | CompGtT ->
         compat m ((fun (n : int) (m : int) -> if n <= m then n else m) n m)
           __ (hr __)
       | _ ->
         compat n ((fun (n : int) (m : int) -> if n <= m then n else m) n m)
           __ (hl __))

    (** val min_case :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1 **)

    let min_case n m x x0 x1 =
      min_case_strong n m x (fun _ -> x0) (fun _ -> x1)

    (** val min_dec : int -> int -> bool **)

    let min_dec n m =
      min_case n m (fun _ _ _ h0 -> h0) true false
   end

  module Private_Parity =
   struct
   end

  module type PrivateBitwiseSpec =
   sig
   end

  module PrivateImplementsBitwiseSpec =
   struct
    (** val div2_double : __ **)

    let div2_double =
      __

    (** val div2_succ_double : __ **)

    let div2_succ_double =
      __

    (** val testbit_odd_0 : __ **)

    let testbit_odd_0 =
      __

    (** val testbit_even_0 : __ **)

    let testbit_even_0 =
      __

    (** val shiftl_spec_low : __ **)

    let shiftl_spec_low =
      __

    (** val div2_bitwise : __ **)

    let div2_bitwise =
      __

    (** val odd_bitwise : __ **)

    let odd_bitwise =
      __

    (** val testbit_bitwise_1 : __ **)

    let testbit_bitwise_1 =
      __

    (** val testbit_bitwise_2 : __ **)

    let testbit_bitwise_2 =
      __

    (** val land_spec : __ **)

    let land_spec =
      __

    (** val ldiff_spec : __ **)

    let ldiff_spec =
      __

    (** val lor_spec : __ **)

    let lor_spec =
      __

    (** val lxor_spec : __ **)

    let lxor_spec =
      __

    (** val div2_spec : __ **)

    let div2_spec =
      __

    (** val testbit_odd_succ : __ **)

    let testbit_odd_succ =
      __

    (** val testbit_even_succ : __ **)

    let testbit_even_succ =
      __

    (** val testbit_neg_r : __ **)

    let testbit_neg_r =
      __

    (** val shiftl_spec_high : __ **)

    let shiftl_spec_high =
      __

    (** val shiftr_spec : __ **)

    let shiftr_spec =
      __
   end

  module Private_NZPow =
   struct
   end

  module Private_NZSqrt =
   struct
   end

  module Private_NZGcdProp =
   struct
   end

  module Private_NDivProp =
   struct
    module Private_NZDiv =
     struct
     end
   end

  module Div0 =
   struct
   end

  module Private_NLcmProp =
   struct
    (** val lcm : int -> int -> int **)

    let lcm a b =
      ( * ) a (div b (gcd a b))
   end

  module Lcm0 =
   struct
   end

  type rocq_EvenT = int

  type rocq_OddT = int

  (** val rocq_EvenT_0 : rocq_EvenT **)

  let rocq_EvenT_0 =
    0

  (** val rocq_EvenT_2 : int -> rocq_EvenT -> rocq_EvenT **)

  let rocq_EvenT_2 _ h0 =
    Stdlib.Int.succ h0

  (** val rocq_OddT_1 : rocq_OddT **)

  let rocq_OddT_1 =
    0

  (** val rocq_OddT_2 : int -> rocq_OddT -> rocq_OddT **)

  let rocq_OddT_2 _ h0 =
    Stdlib.Int.succ h0

  (** val rocq_EvenT_S_OddT : int -> rocq_EvenT -> rocq_OddT **)

  let rocq_EvenT_S_OddT _ h =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> assert false (* absurd case *))
      (fun n -> n)
      h

  (** val rocq_OddT_S_EvenT : int -> rocq_OddT -> rocq_EvenT **)

  let rocq_OddT_S_EvenT _ h =
    h

  (** val even_EvenT : int -> rocq_EvenT **)

  let rec even_EvenT n =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> rocq_EvenT_0)
      (fun n0 ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> assert false (* absurd case *))
        (fun n1 -> let he = even_EvenT n1 in rocq_EvenT_2 n1 he)
        n0)
      n

  (** val odd_OddT : int -> rocq_OddT **)

  let rec odd_OddT n =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> assert false (* absurd case *))
      (fun n0 ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> rocq_OddT_1)
        (fun n1 -> let he = odd_OddT n1 in rocq_OddT_2 n1 he)
        n0)
      n

  (** val rocq_Even_EvenT : int -> rocq_EvenT **)

  let rocq_Even_EvenT =
    even_EvenT

  (** val rocq_Odd_OddT : int -> rocq_OddT **)

  let rocq_Odd_OddT =
    odd_OddT

  (** val rocq_EvenT_OddT_dec : int -> (rocq_EvenT, rocq_OddT) sum **)

  let rocq_EvenT_OddT_dec n =
    if even n then Rocq_inl (even_EvenT n) else Rocq_inr (odd_OddT n)

  (** val rocq_OddT_EvenT_rect :
      (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1 ->
      'a2) -> int -> rocq_OddT -> 'a1 **)

  let rec rocq_OddT_EvenT_rect hQP hQ0 hPQ n0 h =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> assert false (* absurd case *))
        (fun _ -> assert false (* absurd case *))
        h)
      (fun n ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> hQP 0 rocq_EvenT_0 hQ0)
        (fun n1 ->
        let hES = rocq_OddT_S_EvenT (Stdlib.Int.succ n1) h in
        let hO = rocq_EvenT_S_OddT n1 hES in
        hQP (Stdlib.Int.succ n1) hES
          (hPQ n1 hO (rocq_OddT_EvenT_rect hQP hQ0 hPQ n1 hO)))
        n)
      n0

  (** val rocq_EvenT_OddT_rect :
      (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1 ->
      'a2) -> int -> rocq_EvenT -> 'a2 **)

  let rocq_EvenT_OddT_rect hQP hQ0 hPQ n0 hES =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> hQ0)
      (fun n ->
      let hO = rocq_EvenT_S_OddT n hES in
      hPQ n hO (rocq_OddT_EvenT_rect hQP hQ0 hPQ n hO))
      n0
 end
