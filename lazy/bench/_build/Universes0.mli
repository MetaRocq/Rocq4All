open BasicAst
open Bool
open Byte
open Classes0
open Datatypes
open DecidableClass
open Decimal
open EqDecInstances
open Hexadecimal
open Int0
open Kernames
open List0
open ListDef
open MRClasses
open MRList
open MRPrelude
open MRString
open MSetAVL
open MSetList
open MSetProperties
open Nat0
open Number
open PeanoNat
open ReflectEq
open SemiLattice
open UnivConstraintType
open Bytestring

type __ = Obj.t

type valuation = { valuation_mono : (String.t -> int);
                   valuation_poly : (int -> int) }

type 'a rocq_Evaluable = valuation -> 'a -> int

val rocq_val : 'a1 rocq_Evaluable -> valuation -> 'a1 -> int

type valuation_inf = { valuation_inf_mono : (String.t -> int option);
                       valuation_inf_poly : (int -> int option) }

type 'a rocq_EvaluableInf = valuation_inf -> 'a -> int option

val val_inf : 'a1 rocq_EvaluableInf -> valuation_inf -> 'a1 -> int option

module Level :
 sig
  type t_ =
  | Rocq_lzero
  | Rocq_level of String.t
  | Rocq_lvar of int

  val t__rect : 'a1 -> (String.t -> 'a1) -> (int -> 'a1) -> t_ -> 'a1

  val t__rec : 'a1 -> (String.t -> 'a1) -> (int -> 'a1) -> t_ -> 'a1

  val rocq_NoConfusionPackage_t_ : t_ rocq_NoConfusionPackage

  type t = t_

  val is_set : t -> bool

  val is_var : t -> bool

  val rocq_Evaluable : t rocq_Evaluable

  val rocq_EvaluableInf : t rocq_EvaluableInf

  val compare : t -> t -> comparison

  val lt__sig_pack : t -> t -> (t * t) * __

  val lt__Signature : t -> t -> (t * t) * __

  val eq_level : t_ -> t_ -> bool

  val reflect_level : t rocq_ReflectEq

  val eqb : t_ -> t_ -> bool

  val eqb_spec : t -> t -> reflect

  val eq_dec : t -> t -> bool

  val reflect_eq : t rocq_ReflectEq
 end

module LevelSet :
 sig
  module Raw :
   sig
    type elt = Level.t_

    type tree =
    | Leaf
    | Node of Z_as_Int.t * tree * Level.t_ * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : Level.t_ -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : Level.t_ list -> tree -> Level.t_ list

    val elements : tree -> Level.t_ list

    val rev_elements_aux : Level.t_ list -> tree -> Level.t_ list

    val rev_elements : tree -> Level.t_ list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      Level.t_ -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> Level.t_ -> tree -> bool

    val subsetr : (tree -> bool) -> Level.t_ -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val height : t -> Z_as_Int.t

    val singleton : Level.t_ -> tree

    val create : t -> Level.t_ -> t -> tree

    val assert_false : t -> Level.t_ -> t -> tree

    val bal : t -> Level.t_ -> t -> tree

    val add : Level.t_ -> tree -> tree

    val join : tree -> elt -> t -> t

    val remove_min : tree -> elt -> t -> t * elt

    val merge : tree -> tree -> tree

    val remove : Level.t_ -> tree -> tree

    val concat : tree -> tree -> tree

    type triple = { t_left : t; t_in : bool; t_right : t }

    val t_left : triple -> t

    val t_in : triple -> bool

    val t_right : triple -> t

    val split : Level.t_ -> tree -> triple

    val inter : tree -> tree -> tree

    val diff : tree -> tree -> tree

    val union : tree -> tree -> tree

    val filter : (elt -> bool) -> tree -> tree

    val partition : (elt -> bool) -> t -> t * t

    val ltb_tree : Level.t_ -> tree -> bool

    val gtb_tree : Level.t_ -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = Level.t_

          val compare : Level.t_ -> Level.t_ -> comparison

          val eq_dec : Level.t_ -> Level.t_ -> bool
         end

        module TO :
         sig
          type t = Level.t_

          val compare : Level.t_ -> Level.t_ -> comparison

          val eq_dec : Level.t_ -> Level.t_ -> bool
         end
       end

      val eq_dec : Level.t_ -> Level.t_ -> bool

      val lt_dec : Level.t_ -> Level.t_ -> bool

      val eqb : Level.t_ -> Level.t_ -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = Level.t_

            val compare : Level.t_ -> Level.t_ -> comparison

            val eq_dec : Level.t_ -> Level.t_ -> bool
           end

          module TO :
           sig
            type t = Level.t_

            val compare : Level.t_ -> Level.t_ -> comparison

            val eq_dec : Level.t_ -> Level.t_ -> bool
           end
         end

        val eq_dec : Level.t_ -> Level.t_ -> bool

        val lt_dec : Level.t_ -> Level.t_ -> bool

        val eqb : Level.t_ -> Level.t_ -> bool
       end
     end

    val flatten_e : enumeration -> elt list
   end

  module E :
   sig
    type t = Level.t_

    val compare : Level.t_ -> Level.t_ -> comparison

    val eq_dec : Level.t_ -> Level.t_ -> bool
   end

  type elt = Level.t_

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option
 end

module LevelSetOrdProp :
 sig
  module ME :
   sig
    module OrderTac :
     sig
      module OTF :
       sig
        type t = Level.t_

        val compare : Level.t_ -> Level.t_ -> comparison

        val eq_dec : Level.t_ -> Level.t_ -> bool
       end

      module TO :
       sig
        type t = Level.t_

        val compare : Level.t_ -> Level.t_ -> comparison

        val eq_dec : Level.t_ -> Level.t_ -> bool
       end
     end

    val eq_dec : Level.t_ -> Level.t_ -> bool

    val lt_dec : Level.t_ -> Level.t_ -> bool

    val eqb : Level.t_ -> Level.t_ -> bool
   end

  module ML :
   sig
   end

  module P :
   sig
    module Dec :
     sig
      module F :
       sig
        val eqb : Level.t_ -> Level.t_ -> bool
       end

      module MSetLogicalFacts :
       sig
       end

      module MSetDecideAuxiliary :
       sig
       end

      module MSetDecideTestCases :
       sig
       end
     end

    module FM :
     sig
      val eqb : Level.t_ -> Level.t_ -> bool
     end

    val rocq_In_dec : LevelSet.elt -> LevelSet.t -> bool

    val of_list : LevelSet.elt list -> LevelSet.t

    val to_list : LevelSet.t -> LevelSet.elt list

    val fold_rec :
      (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t -> __
      -> 'a2) -> (LevelSet.elt -> 'a1 -> LevelSet.t -> LevelSet.t -> __ -> __
      -> __ -> 'a2 -> 'a2) -> 'a2

    val fold_rec_bis :
      (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
      LevelSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1
      -> LevelSet.t -> __ -> __ -> 'a2 -> 'a2) -> 'a2

    val fold_rec_nodep :
      (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> 'a2 ->
      (LevelSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

    val fold_rec_weak :
      (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.t -> LevelSet.t -> 'a1
      -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1 -> LevelSet.t -> __
      -> 'a2 -> 'a2) -> LevelSet.t -> 'a2

    val fold_rel :
      (LevelSet.elt -> 'a1 -> 'a1) -> (LevelSet.elt -> 'a2 -> 'a2) -> 'a1 ->
      'a2 -> LevelSet.t -> 'a3 -> (LevelSet.elt -> 'a1 -> 'a2 -> __ -> 'a3 ->
      'a3) -> 'a3

    val set_induction :
      (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
      LevelSet.elt -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

    val set_induction_bis :
      (LevelSet.t -> LevelSet.t -> __ -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.elt
      -> LevelSet.t -> __ -> 'a1 -> 'a1) -> LevelSet.t -> 'a1

    val cardinal_inv_2 : LevelSet.t -> int -> LevelSet.elt

    val cardinal_inv_2b : LevelSet.t -> LevelSet.elt
   end

  val gtb : Level.t_ -> Level.t_ -> bool

  val leb : Level.t_ -> Level.t_ -> bool

  val elements_lt : Level.t_ -> LevelSet.t -> Level.t_ list

  val elements_ge : Level.t_ -> LevelSet.t -> Level.t_ list

  val set_induction_max :
    (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 -> Level.t_
    -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

  val set_induction_min :
    (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 -> Level.t_
    -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1
 end

module LevelSetProp :
 sig
  module Dec :
   sig
    module F :
     sig
      val eqb : Level.t_ -> Level.t_ -> bool
     end

    module MSetLogicalFacts :
     sig
     end

    module MSetDecideAuxiliary :
     sig
     end

    module MSetDecideTestCases :
     sig
     end
   end

  module FM :
   sig
    val eqb : Level.t_ -> Level.t_ -> bool
   end

  val rocq_In_dec : LevelSet.elt -> LevelSet.t -> bool

  val of_list : LevelSet.elt list -> LevelSet.t

  val to_list : LevelSet.t -> LevelSet.elt list

  val fold_rec :
    (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t -> __ ->
    'a2) -> (LevelSet.elt -> 'a1 -> LevelSet.t -> LevelSet.t -> __ -> __ ->
    __ -> 'a2 -> 'a2) -> 'a2

  val fold_rec_bis :
    (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
    LevelSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1 ->
    LevelSet.t -> __ -> __ -> 'a2 -> 'a2) -> 'a2

  val fold_rec_nodep :
    (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> 'a2 -> (LevelSet.elt
    -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

  val fold_rec_weak :
    (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.t -> LevelSet.t -> 'a1
    -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1 -> LevelSet.t -> __
    -> 'a2 -> 'a2) -> LevelSet.t -> 'a2

  val fold_rel :
    (LevelSet.elt -> 'a1 -> 'a1) -> (LevelSet.elt -> 'a2 -> 'a2) -> 'a1 ->
    'a2 -> LevelSet.t -> 'a3 -> (LevelSet.elt -> 'a1 -> 'a2 -> __ -> 'a3 ->
    'a3) -> 'a3

  val set_induction :
    (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
    LevelSet.elt -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

  val set_induction_bis :
    (LevelSet.t -> LevelSet.t -> __ -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.elt ->
    LevelSet.t -> __ -> 'a1 -> 'a1) -> LevelSet.t -> 'a1

  val cardinal_inv_2 : LevelSet.t -> int -> LevelSet.elt

  val cardinal_inv_2b : LevelSet.t -> LevelSet.elt
 end

module LevelExpr :
 sig
  type t = Level.t * int

  val rocq_Evaluable : t rocq_Evaluable

  val rocq_EvaluableInf : t rocq_EvaluableInf

  val succ : t -> t

  val add : int -> t -> t

  val level : t -> Level.t

  val get_level : t -> Level.t

  val get_noprop : t -> Level.t option

  val is_level : t -> bool

  val make : Level.t -> t

  val set : t

  val type1 : t

  val lt__sig_pack : t -> t -> (t * t) * __

  val lt__Signature : t -> t -> (t * t) * __

  val compare : t -> t -> comparison

  val reflect_t : t rocq_ReflectEq

  val eq_dec : t -> t -> bool
 end

module LevelExprSet :
 sig
  module E :
   sig
    type t = Level.t * int

    val compare : (Level.t * int) -> (Level.t * int) -> comparison

    val eq_dec : (Level.t * int) -> (Level.t * int) -> bool
   end

  module Raw :
   sig
    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = Level.t * int

          val compare : (Level.t * int) -> (Level.t * int) -> comparison

          val eq_dec : (Level.t * int) -> (Level.t * int) -> bool
         end

        module TO :
         sig
          type t = Level.t * int

          val compare : (Level.t * int) -> (Level.t * int) -> comparison

          val eq_dec : (Level.t * int) -> (Level.t * int) -> bool
         end
       end

      val eq_dec : (Level.t * int) -> (Level.t * int) -> bool

      val lt_dec : (Level.t * int) -> (Level.t * int) -> bool

      val eqb : (Level.t * int) -> (Level.t * int) -> bool
     end

    module ML :
     sig
     end

    type elt = Level.t * int

    type t = elt list

    val empty : t

    val is_empty : t -> bool

    val mem : (Level.t * int) -> (Level.t * int) list -> bool

    val add : (Level.t * int) -> (Level.t * int) list -> (Level.t * int) list

    val singleton : elt -> elt list

    val remove : (Level.t * int) -> (Level.t * int) list -> t

    val union : t -> t -> t

    val inter : t -> t -> t

    val diff : t -> t -> t

    val equal : t -> t -> bool

    val subset : (Level.t * int) list -> (Level.t * int) list -> bool

    val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

    val filter : (elt -> bool) -> t -> t

    val for_all : (elt -> bool) -> t -> bool

    val exists_ : (elt -> bool) -> t -> bool

    val partition : (elt -> bool) -> t -> t * t

    val cardinal : t -> int

    val elements : t -> elt list

    val min_elt : t -> elt option

    val max_elt : t -> elt option

    val choose : t -> elt option

    val compare : (Level.t * int) list -> (Level.t * int) list -> comparison

    val inf : (Level.t * int) -> (Level.t * int) list -> bool

    val isok : (Level.t * int) list -> bool

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = Level.t * int

            val compare : (Level.t * int) -> (Level.t * int) -> comparison

            val eq_dec : (Level.t * int) -> (Level.t * int) -> bool
           end

          module TO :
           sig
            type t = Level.t * int

            val compare : (Level.t * int) -> (Level.t * int) -> comparison

            val eq_dec : (Level.t * int) -> (Level.t * int) -> bool
           end
         end

        val eq_dec : (Level.t * int) -> (Level.t * int) -> bool

        val lt_dec : (Level.t * int) -> (Level.t * int) -> bool

        val eqb : (Level.t * int) -> (Level.t * int) -> bool
       end
     end
   end

  type elt = Level.t * int

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val reflect_eq : t rocq_ReflectEq
 end

module Universe :
 sig
  module Q :
   sig
    type t = int

    val zero : int

    val one : int

    val two : int

    val succ : int -> int

    val pred : int -> int

    val add : int -> int -> int

    val double : int -> int

    val mul : int -> int -> int

    val sub : int -> int -> int

    val eqb : int -> int -> bool

    val leb : int -> int -> bool

    val ltb : int -> int -> bool

    val compare : int -> int -> comparison

    val max : int -> int -> int

    val min : int -> int -> int

    val even : int -> bool

    val odd : int -> bool

    val pow : int -> int -> int

    val tail_add : int -> int -> int

    val tail_addmul : int -> int -> int -> int

    val tail_mul : int -> int -> int

    val of_uint_acc : Decimal.uint -> int -> int

    val of_uint : Decimal.uint -> int

    val of_hex_uint_acc : Hexadecimal.uint -> int -> int

    val of_hex_uint : Hexadecimal.uint -> int

    val of_num_uint : uint -> int

    val to_little_uint : int -> Decimal.uint -> Decimal.uint

    val to_uint : int -> Decimal.uint

    val to_little_hex_uint : int -> Hexadecimal.uint -> Hexadecimal.uint

    val to_hex_uint : int -> Hexadecimal.uint

    val to_num_uint : int -> uint

    val to_num_hex_uint : int -> uint

    val of_int : Decimal.signed_int -> int option

    val of_hex_int : Hexadecimal.signed_int -> int option

    val of_num_int : signed_int -> int option

    val to_int : int -> Decimal.signed_int

    val to_hex_int : int -> Hexadecimal.signed_int

    val to_num_int : int -> signed_int

    val divmod : int -> int -> int -> int -> int * int

    val div : int -> int -> int

    val modulo : int -> int -> int

    val gcd : int -> int -> int

    val square : int -> int

    val sqrt_iter : int -> int -> int -> int -> int

    val sqrt : int -> int

    val log2_iter : int -> int -> int -> int -> int

    val log2 : int -> int

    val iter : int -> ('a1 -> 'a1) -> 'a1 -> 'a1

    val div2 : int -> int

    val testbit : int -> int -> bool

    val shiftl : int -> int -> int

    val shiftr : int -> int -> int

    val bitwise : (bool -> bool -> bool) -> int -> int -> int -> int

    val rocq_land : int -> int -> int

    val rocq_lor : int -> int -> int

    val ldiff : int -> int -> int

    val rocq_lxor : int -> int -> int

    module NumberNotations :
     sig
     end

    val recursion : 'a1 -> (int -> 'a1 -> 'a1) -> int -> 'a1

    val rocq_Decidable_eq_nat : int -> int -> rocq_Decidable

    val rocq_Decidable_le_nat : int -> int -> rocq_Decidable

    val eq_dec : int -> int -> bool

    val leb_spec0 : int -> int -> reflect

    val ltb_spec0 : int -> int -> reflect

    module Private_OrderTac :
     sig
      module IsTotal :
       sig
       end

      module Tac :
       sig
       end
     end

    val measure_right_induction :
      ('a1 -> int) -> int -> ('a1 -> __ -> ('a1 -> __ -> 'a2) -> 'a2) -> 'a1
      -> 'a2

    val measure_left_induction :
      ('a1 -> int) -> int -> ('a1 -> __ -> ('a1 -> __ -> 'a2) -> 'a2) -> 'a1
      -> 'a2

    val measure_induction :
      ('a1 -> int) -> ('a1 -> ('a1 -> __ -> 'a2) -> 'a2) -> 'a1 -> 'a2

    module Private_Tac :
     sig
     end

    module Private_Dec :
     sig
      val max_case_strong :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__
        -> 'a1) -> 'a1

      val max_case :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1

      val max_dec : int -> int -> bool

      val min_case_strong :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> (__ -> 'a1) -> (__
        -> 'a1) -> 'a1

      val min_case :
        int -> int -> (int -> int -> __ -> 'a1 -> 'a1) -> 'a1 -> 'a1 -> 'a1

      val min_dec : int -> int -> bool
     end

    val max_case_strong : int -> int -> (__ -> 'a1) -> (__ -> 'a1) -> 'a1

    val max_case : int -> int -> 'a1 -> 'a1 -> 'a1

    val max_dec : int -> int -> bool

    val min_case_strong : int -> int -> (__ -> 'a1) -> (__ -> 'a1) -> 'a1

    val min_case : int -> int -> 'a1 -> 'a1 -> 'a1

    val min_dec : int -> int -> bool

    module Private_Parity :
     sig
     end

    val iter_rect :
      ('a1 -> 'a1) -> 'a1 -> 'a2 -> (int -> 'a1 -> 'a2 -> 'a2) -> int -> 'a2

    module type PrivateBitwiseSpec =
     sig
     end

    module PrivateImplementsBitwiseSpec :
     Nat.PrivateBitwiseSpec

    module Private_NZPow :
     sig
     end

    module Private_NZSqrt :
     sig
     end

    val sqrt_up : int -> int

    val log2_up : int -> int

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

    val lcm : int -> int -> int

    module Lcm0 :
     sig
     end

    val eqb_spec : int -> int -> reflect

    val b2n : bool -> int

    val setbit : int -> int -> int

    val clearbit : int -> int -> int

    val ones : int -> int

    val lnot : int -> int -> int

    val rocq_Even_Odd_dec : int -> bool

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

    val comm_monoid : int CommutativeMonoid.rocq_IsCommMonoid

    val reflect_eq : t rocq_ReflectEq
   end

  module NES :
   sig
    module LevelExprSetFact :
     sig
      val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
     end

    module LevelExprSetOrdProp :
     sig
      module ME :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = Level.t_ * int

            val compare : (Level.t_ * int) -> (Level.t_ * int) -> comparison

            val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool
           end

          module TO :
           sig
            type t = Level.t_ * int

            val compare : (Level.t_ * int) -> (Level.t_ * int) -> comparison

            val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool
           end
         end

        val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool

        val lt_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool

        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      module ML :
       sig
       end

      module P :
       sig
        module Dec :
         sig
          module F :
           sig
            val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
           end

          module MSetLogicalFacts :
           sig
           end

          module MSetDecideAuxiliary :
           sig
           end

          module MSetDecideTestCases :
           sig
           end
         end

        module FM :
         sig
          val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
         end

        val rocq_In_dec : LevelExprSet.elt -> LevelExprSet.t -> bool

        val of_list : LevelExprSet.elt list -> LevelExprSet.t

        val to_list : LevelExprSet.t -> LevelExprSet.elt list

        val fold_rec :
          (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
          (LevelExprSet.t -> __ -> 'a2) -> (LevelExprSet.elt -> 'a1 ->
          LevelExprSet.t -> LevelExprSet.t -> __ -> __ -> __ -> 'a2 -> 'a2)
          -> 'a2

        val fold_rec_bis :
          (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
          (LevelExprSet.t -> LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) ->
          'a2 -> (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> __ ->
          'a2 -> 'a2) -> 'a2

        val fold_rec_nodep :
          (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t -> 'a2 ->
          (LevelExprSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

        val fold_rec_weak :
          (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelExprSet.t ->
          LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 ->
          (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> 'a2 -> 'a2) ->
          LevelExprSet.t -> 'a2

        val fold_rel :
          (LevelExprSet.elt -> 'a1 -> 'a1) -> (LevelExprSet.elt -> 'a2 ->
          'a2) -> 'a1 -> 'a2 -> LevelExprSet.t -> 'a3 -> (LevelExprSet.elt ->
          'a1 -> 'a2 -> __ -> 'a3 -> 'a3) -> 'a3

        val set_induction :
          (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t
          -> 'a1 -> LevelExprSet.elt -> __ -> __ -> 'a1) -> LevelExprSet.t ->
          'a1

        val set_induction_bis :
          (LevelExprSet.t -> LevelExprSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
          (LevelExprSet.elt -> LevelExprSet.t -> __ -> 'a1 -> 'a1) ->
          LevelExprSet.t -> 'a1

        val cardinal_inv_2 : LevelExprSet.t -> int -> LevelExprSet.elt

        val cardinal_inv_2b : LevelExprSet.t -> LevelExprSet.elt
       end

      val gtb : (Level.t_ * int) -> (Level.t_ * int) -> bool

      val leb : (Level.t_ * int) -> (Level.t_ * int) -> bool

      val elements_lt :
        (Level.t_ * int) -> LevelExprSet.t -> (Level.t_ * int) list

      val elements_ge :
        (Level.t_ * int) -> LevelExprSet.t -> (Level.t_ * int) list

      val set_induction_max :
        (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
        'a1 -> (Level.t_ * int) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

      val set_induction_min :
        (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
        'a1 -> (Level.t_ * int) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1
     end

    module LevelExprSetProp :
     sig
      module Dec :
       sig
        module F :
         sig
          val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
         end

        module MSetLogicalFacts :
         sig
         end

        module MSetDecideAuxiliary :
         sig
         end

        module MSetDecideTestCases :
         sig
         end
       end

      module FM :
       sig
        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      val rocq_In_dec : LevelExprSet.elt -> LevelExprSet.t -> bool

      val of_list : LevelExprSet.elt list -> LevelExprSet.t

      val to_list : LevelExprSet.t -> LevelExprSet.elt list

      val fold_rec :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
        (LevelExprSet.t -> __ -> 'a2) -> (LevelExprSet.elt -> 'a1 ->
        LevelExprSet.t -> LevelExprSet.t -> __ -> __ -> __ -> 'a2 -> 'a2) ->
        'a2

      val fold_rec_bis :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
        (LevelExprSet.t -> LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2
        -> (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> __ -> 'a2 ->
        'a2) -> 'a2

      val fold_rec_nodep :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t -> 'a2 ->
        (LevelExprSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

      val fold_rec_weak :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelExprSet.t ->
        LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 ->
        (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> 'a2 -> 'a2) ->
        LevelExprSet.t -> 'a2

      val fold_rel :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> (LevelExprSet.elt -> 'a2 -> 'a2)
        -> 'a1 -> 'a2 -> LevelExprSet.t -> 'a3 -> (LevelExprSet.elt -> 'a1 ->
        'a2 -> __ -> 'a3 -> 'a3) -> 'a3

      val set_induction :
        (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
        'a1 -> LevelExprSet.elt -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

      val set_induction_bis :
        (LevelExprSet.t -> LevelExprSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
        (LevelExprSet.elt -> LevelExprSet.t -> __ -> 'a1 -> 'a1) ->
        LevelExprSet.t -> 'a1

      val cardinal_inv_2 : LevelExprSet.t -> int -> LevelExprSet.elt

      val cardinal_inv_2b : LevelExprSet.t -> LevelExprSet.elt
     end

    module UCS :
     sig
      module E :
       sig
        type t = Level.t_ * int

        val compare : (Level.t_ * int) -> (Level.t_ * int) -> comparison

        val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      type elt = Level.t_ * int

      type t = LevelExprSet.t

      val empty : t

      val is_empty : t -> bool

      val mem : elt -> t -> bool

      val add : elt -> t -> t

      val singleton : elt -> t

      val remove : elt -> t -> t

      val union : t -> t -> t

      val inter : t -> t -> t

      val diff : t -> t -> t

      val equal : t -> t -> bool

      val subset : t -> t -> bool

      val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

      val for_all : (elt -> bool) -> t -> bool

      val exists_ : (elt -> bool) -> t -> bool

      val filter : (elt -> bool) -> t -> t

      val partition : (elt -> bool) -> t -> t * t

      val cardinal : t -> int

      val elements : t -> elt list

      val choose : t -> elt option

      val eq_dec : t -> t -> bool

      val compare : t -> t -> comparison

      val min_elt : t -> elt option

      val max_elt : t -> elt option

      val reflect_eq : t rocq_ReflectEq
     end

    module LevelSetOrdProp :
     sig
      module ME :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = Level.t_

            val compare : Level.t_ -> Level.t_ -> comparison

            val eq_dec : Level.t_ -> Level.t_ -> bool
           end

          module TO :
           sig
            type t = Level.t_

            val compare : Level.t_ -> Level.t_ -> comparison

            val eq_dec : Level.t_ -> Level.t_ -> bool
           end
         end

        val eq_dec : Level.t_ -> Level.t_ -> bool

        val lt_dec : Level.t_ -> Level.t_ -> bool

        val eqb : Level.t_ -> Level.t_ -> bool
       end

      module ML :
       sig
       end

      module P :
       sig
        module Dec :
         sig
          module F :
           sig
            val eqb : Level.t_ -> Level.t_ -> bool
           end

          module MSetLogicalFacts :
           sig
           end

          module MSetDecideAuxiliary :
           sig
           end

          module MSetDecideTestCases :
           sig
           end
         end

        module FM :
         sig
          val eqb : Level.t_ -> Level.t_ -> bool
         end

        val rocq_In_dec : LevelSet.elt -> LevelSet.t -> bool

        val of_list : LevelSet.elt list -> LevelSet.t

        val to_list : LevelSet.t -> LevelSet.elt list

        val fold_rec :
          (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
          __ -> 'a2) -> (LevelSet.elt -> 'a1 -> LevelSet.t -> LevelSet.t ->
          __ -> __ -> __ -> 'a2 -> 'a2) -> 'a2

        val fold_rec_bis :
          (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
          LevelSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt ->
          'a1 -> LevelSet.t -> __ -> __ -> 'a2 -> 'a2) -> 'a2

        val fold_rec_nodep :
          (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> 'a2 ->
          (LevelSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

        val fold_rec_weak :
          (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.t -> LevelSet.t ->
          'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1 ->
          LevelSet.t -> __ -> 'a2 -> 'a2) -> LevelSet.t -> 'a2

        val fold_rel :
          (LevelSet.elt -> 'a1 -> 'a1) -> (LevelSet.elt -> 'a2 -> 'a2) -> 'a1
          -> 'a2 -> LevelSet.t -> 'a3 -> (LevelSet.elt -> 'a1 -> 'a2 -> __ ->
          'a3 -> 'a3) -> 'a3

        val set_induction :
          (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
          LevelSet.elt -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

        val set_induction_bis :
          (LevelSet.t -> LevelSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
          (LevelSet.elt -> LevelSet.t -> __ -> 'a1 -> 'a1) -> LevelSet.t ->
          'a1

        val cardinal_inv_2 : LevelSet.t -> int -> LevelSet.elt

        val cardinal_inv_2b : LevelSet.t -> LevelSet.elt
       end

      val gtb : Level.t_ -> Level.t_ -> bool

      val leb : Level.t_ -> Level.t_ -> bool

      val elements_lt : Level.t_ -> LevelSet.t -> Level.t_ list

      val elements_ge : Level.t_ -> LevelSet.t -> Level.t_ list

      val set_induction_max :
        (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
        Level.t_ -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

      val set_induction_min :
        (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
        Level.t_ -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1
     end

    module LevelSetProp :
     sig
      module Dec :
       sig
        module F :
         sig
          val eqb : Level.t_ -> Level.t_ -> bool
         end

        module MSetLogicalFacts :
         sig
         end

        module MSetDecideAuxiliary :
         sig
         end

        module MSetDecideTestCases :
         sig
         end
       end

      module FM :
       sig
        val eqb : Level.t_ -> Level.t_ -> bool
       end

      val rocq_In_dec : LevelSet.elt -> LevelSet.t -> bool

      val of_list : LevelSet.elt list -> LevelSet.t

      val to_list : LevelSet.t -> LevelSet.elt list

      val fold_rec :
        (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
        __ -> 'a2) -> (LevelSet.elt -> 'a1 -> LevelSet.t -> LevelSet.t -> __
        -> __ -> __ -> 'a2 -> 'a2) -> 'a2

      val fold_rec_bis :
        (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> (LevelSet.t ->
        LevelSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1
        -> LevelSet.t -> __ -> __ -> 'a2 -> 'a2) -> 'a2

      val fold_rec_nodep :
        (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelSet.t -> 'a2 ->
        (LevelSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

      val fold_rec_weak :
        (LevelSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelSet.t -> LevelSet.t ->
        'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelSet.elt -> 'a1 -> LevelSet.t
        -> __ -> 'a2 -> 'a2) -> LevelSet.t -> 'a2

      val fold_rel :
        (LevelSet.elt -> 'a1 -> 'a1) -> (LevelSet.elt -> 'a2 -> 'a2) -> 'a1
        -> 'a2 -> LevelSet.t -> 'a3 -> (LevelSet.elt -> 'a1 -> 'a2 -> __ ->
        'a3 -> 'a3) -> 'a3

      val set_induction :
        (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
        LevelSet.elt -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

      val set_induction_bis :
        (LevelSet.t -> LevelSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
        (LevelSet.elt -> LevelSet.t -> __ -> 'a1 -> 'a1) -> LevelSet.t -> 'a1

      val cardinal_inv_2 : LevelSet.t -> int -> LevelSet.elt

      val cardinal_inv_2b : LevelSet.t -> LevelSet.elt
     end

    module LevelSetDecide :
     sig
      module F :
       sig
        val eqb : Level.t_ -> Level.t_ -> bool
       end

      module MSetLogicalFacts :
       sig
       end

      module MSetDecideAuxiliary :
       sig
       end

      module MSetDecideTestCases :
       sig
       end
     end

    module LevelExprSetDecide :
     sig
      module F :
       sig
        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      module MSetLogicalFacts :
       sig
       end

      module MSetDecideAuxiliary :
       sig
       end

      module MSetDecideTestCases :
       sig
       end
     end

    module LevelExprSetExtraDecide :
     sig
      module F :
       sig
        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      module MSetLogicalFacts :
       sig
       end

      module MSetDecideAuxiliary :
       sig
       end

      module MSetDecideTestCases :
       sig
       end
     end

    module OfQ :
     sig
     end

    val level : (Level.t * int) -> Level.t_

    val leset_levels : LevelExprSet.t -> LevelSet.t

    type t =
      LevelExprSet.t
      (* singleton inductive, whose constructor was Build_t *)

    val t_set : t -> LevelExprSet.t

    val levels : t -> LevelSet.t

    val reflect_eq : t rocq_ReflectEq

    val singleton : (Level.t * int) -> t

    val add : (Level.t * int) -> t -> t

    val add_list : (Level.t * int) list -> t -> t

    val to_nonempty_list_clause_1 :
      t -> LevelExprSet.elt list -> (Level.t * int) * (Level.t * int) list

    val to_nonempty_list : t -> (Level.t * int) * (Level.t * int) list

    type to_nonempty_list_graph =
    | Rocq_to_nonempty_list_graph_refinement_1 of t
       * to_nonempty_list_clause_1_graph
    and to_nonempty_list_clause_1_graph =
    | Rocq_to_nonempty_list_clause_1_graph_equation_1 of t
    | Rocq_to_nonempty_list_clause_1_graph_equation_2 of t * LevelExprSet.elt
       * LevelExprSet.elt list

    val to_nonempty_list_graph_mut :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> ((Level.t * int) * (Level.t * int) list) ->
      to_nonempty_list_graph -> 'a1

    val to_nonempty_list_clause_1_graph_mut :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> LevelExprSet.elt list -> ((Level.t * int) * (Level.t * int)
      list) -> to_nonempty_list_clause_1_graph -> 'a2

    val to_nonempty_list_graph_rect :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> ((Level.t * int) * (Level.t * int) list) ->
      to_nonempty_list_graph -> 'a1

    val to_nonempty_list_graph_correct : t -> to_nonempty_list_graph

    val to_nonempty_list_elim :
      (t -> __ -> __ -> 'a1) -> (t -> LevelExprSet.elt -> LevelExprSet.elt
      list -> __ -> __ -> 'a1) -> t -> 'a1

    val rocq_FunctionalElimination_to_nonempty_list :
      (t -> __ -> __ -> __) -> (t -> LevelExprSet.elt -> LevelExprSet.elt
      list -> __ -> __ -> __) -> t -> __

    val rocq_FunctionalInduction_to_nonempty_list :
      (t -> (Level.t * int) * (Level.t * int) list) rocq_FunctionalInduction

    val map_levelexprset :
      (LevelExprSet.elt -> LevelExprSet.elt) -> LevelExprSet.t ->
      LevelExprSet.t

    val map : ((Level.t * int) -> Level.t * int) -> t -> t

    val non_empty_union : t -> t -> t

    val union : t -> t -> t

    val choose : t -> Level.t * int

    val elim :
      ((Level.t * int) -> 'a1) -> (LevelExprSet.elt -> t -> 'a1 -> __ -> 'a1)
      -> t -> 'a1

    val add_expr : int -> (Level.t * int) -> Level.t_ * int

    val add_prems : int -> t -> t

    val choose_prems : t -> Level.t * int

    val interp_expr :
      ('a1, int) Semilattice.rocq_Semilattice -> (Level.t_ -> 'a1) ->
      (Level.t_ * int) -> 'a1

    val interp_nes :
      ('a1, int) Semilattice.rocq_Semilattice -> (Level.t_ -> 'a1) -> t -> 'a1
   end

  module LevelExprSetOrdProp :
   sig
    module ME :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = Level.t_ * int

          val compare : (Level.t_ * int) -> (Level.t_ * int) -> comparison

          val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool
         end

        module TO :
         sig
          type t = Level.t_ * int

          val compare : (Level.t_ * int) -> (Level.t_ * int) -> comparison

          val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool
         end
       end

      val eq_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool

      val lt_dec : (Level.t_ * int) -> (Level.t_ * int) -> bool

      val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
     end

    module ML :
     sig
     end

    module P :
     sig
      module Dec :
       sig
        module F :
         sig
          val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
         end

        module MSetLogicalFacts :
         sig
         end

        module MSetDecideAuxiliary :
         sig
         end

        module MSetDecideTestCases :
         sig
         end
       end

      module FM :
       sig
        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      val rocq_In_dec : LevelExprSet.elt -> LevelExprSet.t -> bool

      val of_list : LevelExprSet.elt list -> LevelExprSet.t

      val to_list : LevelExprSet.t -> LevelExprSet.elt list

      val fold_rec :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
        (LevelExprSet.t -> __ -> 'a2) -> (LevelExprSet.elt -> 'a1 ->
        LevelExprSet.t -> LevelExprSet.t -> __ -> __ -> __ -> 'a2 -> 'a2) ->
        'a2

      val fold_rec_bis :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
        (LevelExprSet.t -> LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2
        -> (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> __ -> 'a2 ->
        'a2) -> 'a2

      val fold_rec_nodep :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t -> 'a2 ->
        (LevelExprSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

      val fold_rec_weak :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelExprSet.t ->
        LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 ->
        (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> 'a2 -> 'a2) ->
        LevelExprSet.t -> 'a2

      val fold_rel :
        (LevelExprSet.elt -> 'a1 -> 'a1) -> (LevelExprSet.elt -> 'a2 -> 'a2)
        -> 'a1 -> 'a2 -> LevelExprSet.t -> 'a3 -> (LevelExprSet.elt -> 'a1 ->
        'a2 -> __ -> 'a3 -> 'a3) -> 'a3

      val set_induction :
        (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
        'a1 -> LevelExprSet.elt -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

      val set_induction_bis :
        (LevelExprSet.t -> LevelExprSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
        (LevelExprSet.elt -> LevelExprSet.t -> __ -> 'a1 -> 'a1) ->
        LevelExprSet.t -> 'a1

      val cardinal_inv_2 : LevelExprSet.t -> int -> LevelExprSet.elt

      val cardinal_inv_2b : LevelExprSet.t -> LevelExprSet.elt
     end

    val gtb : (Level.t_ * int) -> (Level.t_ * int) -> bool

    val leb : (Level.t_ * int) -> (Level.t_ * int) -> bool

    val elements_lt :
      (Level.t_ * int) -> LevelExprSet.t -> (Level.t_ * int) list

    val elements_ge :
      (Level.t_ * int) -> LevelExprSet.t -> (Level.t_ * int) list

    val set_induction_max :
      (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
      'a1 -> (Level.t_ * int) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

    val set_induction_min :
      (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
      'a1 -> (Level.t_ * int) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1
   end

  module LevelExprSetProp :
   sig
    module Dec :
     sig
      module F :
       sig
        val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
       end

      module MSetLogicalFacts :
       sig
       end

      module MSetDecideAuxiliary :
       sig
       end

      module MSetDecideTestCases :
       sig
       end
     end

    module FM :
     sig
      val eqb : (Level.t_ * int) -> (Level.t_ * int) -> bool
     end

    val rocq_In_dec : LevelExprSet.elt -> LevelExprSet.t -> bool

    val of_list : LevelExprSet.elt list -> LevelExprSet.t

    val to_list : LevelExprSet.t -> LevelExprSet.elt list

    val fold_rec :
      (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
      (LevelExprSet.t -> __ -> 'a2) -> (LevelExprSet.elt -> 'a1 ->
      LevelExprSet.t -> LevelExprSet.t -> __ -> __ -> __ -> 'a2 -> 'a2) -> 'a2

    val fold_rec_bis :
      (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t ->
      (LevelExprSet.t -> LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 ->
      (LevelExprSet.elt -> 'a1 -> LevelExprSet.t -> __ -> __ -> 'a2 -> 'a2)
      -> 'a2

    val fold_rec_nodep :
      (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> LevelExprSet.t -> 'a2 ->
      (LevelExprSet.elt -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2

    val fold_rec_weak :
      (LevelExprSet.elt -> 'a1 -> 'a1) -> 'a1 -> (LevelExprSet.t ->
      LevelExprSet.t -> 'a1 -> __ -> 'a2 -> 'a2) -> 'a2 -> (LevelExprSet.elt
      -> 'a1 -> LevelExprSet.t -> __ -> 'a2 -> 'a2) -> LevelExprSet.t -> 'a2

    val fold_rel :
      (LevelExprSet.elt -> 'a1 -> 'a1) -> (LevelExprSet.elt -> 'a2 -> 'a2) ->
      'a1 -> 'a2 -> LevelExprSet.t -> 'a3 -> (LevelExprSet.elt -> 'a1 -> 'a2
      -> __ -> 'a3 -> 'a3) -> 'a3

    val set_induction :
      (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
      'a1 -> LevelExprSet.elt -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

    val set_induction_bis :
      (LevelExprSet.t -> LevelExprSet.t -> __ -> 'a1 -> 'a1) -> 'a1 ->
      (LevelExprSet.elt -> LevelExprSet.t -> __ -> 'a1 -> 'a1) ->
      LevelExprSet.t -> 'a1

    val cardinal_inv_2 : LevelExprSet.t -> int -> LevelExprSet.elt

    val cardinal_inv_2b : LevelExprSet.t -> LevelExprSet.elt
   end

  type t =
    LevelExprSet.t
    (* singleton inductive, whose constructor was Build_t *)

  val t_set : t -> LevelExprSet.t

  val reflect_eq : t rocq_ReflectEq

  val singleton : (Level.t * int) -> t

  val add : (Level.t * int) -> t -> t

  val add_list : (Level.t * int) list -> t -> t

  val to_nonempty_list_clause_1 :
    t -> LevelExprSet.elt list -> (Level.t * int) * (Level.t * int) list

  val to_nonempty_list : t -> (Level.t * int) * (Level.t * int) list

  val map_levelexprset :
    (LevelExprSet.elt -> LevelExprSet.elt) -> LevelExprSet.t -> LevelExprSet.t

  val map : ((Level.t * int) -> Level.t * int) -> t -> t

  val union : t -> t -> t

  val eq_dec_univ0 : t rocq_EqDec

  val make : LevelExpr.t -> t

  val of_level : Level.t -> t

  val zero : t

  val succ : t -> t

  val plus : int -> t -> t

  val from_kernel_repr : (Level.t * int) -> (Level.t * int) list -> t

  val sup : t -> t -> t

  val fold_union : (LevelExpr.t -> t) -> t -> t

  val concat_map : (LevelExpr.t -> t) -> t -> t
 end

module UnivConstraint :
 sig
  type t = (Universe.t * ConstraintType.t) * Universe.t

  val make : Universe.t -> ConstraintType.t -> Universe.t -> t

  val lt__sig_pack : t -> t -> (t * t) * __

  val lt__Signature : t -> t -> (t * t) * __

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end

module UnivConstraintSet :
 sig
  module Raw :
   sig
    type elt = (Universe.t * ConstraintType.t) * Universe.t

    type tree =
    | Leaf
    | Node of Z_as_Int.t * tree
       * ((Universe.t * ConstraintType.t) * Universe.t) * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux :
      ((Universe.t * ConstraintType.t) * Universe.t) list -> tree ->
      ((Universe.t * ConstraintType.t) * Universe.t) list

    val elements : tree -> ((Universe.t * ConstraintType.t) * Universe.t) list

    val rev_elements_aux :
      ((Universe.t * ConstraintType.t) * Universe.t) list -> tree ->
      ((Universe.t * ConstraintType.t) * Universe.t) list

    val rev_elements :
      tree -> ((Universe.t * ConstraintType.t) * Universe.t) list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      ((Universe.t * ConstraintType.t) * Universe.t) -> (enumeration ->
      comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl :
      (tree -> bool) -> ((Universe.t * ConstraintType.t) * Universe.t) ->
      tree -> bool

    val subsetr :
      (tree -> bool) -> ((Universe.t * ConstraintType.t) * Universe.t) ->
      tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val height : t -> Z_as_Int.t

    val singleton : ((Universe.t * ConstraintType.t) * Universe.t) -> tree

    val create :
      t -> ((Universe.t * ConstraintType.t) * Universe.t) -> t -> tree

    val assert_false :
      t -> ((Universe.t * ConstraintType.t) * Universe.t) -> t -> tree

    val bal : t -> ((Universe.t * ConstraintType.t) * Universe.t) -> t -> tree

    val add : ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> tree

    val join : tree -> elt -> t -> t

    val remove_min : tree -> elt -> t -> t * elt

    val merge : tree -> tree -> tree

    val remove :
      ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> tree

    val concat : tree -> tree -> tree

    type triple = { t_left : t; t_in : bool; t_right : t }

    val t_left : triple -> t

    val t_in : triple -> bool

    val t_right : triple -> t

    val split :
      ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> triple

    val inter : tree -> tree -> tree

    val diff : tree -> tree -> tree

    val union : tree -> tree -> tree

    val filter : (elt -> bool) -> tree -> tree

    val partition : (elt -> bool) -> t -> t * t

    val ltb_tree :
      ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> bool

    val gtb_tree :
      ((Universe.t * ConstraintType.t) * Universe.t) -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = (Universe.t * ConstraintType.t) * Universe.t

          val compare :
            ((Universe.t * ConstraintType.t) * Universe.t) ->
            ((Universe.t * ConstraintType.t) * Universe.t) -> comparison

          val eq_dec :
            ((Universe.t * ConstraintType.t) * Universe.t) ->
            ((Universe.t * ConstraintType.t) * Universe.t) -> bool
         end

        module TO :
         sig
          type t = (Universe.t * ConstraintType.t) * Universe.t

          val compare :
            ((Universe.t * ConstraintType.t) * Universe.t) ->
            ((Universe.t * ConstraintType.t) * Universe.t) -> comparison

          val eq_dec :
            ((Universe.t * ConstraintType.t) * Universe.t) ->
            ((Universe.t * ConstraintType.t) * Universe.t) -> bool
         end
       end

      val eq_dec :
        ((Universe.t * ConstraintType.t) * Universe.t) ->
        ((Universe.t * ConstraintType.t) * Universe.t) -> bool

      val lt_dec :
        ((Universe.t * ConstraintType.t) * Universe.t) ->
        ((Universe.t * ConstraintType.t) * Universe.t) -> bool

      val eqb :
        ((Universe.t * ConstraintType.t) * Universe.t) ->
        ((Universe.t * ConstraintType.t) * Universe.t) -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = (Universe.t * ConstraintType.t) * Universe.t

            val compare :
              ((Universe.t * ConstraintType.t) * Universe.t) ->
              ((Universe.t * ConstraintType.t) * Universe.t) -> comparison

            val eq_dec :
              ((Universe.t * ConstraintType.t) * Universe.t) ->
              ((Universe.t * ConstraintType.t) * Universe.t) -> bool
           end

          module TO :
           sig
            type t = (Universe.t * ConstraintType.t) * Universe.t

            val compare :
              ((Universe.t * ConstraintType.t) * Universe.t) ->
              ((Universe.t * ConstraintType.t) * Universe.t) -> comparison

            val eq_dec :
              ((Universe.t * ConstraintType.t) * Universe.t) ->
              ((Universe.t * ConstraintType.t) * Universe.t) -> bool
           end
         end

        val eq_dec :
          ((Universe.t * ConstraintType.t) * Universe.t) ->
          ((Universe.t * ConstraintType.t) * Universe.t) -> bool

        val lt_dec :
          ((Universe.t * ConstraintType.t) * Universe.t) ->
          ((Universe.t * ConstraintType.t) * Universe.t) -> bool

        val eqb :
          ((Universe.t * ConstraintType.t) * Universe.t) ->
          ((Universe.t * ConstraintType.t) * Universe.t) -> bool
       end
     end

    val flatten_e : enumeration -> elt list
   end

  module E :
   sig
    type t = (Universe.t * ConstraintType.t) * Universe.t

    val compare :
      ((Universe.t * ConstraintType.t) * Universe.t) ->
      ((Universe.t * ConstraintType.t) * Universe.t) -> comparison

    val eq_dec :
      ((Universe.t * ConstraintType.t) * Universe.t) ->
      ((Universe.t * ConstraintType.t) * Universe.t) -> bool
   end

  type elt = (Universe.t * ConstraintType.t) * Universe.t

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option
 end

module LevelInstance :
 sig
  type t = Level.t list

  val empty : t
 end

module Instance :
 sig
  type t = Universe.t list

  val of_level_instance : LevelInstance.t -> t
 end

module UContext :
 sig
  type t = name list * (LevelInstance.t * UnivConstraintSet.t)

  val instance : t -> LevelInstance.t
 end

module AUContext :
 sig
  type t = name list * UnivConstraintSet.t

  val make : name list -> UnivConstraintSet.t -> t

  val repr : t -> UContext.t

  val levels : t -> LevelSet.t
 end

module ContextSet :
 sig
  type t = LevelSet.t * UnivConstraintSet.t

  val levels : t -> LevelSet.t

  val constraints : t -> UnivConstraintSet.t

  val empty : t

  val union : t -> t -> t
 end

module Variance :
 sig
  type t =
  | Irrelevant
  | Covariant
  | Invariant
 end

type universes_decl =
| Monomorphic_ctx
| Polymorphic_ctx of AUContext.t

val levels_of_udecl : universes_decl -> LevelSet.t

val constraints_of_udecl : universes_decl -> UnivConstraintSet.t

module Sort :
 sig
  type 'univ t_ =
  | Rocq_sSProp
  | Rocq_sProp
  | Rocq_sType of 'univ

  type t = Universe.t t_

  type family =
  | Rocq_fSProp
  | Rocq_fProp
  | Rocq_fType

  val eqb : 'a1 rocq_ReflectEq -> 'a1 t_ -> 'a1 t_ -> bool

  val reflect_eq_sort : 'a1 rocq_ReflectEq -> 'a1 t_ rocq_ReflectEq

  val is_sprop : 'a1 t_ -> bool

  val is_propositional : 'a1 t_ -> bool

  val type0 : t

  val type1 : t

  val super_ : 'a1 -> ('a1 -> 'a1) -> 'a1 t_ -> 'a1 t_

  val super : t -> t

  val sup_ : ('a1 -> 'a1 -> 'a1) -> 'a1 t_ -> 'a1 t_ -> 'a1 t_

  val sort_of_product_ : ('a1 -> 'a1 -> 'a1) -> 'a1 t_ -> 'a1 t_ -> 'a1 t_

  val sort_of_product : t -> t -> t

  val to_family : 'a1 t_ -> family
 end

val relevance_of_family : Sort.family -> relevance

type allowed_eliminations =
| IntoSProp
| IntoProp
| IntoAny

type 'a rocq_UnivSubst = Instance.t -> 'a -> 'a

val subst_instance : 'a1 rocq_UnivSubst -> Instance.t -> 'a1 -> 'a1

val subst_instance_level : Instance.t -> Level.t -> Universe.t

val subst_instance_level_expr : Instance.t -> LevelExpr.t -> Universe.t

val subst_instance_universe : Universe.t rocq_UnivSubst

val subst_instance_sort : Sort.t rocq_UnivSubst

val subst_instance_instance : Instance.t rocq_UnivSubst

val closedu_level : int -> Level.t -> bool

val closedu_level_expr : int -> LevelExpr.t -> bool

val closedu_universe : int -> Universe.t -> bool

val closedu_sort : int -> Sort.t -> bool

val closedu_instance : int -> Instance.t -> bool

val string_of_level : Level.t -> String.t

val string_of_level_expr : LevelExpr.t -> String.t

val string_of_universe : Universe.t -> String.t

val string_of_universe_instance : Instance.t -> String.t

type universes_entry =
| Monomorphic_entry
| Polymorphic_entry of UContext.t

val abstract_instance : universes_decl -> LevelInstance.t
