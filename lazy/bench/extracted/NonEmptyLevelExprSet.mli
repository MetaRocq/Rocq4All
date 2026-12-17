open Classes0
open Datatypes
open List0
open ListDef
open MRClasses
open MRPrelude
open MSetDecide
open MSetFacts
open MSetProperties
open ReflectEq
open SemiLattice

type __ = Obj.t

module type OrderedTypeWithLeibniz =
 sig
  type t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end

module type Quantity =
 sig
  type t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool

  val comm_monoid : t CommutativeMonoid.rocq_IsCommMonoid
 end

module OfQuantity :
 functor (Q:Quantity) ->
 sig
 end

module NonEmptyLevelExprSet :
 functor (Level:OrderedTypeWithLeibniz) ->
 functor (Q:Quantity) ->
 functor (LevelSet:sig
  module E :
   sig
    type t = Level.t

    val compare : t -> t -> comparison

    val eq_dec : t -> t -> bool
   end

  type elt = E.t

  type t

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
 end) ->
 functor (LevelExpr:sig
  type t = Level.t * Q.t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end) ->
 functor (LevelExprSet:sig
  module E :
   sig
    type t = Level.t * Q.t

    val compare : (Level.t * Q.t) -> (Level.t * Q.t) -> comparison

    val eq_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
   end

  type elt = Level.t * Q.t

  type t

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
 end) ->
 sig
  module LevelExprSetFact :
   sig
    val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
   end

  module LevelExprSetOrdProp :
   sig
    module ME :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = Level.t * Q.t

          val compare : (Level.t * Q.t) -> (Level.t * Q.t) -> comparison

          val eq_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
         end

        module TO :
         sig
          type t = Level.t * Q.t

          val compare : (Level.t * Q.t) -> (Level.t * Q.t) -> comparison

          val eq_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
         end
       end

      val eq_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool

      val lt_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool

      val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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
          val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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
        val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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

    val gtb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool

    val leb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool

    val elements_lt :
      (Level.t * Q.t) -> LevelExprSet.t -> (Level.t * Q.t) list

    val elements_ge :
      (Level.t * Q.t) -> LevelExprSet.t -> (Level.t * Q.t) list

    val set_induction_max :
      (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
      'a1 -> (Level.t * Q.t) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1

    val set_induction_min :
      (LevelExprSet.t -> __ -> 'a1) -> (LevelExprSet.t -> LevelExprSet.t ->
      'a1 -> (Level.t * Q.t) -> __ -> __ -> 'a1) -> LevelExprSet.t -> 'a1
   end

  module LevelExprSetProp :
   sig
    module Dec :
     sig
      module F :
       sig
        val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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
      val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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

  module UCS :
   sig
    module E :
     sig
      type t = Level.t * Q.t

      val compare : (Level.t * Q.t) -> (Level.t * Q.t) -> comparison

      val eq_dec : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
     end

    type elt = Level.t * Q.t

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
          type t = Level.t

          val compare : Level.t -> Level.t -> comparison

          val eq_dec : Level.t -> Level.t -> bool
         end

        module TO :
         sig
          type t = Level.t

          val compare : Level.t -> Level.t -> comparison

          val eq_dec : Level.t -> Level.t -> bool
         end
       end

      val eq_dec : Level.t -> Level.t -> bool

      val lt_dec : Level.t -> Level.t -> bool

      val eqb : Level.t -> Level.t -> bool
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
          val eqb : Level.t -> Level.t -> bool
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
        val eqb : Level.t -> Level.t -> bool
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

    val gtb : Level.t -> Level.t -> bool

    val leb : Level.t -> Level.t -> bool

    val elements_lt : Level.t -> LevelSet.t -> Level.t list

    val elements_ge : Level.t -> LevelSet.t -> Level.t list

    val set_induction_max :
      (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
      Level.t -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1

    val set_induction_min :
      (LevelSet.t -> __ -> 'a1) -> (LevelSet.t -> LevelSet.t -> 'a1 ->
      Level.t -> __ -> __ -> 'a1) -> LevelSet.t -> 'a1
   end

  module LevelSetProp :
   sig
    module Dec :
     sig
      module F :
       sig
        val eqb : Level.t -> Level.t -> bool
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
      val eqb : Level.t -> Level.t -> bool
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

  module LevelSetDecide :
   sig
    module F :
     sig
      val eqb : Level.t -> Level.t -> bool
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
      val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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
      val eqb : (Level.t * Q.t) -> (Level.t * Q.t) -> bool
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

  val level : LevelExpr.t -> Level.t

  val leset_levels : LevelExprSet.t -> LevelSet.t

  type t =
    LevelExprSet.t
    (* singleton inductive, whose constructor was Build_t *)

  val t_set : t -> LevelExprSet.t

  val levels : t -> LevelSet.t

  val reflect_eq : t rocq_ReflectEq

  val singleton : LevelExpr.t -> t

  val add : LevelExpr.t -> t -> t

  val add_list : LevelExpr.t list -> t -> t

  val to_nonempty_list_clause_1 :
    t -> LevelExprSet.elt list -> LevelExpr.t * LevelExpr.t list

  val to_nonempty_list : t -> LevelExpr.t * LevelExpr.t list

  type to_nonempty_list_graph =
  | Rocq_to_nonempty_list_graph_refinement_1 of t
     * to_nonempty_list_clause_1_graph
  and to_nonempty_list_clause_1_graph =
  | Rocq_to_nonempty_list_clause_1_graph_equation_1 of t
  | Rocq_to_nonempty_list_clause_1_graph_equation_2 of t * LevelExprSet.elt
     * LevelExprSet.elt list

  val to_nonempty_list_graph_mut :
    (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ -> 'a2)
    -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2) -> t ->
    (LevelExpr.t * LevelExpr.t list) -> to_nonempty_list_graph -> 'a1

  val to_nonempty_list_clause_1_graph_mut :
    (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ -> 'a2)
    -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2) -> t ->
    LevelExprSet.elt list -> (LevelExpr.t * LevelExpr.t list) ->
    to_nonempty_list_clause_1_graph -> 'a2

  val to_nonempty_list_graph_rect :
    (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ -> 'a2)
    -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2) -> t ->
    (LevelExpr.t * LevelExpr.t list) -> to_nonempty_list_graph -> 'a1

  val to_nonempty_list_graph_correct : t -> to_nonempty_list_graph

  val to_nonempty_list_elim :
    (t -> __ -> __ -> 'a1) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list
    -> __ -> __ -> 'a1) -> t -> 'a1

  val rocq_FunctionalElimination_to_nonempty_list :
    (t -> __ -> __ -> __) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list
    -> __ -> __ -> __) -> t -> __

  val rocq_FunctionalInduction_to_nonempty_list :
    (t -> LevelExpr.t * LevelExpr.t list) rocq_FunctionalInduction

  val map_levelexprset :
    (LevelExprSet.elt -> LevelExprSet.elt) -> LevelExprSet.t -> LevelExprSet.t

  val map : (LevelExpr.t -> LevelExpr.t) -> t -> t

  val non_empty_union : t -> t -> t

  val union : t -> t -> t

  val choose : t -> LevelExpr.t

  val elim :
    (LevelExpr.t -> 'a1) -> (LevelExprSet.elt -> t -> 'a1 -> __ -> 'a1) -> t
    -> 'a1

  val add_expr : Q.t -> LevelExpr.t -> Level.t * Q.t

  val add_prems : Q.t -> t -> t

  val choose_prems : t -> LevelExpr.t

  val interp_expr :
    ('a1, Q.t) Semilattice.rocq_Semilattice -> (Level.t -> 'a1) ->
    (Level.t * Q.t) -> 'a1

  val interp_nes :
    ('a1, Q.t) Semilattice.rocq_Semilattice -> (Level.t -> 'a1) -> t -> 'a1
 end
