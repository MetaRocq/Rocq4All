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
let __ = let rec f _ = Obj.repr f in Obj.repr f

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

module OfQuantity =
 functor (Q:Quantity) ->
 struct
 end

module NonEmptyLevelExprSet =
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
 struct
  module LevelExprSetFact = WFactsOn(LevelExpr)(LevelExprSet)

  module LevelExprSetOrdProp = OrdProperties(LevelExprSet)

  module LevelExprSetProp = LevelExprSetOrdProp.P

  module UCS = LevelExprSet

  module LevelSetOrdProp = OrdProperties(LevelSet)

  module LevelSetProp = LevelSetOrdProp.P

  module LevelSetDecide = LevelSetProp.Dec

  module LevelExprSetDecide = LevelExprSetProp.Dec

  module LevelExprSetExtraDecide = Decide(LevelExprSet)

  module OfQ = OfQuantity(Q)

  (** val level : LevelExpr.t -> Level.t **)

  let level =
    fst

  (** val leset_levels : LevelExprSet.t -> LevelSet.t **)

  let leset_levels e =
    LevelExprSet.fold (fun le -> LevelSet.add (level le)) e LevelSet.empty

  type t =
    LevelExprSet.t
    (* singleton inductive, whose constructor was Build_t *)

  (** val t_set : t -> LevelExprSet.t **)

  let t_set t0 =
    t0

  (** val levels : t -> LevelSet.t **)

  let levels =
    leset_levels

  (** val reflect_eq : t rocq_ReflectEq **)

  let reflect_eq =
    LevelExprSet.reflect_eq

  (** val singleton : LevelExpr.t -> t **)

  let singleton =
    LevelExprSet.singleton

  (** val add : LevelExpr.t -> t -> t **)

  let add =
    LevelExprSet.add

  (** val add_list : LevelExpr.t list -> t -> t **)

  let add_list =
    fold_left (fun u e -> add e u)

  (** val to_nonempty_list_clause_1 :
      t -> LevelExprSet.elt list -> LevelExpr.t * LevelExpr.t list **)

  let to_nonempty_list_clause_1 _ = function
  | [] -> assert false (* absurd case *)
  | e :: l -> (e, l)

  (** val to_nonempty_list : t -> LevelExpr.t * LevelExpr.t list **)

  let to_nonempty_list u =
    to_nonempty_list_clause_1 u (inspect (LevelExprSet.elements u))

  type to_nonempty_list_graph =
  | Rocq_to_nonempty_list_graph_refinement_1 of t
     * to_nonempty_list_clause_1_graph
  and to_nonempty_list_clause_1_graph =
  | Rocq_to_nonempty_list_clause_1_graph_equation_1 of t
  | Rocq_to_nonempty_list_clause_1_graph_equation_2 of t * LevelExprSet.elt
     * LevelExprSet.elt list

  (** val to_nonempty_list_graph_mut :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> (LevelExpr.t * LevelExpr.t list) -> to_nonempty_list_graph ->
      'a1 **)

  let to_nonempty_list_graph_mut to_nonempty_list_graph_refinement_1 to_nonempty_list_clause_1_graph_equation_1 to_nonempty_list_clause_1_graph_equation_2 =
    let rec f _ _ = function
    | Rocq_to_nonempty_list_graph_refinement_1 (u0, hind) ->
      to_nonempty_list_graph_refinement_1 u0 hind
        (f0 u0 (inspect (LevelExprSet.elements u0))
          (to_nonempty_list_clause_1 u0 (inspect (LevelExprSet.elements u0)))
          hind)
    and f0 _ _ _ = function
    | Rocq_to_nonempty_list_clause_1_graph_equation_1 u0 ->
      to_nonempty_list_clause_1_graph_equation_1 u0 __
    | Rocq_to_nonempty_list_clause_1_graph_equation_2 (u0, e, l) ->
      to_nonempty_list_clause_1_graph_equation_2 u0 e l __
    in f

  (** val to_nonempty_list_clause_1_graph_mut :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> LevelExprSet.elt list -> (LevelExpr.t * LevelExpr.t list) ->
      to_nonempty_list_clause_1_graph -> 'a2 **)

  let to_nonempty_list_clause_1_graph_mut _ to_nonempty_list_clause_1_graph_equation_1 to_nonempty_list_clause_1_graph_equation_2 _ _ _ = function
  | Rocq_to_nonempty_list_clause_1_graph_equation_1 u0 ->
    to_nonempty_list_clause_1_graph_equation_1 u0 __
  | Rocq_to_nonempty_list_clause_1_graph_equation_2 (u0, e, l) ->
    to_nonempty_list_clause_1_graph_equation_2 u0 e l __

  (** val to_nonempty_list_graph_rect :
      (t -> to_nonempty_list_clause_1_graph -> 'a2 -> 'a1) -> (t -> __ ->
      'a2) -> (t -> LevelExprSet.elt -> LevelExprSet.elt list -> __ -> 'a2)
      -> t -> (LevelExpr.t * LevelExpr.t list) -> to_nonempty_list_graph ->
      'a1 **)

  let to_nonempty_list_graph_rect =
    to_nonempty_list_graph_mut

  (** val to_nonempty_list_graph_correct : t -> to_nonempty_list_graph **)

  let to_nonempty_list_graph_correct u =
    Rocq_to_nonempty_list_graph_refinement_1 (u,
      (let refine = inspect (LevelExprSet.elements u) in
       match refine with
       | [] -> Rocq_to_nonempty_list_clause_1_graph_equation_1 u
       | e :: l -> Rocq_to_nonempty_list_clause_1_graph_equation_2 (u, e, l)))

  (** val to_nonempty_list_elim :
      (t -> __ -> __ -> 'a1) -> (t -> LevelExprSet.elt -> LevelExprSet.elt
      list -> __ -> __ -> 'a1) -> t -> 'a1 **)

  let to_nonempty_list_elim to_nonempty_list_clause_1_graph_equation_1 to_nonempty_list_clause_1_graph_equation_2 u =
    to_nonempty_list_graph_mut (fun _ _ x -> x __)
      to_nonempty_list_clause_1_graph_equation_1
      to_nonempty_list_clause_1_graph_equation_2 u (to_nonempty_list u)
      (to_nonempty_list_graph_correct u)

  (** val rocq_FunctionalElimination_to_nonempty_list :
      (t -> __ -> __ -> __) -> (t -> LevelExprSet.elt -> LevelExprSet.elt
      list -> __ -> __ -> __) -> t -> __ **)

  let rocq_FunctionalElimination_to_nonempty_list =
    to_nonempty_list_elim

  (** val rocq_FunctionalInduction_to_nonempty_list :
      (t -> LevelExpr.t * LevelExpr.t list) rocq_FunctionalInduction **)

  let rocq_FunctionalInduction_to_nonempty_list =
    Obj.magic to_nonempty_list_graph_correct

  (** val map_levelexprset :
      (LevelExprSet.elt -> LevelExprSet.elt) -> LevelExprSet.t ->
      LevelExprSet.t **)

  let map_levelexprset f u =
    LevelExprSetProp.of_list (map f (LevelExprSet.elements u))

  (** val map : (LevelExpr.t -> LevelExpr.t) -> t -> t **)

  let map =
    map_levelexprset

  (** val non_empty_union : t -> t -> t **)

  let non_empty_union =
    LevelExprSet.union

  (** val union : t -> t -> t **)

  let union =
    LevelExprSet.union

  (** val choose : t -> LevelExpr.t **)

  let choose u =
    fst (to_nonempty_list u)

  (** val elim :
      (LevelExpr.t -> 'a1) -> (LevelExprSet.elt -> t -> 'a1 -> __ -> 'a1) ->
      t -> 'a1 **)

  let elim hs ha x =
    LevelExprSetProp.set_induction (fun _ _ _ -> assert false
      (* absurd case *)) (fun s _ iH x0 _ _ _ ->
      let b = LevelExprSet.is_empty s in
      if b then hs x0 else let iH0 = iH __ in ha x0 s iH0 __) x __

  (** val add_expr : Q.t -> LevelExpr.t -> Level.t * Q.t **)

  let add_expr n = function
  | (l, k) -> (l, (Q.comm_monoid.CommutativeMonoid.add n k))

  (** val add_prems : Q.t -> t -> t **)

  let add_prems n s =
    map (add_expr n) s

  (** val choose_prems : t -> LevelExpr.t **)

  let choose_prems u =
    fst (to_nonempty_list u)

  (** val interp_expr :
      ('a1, Q.t) Semilattice.rocq_Semilattice -> (Level.t -> 'a1) ->
      (Level.t * Q.t) -> 'a1 **)

  let interp_expr sL v = function
  | (l, k) -> sL.Semilattice.add k (v l)

  (** val interp_nes :
      ('a1, Q.t) Semilattice.rocq_Semilattice -> (Level.t -> 'a1) -> t -> 'a1 **)

  let interp_nes sL v prems =
    let (hd, tl) = to_nonempty_list prems in
    fold_right (fun lk acc -> sL.Semilattice.join (interp_expr sL v lk) acc)
      (interp_expr sL v hd) tl
 end
