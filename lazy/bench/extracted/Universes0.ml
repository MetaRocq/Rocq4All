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
let __ = let rec f _ = Obj.repr f in Obj.repr f

type valuation = { valuation_mono : (String.t -> int);
                   valuation_poly : (int -> int) }

type 'a rocq_Evaluable = valuation -> 'a -> int

(** val rocq_val : 'a1 rocq_Evaluable -> valuation -> 'a1 -> int **)

let rocq_val evaluable =
  evaluable

type valuation_inf = { valuation_inf_mono : (String.t -> int option);
                       valuation_inf_poly : (int -> int option) }

type 'a rocq_EvaluableInf = valuation_inf -> 'a -> int option

(** val val_inf :
    'a1 rocq_EvaluableInf -> valuation_inf -> 'a1 -> int option **)

let val_inf evaluableInf =
  evaluableInf

module Level =
 struct
  type t_ =
  | Rocq_lzero
  | Rocq_level of String.t
  | Rocq_lvar of int

  (** val t__rect : 'a1 -> (String.t -> 'a1) -> (int -> 'a1) -> t_ -> 'a1 **)

  let t__rect lzero level0 lvar = function
  | Rocq_lzero -> lzero
  | Rocq_level t1 -> level0 t1
  | Rocq_lvar n -> lvar n

  (** val t__rec : 'a1 -> (String.t -> 'a1) -> (int -> 'a1) -> t_ -> 'a1 **)

  let t__rec lzero level0 lvar = function
  | Rocq_lzero -> lzero
  | Rocq_level t1 -> level0 t1
  | Rocq_lvar n -> lvar n

  (** val rocq_NoConfusionPackage_t_ : t_ rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_t_ =
    Build_NoConfusionPackage

  type t = t_

  (** val is_set : t -> bool **)

  let is_set = function
  | Rocq_lzero -> true
  | _ -> false

  (** val is_var : t -> bool **)

  let is_var = function
  | Rocq_lvar _ -> true
  | _ -> false

  (** val rocq_Evaluable : t rocq_Evaluable **)

  let rocq_Evaluable v = function
  | Rocq_lzero -> 0
  | Rocq_level s -> (fun (p : int) -> p) (v.valuation_mono s)
  | Rocq_lvar x -> v.valuation_poly x

  (** val rocq_EvaluableInf : t rocq_EvaluableInf **)

  let rocq_EvaluableInf v = function
  | Rocq_lzero -> Some 0
  | Rocq_level s -> option_map (fun (p : int) -> p) (v.valuation_inf_mono s)
  | Rocq_lvar x -> v.valuation_inf_poly x

  (** val compare : t -> t -> comparison **)

  let compare l1 l2 =
    match l1 with
    | Rocq_lzero -> (match l2 with
                     | Rocq_lzero -> Eq
                     | _ -> Lt)
    | Rocq_level s1 ->
      (match l2 with
       | Rocq_lzero -> Gt
       | Rocq_level s2 -> StringOT.compare s1 s2
       | Rocq_lvar _ -> Lt)
    | Rocq_lvar n -> (match l2 with
                      | Rocq_lvar m -> Nat.compare n m
                      | _ -> Gt)

  (** val lt__sig_pack : t -> t -> (t * t) * __ **)

  let lt__sig_pack x x0 =
    (x,x0),__

  (** val lt__Signature : t -> t -> (t * t) * __ **)

  let lt__Signature x x0 =
    (x,x0),__

  (** val eq_level : t_ -> t_ -> bool **)

  let eq_level l1 l2 =
    match l1 with
    | Rocq_lzero -> (match l2 with
                     | Rocq_lzero -> true
                     | _ -> false)
    | Rocq_level s1 ->
      (match l2 with
       | Rocq_level s2 -> IdentOT.reflect_eq_string s1 s2
       | _ -> false)
    | Rocq_lvar n1 ->
      (match l2 with
       | Rocq_lvar n2 -> reflect_nat n1 n2
       | _ -> false)

  (** val reflect_level : t rocq_ReflectEq **)

  let reflect_level =
    eq_level

  (** val eqb : t_ -> t_ -> bool **)

  let eqb =
    eq_level

  (** val eqb_spec : t -> t -> reflect **)

  let eqb_spec l l' =
    reflectProp_reflect (eqb l l')

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    eq_dec (rocq_ReflectEq_EqDec reflect_level)

  (** val reflect_eq : t rocq_ReflectEq **)

  let reflect_eq =
    eqb
 end

module LevelSet = Make(Level)

module LevelSetOrdProp = OrdProperties(LevelSet)

module LevelSetProp = LevelSetOrdProp.P

module LevelExpr =
 struct
  type t = Level.t * int

  (** val rocq_Evaluable : t rocq_Evaluable **)

  let rocq_Evaluable v l =
    (+) (snd l) (rocq_val Level.rocq_Evaluable v (fst l))

  (** val rocq_EvaluableInf : t rocq_EvaluableInf **)

  let rocq_EvaluableInf v l =
    option_map ((+) (snd l)) (val_inf Level.rocq_EvaluableInf v (fst l))

  (** val succ : t -> t **)

  let succ l =
    ((fst l), (Stdlib.Int.succ (snd l)))

  (** val add : int -> t -> t **)

  let add k l =
    ((fst l), ((+) k (snd l)))

  (** val level : t -> Level.t **)

  let level =
    fst

  (** val get_level : t -> Level.t **)

  let get_level =
    fst

  (** val get_noprop : t -> Level.t option **)

  let get_noprop e =
    Some (fst e)

  (** val is_level : t -> bool **)

  let is_level = function
  | (_, n) ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> true)
       (fun _ -> false)
       n)

  (** val make : Level.t -> t **)

  let make l =
    (l, 0)

  (** val set : t **)

  let set =
    (Level.Rocq_lzero, 0)

  (** val type1 : t **)

  let type1 =
    (Level.Rocq_lzero, (Stdlib.Int.succ 0))

  (** val lt__sig_pack : t -> t -> (t * t) * __ **)

  let lt__sig_pack x x0 =
    (x,x0),__

  (** val lt__Signature : t -> t -> (t * t) * __ **)

  let lt__Signature x x0 =
    (x,x0),__

  (** val compare : t -> t -> comparison **)

  let compare x y =
    let (l1, b1) = x in
    let (l2, b2) = y in
    (match Level.compare l1 l2 with
     | Eq -> Nat.compare b1 b2
     | x0 -> x0)

  (** val reflect_t : t rocq_ReflectEq **)

  let reflect_t =
    reflect_prod Level.reflect_level reflect_nat

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    eq_dec (rocq_ReflectEq_EqDec reflect_t)
 end

module LevelExprSet =
 struct
  module E = LevelExpr

  module Raw = MakeRaw(LevelExpr)

  type elt = Level.t * int

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  (** val this : t_ -> Raw.t **)

  let this t0 =
    t0

  type t = t_

  (** val mem : elt -> t -> bool **)

  let mem =
    Raw.mem

  (** val add : elt -> t -> t **)

  let add =
    Raw.add

  (** val remove : elt -> t -> t **)

  let remove =
    Raw.remove

  (** val singleton : elt -> t **)

  let singleton =
    Raw.singleton

  (** val union : t -> t -> t **)

  let union =
    Raw.union

  (** val inter : t -> t -> t **)

  let inter =
    Raw.inter

  (** val diff : t -> t -> t **)

  let diff =
    Raw.diff

  (** val equal : t -> t -> bool **)

  let equal =
    Raw.equal

  (** val subset : t -> t -> bool **)

  let subset =
    Raw.subset

  (** val empty : t **)

  let empty =
    Raw.empty

  (** val is_empty : t -> bool **)

  let is_empty =
    Raw.is_empty

  (** val elements : t -> elt list **)

  let elements =
    Raw.elements

  (** val choose : t -> elt option **)

  let choose =
    Raw.choose

  (** val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1 **)

  let fold =
    Raw.fold

  (** val cardinal : t -> int **)

  let cardinal =
    Raw.cardinal

  (** val filter : (elt -> bool) -> t -> t **)

  let filter =
    Raw.filter

  (** val for_all : (elt -> bool) -> t -> bool **)

  let for_all =
    Raw.for_all

  (** val exists_ : (elt -> bool) -> t -> bool **)

  let exists_ =
    Raw.exists_

  (** val partition : (elt -> bool) -> t -> t * t **)

  let partition f s =
    let p = Raw.partition f s in ((fst p), (snd p))

  (** val eq_dec : t -> t -> bool **)

  let eq_dec s0 s'0 =
    let b = Raw.equal s0 s'0 in if b then true else false

  (** val compare : t -> t -> comparison **)

  let compare =
    Raw.compare

  (** val min_elt : t -> elt option **)

  let min_elt =
    Raw.min_elt

  (** val max_elt : t -> elt option **)

  let max_elt =
    Raw.max_elt

  (** val reflect_eq : t rocq_ReflectEq **)

  let reflect_eq =
    equal
 end

module Universe =
 struct
  module Q =
   struct
    type t = int

    (** val zero : int **)

    let zero =
      0

    (** val one : int **)

    let one =
      Stdlib.Int.succ 0

    (** val two : int **)

    let two =
      Stdlib.Int.succ (Stdlib.Int.succ 0)

    (** val succ : int -> int **)

    let succ x =
      Stdlib.Int.succ x

    (** val pred : int -> int **)

    let pred n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> n)
        (fun u -> u)
        n

    (** val add : int -> int -> int **)

    let rec add n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> m)
        (fun p -> Stdlib.Int.succ (add p m))
        n

    (** val double : int -> int **)

    let double n =
      add n n

    (** val mul : int -> int -> int **)

    let rec mul n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> 0)
        (fun p -> add m (mul p m))
        n

    (** val sub : int -> int -> int **)

    let rec sub n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> n)
        (fun k ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> n)
          (fun l -> sub k l)
          m)
        n

    (** val eqb : int -> int -> bool **)

    let rec eqb n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> true)
          (fun _ -> false)
          m)
        (fun n' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> false)
          (fun m' -> eqb n' m')
          m)
        n

    (** val leb : int -> int -> bool **)

    let rec leb n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> true)
        (fun n' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> false)
          (fun m' -> leb n' m')
          m)
        n

    (** val ltb : int -> int -> bool **)

    let ltb n m =
      leb (Stdlib.Int.succ n) m

    (** val compare : int -> int -> comparison **)

    let rec compare n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> Eq)
          (fun _ -> Lt)
          m)
        (fun n' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> Gt)
          (fun m' -> compare n' m')
          m)
        n

    (** val max : int -> int -> int **)

    let rec max n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> m)
        (fun n' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> n)
          (fun m' -> Stdlib.Int.succ (max n' m'))
          m)
        n

    (** val min : int -> int -> int **)

    let rec min n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> 0)
        (fun n' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> 0)
          (fun m' -> Stdlib.Int.succ (min n' m'))
          m)
        n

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

    (** val odd : int -> bool **)

    let odd n =
      negb (even n)

    (** val pow : int -> int -> int **)

    let rec pow n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> Stdlib.Int.succ 0)
        (fun m0 -> mul n (pow n m0))
        m

    (** val tail_add : int -> int -> int **)

    let rec tail_add n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> m)
        (fun n0 -> tail_add n0 (Stdlib.Int.succ m))
        n

    (** val tail_addmul : int -> int -> int -> int **)

    let rec tail_addmul r n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> r)
        (fun n0 -> tail_addmul (tail_add m r) n0 m)
        n

    (** val tail_mul : int -> int -> int **)

    let tail_mul n m =
      tail_addmul 0 n m

    (** val of_uint_acc : Decimal.uint -> int -> int **)

    let rec of_uint_acc d acc =
      match d with
      | Decimal.Nil -> acc
      | Decimal.D0 d0 ->
        of_uint_acc d0
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc)
      | Decimal.D1 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc))
      | Decimal.D2 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc)))
      | Decimal.D3 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc))))
      | Decimal.D4 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc)))))
      | Decimal.D5 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc))))))
      | Decimal.D6 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc)))))))
      | Decimal.D7 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc))))))))
      | Decimal.D8 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc)))))))))
      | Decimal.D9 d0 ->
        of_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))) acc))))))))))

    (** val of_uint : Decimal.uint -> int **)

    let of_uint d =
      of_uint_acc d 0

    (** val of_hex_uint_acc : Hexadecimal.uint -> int -> int **)

    let rec of_hex_uint_acc d acc =
      match d with
      | Nil -> acc
      | D0 d0 ->
        of_hex_uint_acc d0
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)
      | D1 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))
      | D2 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))
      | D3 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))
      | D4 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))
      | D5 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))
      | D6 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))))
      | D7 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))))
      | D8 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))))))
      | D9 d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))))))
      | Da d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))))))))
      | Db d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))))))))
      | Dc d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))))))))))
      | Dd d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))))))))))
      | De d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc)))))))))))))))
      | Df d0 ->
        of_hex_uint_acc d0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (tail_mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ 0)))))))))))))))) acc))))))))))))))))

    (** val of_hex_uint : Hexadecimal.uint -> int **)

    let of_hex_uint d =
      of_hex_uint_acc d 0

    (** val of_num_uint : uint -> int **)

    let of_num_uint = function
    | UIntDecimal d0 -> of_uint d0
    | UIntHexadecimal d0 -> of_hex_uint d0

    (** val to_little_uint : int -> Decimal.uint -> Decimal.uint **)

    let rec to_little_uint n acc =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> acc)
        (fun n0 -> to_little_uint n0 (Decimal.Little.succ acc))
        n

    (** val to_uint : int -> Decimal.uint **)

    let to_uint n =
      Decimal.rev (to_little_uint n (Decimal.D0 Decimal.Nil))

    (** val to_little_hex_uint :
        int -> Hexadecimal.uint -> Hexadecimal.uint **)

    let rec to_little_hex_uint n acc =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> acc)
        (fun n0 -> to_little_hex_uint n0 (Little.succ acc))
        n

    (** val to_hex_uint : int -> Hexadecimal.uint **)

    let to_hex_uint n =
      Hexadecimal.rev (to_little_hex_uint n (D0 Nil))

    (** val to_num_uint : int -> uint **)

    let to_num_uint n =
      UIntDecimal (to_uint n)

    (** val to_num_hex_uint : int -> uint **)

    let to_num_hex_uint n =
      UIntHexadecimal (to_hex_uint n)

    (** val of_int : Decimal.signed_int -> int option **)

    let of_int d =
      match Decimal.norm d with
      | Decimal.Pos u -> Some (of_uint u)
      | Decimal.Neg _ -> None

    (** val of_hex_int : Hexadecimal.signed_int -> int option **)

    let of_hex_int d =
      match norm d with
      | Pos u -> Some (of_hex_uint u)
      | Neg _ -> None

    (** val of_num_int : signed_int -> int option **)

    let of_num_int = function
    | IntDecimal d0 -> of_int d0
    | IntHexadecimal d0 -> of_hex_int d0

    (** val to_int : int -> Decimal.signed_int **)

    let to_int n =
      Decimal.Pos (to_uint n)

    (** val to_hex_int : int -> Hexadecimal.signed_int **)

    let to_hex_int n =
      Pos (to_hex_uint n)

    (** val to_num_int : int -> signed_int **)

    let to_num_int n =
      IntDecimal (to_int n)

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

    (** val square : int -> int **)

    let square n =
      mul n n

    (** val sqrt_iter : int -> int -> int -> int -> int **)

    let rec sqrt_iter k p q r =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> p)
        (fun k' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ ->
          sqrt_iter k' (Stdlib.Int.succ p) (Stdlib.Int.succ (Stdlib.Int.succ
            q)) (Stdlib.Int.succ (Stdlib.Int.succ q)))
          (fun r' -> sqrt_iter k' p q r')
          r)
        k

    (** val sqrt : int -> int **)

    let sqrt n =
      sqrt_iter n 0 0 0

    (** val log2_iter : int -> int -> int -> int -> int **)

    let rec log2_iter k p q r =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> p)
        (fun k' ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ ->
          log2_iter k' (Stdlib.Int.succ p) (Stdlib.Int.succ q) q)
          (fun r' -> log2_iter k' p (Stdlib.Int.succ q) r')
          r)
        k

    (** val log2 : int -> int **)

    let log2 n =
      log2_iter (pred n) 0 (Stdlib.Int.succ 0) 0

    (** val iter : int -> ('a1 -> 'a1) -> 'a1 -> 'a1 **)

    let rec iter n f x =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> x)
        (fun n0 -> f (iter n0 f x))
        n

    (** val div2 : int -> int **)

    let rec div2 n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> 0)
        (fun n0 ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> 0)
          (fun n' -> Stdlib.Int.succ (div2 n'))
          n0)
        n

    (** val testbit : int -> int -> bool **)

    let rec testbit a n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> odd a)
        (fun n0 -> testbit (div2 a) n0)
        n

    (** val shiftl : int -> int -> int **)

    let rec shiftl a n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> a)
        (fun n0 -> double (shiftl a n0))
        n

    (** val shiftr : int -> int -> int **)

    let rec shiftr a n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> a)
        (fun n0 -> div2 (shiftr a n0))
        n

    (** val bitwise : (bool -> bool -> bool) -> int -> int -> int -> int **)

    let rec bitwise op n a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> 0)
        (fun n' ->
        add (if op (odd a) (odd b) then Stdlib.Int.succ 0 else 0)
          (mul (Stdlib.Int.succ (Stdlib.Int.succ 0))
            (bitwise op n' (div2 a) (div2 b))))
        n

    (** val rocq_land : int -> int -> int **)

    let rocq_land a b =
      bitwise (&&) a a b

    (** val rocq_lor : int -> int -> int **)

    let rocq_lor a b =
      bitwise (||) (max a b) a b

    (** val ldiff : int -> int -> int **)

    let ldiff a b =
      bitwise (fun b0 b' -> (&&) b0 (negb b')) a a b

    (** val rocq_lxor : int -> int -> int **)

    let rocq_lxor a b =
      bitwise xorb (max a b) a b

    module NumberNotations = NumberNotations

    (** val recursion : 'a1 -> (int -> 'a1 -> 'a1) -> int -> 'a1 **)

    let rec recursion x s n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> x)
        (fun n0 -> s n0 (recursion x s n0))
        n

    (** val rocq_Decidable_eq_nat : int -> int -> rocq_Decidable **)

    let rocq_Decidable_eq_nat =
      eqb

    (** val rocq_Decidable_le_nat : int -> int -> rocq_Decidable **)

    let rocq_Decidable_le_nat =
      leb

    (** val eq_dec : int -> int -> bool **)

    let rec eq_dec n m =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> true)
          (fun _ -> false)
          m)
        (fun n0 ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> false)
          (fun n1 -> eq_dec n0 n1)
          m)
        n

    (** val leb_spec0 : int -> int -> reflect **)

    let leb_spec0 x y =
      iff_reflect (leb x y)

    (** val ltb_spec0 : int -> int -> reflect **)

    let ltb_spec0 x y =
      iff_reflect (ltb x y)

    module Private_OrderTac = Nat.Private_OrderTac

    (** val measure_right_induction :
        ('a1 -> int) -> int -> ('a1 -> __ -> ('a1 -> __ -> 'a2) -> 'a2) ->
        'a1 -> 'a2 **)

    let measure_right_induction f _ iH x =
      let t0 = f x in
      let rec f0 _ y =
        iH y __ (fun y' _ -> let y0 = f y' in f0 y0 y')
      in f0 t0 x

    (** val measure_left_induction :
        ('a1 -> int) -> int -> ('a1 -> __ -> ('a1 -> __ -> 'a2) -> 'a2) ->
        'a1 -> 'a2 **)

    let measure_left_induction f _ iH x =
      let t0 = f x in
      let rec f0 _ y =
        iH y __ (fun y' _ -> let y0 = f y' in f0 y0 y')
      in f0 t0 x

    (** val measure_induction :
        ('a1 -> int) -> ('a1 -> ('a1 -> __ -> 'a2) -> 'a2) -> 'a1 -> 'a2 **)

    let measure_induction f iH x =
      measure_right_induction f 0 (fun y _ iH' ->
        iH y (fun y0 _ -> iH' y0 __)) x

    module Private_Tac = Nat.Private_Tac

    module Private_Dec = Nat.Private_Dec

    (** val max_case_strong :
        int -> int -> (__ -> 'a1) -> (__ -> 'a1) -> 'a1 **)

    let max_case_strong n m x x0 =
      Private_Dec.max_case_strong n m (fun _ _ _ x1 -> x1) x x0

    (** val max_case : int -> int -> 'a1 -> 'a1 -> 'a1 **)

    let max_case n m x x0 =
      max_case_strong n m (fun _ -> x) (fun _ -> x0)

    (** val max_dec : int -> int -> bool **)

    let max_dec =
      Private_Dec.max_dec

    (** val min_case_strong :
        int -> int -> (__ -> 'a1) -> (__ -> 'a1) -> 'a1 **)

    let min_case_strong n m x x0 =
      Private_Dec.min_case_strong n m (fun _ _ _ x1 -> x1) x x0

    (** val min_case : int -> int -> 'a1 -> 'a1 -> 'a1 **)

    let min_case n m x x0 =
      min_case_strong n m (fun _ -> x) (fun _ -> x0)

    (** val min_dec : int -> int -> bool **)

    let min_dec =
      Private_Dec.min_dec

    module Private_Parity = Nat.Private_Parity

    (** val iter_rect :
        ('a1 -> 'a1) -> 'a1 -> 'a2 -> (int -> 'a1 -> 'a2 -> 'a2) -> int -> 'a2 **)

    let rec iter_rect f a h0 hS n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> h0)
        (fun n0 ->
        hS n0
          (let rec f0 n1 =
             (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
               (fun _ -> a)
               (fun n2 -> f (f0 n2))
               n1
           in f0 n0)
          (iter_rect f a h0 hS n0))
        n

    module type PrivateBitwiseSpec =
     sig
     end

    module PrivateImplementsBitwiseSpec = Nat.PrivateImplementsBitwiseSpec

    module Private_NZPow = Nat.Private_NZPow

    module Private_NZSqrt = Nat.Private_NZSqrt

    (** val sqrt_up : int -> int **)

    let sqrt_up a =
      match compare 0 a with
      | Lt -> Stdlib.Int.succ (sqrt (pred a))
      | _ -> 0

    (** val log2_up : int -> int **)

    let log2_up a =
      match compare (Stdlib.Int.succ 0) a with
      | Lt -> Stdlib.Int.succ (log2 (pred a))
      | _ -> 0

    module Private_NZGcdProp = Nat.Private_NZGcdProp

    module Private_NDivProp = Nat.Private_NDivProp

    module Div0 = Nat.Div0

    module Private_NLcmProp = Nat.Private_NLcmProp

    (** val lcm : int -> int -> int **)

    let lcm a b =
      mul a (div b (gcd a b))

    module Lcm0 = Nat.Lcm0

    (** val eqb_spec : int -> int -> reflect **)

    let eqb_spec x y =
      iff_reflect (eqb x y)

    (** val b2n : bool -> int **)

    let b2n = function
    | true -> Stdlib.Int.succ 0
    | false -> 0

    (** val setbit : int -> int -> int **)

    let setbit a n =
      rocq_lor a (shiftl (Stdlib.Int.succ 0) n)

    (** val clearbit : int -> int -> int **)

    let clearbit a n =
      ldiff a (shiftl (Stdlib.Int.succ 0) n)

    (** val ones : int -> int **)

    let ones n =
      pred (shiftl (Stdlib.Int.succ 0) n)

    (** val lnot : int -> int -> int **)

    let lnot a n =
      rocq_lxor a (ones n)

    (** val rocq_Even_Odd_dec : int -> bool **)

    let rec rocq_Even_Odd_dec n =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> true)
        (fun n0 -> if rocq_Even_Odd_dec n0 then false else true)
        n

    type rocq_EvenT = int

    type rocq_OddT = int

    (** val rocq_EvenT_0 : rocq_EvenT **)

    let rocq_EvenT_0 =
      Nat.rocq_EvenT_0

    (** val rocq_EvenT_2 : int -> rocq_EvenT -> rocq_EvenT **)

    let rocq_EvenT_2 =
      Nat.rocq_EvenT_2

    (** val rocq_OddT_1 : rocq_OddT **)

    let rocq_OddT_1 =
      Nat.rocq_OddT_1

    (** val rocq_OddT_2 : int -> rocq_OddT -> rocq_OddT **)

    let rocq_OddT_2 =
      Nat.rocq_OddT_2

    (** val rocq_EvenT_S_OddT : int -> rocq_EvenT -> rocq_OddT **)

    let rocq_EvenT_S_OddT =
      Nat.rocq_EvenT_S_OddT

    (** val rocq_OddT_S_EvenT : int -> rocq_OddT -> rocq_EvenT **)

    let rocq_OddT_S_EvenT =
      Nat.rocq_OddT_S_EvenT

    (** val even_EvenT : int -> rocq_EvenT **)

    let even_EvenT =
      Nat.even_EvenT

    (** val odd_OddT : int -> rocq_OddT **)

    let odd_OddT =
      Nat.odd_OddT

    (** val rocq_Even_EvenT : int -> rocq_EvenT **)

    let rocq_Even_EvenT =
      Nat.rocq_Even_EvenT

    (** val rocq_Odd_OddT : int -> rocq_OddT **)

    let rocq_Odd_OddT =
      Nat.rocq_Odd_OddT

    (** val rocq_EvenT_OddT_dec : int -> (rocq_EvenT, rocq_OddT) sum **)

    let rocq_EvenT_OddT_dec =
      Nat.rocq_EvenT_OddT_dec

    (** val rocq_OddT_EvenT_rect :
        (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1
        -> 'a2) -> int -> rocq_OddT -> 'a1 **)

    let rocq_OddT_EvenT_rect =
      Nat.rocq_OddT_EvenT_rect

    (** val rocq_EvenT_OddT_rect :
        (int -> rocq_EvenT -> 'a2 -> 'a1) -> 'a2 -> (int -> rocq_OddT -> 'a1
        -> 'a2) -> int -> rocq_EvenT -> 'a2 **)

    let rocq_EvenT_OddT_rect =
      Nat.rocq_EvenT_OddT_rect

    (** val comm_monoid : int CommutativeMonoid.rocq_IsCommMonoid **)

    let comm_monoid =
      { CommutativeMonoid.zero = 0; CommutativeMonoid.one = (Stdlib.Int.succ
        0); CommutativeMonoid.add = (+) }

    (** val reflect_eq : t rocq_ReflectEq **)

    let reflect_eq =
      reflect_nat
   end

  module NES =
   NonEmptyLevelExprSet.NonEmptyLevelExprSet(Level)(Q)(LevelSet)(LevelExpr)(LevelExprSet)

  module LevelExprSetOrdProp = NES.LevelExprSetOrdProp

  module LevelExprSetProp = LevelExprSetOrdProp.P

  type t =
    LevelExprSet.t
    (* singleton inductive, whose constructor was Build_t *)

  (** val t_set : t -> LevelExprSet.t **)

  let t_set t0 =
    t0

  (** val reflect_eq : t rocq_ReflectEq **)

  let reflect_eq =
    LevelExprSet.reflect_eq

  (** val singleton : (Level.t * int) -> t **)

  let singleton =
    LevelExprSet.singleton

  (** val add : (Level.t * int) -> t -> t **)

  let add =
    LevelExprSet.add

  (** val add_list : (Level.t * int) list -> t -> t **)

  let add_list =
    fold_left (fun u e -> add e u)

  (** val to_nonempty_list_clause_1 :
      t -> LevelExprSet.elt list -> (Level.t * int) * (Level.t * int) list **)

  let to_nonempty_list_clause_1 _ = function
  | [] -> assert false (* absurd case *)
  | e :: l -> (e, l)

  (** val to_nonempty_list : t -> (Level.t * int) * (Level.t * int) list **)

  let to_nonempty_list u =
    match inspect (LevelExprSet.elements u) with
    | [] -> assert false (* absurd case *)
    | e :: l -> (e, l)

  (** val map_levelexprset :
      (LevelExprSet.elt -> LevelExprSet.elt) -> LevelExprSet.t ->
      LevelExprSet.t **)

  let map_levelexprset f u =
    LevelExprSetProp.of_list (map f (LevelExprSet.elements u))

  (** val map : ((Level.t * int) -> Level.t * int) -> t -> t **)

  let map =
    map_levelexprset

  (** val union : t -> t -> t **)

  let union =
    LevelExprSet.union

  (** val eq_dec_univ0 : t rocq_EqDec **)

  let eq_dec_univ0 =
    eq_dec (rocq_ReflectEq_EqDec reflect_eq)

  (** val make : LevelExpr.t -> t **)

  let make =
    singleton

  (** val of_level : Level.t -> t **)

  let of_level l =
    singleton (LevelExpr.make l)

  (** val zero : t **)

  let zero =
    of_level Level.Rocq_lzero

  (** val succ : t -> t **)

  let succ =
    map LevelExpr.succ

  (** val plus : int -> t -> t **)

  let plus n =
    map (LevelExpr.add n)

  (** val from_kernel_repr : (Level.t * int) -> (Level.t * int) list -> t **)

  let from_kernel_repr e es =
    add_list es (make e)

  (** val sup : t -> t -> t **)

  let sup =
    union

  (** val fold_union : (LevelExpr.t -> t) -> t -> t **)

  let fold_union f u =
    let (hd, tl) = to_nonempty_list u in
    fold_right (fun r u0 -> sup (f r) u0) (f hd) tl

  (** val concat_map : (LevelExpr.t -> t) -> t -> t **)

  let concat_map =
    fold_union
 end

module UnivConstraint =
 struct
  type t = (Universe.t * ConstraintType.t) * Universe.t

  (** val make : Universe.t -> ConstraintType.t -> Universe.t -> t **)

  let make l1 ct l2 =
    ((l1, ct), l2)

  (** val lt__sig_pack : t -> t -> (t * t) * __ **)

  let lt__sig_pack x x0 =
    (x,x0),__

  (** val lt__Signature : t -> t -> (t * t) * __ **)

  let lt__Signature x x0 =
    (x,x0),__

  (** val compare : t -> t -> comparison **)

  let compare pat pat0 =
    let (p, l2) = pat in
    let (l1, t0) = p in
    let (p0, l2') = pat0 in
    let (l1', t') = p0 in
    (match LevelExprSet.compare l1 l1' with
     | Eq ->
       (match ConstraintType.compare t0 t' with
        | Eq -> LevelExprSet.compare l2 l2'
        | x -> x)
     | x -> x)

  (** val eq_dec : t -> t -> bool **)

  let eq_dec x y =
    let (a, b) = x in
    let (p, t0) = y in
    if eq_dec (prod_eqdec Universe.eq_dec_univ0 ConstraintType.t__EqDec) a p
    then eq_dec Universe.eq_dec_univ0 b t0
    else false
 end

module UnivConstraintSet = Make(UnivConstraint)

module LevelInstance =
 struct
  type t = Level.t list

  (** val empty : t **)

  let empty =
    []
 end

module Instance =
 struct
  type t = Universe.t list

  (** val of_level_instance : LevelInstance.t -> t **)

  let of_level_instance =
    map Universe.of_level
 end

module UContext =
 struct
  type t = name list * (LevelInstance.t * UnivConstraintSet.t)

  (** val instance : t -> LevelInstance.t **)

  let instance x =
    fst (snd x)
 end

module AUContext =
 struct
  type t = name list * UnivConstraintSet.t

  (** val make : name list -> UnivConstraintSet.t -> t **)

  let make ids ctrs =
    (ids, ctrs)

  (** val repr : t -> UContext.t **)

  let repr = function
  | (u, cst) -> (u, ((mapi (fun i _ -> Level.Rocq_lvar i) u), cst))

  (** val levels : t -> LevelSet.t **)

  let levels uctx =
    LevelSetProp.of_list (fst (snd (repr uctx)))
 end

module ContextSet =
 struct
  type t = LevelSet.t * UnivConstraintSet.t

  (** val levels : t -> LevelSet.t **)

  let levels =
    fst

  (** val constraints : t -> UnivConstraintSet.t **)

  let constraints =
    snd

  (** val empty : t **)

  let empty =
    (LevelSet.empty, UnivConstraintSet.empty)

  (** val union : t -> t -> t **)

  let union x y =
    ((LevelSet.union (levels x) (levels y)),
      (UnivConstraintSet.union (constraints x) (constraints y)))
 end

module Variance =
 struct
  type t =
  | Irrelevant
  | Covariant
  | Invariant
 end

type universes_decl =
| Monomorphic_ctx
| Polymorphic_ctx of AUContext.t

(** val levels_of_udecl : universes_decl -> LevelSet.t **)

let levels_of_udecl = function
| Monomorphic_ctx -> LevelSet.empty
| Polymorphic_ctx ctx -> AUContext.levels ctx

(** val constraints_of_udecl : universes_decl -> UnivConstraintSet.t **)

let constraints_of_udecl = function
| Monomorphic_ctx -> UnivConstraintSet.empty
| Polymorphic_ctx ctx -> snd (snd (AUContext.repr ctx))

module Sort =
 struct
  type 'univ t_ =
  | Rocq_sSProp
  | Rocq_sProp
  | Rocq_sType of 'univ

  type t = Universe.t t_

  type family =
  | Rocq_fSProp
  | Rocq_fProp
  | Rocq_fType

  (** val eqb : 'a1 rocq_ReflectEq -> 'a1 t_ -> 'a1 t_ -> bool **)

  let eqb h u1 u2 =
    match u1 with
    | Rocq_sSProp -> (match u2 with
                      | Rocq_sSProp -> true
                      | _ -> false)
    | Rocq_sProp -> (match u2 with
                     | Rocq_sProp -> true
                     | _ -> false)
    | Rocq_sType e1 -> (match u2 with
                        | Rocq_sType e2 -> h e1 e2
                        | _ -> false)

  (** val reflect_eq_sort : 'a1 rocq_ReflectEq -> 'a1 t_ rocq_ReflectEq **)

  let reflect_eq_sort =
    eqb

  (** val is_sprop : 'a1 t_ -> bool **)

  let is_sprop = function
  | Rocq_sSProp -> true
  | _ -> false

  (** val is_propositional : 'a1 t_ -> bool **)

  let is_propositional = function
  | Rocq_sType _ -> false
  | _ -> true

  (** val type0 : t **)

  let type0 =
    Rocq_sType (Universe.make LevelExpr.set)

  (** val type1 : t **)

  let type1 =
    Rocq_sType (Universe.make LevelExpr.type1)

  (** val super_ : 'a1 -> ('a1 -> 'a1) -> 'a1 t_ -> 'a1 t_ **)

  let super_ type2 univ_succ = function
  | Rocq_sType l -> Rocq_sType (univ_succ l)
  | _ -> Rocq_sType type2

  (** val super : t -> t **)

  let super =
    super_ (Universe.make LevelExpr.type1) Universe.succ

  (** val sup_ : ('a1 -> 'a1 -> 'a1) -> 'a1 t_ -> 'a1 t_ -> 'a1 t_ **)

  let sup_ univ_sup s s' =
    match s with
    | Rocq_sSProp -> s'
    | Rocq_sProp -> (match s' with
                     | Rocq_sSProp -> Rocq_sProp
                     | _ -> s')
    | Rocq_sType u1 ->
      (match s' with
       | Rocq_sType u2 -> Rocq_sType (univ_sup u1 u2)
       | _ -> s)

  (** val sort_of_product_ :
      ('a1 -> 'a1 -> 'a1) -> 'a1 t_ -> 'a1 t_ -> 'a1 t_ **)

  let sort_of_product_ univ_sup domsort rangsort = match rangsort with
  | Rocq_sType _ -> sup_ univ_sup domsort rangsort
  | _ -> rangsort

  (** val sort_of_product : t -> t -> t **)

  let sort_of_product =
    sort_of_product_ Universe.sup

  (** val to_family : 'a1 t_ -> family **)

  let to_family = function
  | Rocq_sSProp -> Rocq_fSProp
  | Rocq_sProp -> Rocq_fProp
  | Rocq_sType _ -> Rocq_fType
 end

(** val relevance_of_family : Sort.family -> relevance **)

let relevance_of_family = function
| Sort.Rocq_fSProp -> Irrelevant
| _ -> Relevant

type allowed_eliminations =
| IntoSProp
| IntoProp
| IntoAny

type 'a rocq_UnivSubst = Instance.t -> 'a -> 'a

(** val subst_instance : 'a1 rocq_UnivSubst -> Instance.t -> 'a1 -> 'a1 **)

let subst_instance univSubst =
  univSubst

(** val subst_instance_level : Instance.t -> Level.t -> Universe.t **)

let subst_instance_level u l = match l with
| Level.Rocq_lvar n ->
  (match nth_error u n with
   | Some u0 -> u0
   | None -> Universe.zero)
| _ -> Universe.of_level l

(** val subst_instance_level_expr :
    Instance.t -> LevelExpr.t -> Universe.t **)

let subst_instance_level_expr u l =
  Universe.plus (snd l) (subst_instance_level u (fst l))

(** val subst_instance_universe : Universe.t rocq_UnivSubst **)

let subst_instance_universe u =
  Universe.concat_map (subst_instance_level_expr u)

(** val subst_instance_sort : Sort.t rocq_UnivSubst **)

let subst_instance_sort u e = match e with
| Sort.Rocq_sType u' ->
  Sort.Rocq_sType (subst_instance subst_instance_universe u u')
| _ -> e

(** val subst_instance_instance : Instance.t rocq_UnivSubst **)

let subst_instance_instance u u' =
  map (subst_instance_universe u) u'

(** val closedu_level : int -> Level.t -> bool **)

let closedu_level k = function
| Level.Rocq_lvar n -> (fun (n : int) (m : int) -> n < m) n k
| _ -> true

(** val closedu_level_expr : int -> LevelExpr.t -> bool **)

let closedu_level_expr k s =
  closedu_level k (LevelExpr.get_level s)

(** val closedu_universe : int -> Universe.t -> bool **)

let closedu_universe k u =
  LevelExprSet.for_all (closedu_level_expr k) u

(** val closedu_sort : int -> Sort.t -> bool **)

let closedu_sort k = function
| Sort.Rocq_sType l -> closedu_universe k l
| _ -> true

(** val closedu_instance : int -> Instance.t -> bool **)

let closedu_instance k u =
  forallb (closedu_universe k) u

(** val string_of_level : Level.t -> String.t **)

let string_of_level = function
| Level.Rocq_lzero -> String.String (Rocq_x30, String.EmptyString)
| Level.Rocq_level s -> s
| Level.Rocq_lvar n ->
  String.append (String.String (Rocq_x28, (String.String (Rocq_x6c,
    (String.String (Rocq_x76, (String.String (Rocq_x61, (String.String
    (Rocq_x72, (String.String (Rocq_x20, String.EmptyString))))))))))))
    (String.append (string_of_nat n) (String.String (Rocq_x29,
      String.EmptyString)))

(** val string_of_level_expr : LevelExpr.t -> String.t **)

let string_of_level_expr = function
| (l, n) ->
  (match l with
   | Level.Rocq_lzero -> string_of_nat n
   | _ ->
     String.append (string_of_level l)
       ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ -> String.EmptyString)
          (fun _ ->
          String.append (String.String (Rocq_x2b, String.EmptyString))
            (string_of_nat n))
          n))

(** val string_of_universe : Universe.t -> String.t **)

let string_of_universe e =
  string_of_list string_of_level_expr (LevelExprSet.elements e)

(** val string_of_universe_instance : Instance.t -> String.t **)

let string_of_universe_instance u =
  string_of_list string_of_universe u

type universes_entry =
| Monomorphic_entry
| Polymorphic_entry of UContext.t

(** val abstract_instance : universes_decl -> LevelInstance.t **)

let abstract_instance = function
| Monomorphic_ctx -> LevelInstance.empty
| Polymorphic_ctx auctx -> UContext.instance (AUContext.repr auctx)
