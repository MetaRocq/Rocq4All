open All_Forall
open Ast0
open BasicAst
open BinNat
open Byte
open Classes0
open Kernames
open List0
open ListDef
open MROption
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module E = Env

type problem = { pb_env : E.global_declarations; pb_ctx : E.context;
                 pb_type : T.term; pb_sort : Sort.t; pb_left : T.term;
                 pb_right : T.term; pb_expect : bool option;
                 pb_fuel : int option }

(** val bench_nat_ind : inductive **)

let bench_nat_ind =
  { inductive_mind = ((MPfile ((String.String (Rocq_x44, (String.String
    (Rocq_x61, (String.String (Rocq_x74, (String.String (Rocq_x61,
    (String.String (Rocq_x74, (String.String (Rocq_x79, (String.String
    (Rocq_x70, (String.String (Rocq_x65, (String.String (Rocq_x73,
    String.EmptyString)))))))))))))))))) :: ((String.String (Rocq_x49,
    (String.String (Rocq_x6e, (String.String (Rocq_x69, (String.String
    (Rocq_x74, String.EmptyString)))))))) :: ((String.String (Rocq_x43,
    (String.String (Rocq_x6f, (String.String (Rocq_x72, (String.String
    (Rocq_x65, (String.String (Rocq_x6c, (String.String (Rocq_x69,
    (String.String (Rocq_x62, String.EmptyString)))))))))))))) :: [])))),
    (String.String (Rocq_x6e, (String.String (Rocq_x61, (String.String
    (Rocq_x74, String.EmptyString))))))); inductive_ind = 0 }

(** val quote_nat : int -> T.term **)

let rec quote_nat n =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> T.Rocq_tConstruct (bench_nat_ind, 0, []))
    (fun n0 -> T.Rocq_tApp ((T.Rocq_tConstruct (bench_nat_ind,
    (Stdlib.Int.succ 0), [])), ((quote_nat n0) :: [])))
    n

(** val quote_nat_N : int -> T.term **)

let quote_nat_N n =
  quote_nat (N.to_nat n)

(** val strip_lambdas : int -> T.term -> T.term **)

let rec strip_lambdas k t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> t0)
    (fun k0 ->
    match t0 with
    | T.Rocq_tLambda (_, _, b) -> strip_lambdas k0 b
    | _ -> t0)
    k

(** val inst : int -> T.term -> int list -> T.term **)

let inst k t0 ks =
  T.subst (rev (map quote_nat_N ks)) 0 (strip_lambdas k t0)

(** val quoted_problem :
    E.global_env -> T.term -> T.term -> T.term -> bool option -> problem **)

let quoted_problem _UU03a3_ l r a expect =
  { pb_env = (E.declarations _UU03a3_); pb_ctx = []; pb_type = a; pb_sort =
    Sort.type0; pb_left = l; pb_right = r; pb_expect = expect; pb_fuel =
    None }
