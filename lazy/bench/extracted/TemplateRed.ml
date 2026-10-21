open All_Forall
open Ast0
open BasicAst
open Classes0
open Datatypes
open Kernames
open List0
open MRList
open MROption
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open Universes0
open Bytestring

module T = Ast0

module E = Env

module B = TemplateBasicAst

(** val tred_lookup :
    E.global_declarations -> kername -> E.global_decl option **)

let rec tred_lookup _UU03a3_ kn =
  match _UU03a3_ with
  | [] -> None
  | p :: _UU03a3_0 ->
    let (name, d) = p in
    if Kername.reflect_kername name kn
    then Some d
    else tred_lookup _UU03a3_0 kn

(** val tred_inductive :
    E.global_declarations -> inductive ->
    (E.mutual_inductive_body * E.one_inductive_body) option **)

let tred_inductive _UU03a3_ ind =
  match tred_lookup _UU03a3_ ind.inductive_mind with
  | Some g ->
    (match g with
     | E.ConstantDecl _ -> None
     | E.InductiveDecl md ->
       option_map (fun id -> (md, id))
         (nth_error (E.ind_bodies md) ind.inductive_ind))
  | None -> None

(** val tred_context_values_outer :
    E.context -> T.term list -> T.term list -> (T.term list * T.term list)
    option **)

let rec tred_context_values_outer ctx values args =
  match ctx with
  | [] -> Some (values, args)
  | d :: ctx0 ->
    (match B.decl_body (Obj.magic d) with
     | Some body ->
       tred_context_values_outer ctx0 ((T.subst values 0 body) :: values) args
     | None ->
       (match args with
        | [] -> None
        | a :: args0 -> tred_context_values_outer ctx0 (a :: values) args0))

(** val tred_context_values :
    E.context_decl list -> T.term list -> T.term list option **)

let tred_context_values ctx args =
  match tred_context_values_outer (rev ctx) [] args with
  | Some p ->
    let (values, rest) = p in
    (match rest with
     | [] -> Some values
     | _ :: _ -> None)
  | None -> None

(** val tred_subst_context : T.term list -> int -> E.context -> E.context **)

let rec tred_subst_context subs k = function
| [] -> []
| d :: ctx0 ->
  (Obj.magic B.map_decl (T.subst subs ((+) (length ctx0) k)) d) :: (tred_subst_context
                                                                    subs k
                                                                    ctx0)

(** val tred_context_names : aname list -> E.context -> E.context option **)

let rec tred_context_names names ctx =
  match names with
  | [] -> (match ctx with
           | [] -> Some []
           | _ :: _ -> None)
  | name :: names0 ->
    (match ctx with
     | [] -> None
     | d :: ctx0 ->
       option_map (fun ctx1 ->
         (Obj.magic { B.decl_name = name; B.decl_body =
           (B.decl_body (Obj.magic d)); B.decl_type =
           (B.decl_type (Obj.magic d)) }) :: ctx1)
         (tred_context_names names0 ctx0))

(** val tred_block_values :
    kername -> Instance.t -> E.one_inductive_body list -> T.term list **)

let tred_block_values kn u bodies =
  rev
    (mapi (fun i _ -> T.Rocq_tInd ({ inductive_mind = kn; inductive_ind =
      i }, u)) bodies)

(** val tred_abstract_instance : E.mutual_inductive_body -> Instance.t **)

let tred_abstract_instance md =
  Instance.of_level_instance (abstract_instance (E.ind_universes md))

(** val tred_parameter_values :
    E.mutual_inductive_body -> Instance.t -> T.term list -> T.term list option **)

let tred_parameter_values md inst params =
  tred_context_values
    (Obj.magic B.map_context (subst_instance T.subst_instance_constr inst)
      (E.ind_params md))
    params

(** val tred_branch_context :
    inductive -> E.mutual_inductive_body -> E.constructor_body -> Instance.t
    -> T.term list -> aname list -> E.context option **)

let tred_branch_context ind md cd inst params names =
  match tred_parameter_values md inst params with
  | Some values ->
    let fields =
      tred_subst_context
        (tred_block_values ind.inductive_mind (tred_abstract_instance md)
          (E.ind_bodies md))
        (length (E.ind_params md)) (E.cstr_args cd)
    in
    let fields0 =
      B.map_context (subst_instance T.subst_instance_constr inst)
        (Obj.magic fields)
    in
    tred_context_names names (tred_subst_context values 0 (Obj.magic fields0))
  | None -> None
