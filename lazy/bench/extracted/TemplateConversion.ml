open All_Forall
open Ast0
open AstUtils
open BasicAst
open Classes0
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open MROption
open Nat0
open PCUICPrimitive
open PrimFloat
open PrimInt63
open PrimString
open Reflect
open ReflectEq
open TemplateBasicAst
open TemplateSyntaxEquality
open Universes0
open Bytestring

module T = Ast0

module E = Env

module B = TemplateBasicAst

type template_universe_comparison = { template_sort_compare : (Sort.t ->
                                                              Sort.t -> bool
                                                              option);
                                      template_instance_compare : (Instance.t
                                                                  ->
                                                                  Instance.t
                                                                  -> bool
                                                                  option) }

(** val template_exact_universes : template_universe_comparison **)

let template_exact_universes =
  { template_sort_compare = (fun s s' ->
    if Sort.reflect_eq_sort Universe.reflect_eq s s'
    then Some true
    else (match s with
          | Sort.Rocq_sType _ ->
            (match s' with
             | Sort.Rocq_sType _ -> None
             | _ -> Some false)
          | _ -> Some false));
    template_instance_compare = (fun u v ->
    if reflect_list Universe.reflect_eq u v then Some true else None) }

(** val template_and : bool option -> (unit -> bool option) -> bool option **)

let template_and first next =
  match first with
  | Some b -> if b then next () else Some false
  | None -> None

(** val template_lookup :
    E.global_declarations -> kername -> E.global_decl option **)

let rec template_lookup _UU03a3_ kn =
  match _UU03a3_ with
  | [] -> None
  | p :: _UU03a3_0 ->
    let (name, d) = p in
    if Kername.reflect_kername name kn
    then Some d
    else template_lookup _UU03a3_0 kn

(** val template_inductive :
    E.global_declarations -> inductive ->
    (E.mutual_inductive_body * E.one_inductive_body) option **)

let template_inductive _UU03a3_ ind =
  match template_lookup _UU03a3_ ind.inductive_mind with
  | Some d ->
    (match d with
     | E.ConstantDecl _ -> None
     | E.InductiveDecl md ->
       option_map (fun id -> (md, id))
         (nth_error (E.ind_bodies md) ind.inductive_ind))
  | None -> None

(** val template_constructor :
    E.global_declarations -> inductive -> int ->
    (E.mutual_inductive_body * E.constructor_body) option **)

let template_constructor _UU03a3_ ind k =
  match template_inductive _UU03a3_ ind with
  | Some p ->
    let (md, id) = p in
    option_map (fun cd -> (md, cd)) (nth_error (E.ind_ctors id) k)
  | None -> None

(** val template_recursive_subst :
    bool -> T.term B.mfixpoint -> T.term list **)

let template_recursive_subst is_cofix ds =
  let rec walk n =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> [])
      (fun k ->
      (if is_cofix
       then T.Rocq_tCoFix ((Obj.magic ds), k)
       else T.Rocq_tFix ((Obj.magic ds), k)) :: (walk k))
      n
  in walk (length ds)

(** val template_unfold :
    bool -> T.term B.mfixpoint -> int -> (int * T.term) option **)

let template_unfold is_cofix ds idx =
  option_map (fun d -> ((B.rarg d),
    (T.subst (template_recursive_subst is_cofix ds) 0 (B.dbody d))))
    (nth_error ds idx)

(** val template_telescope_binder : int -> T.term -> aname option **)

let rec template_telescope_binder k = function
| T.Rocq_tProd (na, _, b) ->
  ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
     (fun _ -> Some na)
     (fun k0 -> template_telescope_binder k0 b)
     k)
| T.Rocq_tLetIn (_, _, _, t1) -> template_telescope_binder k t1
| _ -> None

(** val template_fix_relevance :
    T.term B.mfixpoint -> int -> relevance option **)

let template_fix_relevance ds idx =
  match nth_error ds idx with
  | Some d ->
    option_map (fun b -> b.binder_relevance)
      (template_telescope_binder (B.rarg d) (B.dtype d))
  | None -> None

(** val template_inductive_subst :
    inductive -> Instance.t -> E.mutual_inductive_body -> T.term list **)

let template_inductive_subst ind inst md =
  rev
    (mapi (fun k _ -> T.Rocq_tInd ({ inductive_mind = ind.inductive_mind;
      inductive_ind = k }, inst)) (E.ind_bodies md))

(** val template_constructor_type :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> T.term **)

let template_constructor_type ind inst md cd =
  T.subst (template_inductive_subst ind inst md) 0
    (subst_instance T.subst_instance_constr inst (Obj.magic E.cstr_type cd))

(** val template_fix_context : T.term B.mfixpoint -> E.context **)

let template_fix_context ds =
  rev
    (mapi (fun k d -> E.vass (B.dname d) (Obj.magic T.lift k 0 (B.dtype d)))
      ds)

(** val template_compare_list :
    ('a1 -> 'a1 -> bool option) -> 'a1 list -> 'a1 list -> bool option **)

let rec template_compare_list compare xs ys =
  match xs with
  | [] -> (match ys with
           | [] -> Some true
           | _ :: _ -> Some false)
  | x :: xs0 ->
    (match ys with
     | [] -> Some false
     | y :: ys0 ->
       template_and (compare x y) (fun _ ->
         template_compare_list compare xs0 ys0))

(** val template_compare_block :
    (T.term -> T.term -> bool option) -> (T.term B.def -> T.term -> T.term ->
    bool option) -> T.term B.mfixpoint -> T.term B.mfixpoint -> bool option **)

let template_compare_block compare_type compare_body ds es =
  template_and
    (template_compare_list (fun d e ->
      if (&&) ((fun (n : int) (m : int) -> n = m) (B.rarg d) (B.rarg e))
           (reflect_relevance (B.dname d).binder_relevance
             (B.dname e).binder_relevance)
      then compare_type (B.dtype d) (B.dtype e)
      else Some false) ds es)
    (fun _ ->
    template_compare_list (fun d e -> compare_body d (B.dbody d) (B.dbody e))
      ds es)

(** val template_assumptions : E.context -> int **)

let rec template_assumptions = function
| [] -> 0
| d :: ctx0 ->
  (match B.decl_body (Obj.magic d) with
   | Some _ -> template_assumptions ctx0
   | None -> Stdlib.Int.succ (template_assumptions ctx0))

(** val template_eta_record : E.one_inductive_body -> bool **)

let template_eta_record id =
  match E.ind_ctors id with
  | [] -> false
  | cd :: l ->
    (match l with
     | [] ->
       (match E.ind_indices id with
        | [] ->
          (fun (n : int) (m : int) -> n = m) (length (E.ind_projs id))
            (template_assumptions (E.cstr_args cd))
        | _ :: _ -> false)
     | _ :: _ -> false)

(** val template_context_values_outer :
    E.context -> T.term list -> T.term list -> (T.term list * T.term list)
    option **)

let rec template_context_values_outer ctx values args =
  match ctx with
  | [] -> Some (values, args)
  | d :: ctx0 ->
    (match B.decl_body (Obj.magic d) with
     | Some body ->
       template_context_values_outer ctx0 ((T.subst values 0 body) :: values)
         args
     | None ->
       (match args with
        | [] -> None
        | a :: args0 -> template_context_values_outer ctx0 (a :: values) args0))

(** val template_context_values :
    E.context_decl list -> T.term list -> T.term list option **)

let template_context_values ctx args =
  match template_context_values_outer (rev ctx) [] args with
  | Some p ->
    let (values, rest) = p in
    (match rest with
     | [] -> Some values
     | _ :: _ -> None)
  | None -> None

(** val template_subst_context :
    T.term list -> int -> E.context -> E.context **)

let rec template_subst_context subs k = function
| [] -> []
| d :: ctx0 ->
  (Obj.magic B.map_decl (T.subst subs ((+) (length ctx0) k)) d) :: (template_subst_context
                                                                    subs k
                                                                    ctx0)

(** val template_context_names :
    aname list -> E.context -> E.context option **)

let rec template_context_names names ctx =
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
         (template_context_names names0 ctx0))

(** val template_parameter_values :
    E.mutual_inductive_body -> Instance.t -> T.term list -> T.term list option **)

let template_parameter_values md inst args =
  template_context_values
    (Obj.magic B.map_context (subst_instance T.subst_instance_constr inst)
      (E.ind_params md))
    args

(** val template_fields_context :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> T.term list -> aname list -> E.context option **)

let template_fields_context ind inst md cd params names =
  match template_parameter_values md inst params with
  | Some values ->
    let fields =
      B.map_context (subst_instance T.subst_instance_constr inst)
        (Obj.magic E.cstr_args cd)
    in
    let fields0 =
      template_subst_context (template_inductive_subst ind inst md)
        (length (E.ind_params md)) (Obj.magic fields)
    in
    template_context_names names (template_subst_context values 0 fields0)
  | None -> None

(** val template_indices_context :
    Instance.t -> E.mutual_inductive_body -> E.one_inductive_body -> T.term
    list -> E.context option **)

let template_indices_context inst md id params =
  match template_parameter_values md inst params with
  | Some values ->
    Some
      (template_subst_context values 0
        (Obj.magic B.map_context
          (subst_instance T.subst_instance_constr inst) (E.ind_indices id)))
  | None -> None

(** val template_context_arguments : E.context -> int -> T.term list **)

let rec template_context_arguments ctx k =
  match ctx with
  | [] -> []
  | d :: ctx0 ->
    (match B.decl_body (Obj.magic d) with
     | Some _ -> template_context_arguments ctx0 (Stdlib.Int.succ k)
     | None ->
       app (template_context_arguments ctx0 (Stdlib.Int.succ k))
         ((T.Rocq_tRel k) :: []))

(** val template_predicate_context :
    case_info -> E.mutual_inductive_body -> E.one_inductive_body -> T.term
    T.predicate -> E.context_decl list option **)

let template_predicate_context ci md id p =
  match template_indices_context (T.puinst p) md id (T.pparams p) with
  | Some indices ->
    (match T.pcontext p with
     | [] -> None
     | selfName :: names ->
       (match template_context_names names indices with
        | Some indices0 ->
          let count = length indices0 in
          let selfType =
            T.mkApps (T.Rocq_tInd (ci.ci_ind, (T.puinst p)))
              (app (map (T.lift count 0) (T.pparams p))
                (template_context_arguments indices0 0))
          in
          Some ((E.vass selfName (Obj.magic selfType)) :: indices0)
        | None -> None))
  | None -> None

(** val template_abstract : E.context -> T.term -> T.term **)

let rec template_abstract ctx t0 =
  match ctx with
  | [] -> t0
  | d :: ctx0 ->
    template_abstract ctx0
      (match B.decl_body (Obj.magic d) with
       | Some b ->
         T.Rocq_tLetIn ((B.decl_name (Obj.magic d)), b,
           (B.decl_type (Obj.magic d)), t0)
       | None ->
         T.Rocq_tLambda ((B.decl_name (Obj.magic d)),
           (B.decl_type (Obj.magic d)), t0))

(** val template_motive :
    case_info -> E.mutual_inductive_body -> E.one_inductive_body -> T.term
    T.predicate -> T.term option **)

let template_motive ci md id p =
  match template_predicate_context ci md id p with
  | Some ctx -> Some (template_abstract ctx (T.preturn p))
  | None -> None

(** val template_motive_application :
    case_info -> E.mutual_inductive_body -> E.one_inductive_body -> T.term
    T.predicate -> T.term list -> T.term -> T.term option **)

let template_motive_application ci md id p indices c =
  match template_motive ci md id p with
  | Some motive -> Some (T.mkApps motive (app indices (c :: [])))
  | None -> None

(** val template_branch_application :
    case_info -> E.mutual_inductive_body -> E.one_inductive_body -> T.term
    T.predicate -> E.constructor_body -> int -> aname list ->
    (E.context * T.term) option **)

let template_branch_application ci md id p cd k names =
  match template_fields_context ci.ci_ind (T.puinst p) md cd (T.pparams p)
          names with
  | Some fields ->
    let count = length fields in
    (match template_parameter_values md (T.puinst p) (T.pparams p) with
     | Some params ->
       let indices =
         map (fun t0 ->
           T.subst params count
             (T.subst (template_inductive_subst ci.ci_ind (T.puinst p) md)
               ((+) (length (E.ind_params md)) count)
               (subst_instance T.subst_instance_constr (T.puinst p)
                 (Obj.magic t0))))
           (E.cstr_indices cd)
       in
       let constructor =
         T.mkApps (T.Rocq_tConstruct (ci.ci_ind, k, (T.puinst p)))
           (app (map (T.lift count 0) (T.pparams p))
             (template_context_arguments fields 0))
       in
       (match template_motive ci md id p with
        | Some motive ->
          Some (fields,
            (T.mkApps (T.lift count 0 motive)
              (app indices (constructor :: []))))
        | None -> None)
     | None -> None)
  | None -> None

(** val template_constructor_indices :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> T.term list -> T.term list -> T.term list option **)

let template_constructor_indices ind inst md cd params args =
  match template_parameter_values md inst params with
  | Some values ->
    let fields =
      B.map_context (subst_instance T.subst_instance_constr inst)
        (Obj.magic E.cstr_args cd)
    in
    let fields0 =
      template_subst_context (template_inductive_subst ind inst md)
        (length (E.ind_params md)) (Obj.magic fields)
    in
    let fields1 = template_subst_context values 0 fields0 in
    let count = length fields1 in
    (match template_context_values fields1 args with
     | Some fieldValues ->
       Some
         (map (fun t0 ->
           T.subst fieldValues 0
             (T.subst values count
               (T.subst (template_inductive_subst ind inst md)
                 ((+) (length (E.ind_params md)) count)
                 (subst_instance T.subst_instance_constr inst (Obj.magic t0)))))
           (E.cstr_indices cd))
     | None -> None)
  | None -> None

(** val template_extended_subst : E.context -> int -> T.term list **)

let rec template_extended_subst ctx n =
  match ctx with
  | [] -> []
  | d :: ctx0 ->
    (match B.decl_body (Obj.magic d) with
     | Some body ->
       let subs = template_extended_subst ctx0 n in
       (T.subst subs 0
         (T.lift ((+) (template_assumptions ctx0) n) (length subs) body)) :: subs
     | None ->
       (T.Rocq_tRel n) :: (template_extended_subst ctx0 (Stdlib.Int.succ n)))

(** val template_expand_lets : E.context -> T.term -> T.term **)

let template_expand_lets ctx t0 =
  T.subst (template_extended_subst ctx 0) 0
    (T.lift (template_assumptions ctx) (length ctx) t0)

(** val template_make_projections :
    case_info -> T.term T.predicate -> T.term -> aname list -> int -> term
    B.context_decl list -> T.term list **)

let rec template_make_projections ci p c names count = function
| [] -> []
| d :: ctx0 ->
  let previous = template_make_projections ci p c names count ctx0 in
  (match B.decl_body d with
   | Some _ -> previous
   | None ->
     let fieldType =
       T.subst previous 0
         (template_expand_lets (Obj.magic ctx0) (B.decl_type (Obj.magic d)))
     in
     let pred = { T.puinst = (T.puinst p); T.pparams = (T.pparams p);
       T.pcontext = (T.pcontext p); T.preturn =
       (T.lift (length (T.pcontext p)) 0 fieldType); T.pinvert =
       (T.pinvert p) }
     in
     let info = { ci_ind = ci.ci_ind; ci_npar = ci.ci_npar; ci_relevance =
       Irrelevant }
     in
     (T.Rocq_tCase (info, pred, c, ({ T.bcontext = names; T.bbody =
     (T.Rocq_tRel
     (sub count (Stdlib.Int.succ (length ctx0)))) } :: []))) :: previous)

(** val template_surface_step : T.term -> T.term option **)

let rec template_surface_step = function
| T.Rocq_tCast (t1, _, _) -> Some t1
| T.Rocq_tLetIn (_, b, _, body) -> Some (T.subst (b :: []) 0 body)
| T.Rocq_tApp (f, args) ->
  (match f with
   | T.Rocq_tLambda (_, _, body) ->
     (match args with
      | [] ->
        option_map (fun f0 -> T.mkApps f0 args) (template_surface_step f)
      | a :: args0 -> Some (T.mkApps (T.subst (a :: []) 0 body) args0))
   | T.Rocq_tApp (g, prefix) -> Some (T.mkApps g (app prefix args))
   | _ -> option_map (fun f0 -> T.mkApps f0 args) (template_surface_step f))
| _ -> None

module TemplateSyntacticComparison =
 struct
  (** val template_syntax_equal : int -> T.term -> T.term -> bool **)

  let rec template_syntax_equal fuel x y =
    if eqb_template_term (Obj.magic x) (Obj.magic y)
    then true
    else ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ -> false)
            (fun remaining ->
            match template_surface_step x with
            | Some x' -> template_syntax_equal remaining x' y
            | None ->
              (match template_surface_step y with
               | Some y' -> template_syntax_equal remaining x y'
               | None ->
                 (match x with
                  | T.Rocq_tRel n ->
                    (match y with
                     | T.Rocq_tRel m -> reflect_nat n m
                     | _ -> false)
                  | T.Rocq_tVar n ->
                    (match y with
                     | T.Rocq_tVar m -> IdentOT.reflect_eq_string n m
                     | _ -> false)
                  | T.Rocq_tEvar (n, xs) ->
                    (match y with
                     | T.Rocq_tEvar (m, ys) ->
                       (&&) (reflect_nat n m)
                         (forallb2 (template_syntax_equal remaining) xs ys)
                     | _ -> false)
                  | T.Rocq_tSort s ->
                    (match y with
                     | T.Rocq_tSort s' ->
                       Sort.reflect_eq_sort Universe.reflect_eq s s'
                     | _ -> false)
                  | T.Rocq_tCast (t0, k, a) ->
                    (match y with
                     | T.Rocq_tCast (t', k', a') ->
                       (&&)
                         ((&&) (reflect_cast_kind k k')
                           (template_syntax_equal remaining t0 t'))
                         (template_syntax_equal remaining a a')
                     | _ -> false)
                  | T.Rocq_tProd (na, a, b) ->
                    (match y with
                     | T.Rocq_tProd (na', a', b') ->
                       (&&)
                         ((&&)
                           (reflect_relevance na.binder_relevance
                             na'.binder_relevance)
                           (template_syntax_equal remaining a a'))
                         (template_syntax_equal remaining b b')
                     | _ -> false)
                  | T.Rocq_tLambda (na, a, b) ->
                    (match y with
                     | T.Rocq_tLambda (na', a', b') ->
                       (&&)
                         ((&&)
                           (reflect_relevance na.binder_relevance
                             na'.binder_relevance)
                           (template_syntax_equal remaining a a'))
                         (template_syntax_equal remaining b b')
                     | _ -> false)
                  | T.Rocq_tLetIn (na, b, a, t0) ->
                    (match y with
                     | T.Rocq_tLetIn (na', b', a', t') ->
                       (&&)
                         ((&&)
                           ((&&)
                             (reflect_relevance na.binder_relevance
                               na'.binder_relevance)
                             (template_syntax_equal remaining b b'))
                           (template_syntax_equal remaining a a'))
                         (template_syntax_equal remaining t0 t')
                     | _ -> false)
                  | T.Rocq_tApp (f, args) ->
                    (match y with
                     | T.Rocq_tApp (f', args') ->
                       (&&) (template_syntax_equal remaining f f')
                         (forallb2 (template_syntax_equal remaining) args
                           args')
                     | _ -> false)
                  | T.Rocq_tConst (c, u) ->
                    (match y with
                     | T.Rocq_tConst (c', u') ->
                       (&&) (Kername.reflect_kername c c')
                         (reflect_list Universe.reflect_eq u u')
                     | _ -> false)
                  | T.Rocq_tInd (i, u) ->
                    (match y with
                     | T.Rocq_tInd (i', u') ->
                       (&&) (reflect_eq_inductive i i')
                         (reflect_list Universe.reflect_eq u u')
                     | _ -> false)
                  | T.Rocq_tConstruct (i, k, u) ->
                    (match y with
                     | T.Rocq_tConstruct (i', k', u') ->
                       (&&)
                         ((&&) (reflect_eq_inductive i i') (reflect_nat k k'))
                         (reflect_list Universe.reflect_eq u u')
                     | _ -> false)
                  | T.Rocq_tCase (ci, p, c, brs) ->
                    (match y with
                     | T.Rocq_tCase (ci', p', c', brs') ->
                       (&&)
                         ((&&)
                           ((&&)
                             ((&&)
                               ((&&)
                                 ((&&) (reflect_case_info ci ci')
                                   (forallb2
                                     (template_syntax_equal remaining)
                                     (T.pparams p) (T.pparams p')))
                                 (reflect_list Universe.reflect_eq
                                   (T.puinst p) (T.puinst p')))
                               (forallb2 (fun a b ->
                                 reflect_relevance a.binder_relevance
                                   b.binder_relevance)
                                 (T.pcontext p) (T.pcontext p')))
                             (template_syntax_equal remaining (T.preturn p)
                               (T.preturn p')))
                           (template_syntax_equal remaining c c'))
                         (forallb2 (fun b b' ->
                           (&&)
                             (forallb2 (fun a b0 ->
                               reflect_relevance a.binder_relevance
                                 b0.binder_relevance)
                               (T.bcontext b) (T.bcontext b'))
                             (template_syntax_equal remaining (T.bbody b)
                               (T.bbody b')))
                           brs brs')
                     | _ -> false)
                  | T.Rocq_tProj (pr, c) ->
                    (match y with
                     | T.Rocq_tProj (pr', c') ->
                       (&&) (reflect_eq_projection pr pr')
                         (template_syntax_equal remaining c c')
                     | _ -> false)
                  | T.Rocq_tFix (ds, n) ->
                    (match y with
                     | T.Rocq_tFix (ds', n') ->
                       (&&) (reflect_nat n n')
                         (forallb2 (fun d d' ->
                           (&&)
                             ((&&)
                               ((&&)
                                 (template_syntax_equal remaining
                                   (B.dtype (Obj.magic d))
                                   (B.dtype (Obj.magic d')))
                                 (template_syntax_equal remaining
                                   (B.dbody (Obj.magic d))
                                   (B.dbody (Obj.magic d'))))
                               (reflect_nat (B.rarg (Obj.magic d))
                                 (B.rarg (Obj.magic d'))))
                             (reflect_relevance
                               (B.dname (Obj.magic d)).binder_relevance
                               (B.dname (Obj.magic d')).binder_relevance))
                           ds ds')
                     | _ -> false)
                  | T.Rocq_tCoFix (ds, n) ->
                    (match y with
                     | T.Rocq_tCoFix (ds', n') ->
                       (&&) (reflect_nat n n')
                         (forallb2 (fun d d' ->
                           (&&)
                             ((&&)
                               ((&&)
                                 (template_syntax_equal remaining
                                   (B.dtype (Obj.magic d))
                                   (B.dtype (Obj.magic d')))
                                 (template_syntax_equal remaining
                                   (B.dbody (Obj.magic d))
                                   (B.dbody (Obj.magic d'))))
                               (reflect_nat (B.rarg (Obj.magic d))
                                 (B.rarg (Obj.magic d'))))
                             (reflect_relevance
                               (B.dname (Obj.magic d)).binder_relevance
                               (B.dname (Obj.magic d')).binder_relevance))
                           ds ds')
                     | _ -> false)
                  | T.Rocq_tInt i ->
                    (match y with
                     | T.Rocq_tInt i' -> reflect_prim_int i i'
                     | _ -> false)
                  | T.Rocq_tFloat f ->
                    (match y with
                     | T.Rocq_tFloat f' -> reflect_prim_float f f'
                     | _ -> false)
                  | T.Rocq_tString s ->
                    (match y with
                     | T.Rocq_tString s' -> reflect_eq_pstring s s'
                     | _ -> false)
                  | T.Rocq_tArray (u, xs, d, a) ->
                    (match y with
                     | T.Rocq_tArray (u', xs', d', a') ->
                       (&&)
                         ((&&)
                           ((&&) (Universe.reflect_eq u u')
                             (forallb2 (template_syntax_equal remaining) xs
                               xs'))
                           (template_syntax_equal remaining d d'))
                         (template_syntax_equal remaining a a')
                     | _ -> false))))
            fuel)
 end

(** val template_projection_type :
    Instance.t -> E.projection_body -> T.term -> T.term list -> T.term **)

let template_projection_type inst pd c params =
  T.subst (c :: (rev params)) 0
    (subst_instance T.subst_instance_constr inst (Obj.magic E.proj_type pd))

(** val template_compare_with :
    int -> (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option)
    -> E.context -> T.term -> Universe.t Sort.t_ -> T.term -> T.term -> bool
    option **)

let template_compare_with fuel later _UU0393_ a s t0 u =
  if TemplateSyntacticComparison.template_syntax_equal fuel t0 u
  then Some true
  else if Sort.is_sprop s then Some true else later _UU0393_ a s t0 u

(** val template_relevance_sort : relevance -> Sort.t **)

let template_relevance_sort = function
| Relevant -> Sort.type0
| Irrelevant -> Sort.Rocq_sSProp

(** val template_compare_types :
    (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option) ->
    E.context -> T.term -> T.term -> bool option **)

let template_compare_types compare _UU0393_ a b =
  compare _UU0393_ (T.Rocq_tSort Sort.type0) (Sort.super Sort.type0) a b

(** val template_compare_recursive_block :
    (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option) ->
    E.context_decl list -> T.term B.mfixpoint -> T.term B.mfixpoint -> bool
    option **)

let template_compare_recursive_block compare _UU0393_ ds es =
  let body_UU0393_ = app (template_fix_context ds) _UU0393_ in
  template_compare_block (template_compare_types compare _UU0393_) (fun d ->
    compare body_UU0393_ (T.lift (length ds) 0 (B.dtype d))
      (template_relevance_sort (B.dname d).binder_relevance))
    ds es

(** val template_inductive_telescope :
    Instance.t -> E.mutual_inductive_body -> E.one_inductive_body -> E.context **)

let template_inductive_telescope inst md id =
  rev
    (Obj.magic B.map_context (subst_instance T.subst_instance_constr inst)
      (app (Obj.magic E.ind_indices id) (Obj.magic E.ind_params md)))

(** val template_compare_telescope :
    (T.term -> Sort.t -> T.term -> T.term -> bool option) -> T.term list ->
    E.context -> T.term list -> T.term list -> bool option **)

let rec template_compare_telescope compare values tel xs ys =
  match tel with
  | [] ->
    (match xs with
     | [] -> (match ys with
              | [] -> Some true
              | _ :: _ -> Some false)
     | _ :: _ -> Some false)
  | d :: tel0 ->
    (match B.decl_body (Obj.magic d) with
     | Some body ->
       template_compare_telescope compare ((T.subst values 0 body) :: values)
         tel0 xs ys
     | None ->
       (match xs with
        | [] -> Some false
        | x :: xs0 ->
          (match ys with
           | [] -> Some false
           | y :: ys0 ->
             template_and
               (compare (T.subst values 0 (B.decl_type (Obj.magic d)))
                 (template_relevance_sort
                   (B.decl_name (Obj.magic d)).binder_relevance)
                 x y)
               (fun _ ->
               template_compare_telescope compare (x :: values) tel0 xs0 ys0))))

(** val template_constructor_telescope :
    inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body
    -> E.context **)

let template_constructor_telescope ind inst md cd =
  rev
    (app
      (template_subst_context (template_inductive_subst ind inst md)
        (length (E.ind_params md))
        (Obj.magic B.map_context
          (subst_instance T.subst_instance_constr inst) (E.cstr_args cd)))
      (Obj.magic B.map_context (subst_instance T.subst_instance_constr inst)
        (E.ind_params md)))

(** val template_record_projections :
    inductive -> int -> E.projection_body list -> T.term -> T.term list **)

let template_record_projections ind npars projs x =
  mapi (fun k _ -> T.Rocq_tProj ({ proj_ind = ind; proj_npars = npars;
    proj_arg = k }, x)) projs

(** val template_compare_typed :
    int -> (E.context -> T.term -> T.term option) -> (E.context -> T.term ->
    Sort.t option) -> (E.context -> T.term -> Sort.t -> T.term -> T.term ->
    bool option) -> E.context -> T.term -> T.term -> bool option **)

let template_compare_typed fuel infer sort_of compare _UU0393_ t0 u =
  if TemplateSyntacticComparison.template_syntax_equal fuel t0 u
  then Some true
  else (match infer _UU0393_ t0 with
        | Some a ->
          (match sort_of _UU0393_ a with
           | Some s ->
             (match infer _UU0393_ u with
              | Some b ->
                template_and
                  (compare _UU0393_ (T.Rocq_tSort s) (Sort.super s) a b)
                  (fun _ -> compare _UU0393_ a s t0 u)
              | None -> None)
           | None -> None)
        | None -> None)

(** val template_compare_step :
    E.global_declarations -> template_universe_comparison -> (E.context ->
    T.term -> T.term option) -> (E.context -> T.term -> Sort.t -> T.term ->
    T.term -> bool option) -> (E.context -> T.term -> T.term -> bool option)
    -> E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option **)

let template_compare_step _UU03a3_ universes0 head compare neutral _UU0393_ a s t0 u =
  match head _UU0393_ a with
  | Some a' ->
    (match a' with
     | T.Rocq_tProd (na, dom, cod) ->
       let _UU0393_' = (E.vass na (Obj.magic dom)) :: _UU0393_ in
       compare _UU0393_' cod s
         (T.mkApps (T.lift (Stdlib.Int.succ 0) 0 t0) ((T.Rocq_tRel 0) :: []))
         (T.mkApps (T.lift (Stdlib.Int.succ 0) 0 u) ((T.Rocq_tRel 0) :: []))
     | _ ->
       (match head _UU0393_ t0 with
        | Some t' ->
          (match head _UU0393_ u with
           | Some u' ->
             let (head0, args) = decompose_app (Obj.magic a') in
             let compare_heads = fun _ ->
               match t' with
               | T.Rocq_tSort x ->
                 (match u' with
                  | T.Rocq_tSort y -> universes0.template_sort_compare x y
                  | _ -> neutral _UU0393_ t' u')
               | T.Rocq_tProd (na, dom, cod) ->
                 (match u' with
                  | T.Rocq_tProd (na', dom', cod') ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and
                           (template_compare_types compare _UU0393_ dom dom')
                           (fun _ ->
                           template_compare_types compare
                             ((E.vass na (Obj.magic dom)) :: _UU0393_) cod
                             cod')
                    else Some false
                  | _ -> neutral _UU0393_ t' u')
               | _ -> neutral _UU0393_ t' u'
             in
             (match head0 with
              | Rocq_tRel _ -> compare_heads ()
              | Rocq_tSort _ -> compare_heads ()
              | Rocq_tApp (_, _) -> compare_heads ()
              | Rocq_tConst (_, _) -> compare_heads ()
              | Rocq_tInd (ind, inst) ->
                (match template_inductive _UU03a3_ ind with
                 | Some p ->
                   let (md, id) = p in
                   if template_eta_record id
                   then (match nth_error (E.ind_ctors id) 0 with
                         | Some cd ->
                           let projections =
                             template_record_projections ind (E.ind_npars md)
                               (E.ind_projs id)
                           in
                           template_compare_telescope (compare _UU0393_) []
                             (template_constructor_telescope ind inst md cd)
                             (app (Obj.magic args) (projections t'))
                             (app (Obj.magic args) (projections u'))
                         | None -> None)
                   else compare_heads ()
                 | None -> None)
              | Rocq_tCase (_, _, _, _) -> compare_heads ()
              | Rocq_tProj (_, _) -> compare_heads ()
              | Rocq_tFix (_, _) -> compare_heads ()
              | _ -> None)
           | None -> None)
        | None -> None))
  | None -> None

(** val template_apply_type :
    (E.context -> T.term -> T.term option) -> E.context -> T.term -> T.term
    list -> T.term option **)

let rec template_apply_type head _UU0393_ a = function
| [] -> Some a
| a0 :: args0 ->
  (match head _UU0393_ a with
   | Some a' ->
     (match a' with
      | T.Rocq_tProd (_, _, b) ->
        template_apply_type head _UU0393_ (T.subst (a0 :: []) 0 b) args0
      | _ -> None)
   | None -> None)

(** val template_infer_step :
    E.global_declarations -> (E.context -> T.term -> T.term option) ->
    (E.context -> T.term -> Sort.t option) -> (E.context -> T.term -> T.term
    option) -> E.context -> T.term -> T.term option **)

let template_infer_step _UU03a3_ head sort_of infer _UU0393_ = function
| T.Rocq_tRel k ->
  option_map (fun d ->
    T.lift (Stdlib.Int.succ k) 0 (B.decl_type (Obj.magic d)))
    (nth_error _UU0393_ k)
| T.Rocq_tSort s -> Some (T.Rocq_tSort (Sort.super s))
| T.Rocq_tCast (_, _, a) -> Some a
| T.Rocq_tProd (na, a, b) ->
  (match sort_of _UU0393_ a with
   | Some sa ->
     (match sort_of ((E.vass na (Obj.magic a)) :: _UU0393_) b with
      | Some sb -> Some (T.Rocq_tSort (Sort.sort_of_product sa sb))
      | None -> None)
   | None -> None)
| T.Rocq_tLambda (na, a, body) ->
  option_map (fun x -> T.Rocq_tProd (na, a, x))
    (infer ((E.vass na (Obj.magic a)) :: _UU0393_) body)
| T.Rocq_tLetIn (na, b, a, body) ->
  option_map (T.subst (b :: []) 0)
    (infer ((E.vdef na (Obj.magic b) (Obj.magic a)) :: _UU0393_) body)
| T.Rocq_tApp (f, args) ->
  (match infer _UU0393_ f with
   | Some a -> template_apply_type head _UU0393_ a args
   | None -> None)
| T.Rocq_tConst (kn, inst) ->
  (match template_lookup _UU03a3_ kn with
   | Some d ->
     (match d with
      | E.ConstantDecl cb ->
        Some
          (subst_instance T.subst_instance_constr inst
            (Obj.magic E.cst_type cb))
      | E.InductiveDecl _ -> None)
   | None -> None)
| T.Rocq_tInd (ind, inst) ->
  (match template_inductive _UU03a3_ ind with
   | Some p ->
     let (_, id) = p in
     Some
     (subst_instance T.subst_instance_constr inst (Obj.magic E.ind_type id))
   | None -> None)
| T.Rocq_tConstruct (ind, k, inst) ->
  (match template_constructor _UU03a3_ ind k with
   | Some p ->
     let (md, cd) = p in Some (template_constructor_type ind inst md cd)
   | None -> None)
| T.Rocq_tCase (ci, p, c, _) ->
  (match T.pinvert p with
   | Some indices ->
     (match template_inductive _UU03a3_ ci.ci_ind with
      | Some p0 ->
        let (md, id) = p0 in template_motive_application ci md id p indices c
      | None -> None)
   | None ->
     let shown =
       match head _UU0393_ c with
       | Some c' ->
         let (h, args) = decompose_app (Obj.magic c') in
         (match h with
          | Rocq_tRel _ -> None
          | Rocq_tVar _ -> None
          | Rocq_tEvar (_, _) -> None
          | Rocq_tSort _ -> None
          | Rocq_tCast (_, _, _) -> None
          | Rocq_tProd (_, _, _) -> None
          | Rocq_tLambda (_, _, _) -> None
          | Rocq_tLetIn (_, _, _, _) -> None
          | Rocq_tApp (_, _) -> None
          | Rocq_tConst (_, _) -> None
          | Rocq_tInd (_, _) -> None
          | Rocq_tConstruct (ind, k, inst) ->
            if reflect_eq_inductive ind ci.ci_ind
            then (match template_inductive _UU03a3_ ind with
                  | Some p0 ->
                    let (md, id) = p0 in
                    (match nth_error (E.ind_ctors id) k with
                     | Some cd ->
                       template_constructor_indices ind inst md cd
                         (firstn ci.ci_npar (Obj.magic args))
                         (skipn ci.ci_npar (Obj.magic args))
                     | None -> None)
                  | None -> None)
            else None
          | _ -> None)
       | None -> None
     in
     (match shown with
      | Some indices ->
        (match template_inductive _UU03a3_ ci.ci_ind with
         | Some p0 ->
           let (md, id) = p0 in
           template_motive_application ci md id p indices c
         | None -> None)
      | None ->
        (match infer _UU0393_ c with
         | Some c0 ->
           (match head _UU0393_ c0 with
            | Some c' ->
              let (head0, args) = decompose_app (Obj.magic c') in
              (match head0 with
               | Rocq_tInd (ind, _) ->
                 if reflect_eq_inductive ind ci.ci_ind
                 then (match template_inductive _UU03a3_ ind with
                       | Some p0 ->
                         let (md, id) = p0 in
                         template_motive_application ci md id p
                           (skipn ci.ci_npar (Obj.magic args)) c
                       | None -> None)
                 else None
               | _ -> None)
            | None -> None)
         | None -> None)))
| T.Rocq_tProj (pr, c) ->
  (match infer _UU0393_ c with
   | Some c0 ->
     (match head _UU0393_ c0 with
      | Some c' ->
        let (head0, args) = decompose_app (Obj.magic c') in
        (match head0 with
         | Rocq_tInd (ind, inst) ->
           if reflect_eq_inductive ind pr.proj_ind
           then (match template_inductive _UU03a3_ ind with
                 | Some p ->
                   let (_, id) = p in
                   (match nth_error (E.ind_projs id) pr.proj_arg with
                    | Some pd ->
                      Some
                        (template_projection_type inst pd c
                          (firstn pr.proj_npars (Obj.magic args)))
                    | None -> None)
                 | None -> None)
           else None
         | _ -> None)
      | None -> None)
   | None -> None)
| T.Rocq_tFix (ds, idx) -> option_map (Obj.magic B.dtype) (nth_error ds idx)
| T.Rocq_tCoFix (ds, idx) -> option_map (Obj.magic B.dtype) (nth_error ds idx)
| _ -> None

(** val template_field_is_proof : E.context_decl -> bool **)

let template_field_is_proof d =
  match B.decl_body (Obj.magic d) with
  | Some _ -> true
  | None ->
    (match (B.decl_name (Obj.magic d)).binder_relevance with
     | Relevant -> false
     | Irrelevant -> true)

(** val template_constructor_fields_are_proofs :
    E.constructor_body -> bool **)

let template_constructor_fields_are_proofs cd =
  forallb template_field_is_proof (E.cstr_args cd)

(** val template_case_step :
    E.global_declarations -> template_universe_comparison -> (E.context ->
    T.term -> T.term option) -> (E.context -> T.term -> Sort.t option) ->
    (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option) ->
    E.context -> case_info -> T.term T.predicate -> T.term -> T.term T.branch
    list -> T.term option **)

let template_case_step _UU03a3_ universes0 reduce _ compare _UU0393_ ci p c brs =
  let t0 = T.Rocq_tCase (ci, p, c, brs) in
  (match template_inductive _UU03a3_ ci.ci_ind with
   | Some p0 ->
     let (md, id) = p0 in
     (match E.ind_relevance id with
      | Relevant ->
        (match reduce _UU0393_ c with
         | Some c' ->
           let (head, args) = decompose_app (Obj.magic c') in
           (match head with
            | Rocq_tConstruct (ind, k, inst) ->
              if reflect_eq_inductive ind ci.ci_ind
              then (match universes0.template_instance_compare inst
                            (T.puinst p) with
                    | Some same ->
                      if same
                      then (match nth_error brs k with
                            | Some br ->
                              (match nth_error (E.ind_ctors id) k with
                               | Some cd ->
                                 (match template_fields_context ci.ci_ind
                                          (T.puinst p) md cd (T.pparams p)
                                          (T.bcontext br) with
                                  | Some fields ->
                                    (match template_context_values fields
                                             (skipn ci.ci_npar
                                               (Obj.magic args)) with
                                     | Some values ->
                                       reduce _UU0393_
                                         (T.subst values 0 (T.bbody br))
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                      else None
                    | None -> None)
              else None
            | Rocq_tCoFix (_, _) -> None
            | _ -> Some (T.Rocq_tCase (ci, p, c', brs)))
         | None -> None)
      | Irrelevant ->
        (match E.ind_ctors id with
         | [] -> Some t0
         | cd :: l ->
           (match l with
            | [] ->
              (match brs with
               | [] -> Some t0
               | br :: l0 ->
                 (match l0 with
                  | [] ->
                    (match E.ind_kelim id with
                     | IntoAny ->
                       (match T.pinvert p with
                        | Some indices ->
                          (match template_motive_application ci md id p
                                   indices c with
                           | Some result ->
                             (match template_branch_application ci md id p cd
                                      0 (T.bcontext br) with
                              | Some p1 ->
                                let (fields, branchType) = p1 in
                                let branch_UU0393_ = app fields _UU0393_ in
                                let result0 = T.lift (length fields) 0 result
                                in
                                (match template_compare_types compare
                                         branch_UU0393_ result0 branchType with
                                 | Some guard ->
                                   if (&&)
                                        (template_constructor_fields_are_proofs
                                          cd)
                                        guard
                                   then let projections =
                                          template_make_projections ci p c
                                            (map (Obj.magic B.decl_name)
                                              (E.cstr_args cd))
                                            (length fields) (Obj.magic fields)
                                        in
                                        (match template_context_values fields
                                                 (rev projections) with
                                         | Some values ->
                                           let reduct =
                                             T.subst values 0 (T.bbody br)
                                           in
                                           if eqb_template_term
                                                (Obj.magic reduct)
                                                (Obj.magic t0)
                                           then Some t0
                                           else reduce _UU0393_ reduct
                                         | None -> None)
                                   else Some t0
                                 | None -> None)
                              | None -> None)
                           | None -> None)
                        | None -> None)
                     | _ -> Some t0)
                  | _ :: _ -> Some t0))
            | _ :: _ -> Some t0)))
   | None -> None)

(** val template_whnf :
    E.global_declarations -> template_universe_comparison -> int -> E.context
    -> T.term -> T.term option **)

let template_whnf _UU03a3_ universes0 =
  let rec template_whnf0 fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      let compare = template_compare_with n (template_compare_worker0 n) in
      (match t0 with
       | T.Rocq_tRel k ->
         (match nth_error _UU0393_ k with
          | Some d ->
            (match B.decl_body (Obj.magic d) with
             | Some body ->
               template_whnf0 n _UU0393_ (T.lift (Stdlib.Int.succ k) 0 body)
             | None -> Some t0)
          | None -> None)
       | T.Rocq_tCast (t1, _, _) -> template_whnf0 n _UU0393_ t1
       | T.Rocq_tLetIn (_, b, _, body) ->
         template_whnf0 n _UU0393_ (T.subst (b :: []) 0 body)
       | T.Rocq_tApp (f, args) ->
         (match template_whnf0 n _UU0393_ f with
          | Some f' ->
            let (f'0, prefix) = decompose_app (Obj.magic f') in
            let args0 = app (Obj.magic prefix) args in
            (match f'0 with
             | Rocq_tLambda (_, _, body) ->
               (match args0 with
                | [] -> Some (T.mkApps (Obj.magic f'0) args0)
                | a :: rest ->
                  template_whnf0 n _UU0393_
                    (T.mkApps (T.subst (a :: []) 0 (Obj.magic body)) rest))
             | Rocq_tFix (ds, idx) ->
               (match template_unfold false (Obj.magic ds) idx with
                | Some p ->
                  let (rarg0, body) = p in
                  (match nth_error args0 rarg0 with
                   | Some arg ->
                     (match template_fix_relevance (Obj.magic ds) idx with
                      | Some relevance0 ->
                        (match relevance0 with
                         | Relevant ->
                           (match template_whnf0 n _UU0393_ arg with
                            | Some arg' ->
                              let (head, _) = decompose_app (Obj.magic arg')
                              in
                              let args' =
                                app (firstn rarg0 args0)
                                  (arg' :: (skipn (Stdlib.Int.succ rarg0)
                                             args0))
                              in
                              (match head with
                               | Rocq_tConstruct (_, _, _) ->
                                 template_whnf0 n _UU0393_
                                   (T.mkApps body args')
                               | _ -> Some (T.mkApps (Obj.magic f'0) args'))
                            | None -> None)
                         | Irrelevant -> Some (T.mkApps (Obj.magic f'0) args0))
                      | None -> None)
                   | None -> Some (T.mkApps (Obj.magic f'0) args0))
                | None -> None)
             | _ -> Some (T.mkApps (Obj.magic f'0) args0))
          | None -> None)
       | T.Rocq_tConst (kn, inst) ->
         (match template_lookup _UU03a3_ kn with
          | Some d ->
            (match d with
             | E.ConstantDecl cb ->
               (match E.cst_body cb with
                | Some body ->
                  Obj.magic template_whnf0 n _UU0393_
                    (subst_instance (Obj.magic T.subst_instance_constr) inst
                      body)
                | None -> Some t0)
             | E.InductiveDecl _ -> None)
          | None -> None)
       | T.Rocq_tCase (ci, p, c, brs) ->
         template_case_step _UU03a3_ universes0 (template_whnf0 n)
           (template_sort n) compare _UU0393_ ci p c brs
       | T.Rocq_tProj (pr, c) ->
         (match template_whnf0 n _UU0393_ c with
          | Some c' ->
            let (head, args) = decompose_app (Obj.magic c') in
            (match head with
             | Rocq_tConstruct (ind, _, _) ->
               if reflect_eq_inductive ind pr.proj_ind
               then (match nth_error args ((+) pr.proj_npars pr.proj_arg) with
                     | Some field -> Obj.magic template_whnf0 n _UU0393_ field
                     | None -> None)
               else None
             | Rocq_tCoFix (ds, idx) ->
               (match template_unfold true (Obj.magic ds) idx with
                | Some p ->
                  let (_, body) = p in
                  template_whnf0 n _UU0393_ (T.Rocq_tProj (pr,
                    (T.mkApps body (Obj.magic args))))
                | None -> None)
             | _ -> Some (T.Rocq_tProj (pr, c')))
          | None -> None)
       | _ -> Some t0))
      fuel
  and template_infer fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_infer_step _UU03a3_ (template_whnf0 n) (template_sort n)
        (template_infer n) _UU0393_ t0)
      fuel
  and template_sort fuel _UU0393_ a =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match template_infer n _UU0393_ a with
      | Some sortType ->
        (match template_whnf0 n _UU0393_ sortType with
         | Some sortHead ->
           (match sortHead with
            | T.Rocq_tSort s -> Some s
            | _ -> None)
         | None -> None)
      | None -> None)
      fuel
  and template_compare_worker0 fuel _UU0393_ a s t0 u =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_compare_step _UU03a3_ universes0 (template_whnf0 n)
        (template_compare_with n (template_compare_worker0 n))
        (template_compare_neutral n) _UU0393_ a s t0 u)
      fuel
  and template_compare_neutral fuel _UU0393_ t0 u =
    if TemplateSyntacticComparison.template_syntax_equal fuel t0 u
    then Some true
    else ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ -> None)
            (fun n ->
            let compare = template_compare_with n (template_compare_worker0 n)
            in
            let compare_typed =
              template_compare_typed n (template_infer n) (template_sort n)
                compare
            in
            (match t0 with
             | T.Rocq_tRel k ->
               (match u with
                | T.Rocq_tRel l ->
                  Some ((fun (n : int) (m : int) -> n = m) k l)
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tSort _ ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tProd (_, _, _) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tApp (f, xs) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tApp (g, ys) ->
                  template_and (template_compare_neutral n _UU0393_ f g)
                    (fun _ ->
                    match template_infer n _UU0393_ f with
                    | Some ftype ->
                      let rec arguments ftype0 xs0 ys0 =
                        match xs0 with
                        | [] ->
                          (match ys0 with
                           | [] -> Some true
                           | _ :: _ -> Some false)
                        | x :: xs1 ->
                          (match ys0 with
                           | [] -> Some false
                           | y :: ys1 ->
                             (match template_whnf0 n _UU0393_ ftype0 with
                              | Some ty ->
                                (match ty with
                                 | T.Rocq_tProd (na, dom, cod) ->
                                   template_and
                                     (compare _UU0393_ dom
                                       (template_relevance_sort
                                         na.binder_relevance)
                                       x y)
                                     (fun _ ->
                                     arguments (T.subst (x :: []) 0 cod) xs1
                                       ys1)
                                 | _ -> None)
                              | None -> None))
                      in arguments ftype xs ys
                    | None -> None)
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tConst (c, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tConst (c', inst') ->
                  if Kername.reflect_kername c c'
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tInd (i, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInd (j, inst') ->
                  if reflect_eq_inductive i j
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tConstruct (i, k, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tConstruct (j, l, inst') ->
                  if (&&) (reflect_eq_inductive i j)
                       ((fun (n : int) (m : int) -> n = m) k l)
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tCase (ci, p, c, brs) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tCase (ci', p', c', brs') ->
                  if reflect_case_info ci ci'
                  then (match template_inductive _UU03a3_ ci.ci_ind with
                        | Some p0 ->
                          let (md, id) = p0 in
                          (match T.pinvert p with
                           | Some indices ->
                             (match T.pinvert p' with
                              | Some indices' ->
                                template_and
                                  (universes0.template_instance_compare
                                    (T.puinst p) (T.puinst p'))
                                  (fun _ ->
                                  template_and
                                    (template_compare_telescope
                                      (compare _UU0393_) []
                                      (template_inductive_telescope
                                        (T.puinst p) md id)
                                      (app (T.pparams p) indices)
                                      (app (T.pparams p') indices'))
                                    (fun _ ->
                                    template_and
                                      (compare _UU0393_
                                        (T.mkApps (T.Rocq_tInd (ci.ci_ind,
                                          (T.puinst p)))
                                          (app (T.pparams p) indices))
                                        (subst_instance subst_instance_sort
                                          (T.puinst p) (E.ind_sort id))
                                        c c')
                                      (fun _ ->
                                      match template_predicate_context ci md
                                              id p with
                                      | Some predctx ->
                                        template_and
                                          (template_compare_types compare
                                            (app predctx _UU0393_)
                                            (T.preturn p) (T.preturn p'))
                                          (fun _ ->
                                          let rec branches k xs ys =
                                            match xs with
                                            | [] ->
                                              (match ys with
                                               | [] -> Some true
                                               | _ :: _ -> Some false)
                                            | x :: xs0 ->
                                              (match ys with
                                               | [] -> Some false
                                               | y :: ys0 ->
                                                 (match nth_error
                                                          (E.ind_ctors id) k with
                                                  | Some cd ->
                                                    (match template_branch_application
                                                             ci md id p cd k
                                                             (T.bcontext x) with
                                                     | Some p1 ->
                                                       let (fields, result) =
                                                         p1
                                                       in
                                                       (match template_context_names
                                                                (T.bcontext y)
                                                                fields with
                                                        | Some _ ->
                                                          template_and
                                                            (compare
                                                              (app fields
                                                                _UU0393_)
                                                              result
                                                              (template_relevance_sort
                                                                ci.ci_relevance)
                                                              (T.bbody x)
                                                              (T.bbody y))
                                                            (fun _ ->
                                                            branches
                                                              (Stdlib.Int.succ
                                                              k) xs0 ys0)
                                                        | None -> None)
                                                     | None -> None)
                                                  | None -> None))
                                          in branches 0 brs brs')
                                      | None -> None)))
                              | None ->
                                template_and
                                  (universes0.template_instance_compare
                                    (T.puinst p) (T.puinst p'))
                                  (fun _ ->
                                  template_and
                                    (template_compare_list
                                      (compare_typed _UU0393_) (T.pparams p)
                                      (T.pparams p'))
                                    (fun _ ->
                                    template_and
                                      (compare_typed _UU0393_ c c') (fun _ ->
                                      match template_predicate_context ci md
                                              id p with
                                      | Some predctx ->
                                        template_and
                                          (compare_typed
                                            (app predctx _UU0393_)
                                            (T.preturn p) (T.preturn p'))
                                          (fun _ ->
                                          let rec branches k xs ys =
                                            match xs with
                                            | [] ->
                                              (match ys with
                                               | [] -> Some true
                                               | _ :: _ -> Some false)
                                            | x :: xs0 ->
                                              (match ys with
                                               | [] -> Some false
                                               | y :: ys0 ->
                                                 (match nth_error
                                                          (E.ind_ctors id) k with
                                                  | Some cd ->
                                                    (match template_branch_application
                                                             ci md id p cd k
                                                             (T.bcontext x) with
                                                     | Some p1 ->
                                                       let (fields, _) = p1 in
                                                       (match template_context_names
                                                                (T.bcontext y)
                                                                fields with
                                                        | Some _ ->
                                                          template_and
                                                            (compare_typed
                                                              (app fields
                                                                _UU0393_)
                                                              (T.bbody x)
                                                              (T.bbody y))
                                                            (fun _ ->
                                                            branches
                                                              (Stdlib.Int.succ
                                                              k) xs0 ys0)
                                                        | None -> None)
                                                     | None -> None)
                                                  | None -> None))
                                          in branches 0 brs brs')
                                      | None -> None))))
                           | None ->
                             template_and
                               (universes0.template_instance_compare
                                 (T.puinst p) (T.puinst p'))
                               (fun _ ->
                               template_and
                                 (template_compare_list
                                   (compare_typed _UU0393_) (T.pparams p)
                                   (T.pparams p'))
                                 (fun _ ->
                                 template_and (compare_typed _UU0393_ c c')
                                   (fun _ ->
                                   match template_predicate_context ci md id p with
                                   | Some predctx ->
                                     template_and
                                       (compare_typed (app predctx _UU0393_)
                                         (T.preturn p) (T.preturn p'))
                                       (fun _ ->
                                       let rec branches k xs ys =
                                         match xs with
                                         | [] ->
                                           (match ys with
                                            | [] -> Some true
                                            | _ :: _ -> Some false)
                                         | x :: xs0 ->
                                           (match ys with
                                            | [] -> Some false
                                            | y :: ys0 ->
                                              (match nth_error
                                                       (E.ind_ctors id) k with
                                               | Some cd ->
                                                 (match template_branch_application
                                                          ci md id p cd k
                                                          (T.bcontext x) with
                                                  | Some p1 ->
                                                    let (fields, _) = p1 in
                                                    (match template_context_names
                                                             (T.bcontext y)
                                                             fields with
                                                     | Some _ ->
                                                       template_and
                                                         (compare_typed
                                                           (app fields
                                                             _UU0393_)
                                                           (T.bbody x)
                                                           (T.bbody y))
                                                         (fun _ ->
                                                         branches
                                                           (Stdlib.Int.succ
                                                           k) xs0 ys0)
                                                     | None -> None)
                                                  | None -> None)
                                               | None -> None))
                                       in branches 0 brs brs')
                                   | None -> None))))
                        | None -> None)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tProj (pr, c) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tProj (pr', c') ->
                  if reflect_eq_projection pr pr'
                  then template_compare_neutral n _UU0393_ c c'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tFix (ds, k) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tFix (es, l) ->
                  if (fun (n : int) (m : int) -> n = m) k l
                  then template_compare_recursive_block compare _UU0393_
                         (Obj.magic ds) (Obj.magic es)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tCoFix (ds, k) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tCoFix (es, l) ->
                  if (fun (n : int) (m : int) -> n = m) k l
                  then template_compare_recursive_block compare _UU0393_
                         (Obj.magic ds) (Obj.magic es)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | _ -> None))
            fuel)
  in template_whnf0

(** val template_compare_worker :
    E.global_declarations -> template_universe_comparison -> int -> E.context
    -> T.term -> Sort.t -> T.term -> T.term -> bool option **)

let template_compare_worker _UU03a3_ universes0 =
  let rec template_whnf0 fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      let compare = template_compare_with n (template_compare_worker0 n) in
      (match t0 with
       | T.Rocq_tRel k ->
         (match nth_error _UU0393_ k with
          | Some d ->
            (match B.decl_body d with
             | Some body ->
               template_whnf0 n _UU0393_ (T.lift (Stdlib.Int.succ k) 0 body)
             | None -> Some t0)
          | None -> None)
       | T.Rocq_tCast (t1, _, _) -> template_whnf0 n _UU0393_ t1
       | T.Rocq_tLetIn (_, b, _, body) ->
         template_whnf0 n _UU0393_ (T.subst (b :: []) 0 body)
       | T.Rocq_tApp (f, args) ->
         (match template_whnf0 n _UU0393_ f with
          | Some f' ->
            let (f'0, prefix) = decompose_app (Obj.magic f') in
            let args0 = app (Obj.magic prefix) args in
            (match f'0 with
             | Rocq_tLambda (_, _, body) ->
               (match args0 with
                | [] -> Some (T.mkApps (Obj.magic f'0) args0)
                | a :: rest ->
                  template_whnf0 n _UU0393_
                    (T.mkApps (T.subst (a :: []) 0 (Obj.magic body)) rest))
             | Rocq_tFix (ds, idx) ->
               (match template_unfold false (Obj.magic ds) idx with
                | Some p ->
                  let (rarg0, body) = p in
                  (match nth_error args0 rarg0 with
                   | Some arg ->
                     (match template_fix_relevance (Obj.magic ds) idx with
                      | Some relevance0 ->
                        (match relevance0 with
                         | Relevant ->
                           (match template_whnf0 n _UU0393_ arg with
                            | Some arg' ->
                              let (head, _) = decompose_app (Obj.magic arg')
                              in
                              let args' =
                                app (firstn rarg0 args0)
                                  (arg' :: (skipn (Stdlib.Int.succ rarg0)
                                             args0))
                              in
                              (match head with
                               | Rocq_tConstruct (_, _, _) ->
                                 template_whnf0 n _UU0393_
                                   (T.mkApps body args')
                               | _ -> Some (T.mkApps (Obj.magic f'0) args'))
                            | None -> None)
                         | Irrelevant -> Some (T.mkApps (Obj.magic f'0) args0))
                      | None -> None)
                   | None -> Some (T.mkApps (Obj.magic f'0) args0))
                | None -> None)
             | _ -> Some (T.mkApps (Obj.magic f'0) args0))
          | None -> None)
       | T.Rocq_tConst (kn, inst) ->
         (match template_lookup _UU03a3_ kn with
          | Some d ->
            (match d with
             | E.ConstantDecl cb ->
               (match E.cst_body cb with
                | Some body ->
                  Obj.magic template_whnf0 n _UU0393_
                    (subst_instance (Obj.magic T.subst_instance_constr) inst
                      body)
                | None -> Some t0)
             | E.InductiveDecl _ -> None)
          | None -> None)
       | T.Rocq_tCase (ci, p, c, brs) ->
         template_case_step _UU03a3_ universes0 (Obj.magic template_whnf0 n)
           (template_sort n) compare (Obj.magic _UU0393_) ci p c brs
       | T.Rocq_tProj (pr, c) ->
         (match template_whnf0 n _UU0393_ c with
          | Some c' ->
            let (head, args) = decompose_app (Obj.magic c') in
            (match head with
             | Rocq_tConstruct (ind, _, _) ->
               if reflect_eq_inductive ind pr.proj_ind
               then (match nth_error args ((+) pr.proj_npars pr.proj_arg) with
                     | Some field -> Obj.magic template_whnf0 n _UU0393_ field
                     | None -> None)
               else None
             | Rocq_tCoFix (ds, idx) ->
               (match template_unfold true (Obj.magic ds) idx with
                | Some p ->
                  let (_, body) = p in
                  template_whnf0 n _UU0393_ (T.Rocq_tProj (pr,
                    (T.mkApps body (Obj.magic args))))
                | None -> None)
             | _ -> Some (T.Rocq_tProj (pr, c')))
          | None -> None)
       | _ -> Some t0))
      fuel
  and template_infer fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_infer_step _UU03a3_ (Obj.magic template_whnf0 n)
        (template_sort n) (template_infer n) _UU0393_ t0)
      fuel
  and template_sort fuel _UU0393_ a =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match template_infer n _UU0393_ a with
      | Some sortType ->
        (match Obj.magic template_whnf0 n _UU0393_ sortType with
         | Some sortHead ->
           (match sortHead with
            | T.Rocq_tSort s -> Some s
            | _ -> None)
         | None -> None)
      | None -> None)
      fuel
  and template_compare_worker0 fuel _UU0393_ a s t0 u =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_compare_step _UU03a3_ universes0 (Obj.magic template_whnf0 n)
        (template_compare_with n (template_compare_worker0 n))
        (template_compare_neutral n) _UU0393_ a s t0 u)
      fuel
  and template_compare_neutral fuel _UU0393_ t0 u =
    if TemplateSyntacticComparison.template_syntax_equal fuel t0 u
    then Some true
    else ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ -> None)
            (fun n ->
            let compare = template_compare_with n (template_compare_worker0 n)
            in
            let compare_typed =
              template_compare_typed n (template_infer n) (template_sort n)
                compare
            in
            (match t0 with
             | T.Rocq_tRel k ->
               (match u with
                | T.Rocq_tRel l ->
                  Some ((fun (n : int) (m : int) -> n = m) k l)
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tSort _ ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tProd (_, _, _) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tApp (f, xs) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tApp (g, ys) ->
                  template_and (template_compare_neutral n _UU0393_ f g)
                    (fun _ ->
                    match template_infer n _UU0393_ f with
                    | Some ftype ->
                      let rec arguments ftype0 xs0 ys0 =
                        match xs0 with
                        | [] ->
                          (match ys0 with
                           | [] -> Some true
                           | _ :: _ -> Some false)
                        | x :: xs1 ->
                          (match ys0 with
                           | [] -> Some false
                           | y :: ys1 ->
                             (match Obj.magic template_whnf0 n _UU0393_ ftype0 with
                              | Some ty ->
                                (match ty with
                                 | T.Rocq_tProd (na, dom, cod) ->
                                   template_and
                                     (compare _UU0393_ dom
                                       (template_relevance_sort
                                         na.binder_relevance)
                                       x y)
                                     (fun _ ->
                                     arguments (T.subst (x :: []) 0 cod) xs1
                                       ys1)
                                 | _ -> None)
                              | None -> None))
                      in arguments ftype xs ys
                    | None -> None)
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tConst (c, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tConst (c', inst') ->
                  if Kername.reflect_kername c c'
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tInd (i, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tInd (j, inst') ->
                  if reflect_eq_inductive i j
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tConstruct (i, k, inst) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tConstruct (j, l, inst') ->
                  if (&&) (reflect_eq_inductive i j)
                       ((fun (n : int) (m : int) -> n = m) k l)
                  then universes0.template_instance_compare inst inst'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tCase (ci, p, c, brs) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tCase (ci', p', c', brs') ->
                  if reflect_case_info ci ci'
                  then (match template_inductive _UU03a3_ ci.ci_ind with
                        | Some p0 ->
                          let (md, id) = p0 in
                          (match T.pinvert p with
                           | Some indices ->
                             (match T.pinvert p' with
                              | Some indices' ->
                                template_and
                                  (universes0.template_instance_compare
                                    (T.puinst p) (T.puinst p'))
                                  (fun _ ->
                                  template_and
                                    (template_compare_telescope
                                      (compare _UU0393_) []
                                      (template_inductive_telescope
                                        (T.puinst p) md id)
                                      (app (T.pparams p) indices)
                                      (app (T.pparams p') indices'))
                                    (fun _ ->
                                    template_and
                                      (compare _UU0393_
                                        (T.mkApps (T.Rocq_tInd (ci.ci_ind,
                                          (T.puinst p)))
                                          (app (T.pparams p) indices))
                                        (subst_instance subst_instance_sort
                                          (T.puinst p) (E.ind_sort id))
                                        c c')
                                      (fun _ ->
                                      match template_predicate_context ci md
                                              id p with
                                      | Some predctx ->
                                        template_and
                                          (template_compare_types compare
                                            (app predctx _UU0393_)
                                            (T.preturn p) (T.preturn p'))
                                          (fun _ ->
                                          let rec branches k xs ys =
                                            match xs with
                                            | [] ->
                                              (match ys with
                                               | [] -> Some true
                                               | _ :: _ -> Some false)
                                            | x :: xs0 ->
                                              (match ys with
                                               | [] -> Some false
                                               | y :: ys0 ->
                                                 (match nth_error
                                                          (E.ind_ctors id) k with
                                                  | Some cd ->
                                                    (match template_branch_application
                                                             ci md id p cd k
                                                             (T.bcontext x) with
                                                     | Some p1 ->
                                                       let (fields, result) =
                                                         p1
                                                       in
                                                       (match template_context_names
                                                                (T.bcontext y)
                                                                fields with
                                                        | Some _ ->
                                                          template_and
                                                            (compare
                                                              (app fields
                                                                _UU0393_)
                                                              result
                                                              (template_relevance_sort
                                                                ci.ci_relevance)
                                                              (T.bbody x)
                                                              (T.bbody y))
                                                            (fun _ ->
                                                            branches
                                                              (Stdlib.Int.succ
                                                              k) xs0 ys0)
                                                        | None -> None)
                                                     | None -> None)
                                                  | None -> None))
                                          in branches 0 brs brs')
                                      | None -> None)))
                              | None ->
                                template_and
                                  (universes0.template_instance_compare
                                    (T.puinst p) (T.puinst p'))
                                  (fun _ ->
                                  template_and
                                    (template_compare_list
                                      (compare_typed _UU0393_) (T.pparams p)
                                      (T.pparams p'))
                                    (fun _ ->
                                    template_and
                                      (compare_typed _UU0393_ c c') (fun _ ->
                                      match template_predicate_context ci md
                                              id p with
                                      | Some predctx ->
                                        template_and
                                          (compare_typed
                                            (app predctx _UU0393_)
                                            (T.preturn p) (T.preturn p'))
                                          (fun _ ->
                                          let rec branches k xs ys =
                                            match xs with
                                            | [] ->
                                              (match ys with
                                               | [] -> Some true
                                               | _ :: _ -> Some false)
                                            | x :: xs0 ->
                                              (match ys with
                                               | [] -> Some false
                                               | y :: ys0 ->
                                                 (match nth_error
                                                          (E.ind_ctors id) k with
                                                  | Some cd ->
                                                    (match template_branch_application
                                                             ci md id p cd k
                                                             (T.bcontext x) with
                                                     | Some p1 ->
                                                       let (fields, _) = p1 in
                                                       (match template_context_names
                                                                (T.bcontext y)
                                                                fields with
                                                        | Some _ ->
                                                          template_and
                                                            (compare_typed
                                                              (app fields
                                                                _UU0393_)
                                                              (T.bbody x)
                                                              (T.bbody y))
                                                            (fun _ ->
                                                            branches
                                                              (Stdlib.Int.succ
                                                              k) xs0 ys0)
                                                        | None -> None)
                                                     | None -> None)
                                                  | None -> None))
                                          in branches 0 brs brs')
                                      | None -> None))))
                           | None ->
                             template_and
                               (universes0.template_instance_compare
                                 (T.puinst p) (T.puinst p'))
                               (fun _ ->
                               template_and
                                 (template_compare_list
                                   (compare_typed _UU0393_) (T.pparams p)
                                   (T.pparams p'))
                                 (fun _ ->
                                 template_and (compare_typed _UU0393_ c c')
                                   (fun _ ->
                                   match template_predicate_context ci md id p with
                                   | Some predctx ->
                                     template_and
                                       (compare_typed (app predctx _UU0393_)
                                         (T.preturn p) (T.preturn p'))
                                       (fun _ ->
                                       let rec branches k xs ys =
                                         match xs with
                                         | [] ->
                                           (match ys with
                                            | [] -> Some true
                                            | _ :: _ -> Some false)
                                         | x :: xs0 ->
                                           (match ys with
                                            | [] -> Some false
                                            | y :: ys0 ->
                                              (match nth_error
                                                       (E.ind_ctors id) k with
                                               | Some cd ->
                                                 (match template_branch_application
                                                          ci md id p cd k
                                                          (T.bcontext x) with
                                                  | Some p1 ->
                                                    let (fields, _) = p1 in
                                                    (match template_context_names
                                                             (T.bcontext y)
                                                             fields with
                                                     | Some _ ->
                                                       template_and
                                                         (compare_typed
                                                           (app fields
                                                             _UU0393_)
                                                           (T.bbody x)
                                                           (T.bbody y))
                                                         (fun _ ->
                                                         branches
                                                           (Stdlib.Int.succ
                                                           k) xs0 ys0)
                                                     | None -> None)
                                                  | None -> None)
                                               | None -> None))
                                       in branches 0 brs brs')
                                   | None -> None))))
                        | None -> None)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tProj (pr, c) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tProj (pr', c') ->
                  if reflect_eq_projection pr pr'
                  then template_compare_neutral n _UU0393_ c c'
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tFix (ds, k) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tFix (es, l) ->
                  if (fun (n : int) (m : int) -> n = m) k l
                  then template_compare_recursive_block compare _UU0393_
                         (Obj.magic ds) (Obj.magic es)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | T.Rocq_tCoFix (ds, k) ->
               (match u with
                | T.Rocq_tVar _ -> None
                | T.Rocq_tEvar (_, _) -> None
                | T.Rocq_tCast (_, _, _) -> None
                | T.Rocq_tLambda (_, _, _) -> None
                | T.Rocq_tLetIn (_, _, _, _) -> None
                | T.Rocq_tCoFix (es, l) ->
                  if (fun (n : int) (m : int) -> n = m) k l
                  then template_compare_recursive_block compare _UU0393_
                         (Obj.magic ds) (Obj.magic es)
                  else Some false
                | T.Rocq_tInt _ -> None
                | T.Rocq_tFloat _ -> None
                | T.Rocq_tString _ -> None
                | T.Rocq_tArray (_, _, _, _) -> None
                | _ -> Some false)
             | _ -> None))
            fuel)
  in template_compare_worker0

(** val template_compare :
    E.global_declarations -> template_universe_comparison -> int -> E.context
    -> T.term -> Universe.t Sort.t_ -> T.term -> T.term -> bool option **)

let template_compare _UU03a3_ universes0 fuel _UU0393_ a s t0 u =
  template_compare_with fuel
    (template_compare_worker _UU03a3_ universes0 fuel) _UU0393_ a s t0 u
