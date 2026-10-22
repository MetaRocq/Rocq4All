open All_Forall
open BasicAst
open CRelationClasses
open Classes0
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open MROption
open MRProd
open MRReflect
open Primitive
open ReflectEq
open Signature
open Specif
open UnivConstraintType
open Universes0
open Config0

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module Lookup =
 functor (T:Environment.Term) ->
 functor (E:sig
  type judgment = (Sort.t, T.term) judgment_

  val vass : aname -> Sort.t -> T.term -> (Sort.t, T.term) context_decl

  val vdef :
    aname -> Sort.t -> T.term -> T.term -> (Sort.t, T.term) context_decl

  type context = (Sort.t, T.term) context_decl list

  type mark_context = relevance list

  val marks_of_context : context -> mark_context

  val lift_decl :
    int -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val lift_context : int -> int -> context -> context

  val subst_context : T.term list -> int -> context -> context

  val subst_decl :
    T.term list -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val subst_telescope : T.term list -> int -> context -> context

  val subst_instance_decl : (Sort.t, T.term) context_decl rocq_UnivSubst

  val subst_instance_context : context rocq_UnivSubst

  val set_binder_name :
    aname -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl

  val context_assumptions : context -> int

  val is_assumption_context : context -> bool

  val smash_context : context -> context -> context

  val extended_subst : context -> int -> T.term list

  val expand_lets_k : context -> int -> T.term -> T.term

  val expand_lets : context -> T.term -> T.term

  val expand_lets_k_ctx : context -> int -> context -> context

  val expand_lets_ctx : context -> context -> context

  val fix_context : (Sort.t, T.term) mfixpoint -> context

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : T.term list; cstr_type : T.term;
                            cstr_arity : int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> T.term list

  val cstr_type : constructor_body -> T.term

  val cstr_arity : constructor_body -> int

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : T.term; proj_sort : Sort.t }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> T.term

  val proj_sort : projection_body -> Sort.t

  val map_constructor_body :
    int -> (int -> T.term -> T.term) -> constructor_body -> constructor_body

  val map_projection_body :
    int -> (int -> T.term -> T.term) -> projection_body -> projection_body

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : T.term;
                              ind_type_sort : Sort.t;
                              ind_kelim : allowed_eliminations option;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> T.term

  val ind_type_sort : one_inductive_body -> Sort.t

  val ind_kelim : one_inductive_body -> allowed_eliminations option

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  val map_one_inductive_body :
    int -> (int -> T.term -> T.term) -> one_inductive_body ->
    one_inductive_body

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = { cst_type : T.term; cst_body : T.term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  val cst_type : constant_body -> T.term

  val cst_body : constant_body -> T.term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  val map_constant_body : (T.term -> T.term) -> constant_body -> constant_body

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  val global_decl_rect :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val global_decl_rec :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val rocq_NoConfusionPackage_global_decl :
    global_decl rocq_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Environment.Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Environment.Retroknowledge.t

  val empty_global_env : global_env

  val add_global_decl : global_env -> (kername * global_decl) -> global_env

  val set_declarations : global_env -> global_declarations -> global_env

  val lookup_global : global_declarations -> kername -> global_decl option

  val lookup_env : global_env -> kername -> global_decl option

  val lookup_globals : global_declarations -> kername -> global_decl list

  val lookup_envs : global_env -> kername -> global_decl list

  type extends = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_decls = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_strictly_on_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  type strictly_extends_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  val strictly_extends_decls_extends_part_globals :
    (kername * global_decl) list -> (kername * global_decl) list ->
    ((kername * global_decl) list, __) sigT -> kername -> (global_decl list,
    __) sigT

  val strictly_extends_decls_extends_part :
    global_env -> global_env -> ((kername * global_decl) list, __) sigT ->
    kername -> (global_decl list, __) sigT

  val strictly_extends_decls_extends_decls :
    global_env -> global_env -> strictly_extends_decls -> extends_decls

  val strictly_extends_decls_extends_strictly_on_decls :
    global_env -> global_env -> strictly_extends_decls ->
    extends_strictly_on_decls

  val extends_decls_extends :
    global_env -> global_env -> extends_decls -> extends

  val extends_strictly_on_decls_extends :
    global_env -> global_env -> extends_strictly_on_decls -> extends

  val strictly_extends_decls_extends_decls_subrel :
    (global_env, strictly_extends_decls, extends_decls) subrelation

  val strictly_extends_decls_extends_strictly_on_decls_subrel :
    (global_env, strictly_extends_decls, extends_strictly_on_decls)
    subrelation

  val extends_decls_extends_subrel :
    (global_env, extends_decls, extends) subrelation

  val extends_strictly_on_decls_extends_subrel :
    (global_env, extends_strictly_on_decls, extends) subrelation

  val strictly_extends_decls_extends_subrel :
    (global_env, strictly_extends_decls, extends) subrelation

  val strictly_extends_decls_refl :
    (global_env, strictly_extends_decls) rocq_Reflexive

  val extends_decls_refl : (global_env, extends_decls) rocq_Reflexive

  val extends_strictly_on_decls_refl :
    (global_env, extends_strictly_on_decls) rocq_Reflexive

  val extends_refl : (global_env, extends) rocq_Reflexive

  val extends_decls_part_globals_refl :
    global_declarations -> kername -> (global_decl list, __) sigT

  val extends_decls_part_refl :
    global_env -> kername -> (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_refl :
    global_declarations -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_refl :
    global_env -> ((kername * global_decl) list, __) sigT

  val extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    (kername -> (global_decl list, __) sigT) -> (kername -> (global_decl
    list, __) sigT) -> kername -> (global_decl list, __) sigT

  val extends_decls_part_trans :
    global_env -> global_env -> global_env -> (kername -> (global_decl list,
    __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername ->
    (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    ((kername * global_decl) list, __) sigT -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_trans :
    global_env -> global_env -> global_env -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT ->
    ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_trans :
    (global_env, strictly_extends_decls) rocq_Transitive

  val extends_decls_trans : (global_env, extends_decls) rocq_Transitive

  val extends_strictly_on_decls_trans :
    (global_env, extends_strictly_on_decls) rocq_Transitive

  val extends_trans : (global_env, extends) rocq_Transitive

  val declared_kername_set : global_declarations -> KernameSet.t

  val merge_globals :
    global_declarations -> global_declarations -> global_declarations

  val merge_global_envs : global_env -> global_env -> global_env

  val strictly_extends_decls_l_merge_globals :
    global_declarations -> global_declarations -> ((kername * global_decl)
    list, __) sigT

  val extends_l_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_strictly_on_decls_l_merge :
    global_env -> global_env -> extends_strictly_on_decls

  val extends_l_merge : global_env -> global_env -> extends

  val extends_r_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_r_merge : global_env -> global_env -> extends

  val primitive_constant : global_env -> prim_tag -> kername option

  val tImpl : Sort.t -> Sort.t -> T.term -> T.term -> T.term

  val array_uctx : name list * UnivConstraintSet.t

  type global_env_ext = global_env * universes_decl

  val fst_ctx : global_env_ext -> global_env

  val empty_ext : global_env -> global_env_ext

  type program = global_env * T.term

  val mkLambda_or_LetIn :
    (Sort.t, T.term) context_decl -> T.term -> Sort.t -> T.term -> T.term

  val type_of_lambda_or_LetIn :
    (Sort.t, T.term) context_decl -> (T.term * Sort.t) -> T.term * Sort.t

  val it_type_of_lambda_or_LetIn :
    context -> (T.term * Sort.t) -> T.term * Sort.t

  val it_mkLambda_or_LetIn : context -> T.term -> Sort.t -> T.term -> T.term

  val mkProd_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> T.term -> T.term

  val sort_of_prod_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> Sort.t

  val it_sort_of_prod : context -> Sort.t -> Sort.t

  val it_mkProd_or_LetIn : context -> Sort.t -> T.term -> T.term

  val app_spine_tel :
    (Sort.t, T.term) context_decl list -> Sort.t -> T.term -> T.term list ->
    T.term list -> T.app_annot list

  val app_spine :
    context -> Sort.t -> T.term -> T.term list -> T.app_annot list

  val reln :
    T.term list -> int -> (Sort.t, T.term) context_decl list -> T.term list

  val to_extended_list_k :
    (Sort.t, T.term) context_decl list -> int -> T.term list

  val to_extended_list : (Sort.t, T.term) context_decl list -> T.term list

  val reln_alt : int -> context -> T.term list

  val arities_body : one_inductive_body -> one_inductive_body

  val arities_decl : mutual_inductive_body -> mutual_inductive_body

  val arities_env :
    global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

  val map_mutual_inductive_body :
    (int -> T.term -> T.term) -> mutual_inductive_body ->
    mutual_inductive_body

  val projs :
    inductive -> int -> Instance.t -> T.term list -> Sort.t list -> int ->
    T.term list

  type ('p, 'ps) rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * T.term * T.term * T.term
     * T.term * 'ps * 'p * 'p

  val rocq_All_decls_rect :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  val rocq_All_decls_rec :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  val rocq_All_decls_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ((Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl) * ('a1, 'a2) rocq_All_decls

  val rocq_All_decls_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls, (Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl, ('a1, 'a2) rocq_All_decls_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls) rocq_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * T.term * T.term * 'ps * 'p * 'p

  val rocq_All_decls_alpha_rect :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  val rocq_All_decls_alpha_rec :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  val rocq_All_decls_alpha_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls_alpha -> ((Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl) * ('a1, 'a2) rocq_All_decls_alpha

  val rocq_All_decls_alpha_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls_alpha, (Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl, ('a1, 'a2) rocq_All_decls_alpha_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls_alpha) rocq_NoConfusionPackage

  val rocq_All_decls_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t ->
    Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls

  val rocq_All_decls_alpha_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls_alpha -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t
    -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls_alpha

  val rocq_All_decls_to_alpha :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ('a1, 'a2) rocq_All_decls_alpha

  type 'p rocq_All2_fold_over =
    ((Sort.t, T.term) context_decl, ((Sort.t, T.term) context_decl, (Sort.t,
    T.term) context_decl, 'p) rocq_All_over) rocq_All2_fold
 end) ->
 struct
  (** val lookup_constant_gen :
      (kername -> E.global_decl option) -> kername -> E.constant_body option **)

  let lookup_constant_gen lookup kn =
    match lookup kn with
    | Some g ->
      (match g with
       | E.ConstantDecl d -> Some d
       | E.InductiveDecl _ -> None)
    | None -> None

  (** val lookup_constant :
      E.global_env -> kername -> E.constant_body option **)

  let lookup_constant _UU03a3_ =
    lookup_constant_gen (E.lookup_env _UU03a3_)

  (** val lookup_minductive_gen :
      (kername -> E.global_decl option) -> kername -> E.mutual_inductive_body
      option **)

  let lookup_minductive_gen lookup mind =
    match lookup mind with
    | Some g ->
      (match g with
       | E.ConstantDecl _ -> None
       | E.InductiveDecl decl -> Some decl)
    | None -> None

  (** val lookup_minductive :
      E.global_env -> kername -> E.mutual_inductive_body option **)

  let lookup_minductive _UU03a3_ =
    lookup_minductive_gen (E.lookup_env _UU03a3_)

  (** val lookup_inductive_gen :
      (kername -> E.global_decl option) -> inductive ->
      (E.mutual_inductive_body * E.one_inductive_body) option **)

  let lookup_inductive_gen lookup ind =
    match lookup_minductive_gen lookup ind.inductive_mind with
    | Some mdecl ->
      (match nth_error (E.ind_bodies mdecl) ind.inductive_ind with
       | Some idecl -> Some (mdecl, idecl)
       | None -> None)
    | None -> None

  (** val lookup_inductive :
      E.global_env -> inductive ->
      (E.mutual_inductive_body * E.one_inductive_body) option **)

  let lookup_inductive _UU03a3_ =
    lookup_inductive_gen (E.lookup_env _UU03a3_)

  (** val lookup_constructor_gen :
      (kername -> E.global_decl option) -> inductive -> int ->
      ((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body)
      option **)

  let lookup_constructor_gen lookup ind k =
    match lookup_inductive_gen lookup ind with
    | Some p ->
      let (mdecl, idecl) = p in
      (match nth_error (E.ind_ctors idecl) k with
       | Some cdecl -> Some ((mdecl, idecl), cdecl)
       | None -> None)
    | None -> None

  (** val lookup_constructor :
      E.global_env -> inductive -> int ->
      ((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body)
      option **)

  let lookup_constructor _UU03a3_ =
    lookup_constructor_gen (E.lookup_env _UU03a3_)

  (** val lookup_projection_gen :
      (kername -> E.global_decl option) -> projection ->
      (((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body) * E.projection_body)
      option **)

  let lookup_projection_gen lookup p =
    match lookup_constructor_gen lookup p.proj_ind 0 with
    | Some p0 ->
      let (p1, cdecl) = p0 in
      let (mdecl, idecl) = p1 in
      (match nth_error (E.ind_projs idecl) p.proj_arg with
       | Some pdecl -> Some (((mdecl, idecl), cdecl), pdecl)
       | None -> None)
    | None -> None

  (** val lookup_projection :
      E.global_env -> projection ->
      (((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body) * E.projection_body)
      option **)

  let lookup_projection _UU03a3_ =
    lookup_projection_gen (E.lookup_env _UU03a3_)

  (** val on_udecl_decl : (universes_decl -> 'a1) -> E.global_decl -> 'a1 **)

  let on_udecl_decl f = function
  | E.ConstantDecl cb -> f (E.cst_universes cb)
  | E.InductiveDecl mb -> f (E.ind_universes mb)

  (** val universes_decl_of_decl : E.global_decl -> universes_decl **)

  let universes_decl_of_decl =
    on_udecl_decl (fun x -> x)

  (** val global_levels : ContextSet.t -> LevelSet.t **)

  let global_levels univs =
    LevelSet.union (ContextSet.levels univs)
      (LevelSet.singleton Level.Rocq_lzero)

  (** val global_constraints : E.global_env -> UnivConstraintSet.t **)

  let global_constraints _UU03a3_ =
    snd (E.universes _UU03a3_)

  (** val global_uctx : E.global_env -> ContextSet.t **)

  let global_uctx _UU03a3_ =
    ((global_levels (E.universes _UU03a3_)), (global_constraints _UU03a3_))

  (** val global_ext_levels : E.global_env_ext -> LevelSet.t **)

  let global_ext_levels _UU03a3_ =
    LevelSet.union (levels_of_udecl (snd _UU03a3_))
      (global_levels (E.universes (fst _UU03a3_)))

  (** val global_ext_constraints : E.global_env_ext -> UnivConstraintSet.t **)

  let global_ext_constraints _UU03a3_ =
    UnivConstraintSet.union (constraints_of_udecl (snd _UU03a3_))
      (global_constraints (fst _UU03a3_))

  (** val global_ext_uctx : E.global_env_ext -> ContextSet.t **)

  let global_ext_uctx _UU03a3_ =
    ((global_ext_levels _UU03a3_), (global_ext_constraints _UU03a3_))

  (** val wf_universe_dec : E.global_env_ext -> Universe.t -> bool **)

  let rec wf_universe_dec _UU03a3_ = function
  | [] -> true
  | a :: l0 ->
    if wf_universe_dec _UU03a3_ l0
    then LevelSetProp.rocq_In_dec (LevelExpr.get_level a)
           (global_ext_levels _UU03a3_)
    else false

  (** val wf_sort_dec :
      checker_flags -> E.global_env_ext -> Sort.t -> bool **)

  let wf_sort_dec h _UU03a3_ = function
  | Sort.Rocq_sSProp -> if h then true else false
  | Sort.Rocq_sProp -> if h then false else true
  | Sort.Rocq_sType t0 -> wf_universe_dec _UU03a3_ t0

  (** val declared_ind_declared_constructors :
      checker_flags -> E.global_env -> inductive -> E.mutual_inductive_body
      -> E.one_inductive_body -> (E.constructor_body, __) rocq_Alli **)

  let declared_ind_declared_constructors _ _ _ _ oib =
    forall_nth_error_Alli 0 (E.ind_ctors oib) (Obj.magic __)
 end

module EnvTyping =
 functor (T:Environment.Term) ->
 functor (E:sig
  type judgment = (Sort.t, T.term) judgment_

  val vass : aname -> Sort.t -> T.term -> (Sort.t, T.term) context_decl

  val vdef :
    aname -> Sort.t -> T.term -> T.term -> (Sort.t, T.term) context_decl

  type context = (Sort.t, T.term) context_decl list

  type mark_context = relevance list

  val marks_of_context : context -> mark_context

  val lift_decl :
    int -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val lift_context : int -> int -> context -> context

  val subst_context : T.term list -> int -> context -> context

  val subst_decl :
    T.term list -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val subst_telescope : T.term list -> int -> context -> context

  val subst_instance_decl : (Sort.t, T.term) context_decl rocq_UnivSubst

  val subst_instance_context : context rocq_UnivSubst

  val set_binder_name :
    aname -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl

  val context_assumptions : context -> int

  val is_assumption_context : context -> bool

  val smash_context : context -> context -> context

  val extended_subst : context -> int -> T.term list

  val expand_lets_k : context -> int -> T.term -> T.term

  val expand_lets : context -> T.term -> T.term

  val expand_lets_k_ctx : context -> int -> context -> context

  val expand_lets_ctx : context -> context -> context

  val fix_context : (Sort.t, T.term) mfixpoint -> context

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : T.term list; cstr_type : T.term;
                            cstr_arity : int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> T.term list

  val cstr_type : constructor_body -> T.term

  val cstr_arity : constructor_body -> int

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : T.term; proj_sort : Sort.t }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> T.term

  val proj_sort : projection_body -> Sort.t

  val map_constructor_body :
    int -> (int -> T.term -> T.term) -> constructor_body -> constructor_body

  val map_projection_body :
    int -> (int -> T.term -> T.term) -> projection_body -> projection_body

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : T.term;
                              ind_type_sort : Sort.t;
                              ind_kelim : allowed_eliminations option;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> T.term

  val ind_type_sort : one_inductive_body -> Sort.t

  val ind_kelim : one_inductive_body -> allowed_eliminations option

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  val map_one_inductive_body :
    int -> (int -> T.term -> T.term) -> one_inductive_body ->
    one_inductive_body

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = { cst_type : T.term; cst_body : T.term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  val cst_type : constant_body -> T.term

  val cst_body : constant_body -> T.term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  val map_constant_body : (T.term -> T.term) -> constant_body -> constant_body

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  val global_decl_rect :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val global_decl_rec :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val rocq_NoConfusionPackage_global_decl :
    global_decl rocq_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Environment.Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Environment.Retroknowledge.t

  val empty_global_env : global_env

  val add_global_decl : global_env -> (kername * global_decl) -> global_env

  val set_declarations : global_env -> global_declarations -> global_env

  val lookup_global : global_declarations -> kername -> global_decl option

  val lookup_env : global_env -> kername -> global_decl option

  val lookup_globals : global_declarations -> kername -> global_decl list

  val lookup_envs : global_env -> kername -> global_decl list

  type extends = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_decls = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_strictly_on_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  type strictly_extends_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  val strictly_extends_decls_extends_part_globals :
    (kername * global_decl) list -> (kername * global_decl) list ->
    ((kername * global_decl) list, __) sigT -> kername -> (global_decl list,
    __) sigT

  val strictly_extends_decls_extends_part :
    global_env -> global_env -> ((kername * global_decl) list, __) sigT ->
    kername -> (global_decl list, __) sigT

  val strictly_extends_decls_extends_decls :
    global_env -> global_env -> strictly_extends_decls -> extends_decls

  val strictly_extends_decls_extends_strictly_on_decls :
    global_env -> global_env -> strictly_extends_decls ->
    extends_strictly_on_decls

  val extends_decls_extends :
    global_env -> global_env -> extends_decls -> extends

  val extends_strictly_on_decls_extends :
    global_env -> global_env -> extends_strictly_on_decls -> extends

  val strictly_extends_decls_extends_decls_subrel :
    (global_env, strictly_extends_decls, extends_decls) subrelation

  val strictly_extends_decls_extends_strictly_on_decls_subrel :
    (global_env, strictly_extends_decls, extends_strictly_on_decls)
    subrelation

  val extends_decls_extends_subrel :
    (global_env, extends_decls, extends) subrelation

  val extends_strictly_on_decls_extends_subrel :
    (global_env, extends_strictly_on_decls, extends) subrelation

  val strictly_extends_decls_extends_subrel :
    (global_env, strictly_extends_decls, extends) subrelation

  val strictly_extends_decls_refl :
    (global_env, strictly_extends_decls) rocq_Reflexive

  val extends_decls_refl : (global_env, extends_decls) rocq_Reflexive

  val extends_strictly_on_decls_refl :
    (global_env, extends_strictly_on_decls) rocq_Reflexive

  val extends_refl : (global_env, extends) rocq_Reflexive

  val extends_decls_part_globals_refl :
    global_declarations -> kername -> (global_decl list, __) sigT

  val extends_decls_part_refl :
    global_env -> kername -> (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_refl :
    global_declarations -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_refl :
    global_env -> ((kername * global_decl) list, __) sigT

  val extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    (kername -> (global_decl list, __) sigT) -> (kername -> (global_decl
    list, __) sigT) -> kername -> (global_decl list, __) sigT

  val extends_decls_part_trans :
    global_env -> global_env -> global_env -> (kername -> (global_decl list,
    __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername ->
    (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    ((kername * global_decl) list, __) sigT -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_trans :
    global_env -> global_env -> global_env -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT ->
    ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_trans :
    (global_env, strictly_extends_decls) rocq_Transitive

  val extends_decls_trans : (global_env, extends_decls) rocq_Transitive

  val extends_strictly_on_decls_trans :
    (global_env, extends_strictly_on_decls) rocq_Transitive

  val extends_trans : (global_env, extends) rocq_Transitive

  val declared_kername_set : global_declarations -> KernameSet.t

  val merge_globals :
    global_declarations -> global_declarations -> global_declarations

  val merge_global_envs : global_env -> global_env -> global_env

  val strictly_extends_decls_l_merge_globals :
    global_declarations -> global_declarations -> ((kername * global_decl)
    list, __) sigT

  val extends_l_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_strictly_on_decls_l_merge :
    global_env -> global_env -> extends_strictly_on_decls

  val extends_l_merge : global_env -> global_env -> extends

  val extends_r_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_r_merge : global_env -> global_env -> extends

  val primitive_constant : global_env -> prim_tag -> kername option

  val tImpl : Sort.t -> Sort.t -> T.term -> T.term -> T.term

  val array_uctx : name list * UnivConstraintSet.t

  type global_env_ext = global_env * universes_decl

  val fst_ctx : global_env_ext -> global_env

  val empty_ext : global_env -> global_env_ext

  type program = global_env * T.term

  val mkLambda_or_LetIn :
    (Sort.t, T.term) context_decl -> T.term -> Sort.t -> T.term -> T.term

  val type_of_lambda_or_LetIn :
    (Sort.t, T.term) context_decl -> (T.term * Sort.t) -> T.term * Sort.t

  val it_type_of_lambda_or_LetIn :
    context -> (T.term * Sort.t) -> T.term * Sort.t

  val it_mkLambda_or_LetIn : context -> T.term -> Sort.t -> T.term -> T.term

  val mkProd_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> T.term -> T.term

  val sort_of_prod_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> Sort.t

  val it_sort_of_prod : context -> Sort.t -> Sort.t

  val it_mkProd_or_LetIn : context -> Sort.t -> T.term -> T.term

  val app_spine_tel :
    (Sort.t, T.term) context_decl list -> Sort.t -> T.term -> T.term list ->
    T.term list -> T.app_annot list

  val app_spine :
    context -> Sort.t -> T.term -> T.term list -> T.app_annot list

  val reln :
    T.term list -> int -> (Sort.t, T.term) context_decl list -> T.term list

  val to_extended_list_k :
    (Sort.t, T.term) context_decl list -> int -> T.term list

  val to_extended_list : (Sort.t, T.term) context_decl list -> T.term list

  val reln_alt : int -> context -> T.term list

  val arities_body : one_inductive_body -> one_inductive_body

  val arities_decl : mutual_inductive_body -> mutual_inductive_body

  val arities_env :
    global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

  val map_mutual_inductive_body :
    (int -> T.term -> T.term) -> mutual_inductive_body ->
    mutual_inductive_body

  val projs :
    inductive -> int -> Instance.t -> T.term list -> Sort.t list -> int ->
    T.term list

  type ('p, 'ps) rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * T.term * T.term * T.term
     * T.term * 'ps * 'p * 'p

  val rocq_All_decls_rect :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  val rocq_All_decls_rec :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  val rocq_All_decls_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ((Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl) * ('a1, 'a2) rocq_All_decls

  val rocq_All_decls_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls, (Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl, ('a1, 'a2) rocq_All_decls_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls) rocq_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * T.term * T.term * 'ps * 'p * 'p

  val rocq_All_decls_alpha_rect :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  val rocq_All_decls_alpha_rec :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  val rocq_All_decls_alpha_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls_alpha -> ((Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl) * ('a1, 'a2) rocq_All_decls_alpha

  val rocq_All_decls_alpha_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls_alpha, (Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl, ('a1, 'a2) rocq_All_decls_alpha_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls_alpha) rocq_NoConfusionPackage

  val rocq_All_decls_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t ->
    Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls

  val rocq_All_decls_alpha_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls_alpha -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t
    -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls_alpha

  val rocq_All_decls_to_alpha :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ('a1, 'a2) rocq_All_decls_alpha

  type 'p rocq_All2_fold_over =
    ((Sort.t, T.term) context_decl, ((Sort.t, T.term) context_decl, (Sort.t,
    T.term) context_decl, 'p) rocq_All_over) rocq_All2_fold
 end) ->
 functor (TU:sig
  val destArity : E.context -> T.term -> (E.context * Sort.t) option
 end) ->
 struct
  type 'p on_def_type = 'p

  type 'p on_def_body = 'p

  type 'wf_term lift_wf_term = __ * 'wf_term

  type ('wf_term, 'wf_univ) lift_wfu_term = __ * ('wf_term * __)

  (** val lift_wfb_term : (T.term -> bool) -> E.judgment -> bool **)

  let lift_wfb_term wfb_term j =
    (&&) (option_default wfb_term j.j_term true) (wfb_term j.j_typ)

  (** val lift_wfbu_term :
      (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> bool **)

  let lift_wfbu_term wfb_term wfb_univ j =
    (&&) ((&&) (option_default wfb_term j.j_term true) (wfb_term j.j_typ))
      (option_default wfb_univ j.j_univ true)

  type ('checking, 'sorting) lift_sorting = __ * (Sort.t, 'sorting * __) sigT

  type 'typing lift_typing0 = ('typing, 'typing) lift_sorting

  type ('p, 'q) lift_typing_conj = ('p * 'q) lift_typing0

  (** val lift_wf_term_it_impl :
      T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
      Sort.t option -> relevance option -> relevance option -> 'a1
      lift_wf_term -> __ -> ('a1 -> 'a2) -> 'a2 lift_wf_term **)

  let lift_wf_term_it_impl tm tm' _ _ _ _ _ _ tu hPQc hPQs =
    let (o, p) = tu in
    ((match tm with
      | Some _ -> (match tm' with
                   | Some _ -> Obj.magic hPQc o
                   | None -> hPQc)
      | None ->
        (match tm' with
         | Some _ -> assert false (* absurd case *)
         | None -> hPQc)),
    (hPQs p))

  (** val lift_wf_term_f_impl :
      T.term option -> T.term -> Sort.t option -> Sort.t option -> relevance
      option -> relevance option -> (T.term -> T.term) -> 'a1 lift_wf_term ->
      (T.term -> 'a1 -> 'a2) -> 'a2 lift_wf_term **)

  let lift_wf_term_f_impl tm t0 _ _ _ _ _ x hPQ =
    let (o, p) = x in
    ((match tm with
      | Some t1 -> Obj.magic hPQ t1 o
      | None -> o), (hPQ t0 p))

  (** val lift_wf_term_impl :
      E.judgment -> 'a1 lift_wf_term -> (T.term -> 'a1 -> 'a2) -> 'a2
      lift_wf_term **)

  let lift_wf_term_impl j x hPQ =
    let (o, p) = x in
    ((let o0 = j.j_term in
      match o0 with
      | Some t0 -> Obj.magic hPQ t0 o
      | None -> o),
    (hPQ j.j_typ p))

  (** val lift_wf_wfb_term :
      (T.term -> bool) -> E.judgment -> __ lift_wf_term reflectT **)

  let lift_wf_wfb_term p j =
    let hP = reflectT_pred p in
    let r = hP j.j_typ in
    (match r with
     | ReflectT _ ->
       let r0 = reflect_option_default p hP j.j_term in
       (match r0 with
        | ReflectT o -> ReflectT (o, __)
        | ReflectF -> ReflectF)
     | ReflectF -> ReflectF)

  (** val lift_wfu_wfbu_term :
      (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> (__, __)
      lift_wfu_term reflectT **)

  let lift_wfu_wfbu_term p pu j =
    let hP = reflectT_pred p in
    let hPu = reflectT_pred pu in
    let r = hP j.j_typ in
    (match r with
     | ReflectT _ ->
       let r0 = reflect_option_default p hP j.j_term in
       (match r0 with
        | ReflectT o ->
          let r1 = reflect_option_default pu hPu j.j_univ in
          (match r1 with
           | ReflectT o0 -> ReflectT (o, (__, o0))
           | ReflectF -> ReflectF)
        | ReflectF -> ReflectF)
     | ReflectF -> ReflectF)

  (** val unlift_TermTyp :
      T.term -> T.term -> Sort.t option -> relevance option -> ('a1, 'a2)
      lift_sorting -> 'a1 **)

  let unlift_TermTyp _ _ _ _ =
    Obj.magic fst

  (** val unlift_TypUniv :
      T.term option -> T.term -> Sort.t -> relevance option -> ('a1, 'a2)
      lift_sorting -> 'a2 **)

  let unlift_TypUniv _ _ _ _ h =
    fst (projT2 (snd h))

  (** val lift_sorting_extract :
      T.term option -> T.term -> relevance option -> ('a1, 'a2) lift_sorting
      -> ('a1, 'a2) lift_sorting **)

  let lift_sorting_extract _ _ _ w =
    ((fst w), (Rocq_existT ((projT1 (snd w)), ((fst (projT2 (snd w))), __))))

  (** val lift_sorting_forget_univ :
      T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
      'a2) lift_sorting -> ('a1, 'a2) lift_sorting **)

  let lift_sorting_forget_univ _ _ _ _ = function
  | (o, s) ->
    let Rocq_existT (x0, p) = s in
    let (p0, _) = p in (o, (Rocq_existT (x0, (p0, __))))

  (** val lift_sorting_forget_body :
      T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
      'a2) lift_sorting -> ('a1, 'a2) lift_sorting **)

  let lift_sorting_forget_body _ _ _ _ = function
  | (_, s) ->
    let Rocq_existT (x0, p) = s in
    let (p0, _) = p in ((Obj.magic ()), (Rocq_existT (x0, (p0, __))))

  (** val lift_sorting_forget_rel :
      T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
      'a2) lift_sorting -> ('a1, 'a2) lift_sorting **)

  let lift_sorting_forget_rel _ _ _ _ = function
  | (o, s) ->
    let Rocq_existT (x0, p) = s in
    let (p0, _) = p in (o, (Rocq_existT (x0, (p0, __))))

  (** val lift_sorting_ex_it_impl_gen :
      T.term option -> T.term option -> T.term -> T.term -> relevance option
      -> relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> __ ->
      (Universe.t Sort.t_, 'a4 * __) sigT) -> ('a2, 'a4) lift_sorting **)

  let lift_sorting_ex_it_impl_gen tm tm' _ _ _ _ tu hPQc hPQs =
    let (o, s) = tu in
    let Rocq_existT (_, p) = s in
    let (p0, _) = p in
    ((match tm with
      | Some _ -> (match tm' with
                   | Some _ -> Obj.magic hPQc o
                   | None -> hPQc)
      | None ->
        (match tm' with
         | Some _ -> assert false (* absurd case *)
         | None -> hPQc)),
    (let x = hPQs p0 __ in
     let Rocq_existT (x0, p1) = x in
     let (q, _) = p1 in Rocq_existT (x0, (q, __))))

  (** val lift_sorting_it_impl_gen :
      T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
      relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) ->
      ('a2, 'a4) lift_sorting **)

  let lift_sorting_it_impl_gen tm tm' _ _ _ _ = function
  | (o, s) ->
    let Rocq_existT (x, p) = s in
    let (p0, _) = p in
    let s0 = projT1 (snd (o, (Rocq_existT (x, (p0, __))))) in
    (fun hPQc hPQs ->
    ((match tm with
      | Some _ -> (match tm' with
                   | Some _ -> Obj.magic hPQc o
                   | None -> hPQc)
      | None ->
        (match tm' with
         | Some _ -> assert false (* absurd case *)
         | None -> hPQc)),
    (Rocq_existT (s0, ((hPQs p0), __)))))

  (** val lift_sorting_fu_it_impl :
      T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
      -> T.term) -> (Sort.t -> Universe.t Sort.t_) -> ('a1, 'a3) lift_sorting
      -> __ -> ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting **)

  let lift_sorting_fu_it_impl tm _ _ _ _ fu tu x x0 =
    let (o, s) = tu in
    let Rocq_existT (x1, p) = s in
    let (p0, _) = p in
    let s0 = projT1 (snd (o, (Rocq_existT (x1, (p0, __))))) in
    ((match tm with
      | Some _ -> Obj.magic x o
      | None -> x),
    (Rocq_existT ((fu s0), ((x0 p0), __))))

  (** val lift_sorting_f_it_impl :
      E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> __ ->
      ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting **)

  let lift_sorting_f_it_impl j f tu =
    lift_sorting_fu_it_impl j.j_term j.j_typ j.j_univ j.j_rel f
      (Obj.magic id) tu

  (** val lift_sorting_it_impl :
      E.judgment -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) -> ('a2,
      'a4) lift_sorting **)

  let lift_sorting_it_impl j =
    lift_sorting_f_it_impl j (Obj.magic id)

  (** val lift_sorting_fu_impl :
      T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
      -> T.term) -> (Universe.t Sort.t_ -> Universe.t Sort.t_) -> ('a1, 'a3)
      lift_sorting -> (T.term -> T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t
      -> 'a3 -> 'a4) -> ('a2, 'a4) lift_sorting **)

  let lift_sorting_fu_impl tm t0 u r f fu tu x x0 =
    lift_sorting_fu_it_impl tm t0 u r f fu tu
      (match tm with
       | Some t1 -> Obj.magic (fun x1 -> x t1 t0 x1)
       | None -> Obj.magic ())
      (fun x1 -> x0 t0 (projT1 (snd tu)) x1)

  (** val lift_typing_fu_impl :
      T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
      -> T.term) -> (Sort.t -> Sort.t) -> 'a1 lift_typing0 -> (T.term ->
      T.term -> 'a1 -> 'a2) -> 'a2 lift_typing0 **)

  let lift_typing_fu_impl tm t0 u r f fu hT hPQ =
    lift_sorting_fu_impl tm t0 u r f fu hT hPQ (fun t1 u0 x ->
      hPQ t1 (T.tSort u0) x)

  (** val lift_sorting_f_impl :
      E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> (T.term
      -> T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2,
      'a4) lift_sorting **)

  let lift_sorting_f_impl j f tu x x0 =
    lift_sorting_f_it_impl j f tu
      (let o = j.j_term in
       match o with
       | Some t0 -> Obj.magic (fun x1 -> x t0 j.j_typ x1)
       | None -> Obj.magic ())
      (fun x1 -> x0 j.j_typ (projT1 (snd tu)) x1)

  (** val lift_typing_f_impl :
      E.judgment -> (T.term -> T.term) -> 'a1 lift_typing0 -> (T.term ->
      T.term -> 'a1 -> 'a2) -> 'a2 lift_typing0 **)

  let lift_typing_f_impl j f hT hPQ =
    lift_sorting_f_impl j f hT hPQ (fun t0 u x -> hPQ t0 (T.tSort u) x)

  (** val lift_typing_map :
      (T.term -> T.term) -> E.judgment -> 'a1 lift_typing0 -> 'a1 lift_typing0 **)

  let lift_typing_map f j hT =
    lift_typing_f_impl j f hT (fun _ _ x -> x)

  (** val lift_typing_mapu :
      (T.term -> T.term) -> (Sort.t -> Sort.t) -> T.term option -> T.term ->
      Sort.t option -> relevance option -> 'a1 lift_typing0 -> 'a1
      lift_typing0 **)

  let lift_typing_mapu f fu tm ty u r hT =
    lift_typing_fu_impl tm ty u r f fu hT (fun _ _ x -> x)

  (** val lift_sorting_impl :
      E.judgment -> ('a1, 'a3) lift_sorting -> (T.term -> T.term -> 'a1 ->
      'a2) -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) lift_sorting **)

  let lift_sorting_impl j tu x x0 =
    lift_sorting_it_impl j tu
      (let o = j.j_term in
       match o with
       | Some t0 -> Obj.magic (fun x1 -> x t0 j.j_typ x1)
       | None -> Obj.magic ())
      (fun x1 -> x0 j.j_typ (projT1 (snd tu)) x1)

  (** val lift_typing_impl :
      E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) ->
      'a2 lift_typing0 **)

  let lift_typing_impl j hT hPQ =
    lift_sorting_impl j hT hPQ (fun t0 u x -> hPQ t0 (T.tSort u) x)

  (** val lift_typing_subject :
      E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) ->
      'a2 lift_wf_term **)

  let lift_typing_subject j x hPQ =
    let (o, s) = x in
    let Rocq_existT (x0, p) = s in
    let (p0, _) = p in
    ((let o0 = j.j_term in
      match o0 with
      | Some t0 -> Obj.magic hPQ t0 j.j_typ o
      | None -> o),
    (hPQ j.j_typ (T.tSort x0) p0))

  (** val lift_typing_subjtyp :
      E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 ->
      'a2 * 'a2) -> (Sort.t -> 'a2 -> 'a3) -> ('a2, 'a3) lift_wfu_term **)

  let lift_typing_subjtyp j x hPQ hQQ' =
    let (o, s) = x in
    let Rocq_existT (x0, p) = s in
    let (p0, _) = p in
    ((let o0 = j.j_term in
      match o0 with
      | Some t0 -> fst (Obj.magic hPQ t0 j.j_typ o)
      | None -> o),
    ((fst (hPQ j.j_typ (T.tSort x0) p0)),
    (let o0 = j.j_univ in
     match o0 with
     | Some _ ->
       let _UU2017_evar_0_UU2017_ =
         hQQ' x0 (snd (hPQ j.j_typ (T.tSort x0) p0))
       in
       Obj.magic _UU2017_evar_0_UU2017_
     | None -> Obj.magic ())))

  type 'typing rocq_All_local_env =
  | Rocq_localenv_nil
  | Rocq_localenv_cons_abs of E.context * name binder_annot * Sort.t * 
     T.term * 'typing rocq_All_local_env * 'typing
  | Rocq_localenv_cons_def of E.context * name binder_annot * Sort.t * 
     T.term * T.term * 'typing rocq_All_local_env * 'typing

  (** val rocq_All_local_env_rect :
      'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
      rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
      binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
      'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2 **)

  let rec rocq_All_local_env_rect localenv_nil localenv_cons_abs localenv_cons_def _ = function
  | Rocq_localenv_nil -> localenv_nil
  | Rocq_localenv_cons_abs (_UU0393_, na, s, t0, a0, t1) ->
    localenv_cons_abs _UU0393_ na s t0 a0
      (rocq_All_local_env_rect localenv_nil localenv_cons_abs
        localenv_cons_def _UU0393_ a0)
      t1
  | Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, a0, t1) ->
    localenv_cons_def _UU0393_ na s b t0 a0
      (rocq_All_local_env_rect localenv_nil localenv_cons_abs
        localenv_cons_def _UU0393_ a0)
      t1

  (** val rocq_All_local_env_rec :
      'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
      rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
      binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
      'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2 **)

  let rec rocq_All_local_env_rec localenv_nil localenv_cons_abs localenv_cons_def _ = function
  | Rocq_localenv_nil -> localenv_nil
  | Rocq_localenv_cons_abs (_UU0393_, na, s, t0, a0, t1) ->
    localenv_cons_abs _UU0393_ na s t0 a0
      (rocq_All_local_env_rec localenv_nil localenv_cons_abs
        localenv_cons_def _UU0393_ a0)
      t1
  | Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, a0, t1) ->
    localenv_cons_def _UU0393_ na s b t0 a0
      (rocq_All_local_env_rec localenv_nil localenv_cons_abs
        localenv_cons_def _UU0393_ a0)
      t1

  type 'typing rocq_All_local_env_sig = 'typing rocq_All_local_env

  (** val rocq_All_local_env_sig_pack :
      E.context -> 'a1 rocq_All_local_env -> E.context * 'a1
      rocq_All_local_env **)

  let rocq_All_local_env_sig_pack x all_local_env_var =
    x,all_local_env_var

  (** val rocq_All_local_env_Signature :
      E.context -> ('a1 rocq_All_local_env, E.context, 'a1
      rocq_All_local_env_sig) rocq_Signature **)

  let rocq_All_local_env_Signature =
    rocq_All_local_env_sig_pack

  (** val rocq_NoConfusionPackage_All_local_env :
      (E.context * 'a1 rocq_All_local_env) rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_All_local_env =
    Build_NoConfusionPackage

  (** val localenv_cons :
      E.context -> name binder_annot -> T.term option -> T.term -> Sort.t ->
      'a1 rocq_All_local_env -> 'a1 -> 'a1 rocq_All_local_env **)

  let localenv_cons _UU0393_ na bo t0 s x x0 =
    match bo with
    | Some b -> Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, x, x0)
    | None -> Rocq_localenv_cons_abs (_UU0393_, na, s, t0, x, x0)

  (** val rocq_All_local_env_snoc :
      E.context -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_env ->
      'a1 -> 'a1 rocq_All_local_env **)

  let rocq_All_local_env_snoc _UU0393_ decl =
    let { decl_name = na; decl_body = bo; decl_type = t0; decl_sort = s } =
      decl
    in
    localenv_cons _UU0393_ na bo t0 s

  (** val rocq_All_local_env_tip :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl ->
      'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1 **)

  let rocq_All_local_env_tip _UU0393_ decl wf_UU0393_ =
    let wf_UU0393_0 = (snoc _UU0393_ decl),wf_UU0393_ in
    let wf_UU0393_2 = let _,pr2 = wf_UU0393_0 in pr2 in
    (match wf_UU0393_2 with
     | Rocq_localenv_nil -> assert false (* absurd case *)
     | Rocq_localenv_cons_abs (_, _, _, _, a, t0) -> (a, t0)
     | Rocq_localenv_cons_def (_, _, _, _, _, a, t0) -> (a, t0))

  (** val rocq_All_local_env_ind1 :
      'a2 -> ((Sort.t, T.term) context_decl list -> (Sort.t, T.term)
      context_decl -> 'a2 -> 'a1 -> 'a2) -> E.context -> 'a1
      rocq_All_local_env -> 'a2 **)

  let rec rocq_All_local_env_ind1 x x0 _UU0393_ x1 =
    match _UU0393_ with
    | [] -> x
    | a :: l0 ->
      let _UU2017__UU2017_top_assumption_UU2017_ =
        rocq_All_local_env_tip l0 a x1
      in
      let _UU2017_evar_0_UU2017_ = fun _UU2017_a_UU2017_ _UU2017_b_UU2017_ ->
        x0 l0 a (rocq_All_local_env_ind1 x x0 l0 _UU2017_a_UU2017_)
          _UU2017_b_UU2017_
      in
      let (a0, b) = _UU2017__UU2017_top_assumption_UU2017_ in
      _UU2017_evar_0_UU2017_ a0 b

  (** val rocq_All_local_env_All_fold :
      E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
      'a1) rocq_All_fold) iffT **)

  let rocq_All_local_env_All_fold _UU0393_ =
    ((fun x ->
      rocq_All_local_env_ind1 All_fold_nil (fun _UU0393_0 decl iHX x0 ->
        All_fold_cons (decl, _UU0393_0, iHX, x0)) _UU0393_ x),
      (fun x ->
      let rec f _ = function
      | All_fold_nil -> Rocq_localenv_nil
      | All_fold_cons (d, _UU0393_0, a0, p) ->
        let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
          decl_type0; decl_sort = decl_sort0 } = d
        in
        (match decl_body0 with
         | Some t0 ->
           Rocq_localenv_cons_def (_UU0393_0, decl_name0, decl_sort0, t0,
             decl_type0, (f _UU0393_0 a0), p)
         | None ->
           Rocq_localenv_cons_abs (_UU0393_0, decl_name0, decl_sort0,
             decl_type0, (f _UU0393_0 a0), p))
      in f _UU0393_ x))

  (** val rocq_All_local_env_map :
      (T.term -> T.term) -> E.context -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env **)

  let rec rocq_All_local_env_map f _ = function
  | Rocq_localenv_nil -> Rocq_localenv_nil
  | Rocq_localenv_cons_abs (_UU0393_, na, s, t0, a0, t1) ->
    Rocq_localenv_cons_abs
      ((let rec map0 = function
        | [] -> []
        | a :: l0 -> (map_decl f a) :: (map0 l0)
        in map0 _UU0393_),
      (E.vass na s t0).decl_name, (E.vass na s t0).decl_sort,
      (f (E.vass na s t0).decl_type), (rocq_All_local_env_map f _UU0393_ a0),
      t1)
  | Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, a0, t1) ->
    Rocq_localenv_cons_def
      ((let rec map0 = function
        | [] -> []
        | a :: l0 -> (map_decl f a) :: (map0 l0)
        in map0 _UU0393_),
      (E.vdef na s b t0).decl_name, (E.vdef na s b t0).decl_sort, (f b),
      (f (E.vdef na s b t0).decl_type),
      (rocq_All_local_env_map f _UU0393_ a0), t1)

  (** val rocq_All_local_env_fold :
      (int -> T.term -> T.term) -> E.context -> ('a1 rocq_All_local_env, 'a1
      rocq_All_local_env) iffT **)

  let rocq_All_local_env_fold f _UU0393_ =
    ((fun x ->
      let rec f0 _ = function
      | Rocq_localenv_nil -> Rocq_localenv_nil
      | Rocq_localenv_cons_abs (_UU0393_0, na, s, t0, a0, t1) ->
        Rocq_localenv_cons_abs ((fold_context_k f _UU0393_0),
          (E.vass na s t0).decl_name, (E.vass na s t0).decl_sort,
          (f (length _UU0393_0) (E.vass na s t0).decl_type),
          (f0 _UU0393_0 a0), t1)
      | Rocq_localenv_cons_def (_UU0393_0, na, s, b, t0, a0, t1) ->
        Rocq_localenv_cons_def ((fold_context_k f _UU0393_0),
          (E.vdef na s b t0).decl_name, (E.vdef na s b t0).decl_sort,
          (f (length _UU0393_0) b),
          (f (length _UU0393_0) (E.vdef na s b t0).decl_type),
          (f0 _UU0393_0 a0), t1)
      in f0 _UU0393_ x),
      (let rec f0 l h =
         match l with
         | [] -> Rocq_localenv_nil
         | a :: l0 ->
           let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
             decl_type0; decl_sort = decl_sort0 } = a
           in
           (match decl_body0 with
            | Some t0 ->
              let h0 =
                (snoc (fold_context_k f l0)
                  (map_decl (f (length l0)) { decl_name = decl_name0;
                    decl_body = (Some t0); decl_type = decl_type0;
                    decl_sort = decl_sort0 })),h
              in
              let h2 = let _,pr2 = h0 in pr2 in
              (match h2 with
               | Rocq_localenv_cons_def (_, _, _, _, _, a0, p) ->
                 let iH_UU0393_ = f0 l0 a0 in
                 Rocq_localenv_cons_def (l0, decl_name0, decl_sort0, t0,
                 decl_type0, iH_UU0393_, p)
               | _ -> assert false (* absurd case *))
            | None ->
              let h0 =
                (snoc (fold_context_k f l0)
                  (map_decl (f (length l0)) { decl_name = decl_name0;
                    decl_body = None; decl_type = decl_type0; decl_sort =
                    decl_sort0 })),h
              in
              let h2 = let _,pr2 = h0 in pr2 in
              (match h2 with
               | Rocq_localenv_cons_abs (_, _, _, _, a0, p) ->
                 let iH_UU0393_ = f0 l0 a0 in
                 Rocq_localenv_cons_abs (l0, decl_name0, decl_sort0,
                 decl_type0, iH_UU0393_, p)
               | _ -> assert false (* absurd case *)))
       in f0 _UU0393_))

  (** val rocq_All_local_env_impl_gen :
      E.context -> 'a1 rocq_All_local_env -> (E.context -> (Sort.t, T.term)
      context_decl -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env **)

  let rocq_All_local_env_impl_gen l h x =
    rocq_All_local_env_ind1 Rocq_localenv_nil
      (fun _UU0393_ decl iHAll_local_env x0 ->
      rocq_All_local_env_snoc _UU0393_ decl iHAll_local_env
        (x _UU0393_ decl x0))
      l h

  (** val rocq_All_local_env_impl :
      E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a1
      -> 'a2) -> 'a2 rocq_All_local_env **)

  let rec rocq_All_local_env_impl _ a x =
    match a with
    | Rocq_localenv_nil -> Rocq_localenv_nil
    | Rocq_localenv_cons_abs (_UU0393_, na, s, t0, a0, t1) ->
      Rocq_localenv_cons_abs (_UU0393_, na, s, t0,
        (rocq_All_local_env_impl _UU0393_ a0 x),
        (x _UU0393_ { j_term = None; j_typ = t0; j_univ = (Some s); j_rel =
          (Some na.binder_relevance) } t1))
    | Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, a0, t1) ->
      Rocq_localenv_cons_def (_UU0393_, na, s, b, t0,
        (rocq_All_local_env_impl _UU0393_ a0 x),
        (x _UU0393_ { j_term = (Some b); j_typ = t0; j_univ = (Some s);
          j_rel = (Some na.binder_relevance) } t1))

  (** val rocq_All_local_env_impl_ind :
      E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a2
      rocq_All_local_env -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env **)

  let rec rocq_All_local_env_impl_ind _ = function
  | Rocq_localenv_nil -> (fun _ -> Rocq_localenv_nil)
  | Rocq_localenv_cons_abs (_UU0393_, na, s, t0, a0, t1) ->
    let iHX = rocq_All_local_env_impl_ind _UU0393_ a0 in
    (fun x -> Rocq_localenv_cons_abs (_UU0393_, na, s, t0, (iHX x),
    (x _UU0393_ { j_term = None; j_typ = t0; j_univ = (Some s); j_rel = (Some
      na.binder_relevance) } (iHX x) t1)))
  | Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, a0, t1) ->
    let iHX = rocq_All_local_env_impl_ind _UU0393_ a0 in
    (fun x -> Rocq_localenv_cons_def (_UU0393_, na, s, b, t0, (iHX x),
    (x _UU0393_ { j_term = (Some b); j_typ = t0; j_univ = (Some s); j_rel =
      (Some na.binder_relevance) } (iHX x) t1)))

  (** val rocq_All_local_env_skipn :
      E.context -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env **)

  let rec rocq_All_local_env_skipn _UU0393_ n h_UU0393_ =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> h_UU0393_)
      (fun n0 ->
      match _UU0393_ with
      | [] -> h_UU0393_
      | c :: l ->
        let h_UU0393_0 = rocq_All_local_env_tip l c h_UU0393_ in
        let (a, _) = h_UU0393_0 in rocq_All_local_env_skipn l n0 a)
      n

  (** val rocq_All_local_env_app_skipn :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl
      list -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env **)

  let rec rocq_All_local_env_app_skipn _UU0393_ _UU0394_ n h_UU0393_ =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> h_UU0393_)
      (fun n0 ->
      match _UU0394_ with
      | [] -> h_UU0393_
      | c :: l ->
        let h_UU0393_0 =
          rocq_All_local_env_tip
            (let rec app0 l0 m =
               match l0 with
               | [] -> m
               | a :: l1 -> a :: (app0 l1 m)
             in app0 l _UU0393_)
            c h_UU0393_
        in
        let (a, _) = h_UU0393_0 in
        rocq_All_local_env_app_skipn _UU0393_ l n0 a)
      n

  (** val rocq_All_local_env_nth_error :
      E.context -> int -> (Sort.t, T.term) context_decl -> 'a1
      rocq_All_local_env -> 'a1 **)

  let rocq_All_local_env_nth_error _UU0393_ n _ x =
    let rec f l n0 =
      match l with
      | [] ->
        ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
           (fun _ _ _ -> assert false (* absurd case *))
           (fun _ _ _ -> assert false (* absurd case *))
           n0)
      | a :: l0 ->
        (fun _UU2017_view_subject_UU2017_ ->
          (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ ->
            let _UU2017__UU2017_top_assumption_UU2017_ =
              rocq_All_local_env_tip l0 a _UU2017_view_subject_UU2017_
            in
            let _UU2017_evar_0_UU2017_ = fun _ ondecl -> ondecl in
            (fun _ ->
            let (a0, b) = _UU2017__UU2017_top_assumption_UU2017_ in
            _UU2017_evar_0_UU2017_ a0 b))
            (fun n1 ->
            let _UU2017__UU2017_top_assumption_UU2017_ =
              rocq_All_local_env_tip l0 a _UU2017_view_subject_UU2017_
            in
            let _UU2017_evar_0_UU2017_ = fun wf_UU0393_ _ ->
              f l0 n1 wf_UU0393_ __
            in
            (fun _ ->
            let (a0, b) = _UU2017__UU2017_top_assumption_UU2017_ in
            _UU2017_evar_0_UU2017_ a0 b))
            n0)
    in f _UU0393_ n x __

  (** val rocq_All_local_env_cst :
      E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
      'a1) rocq_All) iffT **)

  let rocq_All_local_env_cst _UU0393_ =
    ((fun x ->
      rocq_All_local_env_ind1 All_nil (fun _UU0393_0 decl iHX x0 -> All_cons
        (decl, _UU0393_0, x0, iHX)) _UU0393_ x),
      (fun x ->
      let rec f _ = function
      | All_nil -> Rocq_localenv_nil
      | All_cons (x0, l0, p, a0) -> rocq_All_local_env_snoc l0 x0 (f l0 a0) p
      in f _UU0393_ x))

  type 'p rocq_All_local_rel = 'p rocq_All_local_env

  (** val rocq_All_local_rel_nil :
      (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel **)

  let rocq_All_local_rel_nil _ =
    Rocq_localenv_nil

  (** val rocq_All_local_rel_snoc :
      (Sort.t, T.term) context_decl list -> E.context -> (Sort.t, T.term)
      context_decl -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1 rocq_All_local_rel **)

  let rocq_All_local_rel_snoc _ =
    rocq_All_local_env_snoc

  (** val rocq_All_local_rel_abs :
      (Sort.t, T.term) context_decl list -> E.context -> T.term -> name
      binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
      rocq_All_local_rel **)

  let rocq_All_local_rel_abs _ _UU0393_' a na s =
    localenv_cons _UU0393_' na None a s

  (** val rocq_All_local_rel_def :
      (Sort.t, T.term) context_decl list -> E.context -> T.term -> T.term ->
      name binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
      rocq_All_local_rel **)

  let rocq_All_local_rel_def _ _UU0393_' t0 a na s =
    localenv_cons _UU0393_' na (Some t0) a s

  (** val rocq_All_local_rel_tip :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl
      list -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_rel -> 'a1
      rocq_All_local_rel * 'a1 **)

  let rocq_All_local_rel_tip _ =
    rocq_All_local_env_tip

  (** val rocq_All_local_rel_ind1 :
      (Sort.t, T.term) context_decl list -> 'a2 -> ((Sort.t, T.term)
      context_decl list -> (Sort.t, T.term) context_decl -> 'a2 -> 'a1 ->
      'a2) -> E.context -> 'a1 rocq_All_local_rel -> 'a2 **)

  let rocq_All_local_rel_ind1 _ =
    rocq_All_local_env_ind1

  (** val rocq_All_local_rel_local :
      E.context -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_rel **)

  let rocq_All_local_rel_local _UU0393_ h =
    rocq_All_local_env_impl _UU0393_ h (fun _ _ x -> x)

  (** val rocq_All_local_local_rel :
      E.context -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_env **)

  let rocq_All_local_local_rel _UU0393_ x =
    rocq_All_local_env_impl _UU0393_ x (fun _ _ xX -> xX)

  (** val rocq_All_local_app_rel :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl
      list -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
      rocq_All_local_rel **)

  let rec rocq_All_local_app_rel _UU0393_ _UU0393_' h_UU0393_ =
    match _UU0393_' with
    | [] -> (h_UU0393_, Rocq_localenv_nil)
    | a :: l0 ->
      let _UU2017__UU2017_top_assumption_UU2017_ =
        rocq_All_local_env_tip (app_context _UU0393_ l0) a h_UU0393_
      in
      let _UU2017_evar_0_UU2017_ = fun h_UU0393_0 ona ->
        let p = rocq_All_local_app_rel _UU0393_ l0 h_UU0393_0 in
        let (a0, a1) = p in
        (a0, (rocq_All_local_rel_snoc _UU0393_ l0 a a1 ona))
      in
      let (a0, b) = _UU2017__UU2017_top_assumption_UU2017_ in
      _UU2017_evar_0_UU2017_ a0 b

  (** val rocq_All_local_env_app_inv :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl
      list -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
      rocq_All_local_rel **)

  let rocq_All_local_env_app_inv =
    rocq_All_local_app_rel

  (** val rocq_All_local_rel_app_inv :
      (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl
      list -> (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel ->
      'a1 rocq_All_local_rel * 'a1 rocq_All_local_rel **)

  let rocq_All_local_rel_app_inv _ _UU0393_' _UU0393_'' h =
    let h0 = rocq_All_local_env_app_inv _UU0393_' _UU0393_'' h in
    let (a, a0) = h0 in
    (a, (rocq_All_local_env_impl _UU0393_'' a0 (fun _ _ x -> x)))

  (** val rocq_All_local_env_app :
      E.context -> E.context -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_rel -> 'a1 rocq_All_local_env **)

  let rocq_All_local_env_app _UU0393_ _UU0393_' x x0 =
    rocq_All_local_rel_ind1 _UU0393_ x (fun _UU0394_ decl iHX0 x1 ->
      rocq_All_local_env_snoc (app_context _UU0393_ _UU0394_) decl iHX0 x1)
      _UU0393_' x0

  (** val rocq_All_local_rel_app :
      (Sort.t, T.term) context_decl list -> E.context -> E.context -> 'a1
      rocq_All_local_rel -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_rel **)

  let rocq_All_local_rel_app _UU0393_ _UU0393_' _UU0393_'' x x0 =
    rocq_All_local_rel_ind1 (app_context _UU0393_ _UU0393_') x
      (fun _UU0394_ decl iHX0 x1 ->
      rocq_All_local_rel_snoc _UU0393_ (app_context _UU0393_' _UU0394_) decl
        iHX0 x1)
      _UU0393_'' x0

  (** val rocq_All_local_env_prod_inv :
      E.context -> ('a1 * 'a2) rocq_All_local_env -> 'a1
      rocq_All_local_env * 'a2 rocq_All_local_env **)

  let rocq_All_local_env_prod_inv _UU0393_ h =
    ((rocq_All_local_env_impl _UU0393_ h (fun _ _ x -> let (p, _) = x in p)),
      (rocq_All_local_env_impl _UU0393_ h (fun _ _ x -> let (_, q) = x in q)))

  (** val rocq_All_local_env_lift_prod_inv :
      E.context -> ('a1 * 'a2) lift_typing0 rocq_All_local_env -> 'a1
      lift_typing0 rocq_All_local_env * 'a2 lift_typing0 rocq_All_local_env **)

  let rocq_All_local_env_lift_prod_inv _UU0394_ h =
    ((rocq_All_local_env_impl _UU0394_ h (fun _ j h0 ->
       lift_typing_impl j h0
         (fun _ _ _UU2017__UU2017_top_assumption_UU2017_ ->
         let _UU2017_evar_0_UU2017_ = fun a _ -> a in
         let (a, b) = _UU2017__UU2017_top_assumption_UU2017_ in
         _UU2017_evar_0_UU2017_ a b))),
      (rocq_All_local_env_impl _UU0394_ h (fun _ j h0 ->
        lift_typing_impl j h0
          (fun _ _ _UU2017__UU2017_top_assumption_UU2017_ ->
          let _UU2017_evar_0_UU2017_ = fun _ b -> b in
          let (a, b) = _UU2017__UU2017_top_assumption_UU2017_ in
          _UU2017_evar_0_UU2017_ a b))))

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting =
  | Rocq_localenv_over_nil
  | Rocq_localenv_over_cons_abs of E.context * name binder_annot * Sort.t
     * T.term * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'sproperty
  | Rocq_localenv_over_cons_def of E.context * name binder_annot * Sort.t
     * T.term * T.term
     * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'cproperty * 'sproperty

  (** val rocq_All_local_env_over_sorting_rect :
      'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1,
      'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting ->
      'a4 -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term ->
      T.term -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3,
      'a4) rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting
      -> 'a3 -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting
      rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 **)

  let rec rocq_All_local_env_over_sorting_rect localenv_over_nil localenv_over_cons_abs localenv_over_cons_def _ _ = function
  | Rocq_localenv_over_nil -> localenv_over_nil
  | Rocq_localenv_over_cons_abs (_UU0393_0, na, s, t0, all, a1, tu, hs) ->
    localenv_over_cons_abs _UU0393_0 na s t0 all a1
      (rocq_All_local_env_over_sorting_rect localenv_over_nil
        localenv_over_cons_abs localenv_over_cons_def _UU0393_0 all a1)
      tu hs
  | Rocq_localenv_over_cons_def (_UU0393_0, na, s, b, t0, all, a1, tu, hc, hs) ->
    localenv_over_cons_def _UU0393_0 na s b t0 all a1
      (rocq_All_local_env_over_sorting_rect localenv_over_nil
        localenv_over_cons_abs localenv_over_cons_def _UU0393_0 all a1)
      tu hc hs

  (** val rocq_All_local_env_over_sorting_rec :
      'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1,
      'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting ->
      'a4 -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term ->
      T.term -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3,
      'a4) rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting
      -> 'a3 -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting
      rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 **)

  let rec rocq_All_local_env_over_sorting_rec localenv_over_nil localenv_over_cons_abs localenv_over_cons_def _ _ = function
  | Rocq_localenv_over_nil -> localenv_over_nil
  | Rocq_localenv_over_cons_abs (_UU0393_0, na, s, t0, all, a1, tu, hs) ->
    localenv_over_cons_abs _UU0393_0 na s t0 all a1
      (rocq_All_local_env_over_sorting_rec localenv_over_nil
        localenv_over_cons_abs localenv_over_cons_def _UU0393_0 all a1)
      tu hs
  | Rocq_localenv_over_cons_def (_UU0393_0, na, s, b, t0, all, a1, tu, hc, hs) ->
    localenv_over_cons_def _UU0393_0 na s b t0 all a1
      (rocq_All_local_env_over_sorting_rec localenv_over_nil
        localenv_over_cons_abs localenv_over_cons_def _UU0393_0 all a1)
      tu hc hs

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting_sig =
    ('checking, 'sorting, 'cproperty, 'sproperty)
    rocq_All_local_env_over_sorting

  (** val rocq_All_local_env_over_sorting_sig_pack :
      E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
      'a3, 'a4) rocq_All_local_env_over_sorting -> (E.context * ('a1, 'a2)
      lift_sorting rocq_All_local_env) * ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting **)

  let rocq_All_local_env_over_sorting_sig_pack _UU0393_ x all_local_env_over_sorting_var =
    (_UU0393_,x),all_local_env_over_sorting_var

  (** val rocq_All_local_env_over_sorting_Signature :
      E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> (('a1, 'a2,
      'a3, 'a4) rocq_All_local_env_over_sorting, E.context * ('a1, 'a2)
      lift_sorting rocq_All_local_env, ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting_sig) rocq_Signature **)

  let rocq_All_local_env_over_sorting_Signature =
    rocq_All_local_env_over_sorting_sig_pack

  type ('typing, 'property) rocq_All_local_env_over =
    ('typing, 'typing, 'property, 'property) rocq_All_local_env_over_sorting

  (** val rocq_All_local_env_over_sorting_2 :
      E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
      'a3, 'a4) rocq_All_local_env_over_sorting -> ('a1 * 'a3, 'a2 * 'a4)
      lift_sorting rocq_All_local_env **)

  let rec rocq_All_local_env_over_sorting_2 _ _ = function
  | Rocq_localenv_over_nil -> Rocq_localenv_nil
  | Rocq_localenv_over_cons_abs (_UU0393_0, na, s, t0, all, a1, tu, hs) ->
    Rocq_localenv_cons_abs (_UU0393_0, na, s, t0,
      (rocq_All_local_env_over_sorting_2 _UU0393_0 all a1),
      (let (o, s0) = tu in
       let Rocq_existT (x, p) = s0 in
       let (s1, _) = p in (o, (Rocq_existT (x, ((s1, hs), __))))))
  | Rocq_localenv_over_cons_def (_UU0393_0, na, s, b, t0, all, a1, tu, hc, hs) ->
    Rocq_localenv_cons_def (_UU0393_0, na, s, b, t0,
      (rocq_All_local_env_over_sorting_2 _UU0393_0 all a1),
      (let (o, s0) = tu in
       let Rocq_existT (x, p) = s0 in
       let (s1, _) = p in
       ((Obj.magic (o, hc)), (Rocq_existT (x, ((s1, hs), __))))))

  type ('typing, 'p) on_wf_local_decl = __

  (** val nth_error_All_local_env_over :
      (Sort.t, T.term) context_decl list -> int -> (Sort.t, T.term)
      context_decl -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
      rocq_All_local_env_over -> ('a1, 'a2) rocq_All_local_env_over * ('a1,
      'a2) on_wf_local_decl **)

  let rec nth_error_All_local_env_over _ n decl _ = function
  | Rocq_localenv_over_nil -> assert false (* absurd case *)
  | Rocq_localenv_over_cons_abs (_UU0393_0, _, _, _, all, a1, _, hs) ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> (a1, (Obj.magic hs)))
       (fun n0 -> nth_error_All_local_env_over _UU0393_0 n0 decl all a1)
       n)
  | Rocq_localenv_over_cons_def (_UU0393_0, _, _, _, _, all, a1, _, hc, hs) ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> (a1, (Obj.magic (hc, hs))))
       (fun n0 -> nth_error_All_local_env_over _UU0393_0 n0 decl all a1)
       n)

  (** val rocq_All_local_env_over_2 :
      E.context -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
      rocq_All_local_env_over -> ('a1, 'a2) lift_typing_conj
      rocq_All_local_env **)

  let rocq_All_local_env_over_2 =
    rocq_All_local_env_over_sorting_2

  type 'typing ctx_inst =
  | Rocq_ctx_inst_nil
  | Rocq_ctx_inst_ass of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'typing ctx_inst
  | Rocq_ctx_inst_def of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst

  (** val ctx_inst_rect :
      E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t
      -> T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2
      -> 'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 **)

  let rec ctx_inst_rect _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def _ _ = function
  | Rocq_ctx_inst_nil -> ctx_inst_nil
  | Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, t1, c1) ->
    ctx_inst_ass na s t0 i inst _UU0394_ t1 c1
      (ctx_inst_rect _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def inst
        (E.subst_telescope (i :: []) 0 _UU0394_) c1)
  | Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_, c1) ->
    ctx_inst_def na s b t0 inst _UU0394_ c1
      (ctx_inst_rect _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def inst
        (E.subst_telescope (b :: []) 0 _UU0394_) c1)

  (** val ctx_inst_rec :
      E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t
      -> T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2
      -> 'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 **)

  let rec ctx_inst_rec _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def _ _ = function
  | Rocq_ctx_inst_nil -> ctx_inst_nil
  | Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, t1, c1) ->
    ctx_inst_ass na s t0 i inst _UU0394_ t1 c1
      (ctx_inst_rec _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def inst
        (E.subst_telescope (i :: []) 0 _UU0394_) c1)
  | Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_, c1) ->
    ctx_inst_def na s b t0 inst _UU0394_ c1
      (ctx_inst_rec _UU0393_ ctx_inst_nil ctx_inst_ass ctx_inst_def inst
        (E.subst_telescope (b :: []) 0 _UU0394_) c1)

  type 'typing ctx_inst_sig = 'typing ctx_inst

  (** val ctx_inst_sig_pack :
      E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term
      list * E.context) * 'a1 ctx_inst **)

  let ctx_inst_sig_pack _ x x0 ctx_inst_var =
    (x,x0),ctx_inst_var

  (** val ctx_inst_Signature :
      E.context -> T.term list -> E.context -> ('a1 ctx_inst, T.term
      list * E.context, 'a1 ctx_inst_sig) rocq_Signature **)

  let ctx_inst_Signature =
    ctx_inst_sig_pack

  (** val rocq_NoConfusionPackage_ctx_inst :
      E.context -> ((T.term list * E.context) * 'a1 ctx_inst)
      rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_ctx_inst _ =
    Build_NoConfusionPackage

  type ('typing, 'ptyping) ctx_inst_all =
  | Rocq_ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'ptyping * 'typing ctx_inst
     * ('typing, 'ptyping) ctx_inst_all
  | Rocq_ctx_inst_def_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst * ('typing, 'ptyping) ctx_inst_all

  type 'typing ctx_inst_all__O =
  | Rocq_ctx_inst_nil_all__O
  | Rocq_ctx_inst_ass_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing * 'typing ctx_inst
     * 'typing ctx_inst_all__O
  | Rocq_ctx_inst_def_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing ctx_inst * 'typing ctx_inst_all__O

  (** val ctx_inst_all_rect :
      E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all
      -> 'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3)
      -> T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all
      -> 'a3 **)

  let rec ctx_inst_all_rect _UU0393_ ctx_inst_nil_all ctx_inst_ass_all ctx_inst_def_all _ _ _ = function
  | Rocq_ctx_inst_nil_all -> ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all (na, s, t0, i, inst, _UU0394_, t1, p, c2, c3) ->
    ctx_inst_ass_all na s t0 i inst _UU0394_ t1 p c2 c3
      (ctx_inst_all_rect _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (i :: []) 0 _UU0394_) c2 c3)
  | Rocq_ctx_inst_def_all (na, s, b, t0, inst, _UU0394_, c2, c3) ->
    ctx_inst_def_all na s b t0 inst _UU0394_ c2 c3
      (ctx_inst_all_rect _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (b :: []) 0 _UU0394_) c2 c3)

  (** val ctx_inst_all_rect__O :
      E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
      -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
      E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) ->
      T.term list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 **)

  let rec ctx_inst_all_rect__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all ctx_inst_def_all _ _ _ = function
  | Rocq_ctx_inst_nil_all__O -> ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all__O (na, s, t0, i, inst, _UU0394_, t1, c2, c3) ->
    ctx_inst_ass_all na s t0 i inst _UU0394_ t1 __ c2 c3
      (ctx_inst_all_rect__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (i :: []) 0 _UU0394_) c2 c3)
  | Rocq_ctx_inst_def_all__O (na, s, b, t0, inst, _UU0394_, c2, c3) ->
    ctx_inst_def_all na s b t0 inst _UU0394_ c2 c3
      (ctx_inst_all_rect__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (b :: []) 0 _UU0394_) c2 c3)

  (** val ctx_inst_all_rec :
      E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all
      -> 'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3)
      -> T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all
      -> 'a3 **)

  let rec ctx_inst_all_rec _UU0393_ ctx_inst_nil_all ctx_inst_ass_all ctx_inst_def_all _ _ _ = function
  | Rocq_ctx_inst_nil_all -> ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all (na, s, t0, i, inst, _UU0394_, t1, p, c2, c3) ->
    ctx_inst_ass_all na s t0 i inst _UU0394_ t1 p c2 c3
      (ctx_inst_all_rec _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (i :: []) 0 _UU0394_) c2 c3)
  | Rocq_ctx_inst_def_all (na, s, b, t0, inst, _UU0394_, c2, c3) ->
    ctx_inst_def_all na s b t0 inst _UU0394_ c2 c3
      (ctx_inst_all_rec _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (b :: []) 0 _UU0394_) c2 c3)

  (** val ctx_inst_all_rec__O :
      E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
      -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
      -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
      E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) ->
      T.term list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 **)

  let rec ctx_inst_all_rec__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all ctx_inst_def_all _ _ _ = function
  | Rocq_ctx_inst_nil_all__O -> ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all__O (na, s, t0, i, inst, _UU0394_, t1, c2, c3) ->
    ctx_inst_ass_all na s t0 i inst _UU0394_ t1 __ c2 c3
      (ctx_inst_all_rec__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (i :: []) 0 _UU0394_) c2 c3)
  | Rocq_ctx_inst_def_all__O (na, s, b, t0, inst, _UU0394_, c2, c3) ->
    ctx_inst_def_all na s b t0 inst _UU0394_ c2 c3
      (ctx_inst_all_rec__O _UU0393_ ctx_inst_nil_all ctx_inst_ass_all
        ctx_inst_def_all inst (E.subst_telescope (b :: []) 0 _UU0394_) c2 c3)

  (** val ctx_inst_all_forall :
      (E.context -> T.term -> T.term -> 'a1 -> 'a2) -> E.context -> T.term
      list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all **)

  let rec ctx_inst_all_forall hPtyping _UU0393_ _ _ = function
  | Rocq_ctx_inst_nil -> Rocq_ctx_inst_nil_all
  | Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, t1, c1) ->
    Rocq_ctx_inst_ass_all (na, s, t0, i, inst, _UU0394_, t1,
      (hPtyping _UU0393_ i t0 t1), c1,
      (ctx_inst_all_forall hPtyping _UU0393_ inst
        (E.subst_telescope (i :: []) 0 _UU0394_) c1))
  | Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_, c1) ->
    Rocq_ctx_inst_def_all (na, s, b, t0, inst, _UU0394_, c1,
      (ctx_inst_all_forall hPtyping _UU0393_ inst
        (E.subst_telescope (b :: []) 0 _UU0394_) c1))

  (** val ctx_inst_all_forall__O :
      E.context -> T.term list -> E.context -> 'a1 ctx_inst -> 'a1
      ctx_inst_all__O **)

  let rec ctx_inst_all_forall__O _UU0393_ _ _ = function
  | Rocq_ctx_inst_nil -> Rocq_ctx_inst_nil_all__O
  | Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, t1, c1) ->
    Rocq_ctx_inst_ass_all__O (na, s, t0, i, inst, _UU0394_, t1, c1,
      (ctx_inst_all_forall__O _UU0393_ inst
        (E.subst_telescope (i :: []) 0 _UU0394_) c1))
  | Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_, c1) ->
    Rocq_ctx_inst_def_all__O (na, s, b, t0, inst, _UU0394_, c1,
      (ctx_inst_all_forall__O _UU0393_ inst
        (E.subst_telescope (b :: []) 0 _UU0394_) c1))

  (** val ctx_inst_impl_gen :
      E.context -> T.term list -> E.context -> __ list -> (__, __ ctx_inst)
      sigT -> (T.term -> T.term -> (__, __) rocq_All -> 'a1) -> (__, __
      ctx_inst) rocq_All -> 'a1 ctx_inst **)

  let ctx_inst_impl_gen _ inst _UU0394_ args x hPQ h =
    let Rocq_existT (_, c) = x in
    let rec f _ _ c0 h0 =
      match c0 with
      | Rocq_ctx_inst_nil -> Rocq_ctx_inst_nil
      | Rocq_ctx_inst_ass (na, s, t0, i, inst0, _UU0394_0, _, c1) ->
        Rocq_ctx_inst_ass (na, s, t0, i, inst0, _UU0394_0,
          (hPQ i t0
            (rocq_All_impl args h0 (fun _ x0 ->
              match x0 with
              | Rocq_ctx_inst_ass (_, _, _, _, _, _, x1, _) -> x1
              | _ -> assert false (* absurd case *)))),
          (f inst0 (E.subst_telescope (i :: []) 0 _UU0394_0) c1
            (rocq_All_impl args h0 (fun _ x0 ->
              match x0 with
              | Rocq_ctx_inst_ass (_, _, _, _, _, _, _, x1) -> x1
              | _ -> assert false (* absurd case *)))))
      | Rocq_ctx_inst_def (na, s, b, t0, inst0, _UU0394_0, c1) ->
        Rocq_ctx_inst_def (na, s, b, t0, inst0, _UU0394_0,
          (f inst0 (E.subst_telescope (b :: []) 0 _UU0394_0) c1
            (rocq_All_impl args h0 (fun _ x0 ->
              match x0 with
              | Rocq_ctx_inst_def (_, _, _, _, _, _, x1) -> x1
              | _ -> assert false (* absurd case *)))))
    in f inst _UU0394_ c h

  (** val ctx_inst_impl :
      E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term ->
      T.term -> 'a1 -> 'a2) -> 'a2 ctx_inst **)

  let rec ctx_inst_impl _UU0393_ _ _ h hPQ =
    match h with
    | Rocq_ctx_inst_nil -> Rocq_ctx_inst_nil
    | Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, t1, c1) ->
      Rocq_ctx_inst_ass (na, s, t0, i, inst, _UU0394_, (hPQ i t0 t1),
        (ctx_inst_impl _UU0393_ inst (E.subst_telescope (i :: []) 0 _UU0394_)
          c1 hPQ))
    | Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_, c1) ->
      Rocq_ctx_inst_def (na, s, b, t0, inst, _UU0394_,
        (ctx_inst_impl _UU0393_ inst (E.subst_telescope (b :: []) 0 _UU0394_)
          c1 hPQ))

  (** val option_default_size :
      ('a1 -> 'a2 -> size) -> 'a1 option -> __ -> size **)

  let option_default_size fsize o w =
    match o with
    | Some tm -> Obj.magic fsize tm w
    | None -> 0

  (** val lift_sorting_size_gen :
      (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size)
      -> int -> E.judgment -> ('a1, 'a2) lift_sorting -> size **)

  let lift_sorting_size_gen csize ssize base j w =
    (+)
      ((+) base
        (option_default_size (fun tm -> csize tm j.j_typ) j.j_term (fst w)))
      (ssize j.j_typ (projT1 (snd w)) (fst (projT2 (snd w))))

  (** val lift_sorting_size_gen_impl :
      (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size)
      -> E.judgment -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 ->
      __ -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
      lift_sorting **)

  let lift_sorting_size_gen_impl _ _ j tu hPQc hPQs =
    let (o, s) = tu in
    let Rocq_existT (x, p) = s in
    let (s0, _) = p in
    ((let o0 = j.j_term in
      match o0 with
      | Some t0 -> Obj.magic hPQc t0 j.j_typ o __
      | None -> o),
    (Rocq_existT (x, ((hPQs j.j_typ x s0 __), __))))

  (** val on_def_type_size_gen :
      (E.context -> T.term -> Sort.t -> 'a2 -> size) -> int -> E.context ->
      (Sort.t, T.term) def -> ('a1, 'a2) lift_sorting on_def_type -> size **)

  let on_def_type_size_gen ssize base _UU0393_ d w =
    (+) base (ssize _UU0393_ d.dtype (projT1 (snd w)) (fst (projT2 (snd w))))

  (** val on_def_body_size_gen :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term
      -> Sort.t -> 'a2 -> size) -> int -> (Sort.t, T.term) context_decl list
      -> (Sort.t, T.term) context_decl list -> (Sort.t, T.term) def -> ('a1,
      'a2) lift_sorting on_def_body -> size **)

  let on_def_body_size_gen csize ssize base types _UU0393_ d w =
    (+)
      ((+) base
        (Obj.magic csize (app_context _UU0393_ types) d.dbody
          (T.lift (length types) 0 d.dtype) (fst w)))
      (ssize (app_context _UU0393_ types) (T.lift (length types) 0 d.dtype)
        (projT1 (snd w)) (fst (projT2 (snd w))))

  (** val lift_sorting_size_impl :
      E.judgment -> (T.term -> T.term -> 'a1 -> int) -> (T.term -> Sort.t ->
      'a2 -> size) -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 ->
      __ -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
      lift_sorting **)

  let lift_sorting_size_impl j csize ssize tu xc xs =
    lift_sorting_size_gen_impl csize ssize j tu (fun t0 t1 hty _ ->
      xc t0 t1 hty __) (fun t0 u hty _ -> xs t0 u hty __)

  (** val lift_typing_size_impl :
      E.judgment -> (T.term -> T.term -> 'a1 -> int) -> 'a1 lift_typing0 ->
      (T.term -> T.term -> 'a1 -> __ -> 'a2) -> 'a2 lift_typing0 **)

  let lift_typing_size_impl j psize tu x =
    lift_sorting_size_gen_impl psize (fun t0 s tu0 ->
      psize t0 (T.tSort s) tu0) j tu x (fun t0 t1 -> x t0 (T.tSort t1))

  (** val rocq_All_local_env_size_gen :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term
      -> Sort.t -> 'a2 -> size) -> size -> E.context -> ('a1, 'a2)
      lift_sorting rocq_All_local_env -> size **)

  let rec rocq_All_local_env_size_gen csize ssize base _ = function
  | Rocq_localenv_nil -> base
  | Rocq_localenv_cons_abs (_UU0393_', _, _, t0, w', p) ->
    (+) (ssize _UU0393_' t0 (projT1 (snd p)) (fst (projT2 (snd p))))
      (rocq_All_local_env_size_gen csize ssize base _UU0393_' w')
  | Rocq_localenv_cons_def (_UU0393_', _, _, b, t0, w', p) ->
    (+)
      ((+) (Obj.magic csize _UU0393_' b t0 (fst p))
        (ssize _UU0393_' t0 (projT1 (snd p)) (fst (projT2 (snd p)))))
      (rocq_All_local_env_size_gen csize ssize base _UU0393_' w')

  (** val rocq_All_local_env_size :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context -> ('a1,
      'a1) lift_sorting rocq_All_local_env -> size **)

  let rocq_All_local_env_size typing_size =
    rocq_All_local_env_size_gen typing_size (fun _UU0393_ t0 s ->
      typing_size _UU0393_ t0 (T.tSort s)) 0

  (** val rocq_All_local_rel_size :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context ->
      E.context -> 'a1 lift_typing0 rocq_All_local_rel -> size **)

  let rocq_All_local_rel_size typing_size _UU0393_ _UU0393_' wf_UU0393_ =
    rocq_All_local_env_size_gen (fun _UU0394_0 ->
      typing_size (app_context _UU0393_ _UU0394_0)) (fun _UU0394_0 ->
      let _UU0393_0 = app_context _UU0393_ _UU0394_0 in
      (fun t0 s tu -> typing_size _UU0393_0 t0 (T.tSort s) tu)) 0 _UU0393_'
      wf_UU0393_

  (** val rocq_All_local_env_sorting_size :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term
      -> Sort.t -> 'a2 -> size) -> E.context -> ('a1, 'a2) lift_sorting
      rocq_All_local_env -> size **)

  let rocq_All_local_env_sorting_size checking_size sorting_size =
    rocq_All_local_env_size_gen checking_size sorting_size (Stdlib.Int.succ 0)

  (** val rocq_All_local_rel_sorting_size :
      (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term
      -> Sort.t -> 'a2 -> size) -> (Sort.t, T.term) context_decl list ->
      E.context -> ('a1, 'a2) lift_sorting rocq_All_local_rel -> size **)

  let rocq_All_local_rel_sorting_size checking_size sorting_size _UU0393_ _UU0394_ w =
    rocq_All_local_env_size_gen (fun _UU0394_0 ->
      checking_size (app_context _UU0393_ _UU0394_0)) (fun _UU0394_0 ->
      sorting_size (app_context _UU0393_ _UU0394_0)) (Stdlib.Int.succ 0)
      _UU0394_ w
 end

module Conversion =
 functor (T:Environment.Term) ->
 functor (E:sig
  type judgment = (Sort.t, T.term) judgment_

  val vass : aname -> Sort.t -> T.term -> (Sort.t, T.term) context_decl

  val vdef :
    aname -> Sort.t -> T.term -> T.term -> (Sort.t, T.term) context_decl

  type context = (Sort.t, T.term) context_decl list

  type mark_context = relevance list

  val marks_of_context : context -> mark_context

  val lift_decl :
    int -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val lift_context : int -> int -> context -> context

  val subst_context : T.term list -> int -> context -> context

  val subst_decl :
    T.term list -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val subst_telescope : T.term list -> int -> context -> context

  val subst_instance_decl : (Sort.t, T.term) context_decl rocq_UnivSubst

  val subst_instance_context : context rocq_UnivSubst

  val set_binder_name :
    aname -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl

  val context_assumptions : context -> int

  val is_assumption_context : context -> bool

  val smash_context : context -> context -> context

  val extended_subst : context -> int -> T.term list

  val expand_lets_k : context -> int -> T.term -> T.term

  val expand_lets : context -> T.term -> T.term

  val expand_lets_k_ctx : context -> int -> context -> context

  val expand_lets_ctx : context -> context -> context

  val fix_context : (Sort.t, T.term) mfixpoint -> context

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : T.term list; cstr_type : T.term;
                            cstr_arity : int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> T.term list

  val cstr_type : constructor_body -> T.term

  val cstr_arity : constructor_body -> int

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : T.term; proj_sort : Sort.t }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> T.term

  val proj_sort : projection_body -> Sort.t

  val map_constructor_body :
    int -> (int -> T.term -> T.term) -> constructor_body -> constructor_body

  val map_projection_body :
    int -> (int -> T.term -> T.term) -> projection_body -> projection_body

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : T.term;
                              ind_type_sort : Sort.t;
                              ind_kelim : allowed_eliminations option;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> T.term

  val ind_type_sort : one_inductive_body -> Sort.t

  val ind_kelim : one_inductive_body -> allowed_eliminations option

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  val map_one_inductive_body :
    int -> (int -> T.term -> T.term) -> one_inductive_body ->
    one_inductive_body

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = { cst_type : T.term; cst_body : T.term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  val cst_type : constant_body -> T.term

  val cst_body : constant_body -> T.term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  val map_constant_body : (T.term -> T.term) -> constant_body -> constant_body

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  val global_decl_rect :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val global_decl_rec :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val rocq_NoConfusionPackage_global_decl :
    global_decl rocq_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Environment.Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Environment.Retroknowledge.t

  val empty_global_env : global_env

  val add_global_decl : global_env -> (kername * global_decl) -> global_env

  val set_declarations : global_env -> global_declarations -> global_env

  val lookup_global : global_declarations -> kername -> global_decl option

  val lookup_env : global_env -> kername -> global_decl option

  val lookup_globals : global_declarations -> kername -> global_decl list

  val lookup_envs : global_env -> kername -> global_decl list

  type extends = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_decls = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_strictly_on_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  type strictly_extends_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  val strictly_extends_decls_extends_part_globals :
    (kername * global_decl) list -> (kername * global_decl) list ->
    ((kername * global_decl) list, __) sigT -> kername -> (global_decl list,
    __) sigT

  val strictly_extends_decls_extends_part :
    global_env -> global_env -> ((kername * global_decl) list, __) sigT ->
    kername -> (global_decl list, __) sigT

  val strictly_extends_decls_extends_decls :
    global_env -> global_env -> strictly_extends_decls -> extends_decls

  val strictly_extends_decls_extends_strictly_on_decls :
    global_env -> global_env -> strictly_extends_decls ->
    extends_strictly_on_decls

  val extends_decls_extends :
    global_env -> global_env -> extends_decls -> extends

  val extends_strictly_on_decls_extends :
    global_env -> global_env -> extends_strictly_on_decls -> extends

  val strictly_extends_decls_extends_decls_subrel :
    (global_env, strictly_extends_decls, extends_decls) subrelation

  val strictly_extends_decls_extends_strictly_on_decls_subrel :
    (global_env, strictly_extends_decls, extends_strictly_on_decls)
    subrelation

  val extends_decls_extends_subrel :
    (global_env, extends_decls, extends) subrelation

  val extends_strictly_on_decls_extends_subrel :
    (global_env, extends_strictly_on_decls, extends) subrelation

  val strictly_extends_decls_extends_subrel :
    (global_env, strictly_extends_decls, extends) subrelation

  val strictly_extends_decls_refl :
    (global_env, strictly_extends_decls) rocq_Reflexive

  val extends_decls_refl : (global_env, extends_decls) rocq_Reflexive

  val extends_strictly_on_decls_refl :
    (global_env, extends_strictly_on_decls) rocq_Reflexive

  val extends_refl : (global_env, extends) rocq_Reflexive

  val extends_decls_part_globals_refl :
    global_declarations -> kername -> (global_decl list, __) sigT

  val extends_decls_part_refl :
    global_env -> kername -> (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_refl :
    global_declarations -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_refl :
    global_env -> ((kername * global_decl) list, __) sigT

  val extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    (kername -> (global_decl list, __) sigT) -> (kername -> (global_decl
    list, __) sigT) -> kername -> (global_decl list, __) sigT

  val extends_decls_part_trans :
    global_env -> global_env -> global_env -> (kername -> (global_decl list,
    __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername ->
    (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    ((kername * global_decl) list, __) sigT -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_trans :
    global_env -> global_env -> global_env -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT ->
    ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_trans :
    (global_env, strictly_extends_decls) rocq_Transitive

  val extends_decls_trans : (global_env, extends_decls) rocq_Transitive

  val extends_strictly_on_decls_trans :
    (global_env, extends_strictly_on_decls) rocq_Transitive

  val extends_trans : (global_env, extends) rocq_Transitive

  val declared_kername_set : global_declarations -> KernameSet.t

  val merge_globals :
    global_declarations -> global_declarations -> global_declarations

  val merge_global_envs : global_env -> global_env -> global_env

  val strictly_extends_decls_l_merge_globals :
    global_declarations -> global_declarations -> ((kername * global_decl)
    list, __) sigT

  val extends_l_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_strictly_on_decls_l_merge :
    global_env -> global_env -> extends_strictly_on_decls

  val extends_l_merge : global_env -> global_env -> extends

  val extends_r_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_r_merge : global_env -> global_env -> extends

  val primitive_constant : global_env -> prim_tag -> kername option

  val tImpl : Sort.t -> Sort.t -> T.term -> T.term -> T.term

  val array_uctx : name list * UnivConstraintSet.t

  type global_env_ext = global_env * universes_decl

  val fst_ctx : global_env_ext -> global_env

  val empty_ext : global_env -> global_env_ext

  type program = global_env * T.term

  val mkLambda_or_LetIn :
    (Sort.t, T.term) context_decl -> T.term -> Sort.t -> T.term -> T.term

  val type_of_lambda_or_LetIn :
    (Sort.t, T.term) context_decl -> (T.term * Sort.t) -> T.term * Sort.t

  val it_type_of_lambda_or_LetIn :
    context -> (T.term * Sort.t) -> T.term * Sort.t

  val it_mkLambda_or_LetIn : context -> T.term -> Sort.t -> T.term -> T.term

  val mkProd_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> T.term -> T.term

  val sort_of_prod_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> Sort.t

  val it_sort_of_prod : context -> Sort.t -> Sort.t

  val it_mkProd_or_LetIn : context -> Sort.t -> T.term -> T.term

  val app_spine_tel :
    (Sort.t, T.term) context_decl list -> Sort.t -> T.term -> T.term list ->
    T.term list -> T.app_annot list

  val app_spine :
    context -> Sort.t -> T.term -> T.term list -> T.app_annot list

  val reln :
    T.term list -> int -> (Sort.t, T.term) context_decl list -> T.term list

  val to_extended_list_k :
    (Sort.t, T.term) context_decl list -> int -> T.term list

  val to_extended_list : (Sort.t, T.term) context_decl list -> T.term list

  val reln_alt : int -> context -> T.term list

  val arities_body : one_inductive_body -> one_inductive_body

  val arities_decl : mutual_inductive_body -> mutual_inductive_body

  val arities_env :
    global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

  val map_mutual_inductive_body :
    (int -> T.term -> T.term) -> mutual_inductive_body ->
    mutual_inductive_body

  val projs :
    inductive -> int -> Instance.t -> T.term list -> Sort.t list -> int ->
    T.term list

  type ('p, 'ps) rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * T.term * T.term * T.term
     * T.term * 'ps * 'p * 'p

  val rocq_All_decls_rect :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  val rocq_All_decls_rec :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  val rocq_All_decls_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ((Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl) * ('a1, 'a2) rocq_All_decls

  val rocq_All_decls_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls, (Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl, ('a1, 'a2) rocq_All_decls_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls) rocq_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * T.term * T.term * 'ps * 'p * 'p

  val rocq_All_decls_alpha_rect :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  val rocq_All_decls_alpha_rec :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  val rocq_All_decls_alpha_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls_alpha -> ((Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl) * ('a1, 'a2) rocq_All_decls_alpha

  val rocq_All_decls_alpha_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls_alpha, (Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl, ('a1, 'a2) rocq_All_decls_alpha_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls_alpha) rocq_NoConfusionPackage

  val rocq_All_decls_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t ->
    Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls

  val rocq_All_decls_alpha_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls_alpha -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t
    -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls_alpha

  val rocq_All_decls_to_alpha :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ('a1, 'a2) rocq_All_decls_alpha

  type 'p rocq_All2_fold_over =
    ((Sort.t, T.term) context_decl, ((Sort.t, T.term) context_decl, (Sort.t,
    T.term) context_decl, 'p) rocq_All_over) rocq_All2_fold
 end) ->
 functor (TU:sig
  val destArity : E.context -> T.term -> (E.context * Sort.t) option
 end) ->
 functor (ET:sig
  type 'p on_def_type = 'p

  type 'p on_def_body = 'p

  type 'wf_term lift_wf_term = __ * 'wf_term

  type ('wf_term, 'wf_univ) lift_wfu_term = __ * ('wf_term * __)

  val lift_wfb_term : (T.term -> bool) -> E.judgment -> bool

  val lift_wfbu_term :
    (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> bool

  type ('checking, 'sorting) lift_sorting = __ * (Sort.t, 'sorting * __) sigT

  type 'typing lift_typing0 = ('typing, 'typing) lift_sorting

  type ('p, 'q) lift_typing_conj = ('p * 'q) lift_typing0

  val lift_wf_term_it_impl :
    T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
    Sort.t option -> relevance option -> relevance option -> 'a1 lift_wf_term
    -> __ -> ('a1 -> 'a2) -> 'a2 lift_wf_term

  val lift_wf_term_f_impl :
    T.term option -> T.term -> Sort.t option -> Sort.t option -> relevance
    option -> relevance option -> (T.term -> T.term) -> 'a1 lift_wf_term ->
    (T.term -> 'a1 -> 'a2) -> 'a2 lift_wf_term

  val lift_wf_term_impl :
    E.judgment -> 'a1 lift_wf_term -> (T.term -> 'a1 -> 'a2) -> 'a2
    lift_wf_term

  val lift_wf_wfb_term :
    (T.term -> bool) -> E.judgment -> __ lift_wf_term reflectT

  val lift_wfu_wfbu_term :
    (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> (__, __)
    lift_wfu_term reflectT

  val unlift_TermTyp :
    T.term -> T.term -> Sort.t option -> relevance option -> ('a1, 'a2)
    lift_sorting -> 'a1

  val unlift_TypUniv :
    T.term option -> T.term -> Sort.t -> relevance option -> ('a1, 'a2)
    lift_sorting -> 'a2

  val lift_sorting_extract :
    T.term option -> T.term -> relevance option -> ('a1, 'a2) lift_sorting ->
    ('a1, 'a2) lift_sorting

  val lift_sorting_forget_univ :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_forget_body :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_forget_rel :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_ex_it_impl_gen :
    T.term option -> T.term option -> T.term -> T.term -> relevance option ->
    relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> __ ->
    (Universe.t Sort.t_, 'a4 * __) sigT) -> ('a2, 'a4) lift_sorting

  val lift_sorting_it_impl_gen :
    T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
    relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) ->
    ('a2, 'a4) lift_sorting

  val lift_sorting_fu_it_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Sort.t -> Universe.t Sort.t_) -> ('a1, 'a3) lift_sorting
    -> __ -> ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_sorting_f_it_impl :
    E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> __ -> ('a3
    -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_sorting_it_impl :
    E.judgment -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) -> ('a2, 'a4)
    lift_sorting

  val lift_sorting_fu_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Universe.t Sort.t_ -> Universe.t Sort.t_) -> ('a1, 'a3)
    lift_sorting -> (T.term -> T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t ->
    'a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_typing_fu_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Sort.t -> Sort.t) -> 'a1 lift_typing0 -> (T.term -> T.term
    -> 'a1 -> 'a2) -> 'a2 lift_typing0

  val lift_sorting_f_impl :
    E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> (T.term ->
    T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
    lift_sorting

  val lift_typing_f_impl :
    E.judgment -> (T.term -> T.term) -> 'a1 lift_typing0 -> (T.term -> T.term
    -> 'a1 -> 'a2) -> 'a2 lift_typing0

  val lift_typing_map :
    (T.term -> T.term) -> E.judgment -> 'a1 lift_typing0 -> 'a1 lift_typing0

  val lift_typing_mapu :
    (T.term -> T.term) -> (Sort.t -> Sort.t) -> T.term option -> T.term ->
    Sort.t option -> relevance option -> 'a1 lift_typing0 -> 'a1 lift_typing0

  val lift_sorting_impl :
    E.judgment -> ('a1, 'a3) lift_sorting -> (T.term -> T.term -> 'a1 -> 'a2)
    -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_typing_impl :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) -> 'a2
    lift_typing0

  val lift_typing_subject :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) -> 'a2
    lift_wf_term

  val lift_typing_subjtyp :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2 * 'a2)
    -> (Sort.t -> 'a2 -> 'a3) -> ('a2, 'a3) lift_wfu_term

  type 'typing rocq_All_local_env =
  | Rocq_localenv_nil
  | Rocq_localenv_cons_abs of E.context * name binder_annot * Sort.t * 
     T.term * 'typing rocq_All_local_env * 'typing
  | Rocq_localenv_cons_def of E.context * name binder_annot * Sort.t * 
     T.term * T.term * 'typing rocq_All_local_env * 'typing

  val rocq_All_local_env_rect :
    'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
    rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
    binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
    'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2

  val rocq_All_local_env_rec :
    'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
    rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
    binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
    'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2

  type 'typing rocq_All_local_env_sig = 'typing rocq_All_local_env

  val rocq_All_local_env_sig_pack :
    E.context -> 'a1 rocq_All_local_env -> E.context * 'a1 rocq_All_local_env

  val rocq_All_local_env_Signature :
    E.context -> ('a1 rocq_All_local_env, E.context, 'a1
    rocq_All_local_env_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_local_env :
    (E.context * 'a1 rocq_All_local_env) rocq_NoConfusionPackage

  val localenv_cons :
    E.context -> name binder_annot -> T.term option -> T.term -> Sort.t ->
    'a1 rocq_All_local_env -> 'a1 -> 'a1 rocq_All_local_env

  val rocq_All_local_env_snoc :
    E.context -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_env ->
    'a1 -> 'a1 rocq_All_local_env

  val rocq_All_local_env_tip :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl ->
    'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1

  val rocq_All_local_env_ind1 :
    'a2 -> ((Sort.t, T.term) context_decl list -> (Sort.t, T.term)
    context_decl -> 'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env
    -> 'a2

  val rocq_All_local_env_All_fold :
    E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
    'a1) rocq_All_fold) iffT

  val rocq_All_local_env_map :
    (T.term -> T.term) -> E.context -> 'a1 rocq_All_local_env -> 'a1
    rocq_All_local_env

  val rocq_All_local_env_fold :
    (int -> T.term -> T.term) -> E.context -> ('a1 rocq_All_local_env, 'a1
    rocq_All_local_env) iffT

  val rocq_All_local_env_impl_gen :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> (Sort.t, T.term)
    context_decl -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_impl :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a1 ->
    'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_impl_ind :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a2
    rocq_All_local_env -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_skipn :
    E.context -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env

  val rocq_All_local_env_app_skipn :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env

  val rocq_All_local_env_nth_error :
    E.context -> int -> (Sort.t, T.term) context_decl -> 'a1
    rocq_All_local_env -> 'a1

  val rocq_All_local_env_cst :
    E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
    'a1) rocq_All) iffT

  type 'p rocq_All_local_rel = 'p rocq_All_local_env

  val rocq_All_local_rel_nil :
    (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel

  val rocq_All_local_rel_snoc :
    (Sort.t, T.term) context_decl list -> E.context -> (Sort.t, T.term)
    context_decl -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1 rocq_All_local_rel

  val rocq_All_local_rel_abs :
    (Sort.t, T.term) context_decl list -> E.context -> T.term -> name
    binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_def :
    (Sort.t, T.term) context_decl list -> E.context -> T.term -> T.term ->
    name binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_tip :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_rel -> 'a1
    rocq_All_local_rel * 'a1

  val rocq_All_local_rel_ind1 :
    (Sort.t, T.term) context_decl list -> 'a2 -> ((Sort.t, T.term)
    context_decl list -> (Sort.t, T.term) context_decl -> 'a2 -> 'a1 -> 'a2)
    -> E.context -> 'a1 rocq_All_local_rel -> 'a2

  val rocq_All_local_rel_local :
    E.context -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_rel

  val rocq_All_local_local_rel :
    E.context -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_env

  val rocq_All_local_app_rel :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
    rocq_All_local_rel

  val rocq_All_local_env_app_inv :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_app_inv :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel -> 'a1
    rocq_All_local_rel * 'a1 rocq_All_local_rel

  val rocq_All_local_env_app :
    E.context -> E.context -> 'a1 rocq_All_local_env -> 'a1
    rocq_All_local_rel -> 'a1 rocq_All_local_env

  val rocq_All_local_rel_app :
    (Sort.t, T.term) context_decl list -> E.context -> E.context -> 'a1
    rocq_All_local_rel -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_rel

  val rocq_All_local_env_prod_inv :
    E.context -> ('a1 * 'a2) rocq_All_local_env -> 'a1
    rocq_All_local_env * 'a2 rocq_All_local_env

  val rocq_All_local_env_lift_prod_inv :
    E.context -> ('a1 * 'a2) lift_typing0 rocq_All_local_env -> 'a1
    lift_typing0 rocq_All_local_env * 'a2 lift_typing0 rocq_All_local_env

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting =
  | Rocq_localenv_over_nil
  | Rocq_localenv_over_cons_abs of E.context * name binder_annot * Sort.t
     * T.term * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'sproperty
  | Rocq_localenv_over_cons_def of E.context * name binder_annot * Sort.t
     * T.term * T.term
     * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'cproperty * 'sproperty

  val rocq_All_local_env_over_sorting_rect :
    'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1, 'a2)
    lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a4
    -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term -> T.term
    -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a3
    -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
    -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5

  val rocq_All_local_env_over_sorting_rec :
    'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1, 'a2)
    lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a4
    -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term -> T.term
    -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a3
    -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
    -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting_sig =
    ('checking, 'sorting, 'cproperty, 'sproperty)
    rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_sig_pack :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting -> (E.context * ('a1, 'a2)
    lift_sorting rocq_All_local_env) * ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_Signature :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> (('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting, E.context * ('a1, 'a2)
    lift_sorting rocq_All_local_env, ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting_sig) rocq_Signature

  type ('typing, 'property) rocq_All_local_env_over =
    ('typing, 'typing, 'property, 'property) rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_2 :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting -> ('a1 * 'a3, 'a2 * 'a4)
    lift_sorting rocq_All_local_env

  type ('typing, 'p) on_wf_local_decl = __

  val nth_error_All_local_env_over :
    (Sort.t, T.term) context_decl list -> int -> (Sort.t, T.term)
    context_decl -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
    rocq_All_local_env_over -> ('a1, 'a2) rocq_All_local_env_over * ('a1,
    'a2) on_wf_local_decl

  val rocq_All_local_env_over_2 :
    E.context -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
    rocq_All_local_env_over -> ('a1, 'a2) lift_typing_conj rocq_All_local_env

  type 'typing ctx_inst =
  | Rocq_ctx_inst_nil
  | Rocq_ctx_inst_ass of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'typing ctx_inst
  | Rocq_ctx_inst_def of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst

  val ctx_inst_rect :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t ->
    T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 ->
    'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2

  val ctx_inst_rec :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t ->
    T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 ->
    'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2

  type 'typing ctx_inst_sig = 'typing ctx_inst

  val ctx_inst_sig_pack :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term
    list * E.context) * 'a1 ctx_inst

  val ctx_inst_Signature :
    E.context -> T.term list -> E.context -> ('a1 ctx_inst, T.term
    list * E.context, 'a1 ctx_inst_sig) rocq_Signature

  val rocq_NoConfusionPackage_ctx_inst :
    E.context -> ((T.term list * E.context) * 'a1 ctx_inst)
    rocq_NoConfusionPackage

  type ('typing, 'ptyping) ctx_inst_all =
  | Rocq_ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'ptyping * 'typing ctx_inst
     * ('typing, 'ptyping) ctx_inst_all
  | Rocq_ctx_inst_def_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst * ('typing, 'ptyping) ctx_inst_all

  type 'typing ctx_inst_all__O =
  | Rocq_ctx_inst_nil_all__O
  | Rocq_ctx_inst_ass_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing * 'typing ctx_inst
     * 'typing ctx_inst_all__O
  | Rocq_ctx_inst_def_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing ctx_inst * 'typing ctx_inst_all__O

  val ctx_inst_all_rect :
    E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
    'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) ->
    T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3

  val ctx_inst_all_rect__O :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
    -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> T.term
    list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

  val ctx_inst_all_rec :
    E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
    'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) ->
    T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3

  val ctx_inst_all_rec__O :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
    -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> T.term
    list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

  val ctx_inst_all_forall :
    (E.context -> T.term -> T.term -> 'a1 -> 'a2) -> E.context -> T.term list
    -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all

  val ctx_inst_all_forall__O :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> 'a1
    ctx_inst_all__O

  val ctx_inst_impl_gen :
    E.context -> T.term list -> E.context -> __ list -> (__, __ ctx_inst)
    sigT -> (T.term -> T.term -> (__, __) rocq_All -> 'a1) -> (__, __
    ctx_inst) rocq_All -> 'a1 ctx_inst

  val ctx_inst_impl :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term ->
    T.term -> 'a1 -> 'a2) -> 'a2 ctx_inst

  val option_default_size : ('a1 -> 'a2 -> size) -> 'a1 option -> __ -> size

  val lift_sorting_size_gen :
    (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size) ->
    int -> E.judgment -> ('a1, 'a2) lift_sorting -> size

  val lift_sorting_size_gen_impl :
    (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size) ->
    E.judgment -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 -> __
    -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
    lift_sorting

  val on_def_type_size_gen :
    (E.context -> T.term -> Sort.t -> 'a2 -> size) -> int -> E.context ->
    (Sort.t, T.term) def -> ('a1, 'a2) lift_sorting on_def_type -> size

  val on_def_body_size_gen :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> int -> (Sort.t, T.term) context_decl list ->
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) def -> ('a1, 'a2)
    lift_sorting on_def_body -> size

  val lift_sorting_size_impl :
    E.judgment -> (T.term -> T.term -> 'a1 -> int) -> (T.term -> Sort.t ->
    'a2 -> size) -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 -> __
    -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
    lift_sorting

  val lift_typing_size_impl :
    E.judgment -> (T.term -> T.term -> 'a1 -> int) -> 'a1 lift_typing0 ->
    (T.term -> T.term -> 'a1 -> __ -> 'a2) -> 'a2 lift_typing0

  val rocq_All_local_env_size_gen :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> size -> E.context -> ('a1, 'a2) lift_sorting
    rocq_All_local_env -> size

  val rocq_All_local_env_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context -> ('a1, 'a1)
    lift_sorting rocq_All_local_env -> size

  val rocq_All_local_rel_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context -> E.context
    -> 'a1 lift_typing0 rocq_All_local_rel -> size

  val rocq_All_local_env_sorting_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> E.context -> ('a1, 'a2) lift_sorting
    rocq_All_local_env -> size

  val rocq_All_local_rel_sorting_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> (Sort.t, T.term) context_decl list -> E.context
    -> ('a1, 'a2) lift_sorting rocq_All_local_rel -> size
 end) ->
 struct
  type 'p rocq_All_decls_alpha_pb =
  | Rocq_all_decls_alpha_vass of name binder_annot * name binder_annot
     * T.term * T.term * Sort.t * Sort.t * 'p
  | Rocq_all_decls_alpha_vdef of name binder_annot * name binder_annot
     * T.term * T.term * T.term * T.term * Sort.t * Sort.t * 'p * 'p

  (** val rocq_All_decls_alpha_pb_rect :
      conv_pb -> (name binder_annot -> name binder_annot -> T.term -> T.term
      -> Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot ->
      name binder_annot -> T.term -> T.term -> T.term -> T.term -> Sort.t ->
      Sort.t -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, T.term)
      context_decl -> (Sort.t, T.term) context_decl -> 'a1
      rocq_All_decls_alpha_pb -> 'a2 **)

  let rocq_All_decls_alpha_pb_rect _ all_decls_alpha_vass all_decls_alpha_vdef _ _ = function
  | Rocq_all_decls_alpha_vass (na, na', t0, t', s, s', eqt) ->
    all_decls_alpha_vass na na' t0 t' s s' __ __ eqt
  | Rocq_all_decls_alpha_vdef (na, na', b, t0, b', t', s, s', eqb, eqt) ->
    all_decls_alpha_vdef na na' b t0 b' t' s s' __ __ eqb eqt

  (** val rocq_All_decls_alpha_pb_rec :
      conv_pb -> (name binder_annot -> name binder_annot -> T.term -> T.term
      -> Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot ->
      name binder_annot -> T.term -> T.term -> T.term -> T.term -> Sort.t ->
      Sort.t -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, T.term)
      context_decl -> (Sort.t, T.term) context_decl -> 'a1
      rocq_All_decls_alpha_pb -> 'a2 **)

  let rocq_All_decls_alpha_pb_rec _ all_decls_alpha_vass all_decls_alpha_vdef _ _ = function
  | Rocq_all_decls_alpha_vass (na, na', t0, t', s, s', eqt) ->
    all_decls_alpha_vass na na' t0 t' s s' __ __ eqt
  | Rocq_all_decls_alpha_vdef (na, na', b, t0, b', t', s, s', eqb, eqt) ->
    all_decls_alpha_vdef na na' b t0 b' t' s s' __ __ eqb eqt

  type 'p rocq_All_decls_alpha_pb_sig = 'p rocq_All_decls_alpha_pb

  (** val rocq_All_decls_alpha_pb_sig_pack :
      conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
      context_decl -> 'a1 rocq_All_decls_alpha_pb -> ((Sort.t, T.term)
      context_decl * (Sort.t, T.term) context_decl) * 'a1
      rocq_All_decls_alpha_pb **)

  let rocq_All_decls_alpha_pb_sig_pack _ x x0 all_decls_alpha_pb_var =
    (x,x0),all_decls_alpha_pb_var

  (** val rocq_All_decls_alpha_pb_Signature :
      conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
      context_decl -> ('a1 rocq_All_decls_alpha_pb, (Sort.t, T.term)
      context_decl * (Sort.t, T.term) context_decl, 'a1
      rocq_All_decls_alpha_pb_sig) rocq_Signature **)

  let rocq_All_decls_alpha_pb_Signature =
    rocq_All_decls_alpha_pb_sig_pack

  (** val rocq_NoConfusionPackage_All_decls_alpha_pb :
      conv_pb -> (((Sort.t, T.term) context_decl * (Sort.t, T.term)
      context_decl) * 'a1 rocq_All_decls_alpha_pb) rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_All_decls_alpha_pb _ =
    Build_NoConfusionPackage

  type 'cumul_gen cumul_pb_decls = 'cumul_gen rocq_All_decls_alpha_pb

  type 'cumul_gen cumul_pb_context =
    ((Sort.t, T.term) context_decl, 'cumul_gen cumul_pb_decls) rocq_All2_fold

  type 'cumul_gen cumul_ctx_rel =
    ((Sort.t, T.term) context_decl, 'cumul_gen cumul_pb_decls) rocq_All2_fold

  (** val rocq_All_decls_alpha_pb_impl :
      conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
      context_decl -> (conv_pb -> T.term -> T.term -> T.term -> 'a1 -> 'a2)
      -> 'a1 rocq_All_decls_alpha_pb -> 'a2 rocq_All_decls_alpha_pb **)

  let rocq_All_decls_alpha_pb_impl pb _ _ x = function
  | Rocq_all_decls_alpha_vass (na, na', t0, t', s, s', eqt) ->
    Rocq_all_decls_alpha_vass (na, na', t0, t', s, s',
      (x pb t0 t' (T.tSort s) eqt))
  | Rocq_all_decls_alpha_vdef (na, na', b, t0, b', t', s, s', eqb, eqt) ->
    Rocq_all_decls_alpha_vdef (na, na', b, t0, b', t', s, s',
      (x Conv b b' t0 eqb), (x pb t0 t' (T.tSort s) eqt))
 end

module GlobalMaps =
 functor (T:Environment.Term) ->
 functor (E:sig
  type judgment = (Sort.t, T.term) judgment_

  val vass : aname -> Sort.t -> T.term -> (Sort.t, T.term) context_decl

  val vdef :
    aname -> Sort.t -> T.term -> T.term -> (Sort.t, T.term) context_decl

  type context = (Sort.t, T.term) context_decl list

  type mark_context = relevance list

  val marks_of_context : context -> mark_context

  val lift_decl :
    int -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val lift_context : int -> int -> context -> context

  val subst_context : T.term list -> int -> context -> context

  val subst_decl :
    T.term list -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
    context_decl

  val subst_telescope : T.term list -> int -> context -> context

  val subst_instance_decl : (Sort.t, T.term) context_decl rocq_UnivSubst

  val subst_instance_context : context rocq_UnivSubst

  val set_binder_name :
    aname -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl

  val context_assumptions : context -> int

  val is_assumption_context : context -> bool

  val smash_context : context -> context -> context

  val extended_subst : context -> int -> T.term list

  val expand_lets_k : context -> int -> T.term -> T.term

  val expand_lets : context -> T.term -> T.term

  val expand_lets_k_ctx : context -> int -> context -> context

  val expand_lets_ctx : context -> context -> context

  val fix_context : (Sort.t, T.term) mfixpoint -> context

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : T.term list; cstr_type : T.term;
                            cstr_arity : int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> T.term list

  val cstr_type : constructor_body -> T.term

  val cstr_arity : constructor_body -> int

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : T.term; proj_sort : Sort.t }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> T.term

  val proj_sort : projection_body -> Sort.t

  val map_constructor_body :
    int -> (int -> T.term -> T.term) -> constructor_body -> constructor_body

  val map_projection_body :
    int -> (int -> T.term -> T.term) -> projection_body -> projection_body

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : T.term;
                              ind_type_sort : Sort.t;
                              ind_kelim : allowed_eliminations option;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> T.term

  val ind_type_sort : one_inductive_body -> Sort.t

  val ind_kelim : one_inductive_body -> allowed_eliminations option

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  val map_one_inductive_body :
    int -> (int -> T.term -> T.term) -> one_inductive_body ->
    one_inductive_body

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = { cst_type : T.term; cst_body : T.term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  val cst_type : constant_body -> T.term

  val cst_body : constant_body -> T.term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  val map_constant_body : (T.term -> T.term) -> constant_body -> constant_body

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  val global_decl_rect :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val global_decl_rec :
    (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
    -> 'a1

  val rocq_NoConfusionPackage_global_decl :
    global_decl rocq_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Environment.Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Environment.Retroknowledge.t

  val empty_global_env : global_env

  val add_global_decl : global_env -> (kername * global_decl) -> global_env

  val set_declarations : global_env -> global_declarations -> global_env

  val lookup_global : global_declarations -> kername -> global_decl option

  val lookup_env : global_env -> kername -> global_decl option

  val lookup_globals : global_declarations -> kername -> global_decl list

  val lookup_envs : global_env -> kername -> global_decl list

  type extends = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_decls = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_strictly_on_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  type strictly_extends_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  val strictly_extends_decls_extends_part_globals :
    (kername * global_decl) list -> (kername * global_decl) list ->
    ((kername * global_decl) list, __) sigT -> kername -> (global_decl list,
    __) sigT

  val strictly_extends_decls_extends_part :
    global_env -> global_env -> ((kername * global_decl) list, __) sigT ->
    kername -> (global_decl list, __) sigT

  val strictly_extends_decls_extends_decls :
    global_env -> global_env -> strictly_extends_decls -> extends_decls

  val strictly_extends_decls_extends_strictly_on_decls :
    global_env -> global_env -> strictly_extends_decls ->
    extends_strictly_on_decls

  val extends_decls_extends :
    global_env -> global_env -> extends_decls -> extends

  val extends_strictly_on_decls_extends :
    global_env -> global_env -> extends_strictly_on_decls -> extends

  val strictly_extends_decls_extends_decls_subrel :
    (global_env, strictly_extends_decls, extends_decls) subrelation

  val strictly_extends_decls_extends_strictly_on_decls_subrel :
    (global_env, strictly_extends_decls, extends_strictly_on_decls)
    subrelation

  val extends_decls_extends_subrel :
    (global_env, extends_decls, extends) subrelation

  val extends_strictly_on_decls_extends_subrel :
    (global_env, extends_strictly_on_decls, extends) subrelation

  val strictly_extends_decls_extends_subrel :
    (global_env, strictly_extends_decls, extends) subrelation

  val strictly_extends_decls_refl :
    (global_env, strictly_extends_decls) rocq_Reflexive

  val extends_decls_refl : (global_env, extends_decls) rocq_Reflexive

  val extends_strictly_on_decls_refl :
    (global_env, extends_strictly_on_decls) rocq_Reflexive

  val extends_refl : (global_env, extends) rocq_Reflexive

  val extends_decls_part_globals_refl :
    global_declarations -> kername -> (global_decl list, __) sigT

  val extends_decls_part_refl :
    global_env -> kername -> (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_refl :
    global_declarations -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_refl :
    global_env -> ((kername * global_decl) list, __) sigT

  val extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    (kername -> (global_decl list, __) sigT) -> (kername -> (global_decl
    list, __) sigT) -> kername -> (global_decl list, __) sigT

  val extends_decls_part_trans :
    global_env -> global_env -> global_env -> (kername -> (global_decl list,
    __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername ->
    (global_decl list, __) sigT

  val strictly_extends_decls_part_globals_trans :
    global_declarations -> global_declarations -> global_declarations ->
    ((kername * global_decl) list, __) sigT -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_part_trans :
    global_env -> global_env -> global_env -> ((kername * global_decl) list,
    __) sigT -> ((kername * global_decl) list, __) sigT ->
    ((kername * global_decl) list, __) sigT

  val strictly_extends_decls_trans :
    (global_env, strictly_extends_decls) rocq_Transitive

  val extends_decls_trans : (global_env, extends_decls) rocq_Transitive

  val extends_strictly_on_decls_trans :
    (global_env, extends_strictly_on_decls) rocq_Transitive

  val extends_trans : (global_env, extends) rocq_Transitive

  val declared_kername_set : global_declarations -> KernameSet.t

  val merge_globals :
    global_declarations -> global_declarations -> global_declarations

  val merge_global_envs : global_env -> global_env -> global_env

  val strictly_extends_decls_l_merge_globals :
    global_declarations -> global_declarations -> ((kername * global_decl)
    list, __) sigT

  val extends_l_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_strictly_on_decls_l_merge :
    global_env -> global_env -> extends_strictly_on_decls

  val extends_l_merge : global_env -> global_env -> extends

  val extends_r_merge_globals :
    global_declarations -> global_declarations -> kername -> (global_decl
    list, __) sigT

  val extends_r_merge : global_env -> global_env -> extends

  val primitive_constant : global_env -> prim_tag -> kername option

  val tImpl : Sort.t -> Sort.t -> T.term -> T.term -> T.term

  val array_uctx : name list * UnivConstraintSet.t

  type global_env_ext = global_env * universes_decl

  val fst_ctx : global_env_ext -> global_env

  val empty_ext : global_env -> global_env_ext

  type program = global_env * T.term

  val mkLambda_or_LetIn :
    (Sort.t, T.term) context_decl -> T.term -> Sort.t -> T.term -> T.term

  val type_of_lambda_or_LetIn :
    (Sort.t, T.term) context_decl -> (T.term * Sort.t) -> T.term * Sort.t

  val it_type_of_lambda_or_LetIn :
    context -> (T.term * Sort.t) -> T.term * Sort.t

  val it_mkLambda_or_LetIn : context -> T.term -> Sort.t -> T.term -> T.term

  val mkProd_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> T.term -> T.term

  val sort_of_prod_or_LetIn :
    (Sort.t, T.term) context_decl -> Sort.t -> Sort.t

  val it_sort_of_prod : context -> Sort.t -> Sort.t

  val it_mkProd_or_LetIn : context -> Sort.t -> T.term -> T.term

  val app_spine_tel :
    (Sort.t, T.term) context_decl list -> Sort.t -> T.term -> T.term list ->
    T.term list -> T.app_annot list

  val app_spine :
    context -> Sort.t -> T.term -> T.term list -> T.app_annot list

  val reln :
    T.term list -> int -> (Sort.t, T.term) context_decl list -> T.term list

  val to_extended_list_k :
    (Sort.t, T.term) context_decl list -> int -> T.term list

  val to_extended_list : (Sort.t, T.term) context_decl list -> T.term list

  val reln_alt : int -> context -> T.term list

  val arities_body : one_inductive_body -> one_inductive_body

  val arities_decl : mutual_inductive_body -> mutual_inductive_body

  val arities_env :
    global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

  val map_mutual_inductive_body :
    (int -> T.term -> T.term) -> mutual_inductive_body ->
    mutual_inductive_body

  val projs :
    inductive -> int -> Instance.t -> T.term list -> Sort.t list -> int ->
    T.term list

  type ('p, 'ps) rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * T.term * T.term * T.term
     * T.term * 'ps * 'p * 'p

  val rocq_All_decls_rect :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  val rocq_All_decls_rec :
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a2
    -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
    T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  val rocq_All_decls_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ((Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl) * ('a1, 'a2) rocq_All_decls

  val rocq_All_decls_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls, (Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl, ('a1, 'a2) rocq_All_decls_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls) rocq_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * T.term * T.term * 'ps * 'p * 'p

  val rocq_All_decls_alpha_rect :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  val rocq_All_decls_alpha_rec :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term ->
    T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term
    -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> 'a3

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  val rocq_All_decls_alpha_sig_pack :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls_alpha -> ((Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl) * ('a1, 'a2) rocq_All_decls_alpha

  val rocq_All_decls_alpha_Signature :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> (('a1,
    'a2) rocq_All_decls_alpha, (Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl, ('a1, 'a2) rocq_All_decls_alpha_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha :
    (((Sort.t, T.term) context_decl * (Sort.t, T.term) context_decl) * ('a1,
    'a2) rocq_All_decls_alpha) rocq_NoConfusionPackage

  val rocq_All_decls_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t ->
    Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls

  val rocq_All_decls_alpha_impl :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a3) rocq_All_decls_alpha -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t
    -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls_alpha

  val rocq_All_decls_to_alpha :
    (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
    'a2) rocq_All_decls -> ('a1, 'a2) rocq_All_decls_alpha

  type 'p rocq_All2_fold_over =
    ((Sort.t, T.term) context_decl, ((Sort.t, T.term) context_decl, (Sort.t,
    T.term) context_decl, 'p) rocq_All_over) rocq_All2_fold
 end) ->
 functor (TU:sig
  val destArity : E.context -> T.term -> (E.context * Sort.t) option
 end) ->
 functor (ET:sig
  type 'p on_def_type = 'p

  type 'p on_def_body = 'p

  type 'wf_term lift_wf_term = __ * 'wf_term

  type ('wf_term, 'wf_univ) lift_wfu_term = __ * ('wf_term * __)

  val lift_wfb_term : (T.term -> bool) -> E.judgment -> bool

  val lift_wfbu_term :
    (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> bool

  type ('checking, 'sorting) lift_sorting = __ * (Sort.t, 'sorting * __) sigT

  type 'typing lift_typing0 = ('typing, 'typing) lift_sorting

  type ('p, 'q) lift_typing_conj = ('p * 'q) lift_typing0

  val lift_wf_term_it_impl :
    T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
    Sort.t option -> relevance option -> relevance option -> 'a1 lift_wf_term
    -> __ -> ('a1 -> 'a2) -> 'a2 lift_wf_term

  val lift_wf_term_f_impl :
    T.term option -> T.term -> Sort.t option -> Sort.t option -> relevance
    option -> relevance option -> (T.term -> T.term) -> 'a1 lift_wf_term ->
    (T.term -> 'a1 -> 'a2) -> 'a2 lift_wf_term

  val lift_wf_term_impl :
    E.judgment -> 'a1 lift_wf_term -> (T.term -> 'a1 -> 'a2) -> 'a2
    lift_wf_term

  val lift_wf_wfb_term :
    (T.term -> bool) -> E.judgment -> __ lift_wf_term reflectT

  val lift_wfu_wfbu_term :
    (T.term -> bool) -> (Sort.t -> bool) -> E.judgment -> (__, __)
    lift_wfu_term reflectT

  val unlift_TermTyp :
    T.term -> T.term -> Sort.t option -> relevance option -> ('a1, 'a2)
    lift_sorting -> 'a1

  val unlift_TypUniv :
    T.term option -> T.term -> Sort.t -> relevance option -> ('a1, 'a2)
    lift_sorting -> 'a2

  val lift_sorting_extract :
    T.term option -> T.term -> relevance option -> ('a1, 'a2) lift_sorting ->
    ('a1, 'a2) lift_sorting

  val lift_sorting_forget_univ :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_forget_body :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_forget_rel :
    T.term option -> T.term -> Sort.t option -> relevance option -> ('a1,
    'a2) lift_sorting -> ('a1, 'a2) lift_sorting

  val lift_sorting_ex_it_impl_gen :
    T.term option -> T.term option -> T.term -> T.term -> relevance option ->
    relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> __ ->
    (Universe.t Sort.t_, 'a4 * __) sigT) -> ('a2, 'a4) lift_sorting

  val lift_sorting_it_impl_gen :
    T.term option -> T.term option -> T.term -> T.term -> Sort.t option ->
    relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) ->
    ('a2, 'a4) lift_sorting

  val lift_sorting_fu_it_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Sort.t -> Universe.t Sort.t_) -> ('a1, 'a3) lift_sorting
    -> __ -> ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_sorting_f_it_impl :
    E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> __ -> ('a3
    -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_sorting_it_impl :
    E.judgment -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) -> ('a2, 'a4)
    lift_sorting

  val lift_sorting_fu_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Universe.t Sort.t_ -> Universe.t Sort.t_) -> ('a1, 'a3)
    lift_sorting -> (T.term -> T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t ->
    'a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_typing_fu_impl :
    T.term option -> T.term -> Sort.t option -> relevance option -> (T.term
    -> T.term) -> (Sort.t -> Sort.t) -> 'a1 lift_typing0 -> (T.term -> T.term
    -> 'a1 -> 'a2) -> 'a2 lift_typing0

  val lift_sorting_f_impl :
    E.judgment -> (T.term -> T.term) -> ('a1, 'a3) lift_sorting -> (T.term ->
    T.term -> 'a1 -> 'a2) -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
    lift_sorting

  val lift_typing_f_impl :
    E.judgment -> (T.term -> T.term) -> 'a1 lift_typing0 -> (T.term -> T.term
    -> 'a1 -> 'a2) -> 'a2 lift_typing0

  val lift_typing_map :
    (T.term -> T.term) -> E.judgment -> 'a1 lift_typing0 -> 'a1 lift_typing0

  val lift_typing_mapu :
    (T.term -> T.term) -> (Sort.t -> Sort.t) -> T.term option -> T.term ->
    Sort.t option -> relevance option -> 'a1 lift_typing0 -> 'a1 lift_typing0

  val lift_sorting_impl :
    E.judgment -> ('a1, 'a3) lift_sorting -> (T.term -> T.term -> 'a1 -> 'a2)
    -> (T.term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) lift_sorting

  val lift_typing_impl :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) -> 'a2
    lift_typing0

  val lift_typing_subject :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2) -> 'a2
    lift_wf_term

  val lift_typing_subjtyp :
    E.judgment -> 'a1 lift_typing0 -> (T.term -> T.term -> 'a1 -> 'a2 * 'a2)
    -> (Sort.t -> 'a2 -> 'a3) -> ('a2, 'a3) lift_wfu_term

  type 'typing rocq_All_local_env =
  | Rocq_localenv_nil
  | Rocq_localenv_cons_abs of E.context * name binder_annot * Sort.t * 
     T.term * 'typing rocq_All_local_env * 'typing
  | Rocq_localenv_cons_def of E.context * name binder_annot * Sort.t * 
     T.term * T.term * 'typing rocq_All_local_env * 'typing

  val rocq_All_local_env_rect :
    'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
    rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
    binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
    'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2

  val rocq_All_local_env_rec :
    'a2 -> (E.context -> name binder_annot -> Sort.t -> T.term -> 'a1
    rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) -> (E.context -> name
    binder_annot -> Sort.t -> T.term -> T.term -> 'a1 rocq_All_local_env ->
    'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env -> 'a2

  type 'typing rocq_All_local_env_sig = 'typing rocq_All_local_env

  val rocq_All_local_env_sig_pack :
    E.context -> 'a1 rocq_All_local_env -> E.context * 'a1 rocq_All_local_env

  val rocq_All_local_env_Signature :
    E.context -> ('a1 rocq_All_local_env, E.context, 'a1
    rocq_All_local_env_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_local_env :
    (E.context * 'a1 rocq_All_local_env) rocq_NoConfusionPackage

  val localenv_cons :
    E.context -> name binder_annot -> T.term option -> T.term -> Sort.t ->
    'a1 rocq_All_local_env -> 'a1 -> 'a1 rocq_All_local_env

  val rocq_All_local_env_snoc :
    E.context -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_env ->
    'a1 -> 'a1 rocq_All_local_env

  val rocq_All_local_env_tip :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl ->
    'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1

  val rocq_All_local_env_ind1 :
    'a2 -> ((Sort.t, T.term) context_decl list -> (Sort.t, T.term)
    context_decl -> 'a2 -> 'a1 -> 'a2) -> E.context -> 'a1 rocq_All_local_env
    -> 'a2

  val rocq_All_local_env_All_fold :
    E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
    'a1) rocq_All_fold) iffT

  val rocq_All_local_env_map :
    (T.term -> T.term) -> E.context -> 'a1 rocq_All_local_env -> 'a1
    rocq_All_local_env

  val rocq_All_local_env_fold :
    (int -> T.term -> T.term) -> E.context -> ('a1 rocq_All_local_env, 'a1
    rocq_All_local_env) iffT

  val rocq_All_local_env_impl_gen :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> (Sort.t, T.term)
    context_decl -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_impl :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a1 ->
    'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_impl_ind :
    E.context -> 'a1 rocq_All_local_env -> (E.context -> E.judgment -> 'a2
    rocq_All_local_env -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env

  val rocq_All_local_env_skipn :
    E.context -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env

  val rocq_All_local_env_app_skipn :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> int -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env

  val rocq_All_local_env_nth_error :
    E.context -> int -> (Sort.t, T.term) context_decl -> 'a1
    rocq_All_local_env -> 'a1

  val rocq_All_local_env_cst :
    E.context -> ('a1 rocq_All_local_env, ((Sort.t, T.term) context_decl,
    'a1) rocq_All) iffT

  type 'p rocq_All_local_rel = 'p rocq_All_local_env

  val rocq_All_local_rel_nil :
    (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel

  val rocq_All_local_rel_snoc :
    (Sort.t, T.term) context_decl list -> E.context -> (Sort.t, T.term)
    context_decl -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1 rocq_All_local_rel

  val rocq_All_local_rel_abs :
    (Sort.t, T.term) context_decl list -> E.context -> T.term -> name
    binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_def :
    (Sort.t, T.term) context_decl list -> E.context -> T.term -> T.term ->
    name binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1 -> 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_tip :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> (Sort.t, T.term) context_decl -> 'a1 rocq_All_local_rel -> 'a1
    rocq_All_local_rel * 'a1

  val rocq_All_local_rel_ind1 :
    (Sort.t, T.term) context_decl list -> 'a2 -> ((Sort.t, T.term)
    context_decl list -> (Sort.t, T.term) context_decl -> 'a2 -> 'a1 -> 'a2)
    -> E.context -> 'a1 rocq_All_local_rel -> 'a2

  val rocq_All_local_rel_local :
    E.context -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_rel

  val rocq_All_local_local_rel :
    E.context -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_env

  val rocq_All_local_app_rel :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
    rocq_All_local_rel

  val rocq_All_local_env_app_inv :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> 'a1 rocq_All_local_env -> 'a1 rocq_All_local_env * 'a1
    rocq_All_local_rel

  val rocq_All_local_rel_app_inv :
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) context_decl list
    -> (Sort.t, T.term) context_decl list -> 'a1 rocq_All_local_rel -> 'a1
    rocq_All_local_rel * 'a1 rocq_All_local_rel

  val rocq_All_local_env_app :
    E.context -> E.context -> 'a1 rocq_All_local_env -> 'a1
    rocq_All_local_rel -> 'a1 rocq_All_local_env

  val rocq_All_local_rel_app :
    (Sort.t, T.term) context_decl list -> E.context -> E.context -> 'a1
    rocq_All_local_rel -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_rel

  val rocq_All_local_env_prod_inv :
    E.context -> ('a1 * 'a2) rocq_All_local_env -> 'a1
    rocq_All_local_env * 'a2 rocq_All_local_env

  val rocq_All_local_env_lift_prod_inv :
    E.context -> ('a1 * 'a2) lift_typing0 rocq_All_local_env -> 'a1
    lift_typing0 rocq_All_local_env * 'a2 lift_typing0 rocq_All_local_env

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting =
  | Rocq_localenv_over_nil
  | Rocq_localenv_over_cons_abs of E.context * name binder_annot * Sort.t
     * T.term * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'sproperty
  | Rocq_localenv_over_cons_def of E.context * name binder_annot * Sort.t
     * T.term * T.term
     * ('checking, 'sorting) lift_sorting rocq_All_local_env
     * ('checking, 'sorting, 'cproperty, 'sproperty)
       rocq_All_local_env_over_sorting
     * ('checking, 'sorting) lift_sorting * 'cproperty * 'sproperty

  val rocq_All_local_env_over_sorting_rect :
    'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1, 'a2)
    lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a4
    -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term -> T.term
    -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a3
    -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
    -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5

  val rocq_All_local_env_over_sorting_rec :
    'a5 -> (E.context -> name binder_annot -> Sort.t -> T.term -> ('a1, 'a2)
    lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a4
    -> 'a5) -> (E.context -> name binder_annot -> Sort.t -> T.term -> T.term
    -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting -> 'a3
    -> 'a4 -> 'a5) -> E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
    -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5

  type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting_sig =
    ('checking, 'sorting, 'cproperty, 'sproperty)
    rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_sig_pack :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting -> (E.context * ('a1, 'a2)
    lift_sorting rocq_All_local_env) * ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_Signature :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> (('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting, E.context * ('a1, 'a2)
    lift_sorting rocq_All_local_env, ('a1, 'a2, 'a3, 'a4)
    rocq_All_local_env_over_sorting_sig) rocq_Signature

  type ('typing, 'property) rocq_All_local_env_over =
    ('typing, 'typing, 'property, 'property) rocq_All_local_env_over_sorting

  val rocq_All_local_env_over_sorting_2 :
    E.context -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2,
    'a3, 'a4) rocq_All_local_env_over_sorting -> ('a1 * 'a3, 'a2 * 'a4)
    lift_sorting rocq_All_local_env

  type ('typing, 'p) on_wf_local_decl = __

  val nth_error_All_local_env_over :
    (Sort.t, T.term) context_decl list -> int -> (Sort.t, T.term)
    context_decl -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
    rocq_All_local_env_over -> ('a1, 'a2) rocq_All_local_env_over * ('a1,
    'a2) on_wf_local_decl

  val rocq_All_local_env_over_2 :
    E.context -> 'a1 lift_typing0 rocq_All_local_env -> ('a1, 'a2)
    rocq_All_local_env_over -> ('a1, 'a2) lift_typing_conj rocq_All_local_env

  type 'typing ctx_inst =
  | Rocq_ctx_inst_nil
  | Rocq_ctx_inst_ass of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'typing ctx_inst
  | Rocq_ctx_inst_def of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst

  val ctx_inst_rect :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t ->
    T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 ->
    'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2

  val ctx_inst_rec :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a1 ctx_inst -> 'a2 -> 'a2) -> (aname -> Sort.t ->
    T.term -> T.term -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2 ->
    'a2) -> T.term list -> E.context -> 'a1 ctx_inst -> 'a2

  type 'typing ctx_inst_sig = 'typing ctx_inst

  val ctx_inst_sig_pack :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term
    list * E.context) * 'a1 ctx_inst

  val ctx_inst_Signature :
    E.context -> T.term list -> E.context -> ('a1 ctx_inst, T.term
    list * E.context, 'a1 ctx_inst_sig) rocq_Signature

  val rocq_NoConfusionPackage_ctx_inst :
    E.context -> ((T.term list * E.context) * 'a1 ctx_inst)
    rocq_NoConfusionPackage

  type ('typing, 'ptyping) ctx_inst_all =
  | Rocq_ctx_inst_nil_all
  | Rocq_ctx_inst_ass_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing * 'ptyping * 'typing ctx_inst
     * ('typing, 'ptyping) ctx_inst_all
  | Rocq_ctx_inst_def_all of aname * Sort.t * T.term * T.term * T.term list
     * E.context * 'typing ctx_inst * ('typing, 'ptyping) ctx_inst_all

  type 'typing ctx_inst_all__O =
  | Rocq_ctx_inst_nil_all__O
  | Rocq_ctx_inst_ass_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing * 'typing ctx_inst
     * 'typing ctx_inst_all__O
  | Rocq_ctx_inst_def_all__O of aname * Sort.t * T.term * T.term
     * T.term list * E.context * 'typing ctx_inst * 'typing ctx_inst_all__O

  val ctx_inst_all_rect :
    E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
    'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) ->
    T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3

  val ctx_inst_all_rect__O :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
    -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> T.term
    list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

  val ctx_inst_all_rec :
    E.context -> 'a3 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> 'a2 -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
    'a3 -> 'a3) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) ->
    T.term list -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all -> 'a3

  val ctx_inst_all_rec__O :
    E.context -> 'a2 -> (aname -> Sort.t -> T.term -> T.term -> T.term list
    -> E.context -> 'a1 -> __ -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2
    -> 'a2) -> (aname -> Sort.t -> T.term -> T.term -> T.term list ->
    E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> T.term
    list -> E.context -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

  val ctx_inst_all_forall :
    (E.context -> T.term -> T.term -> 'a1 -> 'a2) -> E.context -> T.term list
    -> E.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all

  val ctx_inst_all_forall__O :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> 'a1
    ctx_inst_all__O

  val ctx_inst_impl_gen :
    E.context -> T.term list -> E.context -> __ list -> (__, __ ctx_inst)
    sigT -> (T.term -> T.term -> (__, __) rocq_All -> 'a1) -> (__, __
    ctx_inst) rocq_All -> 'a1 ctx_inst

  val ctx_inst_impl :
    E.context -> T.term list -> E.context -> 'a1 ctx_inst -> (T.term ->
    T.term -> 'a1 -> 'a2) -> 'a2 ctx_inst

  val option_default_size : ('a1 -> 'a2 -> size) -> 'a1 option -> __ -> size

  val lift_sorting_size_gen :
    (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size) ->
    int -> E.judgment -> ('a1, 'a2) lift_sorting -> size

  val lift_sorting_size_gen_impl :
    (T.term -> T.term -> 'a1 -> size) -> (T.term -> Sort.t -> 'a2 -> size) ->
    E.judgment -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 -> __
    -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
    lift_sorting

  val on_def_type_size_gen :
    (E.context -> T.term -> Sort.t -> 'a2 -> size) -> int -> E.context ->
    (Sort.t, T.term) def -> ('a1, 'a2) lift_sorting on_def_type -> size

  val on_def_body_size_gen :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> int -> (Sort.t, T.term) context_decl list ->
    (Sort.t, T.term) context_decl list -> (Sort.t, T.term) def -> ('a1, 'a2)
    lift_sorting on_def_body -> size

  val lift_sorting_size_impl :
    E.judgment -> (T.term -> T.term -> 'a1 -> int) -> (T.term -> Sort.t ->
    'a2 -> size) -> ('a1, 'a2) lift_sorting -> (T.term -> T.term -> 'a1 -> __
    -> 'a3) -> (T.term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
    lift_sorting

  val lift_typing_size_impl :
    E.judgment -> (T.term -> T.term -> 'a1 -> int) -> 'a1 lift_typing0 ->
    (T.term -> T.term -> 'a1 -> __ -> 'a2) -> 'a2 lift_typing0

  val rocq_All_local_env_size_gen :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> size -> E.context -> ('a1, 'a2) lift_sorting
    rocq_All_local_env -> size

  val rocq_All_local_env_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context -> ('a1, 'a1)
    lift_sorting rocq_All_local_env -> size

  val rocq_All_local_rel_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> E.context -> E.context
    -> 'a1 lift_typing0 rocq_All_local_rel -> size

  val rocq_All_local_env_sorting_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> E.context -> ('a1, 'a2) lift_sorting
    rocq_All_local_env -> size

  val rocq_All_local_rel_sorting_size :
    (E.context -> T.term -> T.term -> 'a1 -> size) -> (E.context -> T.term ->
    Sort.t -> 'a2 -> size) -> (Sort.t, T.term) context_decl list -> E.context
    -> ('a1, 'a2) lift_sorting rocq_All_local_rel -> size
 end) ->
 functor (C:sig
  type 'p rocq_All_decls_alpha_pb =
  | Rocq_all_decls_alpha_vass of name binder_annot * name binder_annot
     * T.term * T.term * Sort.t * Sort.t * 'p
  | Rocq_all_decls_alpha_vdef of name binder_annot * name binder_annot
     * T.term * T.term * T.term * T.term * Sort.t * Sort.t * 'p * 'p

  val rocq_All_decls_alpha_pb_rect :
    conv_pb -> (name binder_annot -> name binder_annot -> T.term -> T.term ->
    Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot -> name
    binder_annot -> T.term -> T.term -> T.term -> T.term -> Sort.t -> Sort.t
    -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> 'a1 rocq_All_decls_alpha_pb -> 'a2

  val rocq_All_decls_alpha_pb_rec :
    conv_pb -> (name binder_annot -> name binder_annot -> T.term -> T.term ->
    Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot -> name
    binder_annot -> T.term -> T.term -> T.term -> T.term -> Sort.t -> Sort.t
    -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, T.term) context_decl ->
    (Sort.t, T.term) context_decl -> 'a1 rocq_All_decls_alpha_pb -> 'a2

  type 'p rocq_All_decls_alpha_pb_sig = 'p rocq_All_decls_alpha_pb

  val rocq_All_decls_alpha_pb_sig_pack :
    conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl
    -> 'a1 rocq_All_decls_alpha_pb -> ((Sort.t, T.term)
    context_decl * (Sort.t, T.term) context_decl) * 'a1
    rocq_All_decls_alpha_pb

  val rocq_All_decls_alpha_pb_Signature :
    conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl
    -> ('a1 rocq_All_decls_alpha_pb, (Sort.t, T.term) context_decl * (Sort.t,
    T.term) context_decl, 'a1 rocq_All_decls_alpha_pb_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha_pb :
    conv_pb -> (((Sort.t, T.term) context_decl * (Sort.t, T.term)
    context_decl) * 'a1 rocq_All_decls_alpha_pb) rocq_NoConfusionPackage

  type 'cumul_gen cumul_pb_decls = 'cumul_gen rocq_All_decls_alpha_pb

  type 'cumul_gen cumul_pb_context =
    ((Sort.t, T.term) context_decl, 'cumul_gen cumul_pb_decls) rocq_All2_fold

  type 'cumul_gen cumul_ctx_rel =
    ((Sort.t, T.term) context_decl, 'cumul_gen cumul_pb_decls) rocq_All2_fold

  val rocq_All_decls_alpha_pb_impl :
    conv_pb -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl
    -> (conv_pb -> T.term -> T.term -> T.term -> 'a1 -> 'a2) -> 'a1
    rocq_All_decls_alpha_pb -> 'a2 rocq_All_decls_alpha_pb
 end) ->
 functor (L:sig
  val lookup_constant_gen :
    (kername -> E.global_decl option) -> kername -> E.constant_body option

  val lookup_constant : E.global_env -> kername -> E.constant_body option

  val lookup_minductive_gen :
    (kername -> E.global_decl option) -> kername -> E.mutual_inductive_body
    option

  val lookup_minductive :
    E.global_env -> kername -> E.mutual_inductive_body option

  val lookup_inductive_gen :
    (kername -> E.global_decl option) -> inductive ->
    (E.mutual_inductive_body * E.one_inductive_body) option

  val lookup_inductive :
    E.global_env -> inductive ->
    (E.mutual_inductive_body * E.one_inductive_body) option

  val lookup_constructor_gen :
    (kername -> E.global_decl option) -> inductive -> int ->
    ((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body)
    option

  val lookup_constructor :
    E.global_env -> inductive -> int ->
    ((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body)
    option

  val lookup_projection_gen :
    (kername -> E.global_decl option) -> projection ->
    (((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body) * E.projection_body)
    option

  val lookup_projection :
    E.global_env -> projection ->
    (((E.mutual_inductive_body * E.one_inductive_body) * E.constructor_body) * E.projection_body)
    option

  val on_udecl_decl : (universes_decl -> 'a1) -> E.global_decl -> 'a1

  val universes_decl_of_decl : E.global_decl -> universes_decl

  val global_levels : ContextSet.t -> LevelSet.t

  val global_constraints : E.global_env -> UnivConstraintSet.t

  val global_uctx : E.global_env -> ContextSet.t

  val global_ext_levels : E.global_env_ext -> LevelSet.t

  val global_ext_constraints : E.global_env_ext -> UnivConstraintSet.t

  val global_ext_uctx : E.global_env_ext -> ContextSet.t

  val wf_universe_dec : E.global_env_ext -> Universe.t -> bool

  val wf_sort_dec : checker_flags -> E.global_env_ext -> Sort.t -> bool

  val declared_ind_declared_constructors :
    checker_flags -> E.global_env -> inductive -> E.mutual_inductive_body ->
    E.one_inductive_body -> (E.constructor_body, __) rocq_Alli
 end) ->
 struct
  type 'positivityReduction positivity_red = 'positivityReduction

  type 'p on_context = 'p ET.rocq_All_local_env

  type 'p type_local_ctx = __

  type 'p sorts_local_ctx = __

  type 'p on_type = 'p

  type 'p on_type_rel = 'p

  (** val univs_ext_constraints :
      UnivConstraintSet.t -> universes_decl -> UnivConstraintSet.t **)

  let univs_ext_constraints univs _UU03c6_ =
    UnivConstraintSet.union (constraints_of_udecl _UU03c6_) univs

  (** val ind_realargs : E.one_inductive_body -> int **)

  let ind_realargs o =
    match TU.destArity [] (E.ind_type o) with
    | Some p -> let (ctx, _) = p in length (E.smash_context [] ctx)
    | None -> 0

  (** val abstract_ind_instance : E.mutual_inductive_body -> Instance.t **)

  let abstract_ind_instance mdecl =
    Instance.of_level_instance (abstract_instance (E.ind_universes mdecl))

  (** val no_block_occ : kername -> E.context -> T.term -> bool **)

  let no_block_occ kn _UU0393_ t0 =
    (&&) (T.closedn (length _UU0393_) t0) (T.no_ind_occ kn t0)

  type 'positivity_reduction positive_cstr_arg =
  | Rocq_pos_arg_closed of T.term
  | Rocq_pos_arg_concl of T.term list * inductive * E.one_inductive_body
     * (T.term, __) rocq_All
  | Rocq_pos_arg_let of aname * Sort.t * T.term * T.term * T.term * T.term
     * 'positivity_reduction positive_cstr_arg
  | Rocq_pos_arg_ass of aname * Sort.t * Sort.t * T.term * T.term
     * 'positivity_reduction positive_cstr_arg
  | Rocq_pos_arg_red of T.term * T.term
     * 'positivity_reduction positivity_red
     * 'positivity_reduction positive_cstr_arg

  (** val positive_cstr_arg_rect :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
      T.term -> __ -> 'a2) -> (E.context -> T.term list -> inductive ->
      E.one_inductive_body -> __ -> (T.term, __) rocq_All -> __ -> 'a2) ->
      (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term
      -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (E.context -> aname ->
      Sort.t -> Sort.t -> T.term -> T.term -> __ -> 'a1 positive_cstr_arg ->
      'a2 -> 'a2) -> (E.context -> T.term -> T.term -> 'a1 positivity_red ->
      'a1 positive_cstr_arg -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
      positive_cstr_arg -> 'a2 **)

  let rec positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl pos_arg_let pos_arg_ass pos_arg_red _UU0393_ _ = function
  | Rocq_pos_arg_closed ty -> pos_arg_closed _UU0393_ ty __
  | Rocq_pos_arg_concl (l, ind, idecl, a) ->
    pos_arg_concl _UU0393_ l ind idecl __ a __
  | Rocq_pos_arg_let (na, s, b, ty, ty', t0, p0) ->
    pos_arg_let _UU0393_ na s b ty ty' t0 p0
      (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red _UU0393_
        (T.subst (b :: []) 0 ty') p0)
  | Rocq_pos_arg_ass (na, sA, sB, ty, ty', p0) ->
    pos_arg_ass _UU0393_ na sA sB ty ty' __ p0
      (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red ((E.vass na sA ty) :: _UU0393_)
        ty' p0)
  | Rocq_pos_arg_red (ty, ty', p0, p1) ->
    pos_arg_red _UU0393_ ty ty' p0 p1
      (positive_cstr_arg_rect _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red _UU0393_ ty' p1)

  (** val positive_cstr_arg_rec :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
      T.term -> __ -> 'a2) -> (E.context -> T.term list -> inductive ->
      E.one_inductive_body -> __ -> (T.term, __) rocq_All -> __ -> 'a2) ->
      (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term
      -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (E.context -> aname ->
      Sort.t -> Sort.t -> T.term -> T.term -> __ -> 'a1 positive_cstr_arg ->
      'a2 -> 'a2) -> (E.context -> T.term -> T.term -> 'a1 positivity_red ->
      'a1 positive_cstr_arg -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
      positive_cstr_arg -> 'a2 **)

  let rec positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl pos_arg_let pos_arg_ass pos_arg_red _UU0393_ _ = function
  | Rocq_pos_arg_closed ty -> pos_arg_closed _UU0393_ ty __
  | Rocq_pos_arg_concl (l, ind, idecl, a) ->
    pos_arg_concl _UU0393_ l ind idecl __ a __
  | Rocq_pos_arg_let (na, s, b, ty, ty', t0, p0) ->
    pos_arg_let _UU0393_ na s b ty ty' t0 p0
      (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red _UU0393_
        (T.subst (b :: []) 0 ty') p0)
  | Rocq_pos_arg_ass (na, sA, sB, ty, ty', p0) ->
    pos_arg_ass _UU0393_ na sA sB ty ty' __ p0
      (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red ((E.vass na sA ty) :: _UU0393_)
        ty' p0)
  | Rocq_pos_arg_red (ty, ty', p0, p1) ->
    pos_arg_red _UU0393_ ty ty' p0 p1
      (positive_cstr_arg_rec _UU03a3_ kn mdecl pos_arg_closed pos_arg_concl
        pos_arg_let pos_arg_ass pos_arg_red _UU0393_ ty' p1)

  type 'positivity_reduction positive_cstr =
  | Rocq_pos_concl of T.term list * (T.term, __) rocq_All
  | Rocq_pos_let of aname * Sort.t * T.term * T.term * T.term * T.term
     * 'positivity_reduction positive_cstr
  | Rocq_pos_ass of aname * Sort.t * Sort.t * T.term * T.term
     * 'positivity_reduction positive_cstr_arg
     * 'positivity_reduction positive_cstr

  (** val positive_cstr_rect :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      (E.context -> T.term list -> (T.term, __) rocq_All -> 'a2) ->
      (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term
      -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t ->
      Sort.t -> T.term -> T.term -> 'a1 positive_cstr_arg -> 'a1
      positive_cstr -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
      positive_cstr -> 'a2 **)

  let rec positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass _UU0393_ _ = function
  | Rocq_pos_concl (l, a) -> pos_concl _UU0393_ l a
  | Rocq_pos_let (na, s, b, ty, ty', t0, p0) ->
    pos_let _UU0393_ na s b ty ty' t0 p0
      (positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
        _UU0393_ (T.subst (b :: []) 0 ty') p0)
  | Rocq_pos_ass (na, sA, sB, ty, ty', p0, p1) ->
    pos_ass _UU0393_ na sA sB ty ty' p0 p1
      (positive_cstr_rect _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
        ((E.vass na sA ty) :: _UU0393_) ty' p1)

  (** val positive_cstr_rec :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      (E.context -> T.term list -> (T.term, __) rocq_All -> 'a2) ->
      (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term
      -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t ->
      Sort.t -> T.term -> T.term -> 'a1 positive_cstr_arg -> 'a1
      positive_cstr -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
      positive_cstr -> 'a2 **)

  let rec positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass _UU0393_ _ = function
  | Rocq_pos_concl (l, a) -> pos_concl _UU0393_ l a
  | Rocq_pos_let (na, s, b, ty, ty', t0, p0) ->
    pos_let _UU0393_ na s b ty ty' t0 p0
      (positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
        _UU0393_ (T.subst (b :: []) 0 ty') p0)
  | Rocq_pos_ass (na, sA, sB, ty, ty', p0, p1) ->
    pos_ass _UU0393_ na sA sB ty ty' p0 p1
      (positive_cstr_rec _UU03a3_ kn mdecl i pos_concl pos_let pos_ass
        ((E.vass na sA ty) :: _UU0393_) ty' p1)

  (** val lift_level : int -> Level.t_ -> Level.t_ **)

  let lift_level n l = match l with
  | Level.Rocq_lvar k -> Level.Rocq_lvar ((+) n k)
  | _ -> l

  (** val on_fst : ('a1 -> 'a1) -> ('a1 * 'a2) -> 'a1 * 'a2 **)

  let on_fst f x =
    ((f (fst x)), (snd x))

  (** val lift_universe : int -> Universe.t -> Universe.t **)

  let lift_universe n u =
    Universe.map (on_fst (lift_level n)) u

  (** val lift_instance : int -> Universe.t list -> Universe.t list **)

  let lift_instance n l =
    map (lift_universe n) l

  (** val lift_constraint :
      int -> ((Universe.t * ConstraintType.t) * Universe.t) ->
      (Universe.t * ConstraintType.t) * Universe.t **)

  let lift_constraint n = function
  | (p, l') ->
    let (l, r) = p in (((lift_universe n l), r), (lift_universe n l'))

  (** val lift_constraints :
      int -> UnivConstraintSet.t -> UnivConstraintSet.t **)

  let lift_constraints n cstrs =
    UnivConstraintSet.fold (fun elt acc ->
      UnivConstraintSet.add (lift_constraint n elt) acc) cstrs
      UnivConstraintSet.empty

  (** val level_var_instance : int -> name list -> LevelInstance.t **)

  let level_var_instance n inst =
    mapi_rec (fun i _ -> Level.Rocq_lvar i) inst n

  (** val cstr_concl :
      kername -> E.mutual_inductive_body -> int -> E.constructor_body ->
      T.term **)

  let cstr_concl kn mdecl i cdecl =
    T.tInd { inductive_mind = kn; inductive_ind = i }
      (abstract_ind_instance mdecl)
      (app
        (E.to_extended_list_k (E.ind_params mdecl)
          (length (E.cstr_args cdecl)))
        (E.cstr_indices cdecl))

  type ('positivity_reduction, 'p) on_constructor = { on_ctype : 'p
                                                                 on_type_rel;
                                                      on_cargs : 'p
                                                                 sorts_local_ctx;
                                                      on_cindices : 'p
                                                                    ET.ctx_inst;
                                                      on_ctype_positive : 
                                                      'positivity_reduction
                                                      positive_cstr }

  (** val on_ctype :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list
      -> ('a1, 'a2) on_constructor -> 'a2 on_type_rel **)

  let on_ctype _ _ _ _ _ _ _ _ o =
    o.on_ctype

  (** val on_cargs :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list
      -> ('a1, 'a2) on_constructor -> 'a2 sorts_local_ctx **)

  let on_cargs _ _ _ _ _ _ _ _ o =
    o.on_cargs

  (** val on_cindices :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list
      -> ('a1, 'a2) on_constructor -> 'a2 ET.ctx_inst **)

  let on_cindices _ _ _ _ _ _ _ _ o =
    o.on_cindices

  (** val on_ctype_positive :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list
      -> ('a1, 'a2) on_constructor -> 'a1 positive_cstr **)

  let on_ctype_positive _ _ _ _ _ _ _ _ o =
    o.on_ctype_positive

  type ('positivity_reduction, 'p) on_constructors =
    (E.constructor_body, Sort.t list, ('positivity_reduction, 'p)
    on_constructor) rocq_All2

  type on_projections =
    (E.projection_body, __) rocq_Alli
    (* singleton inductive, whose constructor was Build_on_projections *)

  (** val on_projs :
      E.mutual_inductive_body -> kername -> int -> E.one_inductive_body ->
      E.context -> E.constructor_body -> on_projections ->
      (E.projection_body, __) rocq_Alli **)

  let on_projs _ _ _ _ _ _ o =
    o

  type constructor_univs = Sort.t list

  (** val constructor_fields_are_proofs : E.constructor_body -> bool **)

  let constructor_fields_are_proofs cd =
    forallb (fun d ->
      match d.decl_body with
      | Some _ -> true
      | None ->
        (match d.decl_name.binder_relevance with
         | Relevant -> false
         | Irrelevant -> true))
      (E.cstr_args cd)

  (** val elim_sort_sprop_ind :
      recursivity_kind -> constructor_univs list -> allowed_eliminations **)

  let elim_sort_sprop_ind _ = function
  | [] -> IntoAny
  | s :: l ->
    (match l with
     | [] -> if forallb Sort.is_sprop s then IntoAny else IntoSProp
     | _ :: _ -> IntoSProp)

  (** val elim_sort_prop_ind :
      recursivity_kind -> constructor_univs list -> allowed_eliminations **)

  let elim_sort_prop_ind _ = function
  | [] -> IntoAny
  | s :: l ->
    (match l with
     | [] -> if forallb Sort.is_propositional s then IntoAny else IntoProp
     | _ :: _ -> IntoProp)

  type check_ind_sorts = __ * __

  type ('positivity_reduction, 'p) on_ind_body = { onArity : 'p on_type_rel;
                                                   ind_cunivs : constructor_univs
                                                                list;
                                                   onConstructors : ('positivity_reduction,
                                                                    'p)
                                                                    on_constructors;
                                                   onProjections : __;
                                                   ind_sorts : check_ind_sorts }

  (** val onArity :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> ('a1, 'a2) on_ind_body -> 'a2 on_type_rel **)

  let onArity _ _ _ _ _ o =
    o.onArity

  (** val ind_cunivs :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> ('a1, 'a2) on_ind_body -> constructor_univs list **)

  let ind_cunivs _ _ _ _ _ o =
    o.ind_cunivs

  (** val onConstructors :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> ('a1, 'a2) on_ind_body -> ('a1, 'a2)
      on_constructors **)

  let onConstructors _ _ _ _ _ o =
    o.onConstructors

  (** val onProjections :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> ('a1, 'a2) on_ind_body -> __ **)

  let onProjections _ _ _ _ _ o =
    o.onProjections

  (** val ind_sorts :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
      E.one_inductive_body -> ('a1, 'a2) on_ind_body -> check_ind_sorts **)

  let ind_sorts _ _ _ _ _ o =
    o.ind_sorts

  type ('positivity_reduction, 'p) on_inductive = { onInductives : (E.one_inductive_body,
                                                                   ('positivity_reduction,
                                                                   'p)
                                                                   on_ind_body)
                                                                   rocq_Alli;
                                                    onParams : 'p on_context }

  (** val onInductives :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> ('a1, 'a2)
      on_inductive -> (E.one_inductive_body, ('a1, 'a2) on_ind_body) rocq_Alli **)

  let onInductives _ _ _ o =
    o.onInductives

  (** val onParams :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> ('a1, 'a2)
      on_inductive -> 'a2 on_context **)

  let onParams _ _ _ o =
    o.onParams

  type 'p on_constant_decl = 'p

  type ('positivity_reduction, 'p) on_global_decl = __

  type ('positivity_reduction, 'p) on_global_decls_data =
    ('positivity_reduction, 'p) on_global_decl
    (* singleton inductive, whose constructor was Build_on_global_decls_data *)

  (** val udecl :
      ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations
      -> kername -> E.global_decl -> ('a1, 'a2) on_global_decls_data ->
      universes_decl **)

  let udecl _ _ _ _ d _ =
    L.universes_decl_of_decl d

  (** val on_global_decl_d :
      ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations
      -> kername -> E.global_decl -> ('a1, 'a2) on_global_decls_data -> ('a1,
      'a2) on_global_decl **)

  let on_global_decl_d _ _ _ _ _ o =
    o

  type ('positivity_reduction, 'p) on_global_decls =
  | Rocq_globenv_nil
  | Rocq_globenv_decl of E.global_declarations * kername * E.global_decl
     * ('positivity_reduction, 'p) on_global_decls
     * ('positivity_reduction, 'p) on_global_decls_data

  (** val on_global_decls_rect :
      ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
      (E.global_declarations -> kername -> E.global_decl -> ('a1, 'a2)
      on_global_decls -> 'a3 -> ('a1, 'a2) on_global_decls_data -> 'a3) ->
      E.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3 **)

  let rec on_global_decls_rect univs retro globenv_nil globenv_decl _ = function
  | Rocq_globenv_nil -> globenv_nil
  | Rocq_globenv_decl (_UU03a3_, kn, d, o0, o1) ->
    globenv_decl _UU03a3_ kn d o0
      (on_global_decls_rect univs retro globenv_nil globenv_decl _UU03a3_ o0)
      o1

  (** val on_global_decls_rec :
      ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
      (E.global_declarations -> kername -> E.global_decl -> ('a1, 'a2)
      on_global_decls -> 'a3 -> ('a1, 'a2) on_global_decls_data -> 'a3) ->
      E.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3 **)

  let rec on_global_decls_rec univs retro globenv_nil globenv_decl _ = function
  | Rocq_globenv_nil -> globenv_nil
  | Rocq_globenv_decl (_UU03a3_, kn, d, o0, o1) ->
    globenv_decl _UU03a3_ kn d o0
      (on_global_decls_rec univs retro globenv_nil globenv_decl _UU03a3_ o0)
      o1

  type ('positivity_reduction, 'p) on_global_decls_sig =
    ('positivity_reduction, 'p) on_global_decls

  (** val on_global_decls_sig_pack :
      ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations
      -> ('a1, 'a2) on_global_decls -> E.global_declarations * ('a1, 'a2)
      on_global_decls **)

  let on_global_decls_sig_pack _ _ x on_global_decls_var =
    x,on_global_decls_var

  (** val on_global_decls_Signature :
      ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations
      -> (('a1, 'a2) on_global_decls, E.global_declarations, ('a1, 'a2)
      on_global_decls_sig) rocq_Signature **)

  let on_global_decls_Signature =
    on_global_decls_sig_pack

  type ('positivity_reduction, 'p) on_global_env =
    __ * ('positivity_reduction, 'p) on_global_decls

  type ('positivity_reduction, 'p) on_global_env_ext =
    ('positivity_reduction, 'p) on_global_env * __

  (** val on_global_env_ext_empty_ext :
      checker_flags -> E.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
      on_global_env_ext **)

  let on_global_env_ext_empty_ext _ _ h =
    (h, __)

  (** val type_local_ctx_impl_gen :
      checker_flags -> E.global_env_ext -> E.context -> E.context -> Sort.t
      -> __ list -> (__, __ type_local_ctx) sigT -> (E.context -> E.judgment
      -> (__, __) rocq_All -> 'a1) -> (__, __ type_local_ctx) rocq_All -> 'a1
      type_local_ctx **)

  let rec type_local_ctx_impl_gen cf _UU03a3_ _UU0393_ _UU0394_ u args hexists hP hPQ =
    match _UU0394_ with
    | [] -> Obj.magic __ _UU0393_ hPQ hP hexists
    | a :: l0 ->
      let iH_UU0394_ = fun h1 _UU0393_0 h2 h ->
        type_local_ctx_impl_gen cf _UU03a3_ _UU0393_0 l0 u args (Rocq_existT
          (__, h2)) h1 h
      in
      let iH_UU0394_0 = fun _UU0393_0 h2 -> iH_UU0394_ hP _UU0393_0 h2 in
      let Rocq_existT (_, y) = hexists in
      let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
        decl_type0; decl_sort = decl_sort0 } = a
      in
      (match decl_body0 with
       | Some t0 ->
         let (t1, _) = Obj.magic y in
         Obj.magic
           ((iH_UU0394_0 _UU0393_ t1
              (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                let (t2, _) = x in t2))),
           (hP (app_context _UU0393_ l0) { j_term = (Some t0); j_typ =
             decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
             decl_name0.binder_relevance) }
             (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
               let (_, x0) = x in x0))))
       | None ->
         let (t0, _) = Obj.magic y in
         Obj.magic
           ((iH_UU0394_0 _UU0393_ t0
              (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                let (t1, _) = x in t1))),
           ((hP (app_context _UU0393_ l0) { j_term = None; j_typ =
              decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
              decl_name0.binder_relevance) }
              (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                let (_, p) = x in let (x0, _) = p in x0))),
           __)))

  (** val type_local_ctx_impl :
      checker_flags -> E.global_env_ext -> E.global_env_ext -> E.context ->
      E.context -> Sort.t -> 'a1 type_local_ctx -> (E.context -> E.judgment
      -> 'a1 -> 'a2) -> 'a2 type_local_ctx **)

  let type_local_ctx_impl _ _ _ _UU0393_ _UU0394_ _ hP =
    let rec f = function
    | [] -> Obj.magic __
    | a :: l0 ->
      (fun _UU0393_0 _ hP0 x ->
        let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
          decl_type0; decl_sort = decl_sort0 } = a
        in
        (match decl_body0 with
         | Some t0 ->
           let (t1, p) = Obj.magic hP0 in
           Obj.magic ((f l0 _UU0393_0 __ t1 x),
             (x (app_context _UU0393_0 l0) { j_term = (Some t0); j_typ =
               decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
               decl_name0.binder_relevance) } p))
         | None ->
           let (t0, p) = Obj.magic hP0 in
           Obj.magic ((f l0 _UU0393_0 __ t0 x),
             (let (a0, _) = p in
              ((x (app_context _UU0393_0 l0) { j_term = None; j_typ =
                 decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
                 decl_name0.binder_relevance) } a0),
              __)))))
    in f _UU0394_ _UU0393_ __ hP

  (** val sorts_local_ctx_impl_gen :
      E.global_env_ext -> E.context -> E.context -> Sort.t list -> __ list ->
      (__, __ sorts_local_ctx) sigT -> (E.context -> E.judgment -> (__, __)
      rocq_All -> 'a1) -> (__, __ sorts_local_ctx) rocq_All -> 'a1
      sorts_local_ctx **)

  let rec sorts_local_ctx_impl_gen _UU03a3_ _UU0393_ _UU0394_ u args hexists hP hPQ =
    match _UU0394_ with
    | [] -> let Rocq_existT (_, y) = hexists in y
    | a :: l0 ->
      let iH_UU0394_ = fun h1 _UU0393_0 u0 h2 h ->
        sorts_local_ctx_impl_gen _UU03a3_ _UU0393_0 l0 u0 args (Rocq_existT
          (__, h2)) h1 h
      in
      let iH_UU0394_0 = fun _UU0393_0 u0 h2 -> iH_UU0394_ hP _UU0393_0 u0 h2
      in
      let Rocq_existT (_, y) = hexists in
      let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
        decl_type0; decl_sort = decl_sort0 } = a
      in
      (match decl_body0 with
       | Some t0 ->
         let (s, _) = Obj.magic y in
         Obj.magic
           ((iH_UU0394_0 _UU0393_ u s
              (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                let (s0, _) = x in s0))),
           (hP (app_context _UU0393_ l0) { j_term = (Some t0); j_typ =
             decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
             decl_name0.binder_relevance) }
             (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
               let (_, x0) = x in x0))))
       | None ->
         (match u with
          | [] -> Obj.magic __ hPQ y
          | _ :: l ->
            let (s, _) = Obj.magic y in
            Obj.magic
              ((iH_UU0394_0 _UU0393_ l s
                 (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                   let (s0, _) = x in s0))),
              ((hP (app_context _UU0393_ l0) { j_term = None; j_typ =
                 decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
                 decl_name0.binder_relevance) }
                 (rocq_All_impl args (Obj.magic hPQ) (fun _ x ->
                   let (_, p) = x in let (x0, _) = p in x0))),
              __))))

  (** val sorts_local_ctx_impl :
      E.global_env_ext -> E.global_env_ext -> E.context -> E.context ->
      Sort.t list -> 'a1 sorts_local_ctx -> (E.context -> E.judgment -> 'a1
      -> 'a2) -> 'a2 sorts_local_ctx **)

  let rec sorts_local_ctx_impl _UU03a3_ _UU03a3_' _UU0393_ _UU0394_ u hP hPQ =
    match _UU0394_ with
    | [] -> hP
    | a :: l0 ->
      let { decl_name = decl_name0; decl_body = decl_body0; decl_type =
        decl_type0; decl_sort = decl_sort0 } = a
      in
      (match decl_body0 with
       | Some t0 ->
         let (s, p) = Obj.magic hP in
         Obj.magic
           ((sorts_local_ctx_impl _UU03a3_ _UU03a3_' _UU0393_ l0 u s hPQ),
           (hPQ (app_context _UU0393_ l0) { j_term = (Some t0); j_typ =
             decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
             decl_name0.binder_relevance) } p))
       | None ->
         (match u with
          | [] -> Obj.magic __ hP
          | _ :: l ->
            let (s, p) = Obj.magic hP in
            Obj.magic
              ((sorts_local_ctx_impl _UU03a3_ _UU03a3_' _UU0393_ l0 l s hPQ),
              (let (a0, _) = p in
               ((hPQ (app_context _UU0393_ l0) { j_term = None; j_typ =
                  decl_type0; j_univ = (Some decl_sort0); j_rel = (Some
                  decl_name0.binder_relevance) } a0),
               __)))))

  (** val positive_cstr_arg_red_impl :
      E.global_env_ext -> E.global_env_ext -> kername ->
      E.mutual_inductive_body -> E.context -> T.term -> (E.context -> T.term
      -> T.term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
      positive_cstr_arg -> 'a1 positive_cstr_arg **)

  let rec positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl _UU0393_ _ hr = function
  | Rocq_pos_arg_let (na, s, b, ty, ty', t0, p0) ->
    Rocq_pos_arg_let (na, s, b, ty, ty', t0,
      (positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl _UU0393_
        (T.subst (b :: []) 0 ty') hr p0))
  | Rocq_pos_arg_ass (na, sA, sB, ty, ty', p0) ->
    Rocq_pos_arg_ass (na, sA, sB, ty, ty',
      (positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl
        ((E.vass na sA ty) :: _UU0393_) ty' hr p0))
  | Rocq_pos_arg_red (ty, ty', p0, p1) ->
    Rocq_pos_arg_red (ty, ty', (hr _UU0393_ ty ty' p0),
      (positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl _UU0393_ ty' hr
        p1))
  | x -> x

  (** val positive_cstr_red_impl :
      E.global_env_ext -> E.global_env_ext -> kername ->
      E.mutual_inductive_body -> int -> E.context -> T.term -> (E.context ->
      T.term -> T.term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
      positive_cstr -> 'a1 positive_cstr **)

  let rec positive_cstr_red_impl _UU03a3_ _UU03a3_' kn mdecl i _UU0393_ _ hr = function
  | Rocq_pos_concl (l, a) -> Rocq_pos_concl (l, a)
  | Rocq_pos_let (na, s, b, ty, ty', t0, p0) ->
    Rocq_pos_let (na, s, b, ty, ty', t0,
      (positive_cstr_red_impl _UU03a3_ _UU03a3_' kn mdecl i _UU0393_
        (T.subst (b :: []) 0 ty') hr p0))
  | Rocq_pos_ass (na, sA, sB, ty, ty', p0, p1) ->
    Rocq_pos_ass (na, sA, sB, ty, ty',
      (positive_cstr_arg_red_impl _UU03a3_ _UU03a3_' kn mdecl _UU0393_ ty hr
        p0),
      (positive_cstr_red_impl _UU03a3_ _UU03a3_' kn mdecl i
        ((E.vass na sA ty) :: _UU0393_) ty' hr p1))

  (** val on_global_decl_impl_full :
      checker_flags -> E.global_env_ext -> E.global_env_ext -> kername ->
      E.global_decl -> (E.context -> E.judgment -> 'a2 -> 'a3) ->
      (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> 'a2 ->
      'a3) -> (E.context -> T.term -> T.term -> 'a1 positivity_red -> 'a1
      positivity_red) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3)
      on_global_decl **)

  let on_global_decl_impl_full _ _UU03a3_ _UU03a3_' kn d xP xPar xr xv =
    match d with
    | E.ConstantDecl c ->
      Obj.magic xP [] { j_term = (E.cst_body c); j_typ = (E.cst_type c);
        j_univ = None; j_rel = (Some (E.cst_relevance c)) } xv
    | E.InductiveDecl m ->
      let { onInductives = onInductives0; onParams = onParams0 } =
        Obj.magic xv
      in
      Obj.magic { onInductives =
        (rocq_Alli_impl (E.ind_bodies m) 0 onInductives0 (fun n x x0 ->
          { onArity =
          (xP [] { j_term = None; j_typ = (E.ind_type x); j_univ = None;
            j_rel = (Some (relevance_of_family Sort.Rocq_fType)) } x0.onArity);
          ind_cunivs = x0.ind_cunivs; onConstructors =
          (let x1 = x0.onConstructors in
           rocq_All2_impl (E.ind_ctors x) x0.ind_cunivs x1 (fun x2 y x3 ->
             let { on_ctype = on_ctype0; on_cargs = on_cargs0; on_cindices =
               on_cindices0; on_ctype_positive = on_ctype_positive0 } = x3
             in
             { on_ctype =
             (xPar m [] { j_term = None; j_typ = (E.cstr_type x2); j_univ =
               None; j_rel = (Some (E.ind_relevance x)) } __ on_ctype0);
             on_cargs =
             (sorts_local_ctx_impl (E.arities_env _UU03a3_ kn m)
               (E.arities_env _UU03a3_' kn m) (E.ind_params m)
               (E.cstr_args x2) y on_cargs0 (fun _UU0393_ j x4 ->
               xPar m _UU0393_ j __ x4));
             on_cindices =
             (ET.ctx_inst_impl
               (app_context (E.ind_params m) (E.cstr_args x2))
               (E.cstr_indices x2)
               (rev
                 (E.lift_context (length (E.cstr_args x2)) 0
                   (E.ind_indices x)))
               on_cindices0 (fun t0 t1 x4 ->
               xPar m (app_context (E.ind_params m) (E.cstr_args x2))
                 { j_term = (Some t0); j_typ = t1; j_univ = None; j_rel =
                 None } __ x4));
             on_ctype_positive =
             (positive_cstr_red_impl _UU03a3_ _UU03a3_' kn m n []
               (E.cstr_type x2) xr on_ctype_positive0) }));
          onProjections = x0.onProjections; ind_sorts =
          (let x1 = x0.ind_sorts in let (_, y) = x1 in (__, (Obj.magic __ y))) }));
        onParams =
        (ET.rocq_All_local_env_impl (E.ind_params m) onParams0 xP) }

  (** val on_global_decl_impl_only_config :
      (E.global_env * universes_decl) -> kername -> E.global_decl ->
      (E.context -> E.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
      (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> ('a1, 'a2)
      on_global_env -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
      on_global_decl -> ('a1, 'a3) on_global_decl **)

  let on_global_decl_impl_only_config _UU03a3_ kn d x x0 x1 h =
    on_global_decl_impl_full default_checker_flags _UU03a3_ _UU03a3_ kn d
      (fun _UU0393_ j x2 -> x _UU0393_ j x1 x2) (fun mdecl _UU0393_ j _ x2 ->
      x0 mdecl _UU0393_ j __ x1 x2) (fun _ _ _ x2 -> x2) h

  (** val on_global_decl_impl_simple :
      (E.global_env * universes_decl) -> kername -> E.global_decl ->
      (E.context -> E.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
      (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> ('a1, 'a2)
      on_global_env -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
      on_global_decl -> ('a1, 'a3) on_global_decl **)

  let on_global_decl_impl_simple =
    on_global_decl_impl_only_config

  (** val rocq_Alli_map_gen :
      ('a1 -> 'a2) -> int -> 'a1 list -> ('a1, 'a3) rocq_Alli -> ('a2, 'a3)
      rocq_Alli **)

  let rec rocq_Alli_map_gen f k _ = function
  | Alli_nil -> Alli_nil
  | Alli_cons (hd, tl, p, a0) ->
    Alli_cons ((f hd),
      (let rec map0 = function
       | [] -> []
       | a :: l0 -> (f a) :: (map0 l0)
       in map0 tl),
      p, (rocq_Alli_map_gen f (Stdlib.Int.succ k) tl a0))

  (** val on_global_decl_arities_decl :
      E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
      E.judgment -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3)
      on_global_decl **)

  let on_global_decl_arities_decl _ _ mdecl xP x =
    let { onInductives = onInductives0; onParams = onParams0 } = Obj.magic x
    in
    Obj.magic { onInductives =
      (rocq_Alli_map_gen E.arities_body 0 (E.ind_bodies mdecl)
        (rocq_Alli_impl (E.ind_bodies mdecl) 0 onInductives0
          (fun _ idecl x0 -> { onArity =
          (xP [] { j_term = None; j_typ =
            (E.ind_type (E.arities_body idecl)); j_univ = None; j_rel = (Some
            (relevance_of_family Sort.Rocq_fType)) } x0.onArity);
          ind_cunivs = []; onConstructors = All2_nil; onProjections =
          (Obj.magic __); ind_sorts = (__, (Obj.magic __)) })));
      onParams =
      (ET.rocq_All_local_env_impl (E.ind_params mdecl) onParams0 xP) }

  (** val on_global_env_impl_config :
      ((E.global_env * universes_decl) -> E.context -> E.judgment -> ('a1,
      'a2) on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
      E.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3) on_global_env **)

  let on_global_env_impl_config x _UU03a3_ = function
  | (_, o) ->
    (__,
      (let univs = E.universes _UU03a3_ in
       let retro = E.retroknowledge _UU03a3_ in
       let g = E.declarations _UU03a3_ in
       let rec f l iH =
         match l with
         | [] -> Rocq_globenv_nil
         | a :: l0 ->
           let iH0 = (a :: l0),iH in
           let iH2 = let _,pr2 = iH0 in pr2 in
           (match iH2 with
            | Rocq_globenv_nil -> assert false (* absurd case *)
            | Rocq_globenv_decl (_, kn, d, o0, o1) ->
              let iHg = f l0 o0 in
              Rocq_globenv_decl (l0, kn, d, iHg,
              (let udecl0 = L.universes_decl_of_decl d in
               on_global_decl_impl_only_config ({ E.universes = univs;
                 E.declarations = l0; E.retroknowledge = retro }, udecl0) kn
                 d (fun _UU0393_ j x1 x2 ->
                 x ({ E.universes = univs; E.declarations = l0;
                   E.retroknowledge = retro }, udecl0) _UU0393_ j x1 (__,
                   iHg) x2)
                 (fun mdecl _UU0393_ j _ ->
                 let udecl1 = L.universes_decl_of_decl (E.InductiveDecl mdecl)
                 in
                 (fun _ hP ->
                 x
                   (E.arities_env ({ E.universes = univs; E.declarations =
                     l0; E.retroknowledge = retro }, udecl1) kn mdecl)
                   _UU0393_ j (__, (Rocq_globenv_decl (l0, kn,
                   (E.InductiveDecl (E.arities_decl mdecl)), o0,
                   (on_global_decl_arities_decl ({ E.universes = univs;
                     E.declarations = l0; E.retroknowledge = retro },
                     (E.ind_universes mdecl)) kn mdecl (fun _ _ x1 -> x1) o1))))
                   (__, (Rocq_globenv_decl (l0, kn, (E.InductiveDecl
                   (E.arities_decl mdecl)), iHg,
                   (on_global_decl_arities_decl ({ E.universes = univs;
                     E.declarations = l0; E.retroknowledge = retro },
                     (E.ind_universes mdecl)) kn mdecl (fun _UU0393_' j' h ->
                     x ({ E.universes = univs; E.declarations = l0;
                       E.retroknowledge = retro }, (E.ind_universes mdecl))
                       _UU0393_' j' (__, o0) (__, iHg) h)
                     o1))))
                   hP))
                 (__, o0) o1)))
       in f g o))

  (** val on_global_env_impl :
      ((E.global_env * universes_decl) -> E.context -> E.judgment -> ('a1,
      'a2) on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
      E.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3) on_global_env **)

  let on_global_env_impl =
    on_global_env_impl_config

  (** val lookup_on_global_env :
      E.global_env -> kername -> E.global_decl -> ('a1, 'a2) on_global_env ->
      (E.global_env_ext, ('a1, 'a2)
      on_global_env * (E.strictly_extends_decls * ('a1, 'a2) on_global_decl))
      sigT **)

  let lookup_on_global_env _UU03a3_ c _ x =
    let { E.universes = universes0; E.declarations = declarations0;
      E.retroknowledge = retroknowledge0 } = _UU03a3_
    in
    let (_, o) = x in
    let rec f _ = function
    | Rocq_globenv_nil -> (fun _ -> assert false (* absurd case *))
    | Rocq_globenv_decl (_UU03a3_0, kn, d, o1, o2) ->
      let udecl0 = L.universes_decl_of_decl d in
      let _UU2017_evar_0_UU2017_ = fun _ _ -> Rocq_existT (({ E.universes =
        universes0; E.declarations = _UU03a3_0; E.retroknowledge =
        retroknowledge0 }, udecl0), ((__, o1), ((Times3 (__, (Rocq_existT
        (((kn, d) :: []), __)), __)), o2)))
      in
      let _UU2017_evar_0_UU2017_0 = fun _ _ ->
        let x0 = f _UU03a3_0 o1 __ in
        let Rocq_existT (x1, p) = x0 in
        let (p0, p1) = p in
        let (s, o3) = p1 in
        let Times3 (_, s0, _) = s in
        Rocq_existT (x1, (p0, ((Times3 (__,
        (let Rocq_existT (x2, _) = s0 in Rocq_existT (((kn, d) :: x2), __)),
        __)), o3)))
      in
      (match eqb_specT Kername.reflect_kername c kn with
       | Datatypes.ReflectT -> _UU2017_evar_0_UU2017_ __
       | Datatypes.ReflectF -> _UU2017_evar_0_UU2017_0 __)
    in f declarations0 o __
 end
