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

module Lookup :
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
 sig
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
 end

module EnvTyping :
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
 sig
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
 end

module Conversion :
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
 sig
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
 end

module GlobalMaps :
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
 sig
  type 'positivityReduction positivity_red = 'positivityReduction

  type 'p on_context = 'p ET.rocq_All_local_env

  type 'p type_local_ctx = __

  type 'p sorts_local_ctx = __

  type 'p on_type = 'p

  type 'p on_type_rel = 'p

  val univs_ext_constraints :
    UnivConstraintSet.t -> universes_decl -> UnivConstraintSet.t

  val ind_realargs : E.one_inductive_body -> int

  val abstract_ind_instance : E.mutual_inductive_body -> Instance.t

  val no_block_occ : kername -> E.context -> T.term -> bool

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

  val positive_cstr_arg_rect :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
    T.term -> __ -> 'a2) -> (E.context -> T.term list -> inductive ->
    E.one_inductive_body -> __ -> (T.term, __) rocq_All -> __ -> 'a2) ->
    (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term ->
    'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t ->
    Sort.t -> T.term -> T.term -> __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2)
    -> (E.context -> T.term -> T.term -> 'a1 positivity_red -> 'a1
    positive_cstr_arg -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
    positive_cstr_arg -> 'a2

  val positive_cstr_arg_rec :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
    T.term -> __ -> 'a2) -> (E.context -> T.term list -> inductive ->
    E.one_inductive_body -> __ -> (T.term, __) rocq_All -> __ -> 'a2) ->
    (E.context -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term ->
    'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t ->
    Sort.t -> T.term -> T.term -> __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2)
    -> (E.context -> T.term -> T.term -> 'a1 positivity_red -> 'a1
    positive_cstr_arg -> 'a2 -> 'a2) -> E.context -> T.term -> 'a1
    positive_cstr_arg -> 'a2

  type 'positivity_reduction positive_cstr =
  | Rocq_pos_concl of T.term list * (T.term, __) rocq_All
  | Rocq_pos_let of aname * Sort.t * T.term * T.term * T.term * T.term
     * 'positivity_reduction positive_cstr
  | Rocq_pos_ass of aname * Sort.t * Sort.t * T.term * T.term
     * 'positivity_reduction positive_cstr_arg
     * 'positivity_reduction positive_cstr

  val positive_cstr_rect :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    (E.context -> T.term list -> (T.term, __) rocq_All -> 'a2) -> (E.context
    -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t -> Sort.t
    -> T.term -> T.term -> 'a1 positive_cstr_arg -> 'a1 positive_cstr -> 'a2
    -> 'a2) -> E.context -> T.term -> 'a1 positive_cstr -> 'a2

  val positive_cstr_rec :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    (E.context -> T.term list -> (T.term, __) rocq_All -> 'a2) -> (E.context
    -> aname -> Sort.t -> T.term -> T.term -> T.term -> T.term -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> (E.context -> aname -> Sort.t -> Sort.t
    -> T.term -> T.term -> 'a1 positive_cstr_arg -> 'a1 positive_cstr -> 'a2
    -> 'a2) -> E.context -> T.term -> 'a1 positive_cstr -> 'a2

  val lift_level : int -> Level.t_ -> Level.t_

  val on_fst : ('a1 -> 'a1) -> ('a1 * 'a2) -> 'a1 * 'a2

  val lift_universe : int -> Universe.t -> Universe.t

  val lift_instance : int -> Universe.t list -> Universe.t list

  val lift_constraint :
    int -> ((Universe.t * ConstraintType.t) * Universe.t) ->
    (Universe.t * ConstraintType.t) * Universe.t

  val lift_constraints : int -> UnivConstraintSet.t -> UnivConstraintSet.t

  val level_var_instance : int -> name list -> LevelInstance.t

  val cstr_concl :
    kername -> E.mutual_inductive_body -> int -> E.constructor_body -> T.term

  type ('positivity_reduction, 'p) on_constructor = { on_ctype : 'p
                                                                 on_type_rel;
                                                      on_cargs : 'p
                                                                 sorts_local_ctx;
                                                      on_cindices : 'p
                                                                    ET.ctx_inst;
                                                      on_ctype_positive : 
                                                      'positivity_reduction
                                                      positive_cstr }

  val on_ctype :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list ->
    ('a1, 'a2) on_constructor -> 'a2 on_type_rel

  val on_cargs :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list ->
    ('a1, 'a2) on_constructor -> 'a2 sorts_local_ctx

  val on_cindices :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list ->
    ('a1, 'a2) on_constructor -> 'a2 ET.ctx_inst

  val on_ctype_positive :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> E.context -> E.constructor_body -> Sort.t list ->
    ('a1, 'a2) on_constructor -> 'a1 positive_cstr

  type ('positivity_reduction, 'p) on_constructors =
    (E.constructor_body, Sort.t list, ('positivity_reduction, 'p)
    on_constructor) rocq_All2

  type on_projections =
    (E.projection_body, __) rocq_Alli
    (* singleton inductive, whose constructor was Build_on_projections *)

  val on_projs :
    E.mutual_inductive_body -> kername -> int -> E.one_inductive_body ->
    E.context -> E.constructor_body -> on_projections -> (E.projection_body,
    __) rocq_Alli

  type constructor_univs = Sort.t list

  val constructor_fields_are_proofs : E.constructor_body -> bool

  val elim_sort_sprop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations

  val elim_sort_prop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations

  type check_ind_sorts = __ * __

  type ('positivity_reduction, 'p) on_ind_body = { onArity : 'p on_type_rel;
                                                   ind_cunivs : constructor_univs
                                                                list;
                                                   onConstructors : ('positivity_reduction,
                                                                    'p)
                                                                    on_constructors;
                                                   onProjections : __;
                                                   ind_sorts : check_ind_sorts }

  val onArity :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> ('a1, 'a2) on_ind_body -> 'a2 on_type_rel

  val ind_cunivs :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> ('a1, 'a2) on_ind_body -> constructor_univs list

  val onConstructors :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> ('a1, 'a2) on_ind_body -> ('a1, 'a2)
    on_constructors

  val onProjections :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> ('a1, 'a2) on_ind_body -> __

  val ind_sorts :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> int ->
    E.one_inductive_body -> ('a1, 'a2) on_ind_body -> check_ind_sorts

  type ('positivity_reduction, 'p) on_inductive = { onInductives : (E.one_inductive_body,
                                                                   ('positivity_reduction,
                                                                   'p)
                                                                   on_ind_body)
                                                                   rocq_Alli;
                                                    onParams : 'p on_context }

  val onInductives :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> ('a1, 'a2)
    on_inductive -> (E.one_inductive_body, ('a1, 'a2) on_ind_body) rocq_Alli

  val onParams :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> ('a1, 'a2)
    on_inductive -> 'a2 on_context

  type 'p on_constant_decl = 'p

  type ('positivity_reduction, 'p) on_global_decl = __

  type ('positivity_reduction, 'p) on_global_decls_data =
    ('positivity_reduction, 'p) on_global_decl
    (* singleton inductive, whose constructor was Build_on_global_decls_data *)

  val udecl :
    ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations ->
    kername -> E.global_decl -> ('a1, 'a2) on_global_decls_data ->
    universes_decl

  val on_global_decl_d :
    ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations ->
    kername -> E.global_decl -> ('a1, 'a2) on_global_decls_data -> ('a1, 'a2)
    on_global_decl

  type ('positivity_reduction, 'p) on_global_decls =
  | Rocq_globenv_nil
  | Rocq_globenv_decl of E.global_declarations * kername * E.global_decl
     * ('positivity_reduction, 'p) on_global_decls
     * ('positivity_reduction, 'p) on_global_decls_data

  val on_global_decls_rect :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (E.global_declarations -> kername -> E.global_decl -> ('a1, 'a2)
    on_global_decls -> 'a3 -> ('a1, 'a2) on_global_decls_data -> 'a3) ->
    E.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3

  val on_global_decls_rec :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (E.global_declarations -> kername -> E.global_decl -> ('a1, 'a2)
    on_global_decls -> 'a3 -> ('a1, 'a2) on_global_decls_data -> 'a3) ->
    E.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3

  type ('positivity_reduction, 'p) on_global_decls_sig =
    ('positivity_reduction, 'p) on_global_decls

  val on_global_decls_sig_pack :
    ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations ->
    ('a1, 'a2) on_global_decls -> E.global_declarations * ('a1, 'a2)
    on_global_decls

  val on_global_decls_Signature :
    ContextSet.t -> Environment.Retroknowledge.t -> E.global_declarations ->
    (('a1, 'a2) on_global_decls, E.global_declarations, ('a1, 'a2)
    on_global_decls_sig) rocq_Signature

  type ('positivity_reduction, 'p) on_global_env =
    __ * ('positivity_reduction, 'p) on_global_decls

  type ('positivity_reduction, 'p) on_global_env_ext =
    ('positivity_reduction, 'p) on_global_env * __

  val on_global_env_ext_empty_ext :
    checker_flags -> E.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
    on_global_env_ext

  val type_local_ctx_impl_gen :
    checker_flags -> E.global_env_ext -> E.context -> E.context -> Sort.t ->
    __ list -> (__, __ type_local_ctx) sigT -> (E.context -> E.judgment ->
    (__, __) rocq_All -> 'a1) -> (__, __ type_local_ctx) rocq_All -> 'a1
    type_local_ctx

  val type_local_ctx_impl :
    checker_flags -> E.global_env_ext -> E.global_env_ext -> E.context ->
    E.context -> Sort.t -> 'a1 type_local_ctx -> (E.context -> E.judgment ->
    'a1 -> 'a2) -> 'a2 type_local_ctx

  val sorts_local_ctx_impl_gen :
    E.global_env_ext -> E.context -> E.context -> Sort.t list -> __ list ->
    (__, __ sorts_local_ctx) sigT -> (E.context -> E.judgment -> (__, __)
    rocq_All -> 'a1) -> (__, __ sorts_local_ctx) rocq_All -> 'a1
    sorts_local_ctx

  val sorts_local_ctx_impl :
    E.global_env_ext -> E.global_env_ext -> E.context -> E.context -> Sort.t
    list -> 'a1 sorts_local_ctx -> (E.context -> E.judgment -> 'a1 -> 'a2) ->
    'a2 sorts_local_ctx

  val positive_cstr_arg_red_impl :
    E.global_env_ext -> E.global_env_ext -> kername ->
    E.mutual_inductive_body -> E.context -> T.term -> (E.context -> T.term ->
    T.term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
    positive_cstr_arg -> 'a1 positive_cstr_arg

  val positive_cstr_red_impl :
    E.global_env_ext -> E.global_env_ext -> kername ->
    E.mutual_inductive_body -> int -> E.context -> T.term -> (E.context ->
    T.term -> T.term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
    positive_cstr -> 'a1 positive_cstr

  val on_global_decl_impl_full :
    checker_flags -> E.global_env_ext -> E.global_env_ext -> kername ->
    E.global_decl -> (E.context -> E.judgment -> 'a2 -> 'a3) ->
    (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> 'a2 -> 'a3)
    -> (E.context -> T.term -> T.term -> 'a1 positivity_red -> 'a1
    positivity_red) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3) on_global_decl

  val on_global_decl_impl_only_config :
    (E.global_env * universes_decl) -> kername -> E.global_decl -> (E.context
    -> E.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> ('a1, 'a2)
    on_global_env -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
    on_global_decl -> ('a1, 'a3) on_global_decl

  val on_global_decl_impl_simple :
    (E.global_env * universes_decl) -> kername -> E.global_decl -> (E.context
    -> E.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (E.mutual_inductive_body -> E.context -> E.judgment -> __ -> ('a1, 'a2)
    on_global_env -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2)
    on_global_decl -> ('a1, 'a3) on_global_decl

  val rocq_Alli_map_gen :
    ('a1 -> 'a2) -> int -> 'a1 list -> ('a1, 'a3) rocq_Alli -> ('a2, 'a3)
    rocq_Alli

  val on_global_decl_arities_decl :
    E.global_env_ext -> kername -> E.mutual_inductive_body -> (E.context ->
    E.judgment -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3)
    on_global_decl

  val on_global_env_impl_config :
    ((E.global_env * universes_decl) -> E.context -> E.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) -> E.global_env
    -> ('a1, 'a2) on_global_env -> ('a1, 'a3) on_global_env

  val on_global_env_impl :
    ((E.global_env * universes_decl) -> E.context -> E.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) -> E.global_env
    -> ('a1, 'a2) on_global_env -> ('a1, 'a3) on_global_env

  val lookup_on_global_env :
    E.global_env -> kername -> E.global_decl -> ('a1, 'a2) on_global_env ->
    (E.global_env_ext, ('a1, 'a2)
    on_global_env * (E.strictly_extends_decls * ('a1, 'a2) on_global_decl))
    sigT
 end
