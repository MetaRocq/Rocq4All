open All_Forall
open BasicAst
open CRelationClasses
open Classes0
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open MRProd
open Primitive
open ReflectEq
open Signature
open Specif
open Universes0

type __ = Obj.t

module type Term =
 sig
  type term

  type app_annot

  val mk_app_annot :
    aname -> Sort.t -> Sort.t -> term -> term -> term -> app_annot

  val aa_arg : app_annot -> term

  val map_annot_k : (int -> term -> term) -> int -> app_annot -> app_annot

  val test_annot_k : (int -> term -> bool) -> int -> app_annot -> bool

  val subst_instance_annot : app_annot rocq_UnivSubst

  val tRel : int -> term

  val tSort : Sort.t -> term

  val tProd : aname -> Sort.t -> Sort.t -> term -> term -> term

  val tLambda : aname -> Sort.t -> Sort.t -> term -> term -> term -> term

  val tLetIn : aname -> Sort.t -> term -> term -> term -> term -> term

  val tInd : inductive -> Instance.t -> term list -> term

  val tProj : projection -> Instance.t -> term list -> Sort.t -> term -> term

  val mkApps : term -> app_annot list -> term

  val lift : int -> int -> term -> term

  val subst : term list -> int -> term -> term

  val closedn : int -> term -> bool

  val noccur_between : int -> int -> term -> bool

  val no_ind_occ : kername -> term -> bool

  val subst_instance_constr : term rocq_UnivSubst
 end

module Retroknowledge :
 sig
  type t = { retro_int63 : kername option; retro_float64 : kername option;
             retro_string : kername option; retro_array : kername option }

  val retro_int63 : t -> kername option

  val retro_float64 : t -> kername option

  val retro_string : t -> kername option

  val retro_array : t -> kername option

  val empty : t

  val merge : t -> t -> t
 end

module Environment :
 functor (T:Term) ->
 sig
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
                      retroknowledge : Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Retroknowledge.t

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
 end
