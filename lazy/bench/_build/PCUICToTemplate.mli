open All_Forall
open Ast0
open BasicAst
open CRelationClasses
open Classes0
open Datatypes
open Kernames
open ListDef
open MRList
open MROption
open MRProd
open MRReflect
open Nat0
open PCUICAst
open PCUICPrimitive
open PeanoNat
open PrimFloat
open PrimInt63
open PrimString
open Primitive
open ReflectEq
open Signature
open Specif
open TemplateBasicAst
open UnivConstraintType
open Universes0
open Bytestring
open Config0

type __ = Obj.t

module P :
 sig
  type 'term app_annot_ = 'term PCUICAst.app_annot_ = { aa_name : aname;
                                                        aa_sdom : Sort.t;
                                                        aa_scod : Sort.t;
                                                        aa_dom : 'term;
                                                        aa_cod : 'term;
                                                        aa_arg : 'term }

  val aa_name : 'a1 app_annot_ -> aname

  val aa_sdom : 'a1 app_annot_ -> Sort.t

  val aa_scod : 'a1 app_annot_ -> Sort.t

  val aa_dom : 'a1 app_annot_ -> 'a1

  val aa_cod : 'a1 app_annot_ -> 'a1

  val aa_arg : 'a1 app_annot_ -> 'a1

  val rocq_NoConfusionPackage_app_annot_ :
    'a1 app_annot_ rocq_NoConfusionPackage

  val map_annot_k :
    (int -> 'a1 -> 'a2) -> int -> 'a1 app_annot_ -> 'a2 app_annot_

  val map_annot_su :
    (Sort.t -> Sort.t) -> ('a1 -> 'a2) -> 'a1 app_annot_ -> 'a2 app_annot_

  val test_annot_k : (int -> 'a1 -> bool) -> int -> 'a1 app_annot_ -> bool

  val test_annot_ku :
    (int -> Sort.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 app_annot_
    -> bool

  type 'term predicate = 'term PCUICAst.predicate = { pparams : 'term list;
                                                      pindices : 'term list;
                                                      psort : Sort.t;
                                                      puinst : Instance.t;
                                                      pcontext : (Sort.t,
                                                                 'term)
                                                                 BasicAst.context_decl
                                                                 list;
                                                      preturn : 'term }

  val pparams : 'a1 predicate -> 'a1 list

  val pindices : 'a1 predicate -> 'a1 list

  val psort : 'a1 predicate -> Sort.t

  val puinst : 'a1 predicate -> Instance.t

  val pcontext : 'a1 predicate -> (Sort.t, 'a1) BasicAst.context_decl list

  val preturn : 'a1 predicate -> 'a1

  val rocq_NoConfusionPackage_predicate :
    'a1 predicate rocq_NoConfusionPackage

  val map_predicate :
    (Instance.t -> Instance.t) -> (Sort.t -> Sort.t) -> ('a1 -> 'a2) -> ('a1
    -> 'a2) -> ((Sort.t, 'a1) BasicAst.context_decl list -> (Sort.t, 'a2)
    BasicAst.context_decl list) -> 'a1 predicate -> 'a2 predicate

  val shiftf : (int -> 'a1 -> 'a2) -> int -> int -> 'a1 -> 'a2

  val map_predicate_k :
    (Instance.t -> Instance.t) -> (int -> 'a1 -> 'a1) -> int -> 'a1 predicate
    -> 'a1 predicate

  val test_predicate :
    (Instance.t -> bool) -> ('a1 -> bool) -> 'a1 predicate -> bool

  val test_predicate_k :
    (Instance.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 predicate ->
    bool

  val test_predicate_ku :
    (int -> Instance.t -> bool) -> (int -> Sort.t -> bool) -> (int -> 'a1 ->
    bool) -> int -> 'a1 predicate -> bool

  type 'term branch = 'term PCUICAst.branch = { bcontext : (Sort.t, 'term)
                                                           BasicAst.context_decl
                                                           list;
                                                bbody : 'term }

  val bcontext : 'a1 branch -> (Sort.t, 'a1) BasicAst.context_decl list

  val bbody : 'a1 branch -> 'a1

  val rocq_NoConfusionPackage_branch : 'a1 branch rocq_NoConfusionPackage

  val string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t

  val pretty_string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t

  val test_branch : ('a1 -> bool) -> ('a1 -> bool) -> 'a1 branch -> bool

  val test_branch_k :
    'a1 predicate -> (int -> 'a1 -> bool) -> int -> 'a1 branch -> bool

  val map_branch :
    ('a1 -> 'a2) -> ((Sort.t, 'a1) BasicAst.context_decl list -> (Sort.t,
    'a2) BasicAst.context_decl list) -> 'a1 branch -> 'a2 branch

  val map_branches :
    ('a1 -> 'a2) -> ((Sort.t, 'a1) BasicAst.context_decl list -> (Sort.t,
    'a2) BasicAst.context_decl list) -> 'a1 branch list -> 'a2 branch list

  val map_branch_k :
    (int -> 'a1 -> 'a2) -> ((Sort.t, 'a1) BasicAst.context_decl list ->
    (Sort.t, 'a2) BasicAst.context_decl list) -> int -> 'a1 branch -> 'a2
    branch

  module Rocq__1 : sig
   type term = PCUICAst.term =
   | Rocq_tRel of int
   | Rocq_tVar of ident
   | Rocq_tEvar of int * term list
   | Rocq_tSort of Sort.t
   | Rocq_tProd of aname * Sort.t * Sort.t * term * term
   | Rocq_tLambda of aname * Sort.t * Sort.t * term * term * term
   | Rocq_tLetIn of aname * Sort.t * term * term * term * term
   | Rocq_tApp of aname * Sort.t * Sort.t * term * term * term * term
   | Rocq_tConst of kername * Instance.t
   | Rocq_tInd of inductive * Instance.t * term list
   | Rocq_tConstruct of inductive * int * Instance.t * term list
   | Rocq_tCase of case_info * term predicate * term * term branch list
   | Rocq_tProj of projection * Instance.t * term list * Sort.t * term
   | Rocq_tFix of (Sort.t, term) BasicAst.mfixpoint * int
   | Rocq_tCoFix of (Sort.t, term) BasicAst.mfixpoint * int
   | Rocq_tPrim of term prim_val
  end
  include module type of struct include Rocq__1 end

  val term_rect :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> 'a1)
    -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> term -> 'a1 -> 'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1
    -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 -> 'a1) -> (kername ->
    Instance.t -> 'a1) -> (inductive -> Instance.t -> term list -> 'a1) ->
    (inductive -> int -> Instance.t -> term list -> 'a1) -> (case_info ->
    term predicate -> term -> 'a1 -> term branch list -> 'a1) -> (projection
    -> Instance.t -> term list -> Sort.t -> term -> 'a1 -> 'a1) -> ((Sort.t,
    term) BasicAst.mfixpoint -> int -> 'a1) -> ((Sort.t, term)
    BasicAst.mfixpoint -> int -> 'a1) -> (term prim_val -> 'a1) -> term -> 'a1

  val term_rec :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> 'a1)
    -> (aname -> Sort.t -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> Sort.t -> term -> 'a1 -> term -> 'a1 -> term ->
    'a1 -> term -> 'a1 -> 'a1) -> (aname -> Sort.t -> Sort.t -> term -> 'a1
    -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 -> 'a1) -> (kername ->
    Instance.t -> 'a1) -> (inductive -> Instance.t -> term list -> 'a1) ->
    (inductive -> int -> Instance.t -> term list -> 'a1) -> (case_info ->
    term predicate -> term -> 'a1 -> term branch list -> 'a1) -> (projection
    -> Instance.t -> term list -> Sort.t -> term -> 'a1 -> 'a1) -> ((Sort.t,
    term) BasicAst.mfixpoint -> int -> 'a1) -> ((Sort.t, term)
    BasicAst.mfixpoint -> int -> 'a1) -> (term prim_val -> 'a1) -> term -> 'a1

  val rocq_NoConfusionPackage_term : term rocq_NoConfusionPackage

  val mkApp : term app_annot_ -> term -> term

  val mkApps : term -> term app_annot_ list -> term

  val isApp : term -> bool

  val isLambda : term -> bool

  val lift : int -> int -> term -> term

  val subst : term list -> int -> term -> term

  val subst1 : term -> int -> term -> term

  val closedn : int -> term -> bool

  val test_context_nlict :
    (term -> bool) -> (Sort.t, term) BasicAst.context_decl list -> bool

  val test_branch_nlict : (term -> bool) -> term branch -> bool

  val test_branches_nlict : (term -> bool) -> term branch list -> bool

  val nlict : term -> bool

  val noccur_between : int -> int -> term -> bool

  val subst_instance_constr : term rocq_UnivSubst

  val subst_instance_annot : term app_annot_ rocq_UnivSubst

  val closedu : int -> term -> bool

  val no_ind_occ : kername -> term -> bool

  module PCUICTerm :
   sig
    type term = Rocq__1.term

    type app_annot = Rocq__1.term app_annot_

    val mk_app_annot :
      aname -> Sort.t -> Sort.t -> term -> term -> term -> term app_annot_

    val aa_arg : term app_annot_ -> term

    val map_annot_k :
      (int -> term -> term) -> int -> term app_annot_ -> term app_annot_

    val test_annot_k : (int -> term -> bool) -> int -> term app_annot_ -> bool

    val subst_instance_annot : app_annot rocq_UnivSubst

    val tRel : int -> Rocq__1.term

    val tSort : Sort.t -> Rocq__1.term

    val tProd :
      aname -> Sort.t -> Sort.t -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term

    val tLambda :
      aname -> Sort.t -> Sort.t -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term -> Rocq__1.term

    val tLetIn :
      aname -> Sort.t -> Rocq__1.term -> Rocq__1.term -> Rocq__1.term ->
      Rocq__1.term -> Rocq__1.term

    val tInd : inductive -> Instance.t -> Rocq__1.term list -> Rocq__1.term

    val tProj :
      projection -> Instance.t -> Rocq__1.term list -> Sort.t -> Rocq__1.term
      -> Rocq__1.term

    val mkApps : Rocq__1.term -> Rocq__1.term app_annot_ list -> Rocq__1.term

    val lift : int -> int -> Rocq__1.term -> Rocq__1.term

    val subst : Rocq__1.term list -> int -> Rocq__1.term -> Rocq__1.term

    val closedn : int -> Rocq__1.term -> bool

    val noccur_between : int -> int -> Rocq__1.term -> bool

    val no_ind_occ : kername -> Rocq__1.term -> bool

    val subst_instance_constr : term rocq_UnivSubst
   end

  module PCUICEnvironment :
   sig
    type judgment = (Sort.t, term) judgment_

    val vass : aname -> Sort.t -> term -> (Sort.t, term) BasicAst.context_decl

    val vdef :
      aname -> Sort.t -> term -> term -> (Sort.t, term) BasicAst.context_decl

    type context = (Sort.t, term) BasicAst.context_decl list

    type mark_context = relevance list

    val marks_of_context : context -> mark_context

    val lift_decl :
      int -> int -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl

    val lift_context : int -> int -> context -> context

    val subst_context : term list -> int -> context -> context

    val subst_decl :
      term list -> int -> (Sort.t, term) BasicAst.context_decl -> (Sort.t,
      term) BasicAst.context_decl

    val subst_telescope : term list -> int -> context -> context

    val subst_instance_decl :
      (Sort.t, term) BasicAst.context_decl rocq_UnivSubst

    val subst_instance_context : context rocq_UnivSubst

    val set_binder_name :
      aname -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl

    val context_assumptions : context -> int

    val is_assumption_context : context -> bool

    val smash_context : context -> context -> context

    val extended_subst : context -> int -> term list

    val expand_lets_k : context -> int -> term -> term

    val expand_lets : context -> term -> term

    val expand_lets_k_ctx : context -> int -> context -> context

    val expand_lets_ctx : context -> context -> context

    val fix_context : (Sort.t, term) BasicAst.mfixpoint -> context

    type constructor_body = PCUICEnvironment.constructor_body = { cstr_name : 
                                                                  ident;
                                                                  cstr_args : 
                                                                  context;
                                                                  cstr_indices : 
                                                                  term list;
                                                                  cstr_type : 
                                                                  term;
                                                                  cstr_arity : 
                                                                  int }

    val cstr_name : constructor_body -> ident

    val cstr_args : constructor_body -> context

    val cstr_indices : constructor_body -> term list

    val cstr_type : constructor_body -> term

    val cstr_arity : constructor_body -> int

    type projection_body = PCUICEnvironment.projection_body = { proj_name : 
                                                                ident;
                                                                proj_relevance : 
                                                                relevance;
                                                                proj_type : 
                                                                term;
                                                                proj_sort : 
                                                                Sort.t }

    val proj_name : projection_body -> ident

    val proj_relevance : projection_body -> relevance

    val proj_type : projection_body -> term

    val proj_sort : projection_body -> Sort.t

    val map_constructor_body :
      int -> (int -> term -> term) -> constructor_body -> constructor_body

    val map_projection_body :
      int -> (int -> term -> term) -> projection_body -> projection_body

    type one_inductive_body = PCUICEnvironment.one_inductive_body = { 
    ind_name : ident; ind_indices : context; ind_sort : Sort.t;
    ind_type : term; ind_type_sort : Sort.t;
    ind_kelim : allowed_eliminations option;
    ind_ctors : constructor_body list; ind_projs : projection_body list;
    ind_relevance : relevance }

    val ind_name : one_inductive_body -> ident

    val ind_indices : one_inductive_body -> context

    val ind_sort : one_inductive_body -> Sort.t

    val ind_type : one_inductive_body -> term

    val ind_type_sort : one_inductive_body -> Sort.t

    val ind_kelim : one_inductive_body -> allowed_eliminations option

    val ind_ctors : one_inductive_body -> constructor_body list

    val ind_projs : one_inductive_body -> projection_body list

    val ind_relevance : one_inductive_body -> relevance

    val map_one_inductive_body :
      int -> (int -> term -> term) -> one_inductive_body -> one_inductive_body

    type mutual_inductive_body = PCUICEnvironment.mutual_inductive_body = { 
    ind_finite : recursivity_kind; ind_npars : int; ind_params : context;
    ind_bodies : one_inductive_body list; ind_universes : universes_decl;
    ind_variance : Variance.t list option }

    val ind_finite : mutual_inductive_body -> recursivity_kind

    val ind_npars : mutual_inductive_body -> int

    val ind_params : mutual_inductive_body -> context

    val ind_bodies : mutual_inductive_body -> one_inductive_body list

    val ind_universes : mutual_inductive_body -> universes_decl

    val ind_variance : mutual_inductive_body -> Variance.t list option

    type constant_body = PCUICEnvironment.constant_body = { cst_type : 
                                                            term;
                                                            cst_body : 
                                                            term option;
                                                            cst_universes : 
                                                            universes_decl;
                                                            cst_relevance : 
                                                            relevance }

    val cst_type : constant_body -> term

    val cst_body : constant_body -> term option

    val cst_universes : constant_body -> universes_decl

    val cst_relevance : constant_body -> relevance

    val map_constant_body : (term -> term) -> constant_body -> constant_body

    type global_decl = PCUICEnvironment.global_decl =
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

    type global_env = PCUICEnvironment.global_env = { universes : ContextSet.t;
                                                      declarations : 
                                                      global_declarations;
                                                      retroknowledge : 
                                                      Environment.Retroknowledge.t }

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
      ((kername * global_decl) list, __) sigT -> kername -> (global_decl
      list, __) sigT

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
      global_env -> global_env -> global_env -> (kername -> (global_decl
      list, __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername
      -> (global_decl list, __) sigT

    val strictly_extends_decls_part_globals_trans :
      global_declarations -> global_declarations -> global_declarations ->
      ((kername * global_decl) list, __) sigT -> ((kername * global_decl)
      list, __) sigT -> ((kername * global_decl) list, __) sigT

    val strictly_extends_decls_part_trans :
      global_env -> global_env -> global_env -> ((kername * global_decl)
      list, __) sigT -> ((kername * global_decl) list, __) sigT ->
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

    val tImpl : Sort.t -> Sort.t -> term -> term -> term

    val array_uctx : name list * UnivConstraintSet.t

    type global_env_ext = global_env * universes_decl

    val fst_ctx : global_env_ext -> global_env

    val empty_ext : global_env -> global_env_ext

    type program = global_env * term

    val mkLambda_or_LetIn :
      (Sort.t, term) BasicAst.context_decl -> term -> Sort.t -> term -> term

    val type_of_lambda_or_LetIn :
      (Sort.t, term) BasicAst.context_decl -> (term * Sort.t) -> term * Sort.t

    val it_type_of_lambda_or_LetIn :
      context -> (term * Sort.t) -> term * Sort.t

    val it_mkLambda_or_LetIn : context -> term -> Sort.t -> term -> term

    val mkProd_or_LetIn :
      (Sort.t, term) BasicAst.context_decl -> Sort.t -> term -> term

    val sort_of_prod_or_LetIn :
      (Sort.t, term) BasicAst.context_decl -> Sort.t -> Sort.t

    val it_sort_of_prod : context -> Sort.t -> Sort.t

    val it_mkProd_or_LetIn : context -> Sort.t -> term -> term

    val app_spine_tel :
      (Sort.t, term) BasicAst.context_decl list -> Sort.t -> term -> term
      list -> term list -> term app_annot_ list

    val app_spine :
      context -> Sort.t -> term -> term list -> term app_annot_ list

    val reln :
      term list -> int -> (Sort.t, term) BasicAst.context_decl list -> term
      list

    val to_extended_list_k :
      (Sort.t, term) BasicAst.context_decl list -> int -> term list

    val to_extended_list :
      (Sort.t, term) BasicAst.context_decl list -> term list

    val reln_alt : int -> context -> term list

    val arities_body : one_inductive_body -> one_inductive_body

    val arities_decl : mutual_inductive_body -> mutual_inductive_body

    val arities_env :
      global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

    val map_mutual_inductive_body :
      (int -> term -> term) -> mutual_inductive_body -> mutual_inductive_body

    val projs :
      inductive -> int -> Instance.t -> term list -> Sort.t list -> int ->
      term list

    type ('p, 'ps) rocq_All_decls = ('p, 'ps) PCUICEnvironment.rocq_All_decls =
    | Rocq_on_vass of aname * Sort.t * Sort.t * term * term * 'ps * 'p
    | Rocq_on_vdef of aname * Sort.t * Sort.t * term * term * term * 
       term * 'ps * 'p * 'p

    val rocq_All_decls_rect :
      (aname -> Sort.t -> Sort.t -> term -> term -> 'a2 -> 'a1 -> 'a3) ->
      (aname -> Sort.t -> Sort.t -> term -> term -> term -> term -> 'a2 ->
      'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl -> (Sort.t,
      term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

    val rocq_All_decls_rec :
      (aname -> Sort.t -> Sort.t -> term -> term -> 'a2 -> 'a1 -> 'a3) ->
      (aname -> Sort.t -> Sort.t -> term -> term -> term -> term -> 'a2 ->
      'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl -> (Sort.t,
      term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

    type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

    val rocq_All_decls_sig_pack :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> ((Sort.t, term)
      BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl) * ('a1,
      'a2) rocq_All_decls

    val rocq_All_decls_Signature :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> (('a1, 'a2) rocq_All_decls, (Sort.t, term)
      BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl, ('a1,
      'a2) rocq_All_decls_sig) rocq_Signature

    val rocq_NoConfusionPackage_All_decls :
      (((Sort.t, term) BasicAst.context_decl * (Sort.t, term)
      BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls)
      rocq_NoConfusionPackage

    type ('p, 'ps) rocq_All_decls_alpha = ('p, 'ps) PCUICEnvironment.rocq_All_decls_alpha =
    | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
       * Sort.t * term * term * 'ps * 'p
    | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
       * Sort.t * term * term * term * term * 'ps * 'p * 'p

    val rocq_All_decls_alpha_rect :
      (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> term ->
      term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
      binder_annot -> Sort.t -> Sort.t -> term -> term -> term -> term -> __
      -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl ->
      (Sort.t, term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha
      -> 'a3

    val rocq_All_decls_alpha_rec :
      (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> term ->
      term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
      binder_annot -> Sort.t -> Sort.t -> term -> term -> term -> term -> __
      -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl ->
      (Sort.t, term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha
      -> 'a3

    type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

    val rocq_All_decls_alpha_sig_pack :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> ((Sort.t,
      term) BasicAst.context_decl * (Sort.t, term)
      BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls_alpha

    val rocq_All_decls_alpha_Signature :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> (('a1, 'a2) rocq_All_decls_alpha, (Sort.t,
      term) BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl,
      ('a1, 'a2) rocq_All_decls_alpha_sig) rocq_Signature

    val rocq_NoConfusionPackage_All_decls_alpha :
      (((Sort.t, term) BasicAst.context_decl * (Sort.t, term)
      BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls_alpha)
      rocq_NoConfusionPackage

    val rocq_All_decls_impl :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1, 'a3) rocq_All_decls -> (term -> term ->
      'a1 -> 'a2) -> (Sort.t -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
      rocq_All_decls

    val rocq_All_decls_alpha_impl :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1, 'a3) rocq_All_decls_alpha -> (term ->
      term -> 'a1 -> 'a2) -> (Sort.t -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
      rocq_All_decls_alpha

    val rocq_All_decls_to_alpha :
      (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> ('a1, 'a2)
      rocq_All_decls_alpha

    type 'p rocq_All2_fold_over =
      ((Sort.t, term) BasicAst.context_decl, ((Sort.t, term)
      BasicAst.context_decl, (Sort.t, term) BasicAst.context_decl, 'p)
      rocq_All_over) rocq_All2_fold
   end

  val destArity :
    (Sort.t, term) BasicAst.context_decl list -> term -> ((Sort.t, term)
    BasicAst.context_decl list * Sort.t) option

  val type_of_constructor :
    PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.constructor_body -> (inductive * int) -> Instance.t ->
    term

  module PCUICTermUtils :
   sig
    val destArity :
      (Sort.t, term) BasicAst.context_decl list -> term -> ((Sort.t, term)
      BasicAst.context_decl list * Sort.t) option
   end

  module PCUICEnvTyping :
   sig
    type 'p on_def_type = 'p

    type 'p on_def_body = 'p

    type 'wf_term lift_wf_term = __ * 'wf_term

    type ('wf_term, 'wf_univ) lift_wfu_term = __ * ('wf_term * __)

    val lift_wfb_term : (term -> bool) -> PCUICEnvironment.judgment -> bool

    val lift_wfbu_term :
      (term -> bool) -> (Sort.t -> bool) -> PCUICEnvironment.judgment -> bool

    type ('checking, 'sorting) lift_sorting =
      __ * (Sort.t, 'sorting * __) sigT

    type 'typing lift_typing0 = ('typing, 'typing) lift_sorting

    type ('p, 'q) lift_typing_conj = ('p * 'q) lift_typing0

    val lift_wf_term_it_impl :
      term option -> term option -> term -> term -> Sort.t option -> Sort.t
      option -> relevance option -> relevance option -> 'a1 lift_wf_term ->
      __ -> ('a1 -> 'a2) -> 'a2 lift_wf_term

    val lift_wf_term_f_impl :
      term option -> term -> Sort.t option -> Sort.t option -> relevance
      option -> relevance option -> (term -> term) -> 'a1 lift_wf_term ->
      (term -> 'a1 -> 'a2) -> 'a2 lift_wf_term

    val lift_wf_term_impl :
      PCUICEnvironment.judgment -> 'a1 lift_wf_term -> (term -> 'a1 -> 'a2)
      -> 'a2 lift_wf_term

    val lift_wf_wfb_term :
      (term -> bool) -> PCUICEnvironment.judgment -> __ lift_wf_term reflectT

    val lift_wfu_wfbu_term :
      (term -> bool) -> (Sort.t -> bool) -> PCUICEnvironment.judgment -> (__,
      __) lift_wfu_term reflectT

    val unlift_TermTyp :
      term -> term -> Sort.t option -> relevance option -> ('a1, 'a2)
      lift_sorting -> 'a1

    val unlift_TypUniv :
      term option -> term -> Sort.t -> relevance option -> ('a1, 'a2)
      lift_sorting -> 'a2

    val lift_sorting_extract :
      term option -> term -> relevance option -> ('a1, 'a2) lift_sorting ->
      ('a1, 'a2) lift_sorting

    val lift_sorting_forget_univ :
      term option -> term -> Sort.t option -> relevance option -> ('a1, 'a2)
      lift_sorting -> ('a1, 'a2) lift_sorting

    val lift_sorting_forget_body :
      term option -> term -> Sort.t option -> relevance option -> ('a1, 'a2)
      lift_sorting -> ('a1, 'a2) lift_sorting

    val lift_sorting_forget_rel :
      term option -> term -> Sort.t option -> relevance option -> ('a1, 'a2)
      lift_sorting -> ('a1, 'a2) lift_sorting

    val lift_sorting_ex_it_impl_gen :
      term option -> term option -> term -> term -> relevance option ->
      relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> __ ->
      (Universe.t Sort.t_, 'a4 * __) sigT) -> ('a2, 'a4) lift_sorting

    val lift_sorting_it_impl_gen :
      term option -> term option -> term -> term -> Sort.t option ->
      relevance option -> ('a1, 'a3) lift_sorting -> __ -> ('a3 -> 'a4) ->
      ('a2, 'a4) lift_sorting

    val lift_sorting_fu_it_impl :
      term option -> term -> Sort.t option -> relevance option -> (term ->
      term) -> (Sort.t -> Universe.t Sort.t_) -> ('a1, 'a3) lift_sorting ->
      __ -> ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting

    val lift_sorting_f_it_impl :
      PCUICEnvironment.judgment -> (term -> term) -> ('a1, 'a3) lift_sorting
      -> __ -> ('a3 -> 'a4) -> ('a2, 'a4) lift_sorting

    val lift_sorting_it_impl :
      PCUICEnvironment.judgment -> ('a1, 'a3) lift_sorting -> __ -> ('a3 ->
      'a4) -> ('a2, 'a4) lift_sorting

    val lift_sorting_fu_impl :
      term option -> term -> Sort.t option -> relevance option -> (term ->
      term) -> (Universe.t Sort.t_ -> Universe.t Sort.t_) -> ('a1, 'a3)
      lift_sorting -> (term -> term -> 'a1 -> 'a2) -> (term -> Sort.t -> 'a3
      -> 'a4) -> ('a2, 'a4) lift_sorting

    val lift_typing_fu_impl :
      term option -> term -> Sort.t option -> relevance option -> (term ->
      term) -> (Sort.t -> Sort.t) -> 'a1 lift_typing0 -> (term -> term -> 'a1
      -> 'a2) -> 'a2 lift_typing0

    val lift_sorting_f_impl :
      PCUICEnvironment.judgment -> (term -> term) -> ('a1, 'a3) lift_sorting
      -> (term -> term -> 'a1 -> 'a2) -> (term -> Sort.t -> 'a3 -> 'a4) ->
      ('a2, 'a4) lift_sorting

    val lift_typing_f_impl :
      PCUICEnvironment.judgment -> (term -> term) -> 'a1 lift_typing0 ->
      (term -> term -> 'a1 -> 'a2) -> 'a2 lift_typing0

    val lift_typing_map :
      (term -> term) -> PCUICEnvironment.judgment -> 'a1 lift_typing0 -> 'a1
      lift_typing0

    val lift_typing_mapu :
      (term -> term) -> (Sort.t -> Sort.t) -> term option -> term -> Sort.t
      option -> relevance option -> 'a1 lift_typing0 -> 'a1 lift_typing0

    val lift_sorting_impl :
      PCUICEnvironment.judgment -> ('a1, 'a3) lift_sorting -> (term -> term
      -> 'a1 -> 'a2) -> (term -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
      lift_sorting

    val lift_typing_impl :
      PCUICEnvironment.judgment -> 'a1 lift_typing0 -> (term -> term -> 'a1
      -> 'a2) -> 'a2 lift_typing0

    val lift_typing_subject :
      PCUICEnvironment.judgment -> 'a1 lift_typing0 -> (term -> term -> 'a1
      -> 'a2) -> 'a2 lift_wf_term

    val lift_typing_subjtyp :
      PCUICEnvironment.judgment -> 'a1 lift_typing0 -> (term -> term -> 'a1
      -> 'a2 * 'a2) -> (Sort.t -> 'a2 -> 'a3) -> ('a2, 'a3) lift_wfu_term

    type 'typing rocq_All_local_env = 'typing PCUICEnvTyping.rocq_All_local_env =
    | Rocq_localenv_nil
    | Rocq_localenv_cons_abs of PCUICEnvironment.context * name binder_annot
       * Sort.t * term * 'typing rocq_All_local_env * 'typing
    | Rocq_localenv_cons_def of PCUICEnvironment.context * name binder_annot
       * Sort.t * term * term * 'typing rocq_All_local_env * 'typing

    val rocq_All_local_env_rect :
      'a2 -> (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term
      -> 'a1 rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) ->
      (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term ->
      term -> 'a1 rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) ->
      PCUICEnvironment.context -> 'a1 rocq_All_local_env -> 'a2

    val rocq_All_local_env_rec :
      'a2 -> (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term
      -> 'a1 rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) ->
      (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term ->
      term -> 'a1 rocq_All_local_env -> 'a2 -> 'a1 -> 'a2) ->
      PCUICEnvironment.context -> 'a1 rocq_All_local_env -> 'a2

    type 'typing rocq_All_local_env_sig = 'typing rocq_All_local_env

    val rocq_All_local_env_sig_pack :
      PCUICEnvironment.context -> 'a1 rocq_All_local_env ->
      PCUICEnvironment.context * 'a1 rocq_All_local_env

    val rocq_All_local_env_Signature :
      PCUICEnvironment.context -> ('a1 rocq_All_local_env,
      PCUICEnvironment.context, 'a1 rocq_All_local_env_sig) rocq_Signature

    val rocq_NoConfusionPackage_All_local_env :
      (PCUICEnvironment.context * 'a1 rocq_All_local_env)
      rocq_NoConfusionPackage

    val localenv_cons :
      PCUICEnvironment.context -> name binder_annot -> term option -> term ->
      Sort.t -> 'a1 rocq_All_local_env -> 'a1 -> 'a1 rocq_All_local_env

    val rocq_All_local_env_snoc :
      PCUICEnvironment.context -> (Sort.t, term) BasicAst.context_decl -> 'a1
      rocq_All_local_env -> 'a1 -> 'a1 rocq_All_local_env

    val rocq_All_local_env_tip :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env * 'a1

    val rocq_All_local_env_ind1 :
      'a2 -> ((Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl -> 'a2 -> 'a1 -> 'a2) -> PCUICEnvironment.context
      -> 'a1 rocq_All_local_env -> 'a2

    val rocq_All_local_env_All_fold :
      PCUICEnvironment.context -> ('a1 rocq_All_local_env, ((Sort.t, term)
      BasicAst.context_decl, 'a1) rocq_All_fold) iffT

    val rocq_All_local_env_map :
      (term -> term) -> PCUICEnvironment.context -> 'a1 rocq_All_local_env ->
      'a1 rocq_All_local_env

    val rocq_All_local_env_fold :
      (int -> term -> term) -> PCUICEnvironment.context -> ('a1
      rocq_All_local_env, 'a1 rocq_All_local_env) iffT

    val rocq_All_local_env_impl_gen :
      PCUICEnvironment.context -> 'a1 rocq_All_local_env ->
      (PCUICEnvironment.context -> (Sort.t, term) BasicAst.context_decl ->
      'a1 -> 'a2) -> 'a2 rocq_All_local_env

    val rocq_All_local_env_impl :
      PCUICEnvironment.context -> 'a1 rocq_All_local_env ->
      (PCUICEnvironment.context -> PCUICEnvironment.judgment -> 'a1 -> 'a2)
      -> 'a2 rocq_All_local_env

    val rocq_All_local_env_impl_ind :
      PCUICEnvironment.context -> 'a1 rocq_All_local_env ->
      (PCUICEnvironment.context -> PCUICEnvironment.judgment -> 'a2
      rocq_All_local_env -> 'a1 -> 'a2) -> 'a2 rocq_All_local_env

    val rocq_All_local_env_skipn :
      PCUICEnvironment.context -> int -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env

    val rocq_All_local_env_app_skipn :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> int -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env

    val rocq_All_local_env_nth_error :
      PCUICEnvironment.context -> int -> (Sort.t, term) BasicAst.context_decl
      -> 'a1 rocq_All_local_env -> 'a1

    val rocq_All_local_env_cst :
      PCUICEnvironment.context -> ('a1 rocq_All_local_env, ((Sort.t, term)
      BasicAst.context_decl, 'a1) rocq_All) iffT

    type 'p rocq_All_local_rel = 'p rocq_All_local_env

    val rocq_All_local_rel_nil :
      (Sort.t, term) BasicAst.context_decl list -> 'a1 rocq_All_local_rel

    val rocq_All_local_rel_snoc :
      (Sort.t, term) BasicAst.context_decl list -> PCUICEnvironment.context
      -> (Sort.t, term) BasicAst.context_decl -> 'a1 rocq_All_local_rel ->
      'a1 -> 'a1 rocq_All_local_rel

    val rocq_All_local_rel_abs :
      (Sort.t, term) BasicAst.context_decl list -> PCUICEnvironment.context
      -> term -> name binder_annot -> Sort.t -> 'a1 rocq_All_local_rel -> 'a1
      -> 'a1 rocq_All_local_rel

    val rocq_All_local_rel_def :
      (Sort.t, term) BasicAst.context_decl list -> PCUICEnvironment.context
      -> term -> term -> name binder_annot -> Sort.t -> 'a1
      rocq_All_local_rel -> 'a1 -> 'a1 rocq_All_local_rel

    val rocq_All_local_rel_tip :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> (Sort.t, term) BasicAst.context_decl ->
      'a1 rocq_All_local_rel -> 'a1 rocq_All_local_rel * 'a1

    val rocq_All_local_rel_ind1 :
      (Sort.t, term) BasicAst.context_decl list -> 'a2 -> ((Sort.t, term)
      BasicAst.context_decl list -> (Sort.t, term) BasicAst.context_decl ->
      'a2 -> 'a1 -> 'a2) -> PCUICEnvironment.context -> 'a1
      rocq_All_local_rel -> 'a2

    val rocq_All_local_rel_local :
      PCUICEnvironment.context -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_rel

    val rocq_All_local_local_rel :
      PCUICEnvironment.context -> 'a1 rocq_All_local_rel -> 'a1
      rocq_All_local_env

    val rocq_All_local_app_rel :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env * 'a1 rocq_All_local_rel

    val rocq_All_local_env_app_inv :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> 'a1 rocq_All_local_env -> 'a1
      rocq_All_local_env * 'a1 rocq_All_local_rel

    val rocq_All_local_rel_app_inv :
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> (Sort.t, term) BasicAst.context_decl list
      -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_rel * 'a1
      rocq_All_local_rel

    val rocq_All_local_env_app :
      PCUICEnvironment.context -> PCUICEnvironment.context -> 'a1
      rocq_All_local_env -> 'a1 rocq_All_local_rel -> 'a1 rocq_All_local_env

    val rocq_All_local_rel_app :
      (Sort.t, term) BasicAst.context_decl list -> PCUICEnvironment.context
      -> PCUICEnvironment.context -> 'a1 rocq_All_local_rel -> 'a1
      rocq_All_local_rel -> 'a1 rocq_All_local_rel

    val rocq_All_local_env_prod_inv :
      PCUICEnvironment.context -> ('a1 * 'a2) rocq_All_local_env -> 'a1
      rocq_All_local_env * 'a2 rocq_All_local_env

    val rocq_All_local_env_lift_prod_inv :
      PCUICEnvironment.context -> ('a1 * 'a2) lift_typing0 rocq_All_local_env
      -> 'a1 lift_typing0 rocq_All_local_env * 'a2 lift_typing0
      rocq_All_local_env

    type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting = (
    'checking, 'sorting, 'cproperty, 'sproperty) PCUICEnvTyping.rocq_All_local_env_over_sorting =
    | Rocq_localenv_over_nil
    | Rocq_localenv_over_cons_abs of PCUICEnvironment.context
       * name binder_annot * Sort.t * term
       * ('checking, 'sorting) lift_sorting rocq_All_local_env
       * ('checking, 'sorting, 'cproperty, 'sproperty)
         rocq_All_local_env_over_sorting
       * ('checking, 'sorting) lift_sorting * 'sproperty
    | Rocq_localenv_over_cons_def of PCUICEnvironment.context
       * name binder_annot * Sort.t * term * term
       * ('checking, 'sorting) lift_sorting rocq_All_local_env
       * ('checking, 'sorting, 'cproperty, 'sproperty)
         rocq_All_local_env_over_sorting
       * ('checking, 'sorting) lift_sorting * 'cproperty * 'sproperty

    val rocq_All_local_env_over_sorting_rect :
      'a5 -> (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term
      -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting ->
      'a4 -> 'a5) -> (PCUICEnvironment.context -> name binder_annot -> Sort.t
      -> term -> term -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1,
      'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2)
      lift_sorting -> 'a3 -> 'a4 -> 'a5) -> PCUICEnvironment.context -> ('a1,
      'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5

    val rocq_All_local_env_over_sorting_rec :
      'a5 -> (PCUICEnvironment.context -> name binder_annot -> Sort.t -> term
      -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2) lift_sorting ->
      'a4 -> 'a5) -> (PCUICEnvironment.context -> name binder_annot -> Sort.t
      -> term -> term -> ('a1, 'a2) lift_sorting rocq_All_local_env -> ('a1,
      'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> 'a5 -> ('a1, 'a2)
      lift_sorting -> 'a3 -> 'a4 -> 'a5) -> PCUICEnvironment.context -> ('a1,
      'a2) lift_sorting rocq_All_local_env -> ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting -> 'a5

    type ('checking, 'sorting, 'cproperty, 'sproperty) rocq_All_local_env_over_sorting_sig =
      ('checking, 'sorting, 'cproperty, 'sproperty)
      rocq_All_local_env_over_sorting

    val rocq_All_local_env_over_sorting_sig_pack :
      PCUICEnvironment.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
      -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting ->
      (PCUICEnvironment.context * ('a1, 'a2) lift_sorting
      rocq_All_local_env) * ('a1, 'a2, 'a3, 'a4)
      rocq_All_local_env_over_sorting

    val rocq_All_local_env_over_sorting_Signature :
      PCUICEnvironment.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
      -> (('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting,
      PCUICEnvironment.context * ('a1, 'a2) lift_sorting rocq_All_local_env,
      ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting_sig) rocq_Signature

    type ('typing, 'property) rocq_All_local_env_over =
      ('typing, 'typing, 'property, 'property) rocq_All_local_env_over_sorting

    val rocq_All_local_env_over_sorting_2 :
      PCUICEnvironment.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
      -> ('a1, 'a2, 'a3, 'a4) rocq_All_local_env_over_sorting -> ('a1 * 'a3,
      'a2 * 'a4) lift_sorting rocq_All_local_env

    type ('typing, 'p) on_wf_local_decl = __

    val nth_error_All_local_env_over :
      (Sort.t, term) BasicAst.context_decl list -> int -> (Sort.t, term)
      BasicAst.context_decl -> 'a1 lift_typing0 rocq_All_local_env -> ('a1,
      'a2) rocq_All_local_env_over -> ('a1, 'a2)
      rocq_All_local_env_over * ('a1, 'a2) on_wf_local_decl

    val rocq_All_local_env_over_2 :
      PCUICEnvironment.context -> 'a1 lift_typing0 rocq_All_local_env ->
      ('a1, 'a2) rocq_All_local_env_over -> ('a1, 'a2) lift_typing_conj
      rocq_All_local_env

    type 'typing ctx_inst = 'typing PCUICEnvTyping.ctx_inst =
    | Rocq_ctx_inst_nil
    | Rocq_ctx_inst_ass of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing * 'typing ctx_inst
    | Rocq_ctx_inst_def of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing ctx_inst

    val ctx_inst_rect :
      PCUICEnvironment.context -> 'a2 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> 'a1 ctx_inst -> 'a2 ->
      'a2) -> (aname -> Sort.t -> term -> term -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> 'a2 -> 'a2) -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> 'a2

    val ctx_inst_rec :
      PCUICEnvironment.context -> 'a2 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> 'a1 ctx_inst -> 'a2 ->
      'a2) -> (aname -> Sort.t -> term -> term -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> 'a2 -> 'a2) -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> 'a2

    type 'typing ctx_inst_sig = 'typing ctx_inst

    val ctx_inst_sig_pack :
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context ->
      'a1 ctx_inst -> (term list * PCUICEnvironment.context) * 'a1 ctx_inst

    val ctx_inst_Signature :
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context ->
      ('a1 ctx_inst, term list * PCUICEnvironment.context, 'a1 ctx_inst_sig)
      rocq_Signature

    val rocq_NoConfusionPackage_ctx_inst :
      PCUICEnvironment.context -> ((term
      list * PCUICEnvironment.context) * 'a1 ctx_inst) rocq_NoConfusionPackage

    type ('typing, 'ptyping) ctx_inst_all = ('typing, 'ptyping) PCUICEnvTyping.ctx_inst_all =
    | Rocq_ctx_inst_nil_all
    | Rocq_ctx_inst_ass_all of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing * 'ptyping * 'typing ctx_inst
       * ('typing, 'ptyping) ctx_inst_all
    | Rocq_ctx_inst_def_all of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing ctx_inst
       * ('typing, 'ptyping) ctx_inst_all

    type 'typing ctx_inst_all__O = 'typing PCUICEnvTyping.ctx_inst_all__O =
    | Rocq_ctx_inst_nil_all__O
    | Rocq_ctx_inst_ass_all__O of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing * 'typing ctx_inst
       * 'typing ctx_inst_all__O
    | Rocq_ctx_inst_def_all__O of aname * Sort.t * term * term * term list
       * PCUICEnvironment.context * 'typing ctx_inst * 'typing ctx_inst_all__O

    val ctx_inst_all_rect :
      PCUICEnvironment.context -> 'a3 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> 'a2 -> 'a1 ctx_inst ->
      ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) -> (aname -> Sort.t -> term ->
      term -> term list -> PCUICEnvironment.context -> 'a1 ctx_inst -> ('a1,
      'a2) ctx_inst_all -> 'a3 -> 'a3) -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
      'a3

    val ctx_inst_all_rect__O :
      PCUICEnvironment.context -> 'a2 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> __ -> 'a1 ctx_inst ->
      'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> (aname -> Sort.t -> term -> term
      -> term list -> PCUICEnvironment.context -> 'a1 ctx_inst -> 'a1
      ctx_inst_all__O -> 'a2 -> 'a2) -> term list -> PCUICEnvironment.context
      -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

    val ctx_inst_all_rec :
      PCUICEnvironment.context -> 'a3 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> 'a2 -> 'a1 ctx_inst ->
      ('a1, 'a2) ctx_inst_all -> 'a3 -> 'a3) -> (aname -> Sort.t -> term ->
      term -> term list -> PCUICEnvironment.context -> 'a1 ctx_inst -> ('a1,
      'a2) ctx_inst_all -> 'a3 -> 'a3) -> term list ->
      PCUICEnvironment.context -> 'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all ->
      'a3

    val ctx_inst_all_rec__O :
      PCUICEnvironment.context -> 'a2 -> (aname -> Sort.t -> term -> term ->
      term list -> PCUICEnvironment.context -> 'a1 -> __ -> 'a1 ctx_inst ->
      'a1 ctx_inst_all__O -> 'a2 -> 'a2) -> (aname -> Sort.t -> term -> term
      -> term list -> PCUICEnvironment.context -> 'a1 ctx_inst -> 'a1
      ctx_inst_all__O -> 'a2 -> 'a2) -> term list -> PCUICEnvironment.context
      -> 'a1 ctx_inst -> 'a1 ctx_inst_all__O -> 'a2

    val ctx_inst_all_forall :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> 'a2) ->
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context ->
      'a1 ctx_inst -> ('a1, 'a2) ctx_inst_all

    val ctx_inst_all_forall__O :
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context ->
      'a1 ctx_inst -> 'a1 ctx_inst_all__O

    val ctx_inst_impl_gen :
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context -> __
      list -> (__, __ ctx_inst) sigT -> (term -> term -> (__, __) rocq_All ->
      'a1) -> (__, __ ctx_inst) rocq_All -> 'a1 ctx_inst

    val ctx_inst_impl :
      PCUICEnvironment.context -> term list -> PCUICEnvironment.context ->
      'a1 ctx_inst -> (term -> term -> 'a1 -> 'a2) -> 'a2 ctx_inst

    val option_default_size : ('a1 -> 'a2 -> size) -> 'a1 option -> __ -> size

    val lift_sorting_size_gen :
      (term -> term -> 'a1 -> size) -> (term -> Sort.t -> 'a2 -> size) -> int
      -> PCUICEnvironment.judgment -> ('a1, 'a2) lift_sorting -> size

    val lift_sorting_size_gen_impl :
      (term -> term -> 'a1 -> size) -> (term -> Sort.t -> 'a2 -> size) ->
      PCUICEnvironment.judgment -> ('a1, 'a2) lift_sorting -> (term -> term
      -> 'a1 -> __ -> 'a3) -> (term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3,
      'a4) lift_sorting

    val on_def_type_size_gen :
      (PCUICEnvironment.context -> term -> Sort.t -> 'a2 -> size) -> int ->
      PCUICEnvironment.context -> (Sort.t, term) BasicAst.def -> ('a1, 'a2)
      lift_sorting on_def_type -> size

    val on_def_body_size_gen :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      (PCUICEnvironment.context -> term -> Sort.t -> 'a2 -> size) -> int ->
      (Sort.t, term) BasicAst.context_decl list -> (Sort.t, term)
      BasicAst.context_decl list -> (Sort.t, term) BasicAst.def -> ('a1, 'a2)
      lift_sorting on_def_body -> size

    val lift_sorting_size_impl :
      PCUICEnvironment.judgment -> (term -> term -> 'a1 -> int) -> (term ->
      Sort.t -> 'a2 -> size) -> ('a1, 'a2) lift_sorting -> (term -> term ->
      'a1 -> __ -> 'a3) -> (term -> Sort.t -> 'a2 -> __ -> 'a4) -> ('a3, 'a4)
      lift_sorting

    val lift_typing_size_impl :
      PCUICEnvironment.judgment -> (term -> term -> 'a1 -> int) -> 'a1
      lift_typing0 -> (term -> term -> 'a1 -> __ -> 'a2) -> 'a2 lift_typing0

    val rocq_All_local_env_size_gen :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      (PCUICEnvironment.context -> term -> Sort.t -> 'a2 -> size) -> size ->
      PCUICEnvironment.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
      -> size

    val rocq_All_local_env_size :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      PCUICEnvironment.context -> ('a1, 'a1) lift_sorting rocq_All_local_env
      -> size

    val rocq_All_local_rel_size :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      PCUICEnvironment.context -> PCUICEnvironment.context -> 'a1
      lift_typing0 rocq_All_local_rel -> size

    val rocq_All_local_env_sorting_size :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      (PCUICEnvironment.context -> term -> Sort.t -> 'a2 -> size) ->
      PCUICEnvironment.context -> ('a1, 'a2) lift_sorting rocq_All_local_env
      -> size

    val rocq_All_local_rel_sorting_size :
      (PCUICEnvironment.context -> term -> term -> 'a1 -> size) ->
      (PCUICEnvironment.context -> term -> Sort.t -> 'a2 -> size) -> (Sort.t,
      term) BasicAst.context_decl list -> PCUICEnvironment.context -> ('a1,
      'a2) lift_sorting rocq_All_local_rel -> size
   end

  module PCUICConversion :
   sig
    type 'p rocq_All_decls_alpha_pb = 'p PCUICConversion.rocq_All_decls_alpha_pb =
    | Rocq_all_decls_alpha_vass of name binder_annot * name binder_annot
       * term * term * Sort.t * Sort.t * 'p
    | Rocq_all_decls_alpha_vdef of name binder_annot * name binder_annot
       * term * term * term * term * Sort.t * Sort.t * 'p * 'p

    val rocq_All_decls_alpha_pb_rect :
      conv_pb -> (name binder_annot -> name binder_annot -> term -> term ->
      Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot ->
      name binder_annot -> term -> term -> term -> term -> Sort.t -> Sort.t
      -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, term)
      BasicAst.context_decl -> (Sort.t, term) BasicAst.context_decl -> 'a1
      rocq_All_decls_alpha_pb -> 'a2

    val rocq_All_decls_alpha_pb_rec :
      conv_pb -> (name binder_annot -> name binder_annot -> term -> term ->
      Sort.t -> Sort.t -> __ -> __ -> 'a1 -> 'a2) -> (name binder_annot ->
      name binder_annot -> term -> term -> term -> term -> Sort.t -> Sort.t
      -> __ -> __ -> 'a1 -> 'a1 -> 'a2) -> (Sort.t, term)
      BasicAst.context_decl -> (Sort.t, term) BasicAst.context_decl -> 'a1
      rocq_All_decls_alpha_pb -> 'a2

    type 'p rocq_All_decls_alpha_pb_sig = 'p rocq_All_decls_alpha_pb

    val rocq_All_decls_alpha_pb_sig_pack :
      conv_pb -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> 'a1 rocq_All_decls_alpha_pb -> ((Sort.t, term)
      BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl) * 'a1
      rocq_All_decls_alpha_pb

    val rocq_All_decls_alpha_pb_Signature :
      conv_pb -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> ('a1 rocq_All_decls_alpha_pb, (Sort.t, term)
      BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl, 'a1
      rocq_All_decls_alpha_pb_sig) rocq_Signature

    val rocq_NoConfusionPackage_All_decls_alpha_pb :
      conv_pb -> (((Sort.t, term) BasicAst.context_decl * (Sort.t, term)
      BasicAst.context_decl) * 'a1 rocq_All_decls_alpha_pb)
      rocq_NoConfusionPackage

    type 'cumul_gen cumul_pb_decls = 'cumul_gen rocq_All_decls_alpha_pb

    type 'cumul_gen cumul_pb_context =
      ((Sort.t, term) BasicAst.context_decl, 'cumul_gen cumul_pb_decls)
      rocq_All2_fold

    type 'cumul_gen cumul_ctx_rel =
      ((Sort.t, term) BasicAst.context_decl, 'cumul_gen cumul_pb_decls)
      rocq_All2_fold

    val rocq_All_decls_alpha_pb_impl :
      conv_pb -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
      BasicAst.context_decl -> (conv_pb -> term -> term -> term -> 'a1 ->
      'a2) -> 'a1 rocq_All_decls_alpha_pb -> 'a2 rocq_All_decls_alpha_pb
   end

  val context_reflect :
    term rocq_ReflectEq -> (Sort.t, term) BasicAst.context_decl list
    rocq_ReflectEq

  val string_of_predicate : ('a1 -> String.t) -> 'a1 predicate -> String.t

  val eqb_app_annot_gen :
    (Sort.t -> Sort.t -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1 app_annot_ ->
    'a1 app_annot_ -> bool

  val eqb_predicate_gen :
    (Instance.t -> Instance.t -> bool) -> (Sort.t -> Sort.t -> bool) ->
    ((Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> bool) -> (term -> term -> bool) -> term
    predicate -> term predicate -> bool

  val eqb_predicate :
    (term -> term -> bool) -> term predicate -> term predicate -> bool

  type ('term, 'p) on_annot = 'p * ('p * 'p)

  type ('term, 'p) on_annot_k = 'p * ('p * 'p)

  type 'p tCasePredProp_k =
    (term, 'p) rocq_All * ((term, 'p) rocq_All * ((Sort.t, term, 'p)
    onctx_k * 'p))

  type ('term, 'pparams, 'preturn) tCasePredProp =
    ('term, 'pparams) rocq_All * (('term, 'pparams) rocq_All * (((Sort.t,
    'term) BasicAst.context_decl, (Sort.t, 'term, 'pparams) ondecl)
    rocq_All * 'preturn))

  val test_prim_primProp :
    ('a1 -> bool) -> 'a1 prim_val -> ('a1, __) tPrimProp

  val tPrimProp_impl :
    'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1 -> 'a2 -> 'a3) -> ('a1, 'a3)
    tPrimProp

  val tPrimProp_prod :
    'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a3) tPrimProp -> ('a1,
    'a2 * 'a3) tPrimProp

  val primProp_map :
    ('a1 -> 'a1) -> 'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a2)
    tPrimProp

  val primProp_map_inv :
    ('a1 -> 'a1) -> 'a1 prim_val -> ('a1, 'a2) tPrimProp -> ('a1, 'a2)
    tPrimProp

  type ('a, 'p) tCaseBrsProp =
    ('a branch, ((Sort.t, 'a) BasicAst.context_decl, (Sort.t, 'a, 'p) ondecl)
    rocq_All * 'p) rocq_All

  type 'p tCaseBrsProp_k =
    (term branch, (Sort.t, term, 'p) onctx_k * 'p) rocq_All

  val onctx_k_rev :
    int -> PCUICEnvironment.context -> ((Sort.t, term, 'a1) onctx_k,
    ((Sort.t, term) BasicAst.context_decl, (Sort.t, term, 'a1) ondecl)
    rocq_Alli) iffT

  val onctx_k_shift :
    int -> PCUICEnvironment.context -> (Sort.t, term, 'a1) onctx_k ->
    (Sort.t, term, 'a1) onctx_k

  val onctx_k_P :
    (int -> term -> bool) -> int -> PCUICEnvironment.context -> (int -> term
    -> 'a1 reflectT) -> (Sort.t, term, 'a1) onctx_k reflectT

  module PCUICLookup :
   sig
    val lookup_constant_gen :
      (kername -> PCUICEnvironment.global_decl option) -> kername ->
      PCUICEnvironment.constant_body option

    val lookup_constant :
      PCUICEnvironment.global_env -> kername ->
      PCUICEnvironment.constant_body option

    val lookup_minductive_gen :
      (kername -> PCUICEnvironment.global_decl option) -> kername ->
      PCUICEnvironment.mutual_inductive_body option

    val lookup_minductive :
      PCUICEnvironment.global_env -> kername ->
      PCUICEnvironment.mutual_inductive_body option

    val lookup_inductive_gen :
      (kername -> PCUICEnvironment.global_decl option) -> inductive ->
      (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
      option

    val lookup_inductive :
      PCUICEnvironment.global_env -> inductive ->
      (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
      option

    val lookup_constructor_gen :
      (kername -> PCUICEnvironment.global_decl option) -> inductive -> int ->
      ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
      option

    val lookup_constructor :
      PCUICEnvironment.global_env -> inductive -> int ->
      ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
      option

    val lookup_projection_gen :
      (kername -> PCUICEnvironment.global_decl option) -> projection ->
      (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
      option

    val lookup_projection :
      PCUICEnvironment.global_env -> projection ->
      (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
      option

    val on_udecl_decl :
      (universes_decl -> 'a1) -> PCUICEnvironment.global_decl -> 'a1

    val universes_decl_of_decl :
      PCUICEnvironment.global_decl -> universes_decl

    val global_levels : ContextSet.t -> LevelSet.t

    val global_constraints :
      PCUICEnvironment.global_env -> UnivConstraintSet.t

    val global_uctx : PCUICEnvironment.global_env -> ContextSet.t

    val global_ext_levels : PCUICEnvironment.global_env_ext -> LevelSet.t

    val global_ext_constraints :
      PCUICEnvironment.global_env_ext -> UnivConstraintSet.t

    val global_ext_uctx : PCUICEnvironment.global_env_ext -> ContextSet.t

    val wf_universe_dec :
      PCUICEnvironment.global_env_ext -> Universe.t -> bool

    val wf_sort_dec :
      checker_flags -> PCUICEnvironment.global_env_ext -> Sort.t -> bool

    val declared_ind_declared_constructors :
      checker_flags -> PCUICEnvironment.global_env -> inductive ->
      PCUICEnvironment.mutual_inductive_body ->
      PCUICEnvironment.one_inductive_body ->
      (PCUICEnvironment.constructor_body, __) rocq_Alli
   end

  val lookup_constant_gen :
    (kername -> PCUICEnvironment.global_decl option) -> kername ->
    PCUICEnvironment.constant_body option

  val lookup_constant :
    PCUICEnvironment.global_env -> kername -> PCUICEnvironment.constant_body
    option

  val lookup_minductive_gen :
    (kername -> PCUICEnvironment.global_decl option) -> kername ->
    PCUICEnvironment.mutual_inductive_body option

  val lookup_minductive :
    PCUICEnvironment.global_env -> kername ->
    PCUICEnvironment.mutual_inductive_body option

  val lookup_inductive_gen :
    (kername -> PCUICEnvironment.global_decl option) -> inductive ->
    (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
    option

  val lookup_inductive :
    PCUICEnvironment.global_env -> inductive ->
    (PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body)
    option

  val lookup_constructor_gen :
    (kername -> PCUICEnvironment.global_decl option) -> inductive -> int ->
    ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
    option

  val lookup_constructor :
    PCUICEnvironment.global_env -> inductive -> int ->
    ((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body)
    option

  val lookup_projection_gen :
    (kername -> PCUICEnvironment.global_decl option) -> projection ->
    (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
    option

  val lookup_projection :
    PCUICEnvironment.global_env -> projection ->
    (((PCUICEnvironment.mutual_inductive_body * PCUICEnvironment.one_inductive_body) * PCUICEnvironment.constructor_body) * PCUICEnvironment.projection_body)
    option

  val on_udecl_decl :
    (universes_decl -> 'a1) -> PCUICEnvironment.global_decl -> 'a1

  val universes_decl_of_decl : PCUICEnvironment.global_decl -> universes_decl

  val global_levels : ContextSet.t -> LevelSet.t

  val global_constraints : PCUICEnvironment.global_env -> UnivConstraintSet.t

  val global_uctx : PCUICEnvironment.global_env -> ContextSet.t

  val global_ext_levels : PCUICEnvironment.global_env_ext -> LevelSet.t

  val global_ext_constraints :
    PCUICEnvironment.global_env_ext -> UnivConstraintSet.t

  val global_ext_uctx : PCUICEnvironment.global_env_ext -> ContextSet.t

  val wf_universe_dec : PCUICEnvironment.global_env_ext -> Universe.t -> bool

  val wf_sort_dec :
    checker_flags -> PCUICEnvironment.global_env_ext -> Sort.t -> bool

  val declared_ind_declared_constructors :
    checker_flags -> PCUICEnvironment.global_env -> inductive ->
    PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.one_inductive_body ->
    (PCUICEnvironment.constructor_body, __) rocq_Alli

  val rocq_NoConfusionPackage_global_decl :
    PCUICEnvironment.global_decl rocq_NoConfusionPackage

  module PCUICGlobalMaps :
   sig
    type 'positivityReduction positivity_red = 'positivityReduction

    type 'p on_context = 'p PCUICEnvTyping.rocq_All_local_env

    type 'p type_local_ctx = __

    type 'p sorts_local_ctx = __

    type 'p on_type = 'p

    type 'p on_type_rel = 'p

    val univs_ext_constraints :
      UnivConstraintSet.t -> universes_decl -> UnivConstraintSet.t

    val ind_realargs : PCUICEnvironment.one_inductive_body -> int

    val abstract_ind_instance :
      PCUICEnvironment.mutual_inductive_body -> Instance.t

    val no_block_occ : kername -> PCUICEnvironment.context -> term -> bool

    type 'positivity_reduction positive_cstr_arg = 'positivity_reduction PCUICGlobalMaps.positive_cstr_arg =
    | Rocq_pos_arg_closed of term
    | Rocq_pos_arg_concl of term list * inductive
       * PCUICEnvironment.one_inductive_body * (term, __) rocq_All
    | Rocq_pos_arg_let of aname * Sort.t * term * term * term * term
       * 'positivity_reduction positive_cstr_arg
    | Rocq_pos_arg_ass of aname * Sort.t * Sort.t * term * term
       * 'positivity_reduction positive_cstr_arg
    | Rocq_pos_arg_red of term * term * 'positivity_reduction positivity_red
       * 'positivity_reduction positive_cstr_arg

    val positive_cstr_arg_rect :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
      term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list ->
      inductive -> PCUICEnvironment.one_inductive_body -> __ -> (term, __)
      rocq_All -> __ -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t
      -> term -> term -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2)
      -> (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term ->
      term -> __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
      (PCUICEnvironment.context -> term -> term -> 'a1 positivity_red -> 'a1
      positive_cstr_arg -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term ->
      'a1 positive_cstr_arg -> 'a2

    val positive_cstr_arg_rec :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
      term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list ->
      inductive -> PCUICEnvironment.one_inductive_body -> __ -> (term, __)
      rocq_All -> __ -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t
      -> term -> term -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2)
      -> (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term ->
      term -> __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
      (PCUICEnvironment.context -> term -> term -> 'a1 positivity_red -> 'a1
      positive_cstr_arg -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term ->
      'a1 positive_cstr_arg -> 'a2

    type 'positivity_reduction positive_cstr = 'positivity_reduction PCUICGlobalMaps.positive_cstr =
    | Rocq_pos_concl of term list * (term, __) rocq_All
    | Rocq_pos_let of aname * Sort.t * term * term * term * term
       * 'positivity_reduction positive_cstr
    | Rocq_pos_ass of aname * Sort.t * Sort.t * term * term
       * 'positivity_reduction positive_cstr_arg
       * 'positivity_reduction positive_cstr

    val positive_cstr_rect :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2)
      -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term
      -> term -> 'a1 positive_cstr -> 'a2 -> 'a2) ->
      (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term
      -> 'a1 positive_cstr_arg -> 'a1 positive_cstr -> 'a2 -> 'a2) ->
      PCUICEnvironment.context -> term -> 'a1 positive_cstr -> 'a2

    val positive_cstr_rec :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2)
      -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term
      -> term -> 'a1 positive_cstr -> 'a2 -> 'a2) ->
      (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term
      -> 'a1 positive_cstr_arg -> 'a1 positive_cstr -> 'a2 -> 'a2) ->
      PCUICEnvironment.context -> term -> 'a1 positive_cstr -> 'a2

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
      kername -> PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.constructor_body -> term

    type ('positivity_reduction, 'p) on_constructor = ('positivity_reduction,
                                                       'p) PCUICGlobalMaps.on_constructor = { 
    on_ctype : 'p on_type_rel; on_cargs : 'p sorts_local_ctx;
    on_cindices : 'p PCUICEnvTyping.ctx_inst;
    on_ctype_positive : 'positivity_reduction positive_cstr }

    val on_ctype :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
      on_constructor -> 'a2 on_type_rel

    val on_cargs :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
      on_constructor -> 'a2 sorts_local_ctx

    val on_cindices :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
      on_constructor -> 'a2 PCUICEnvTyping.ctx_inst

    val on_ctype_positive :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
      on_constructor -> 'a1 positive_cstr

    type ('positivity_reduction, 'p) on_constructors =
      (PCUICEnvironment.constructor_body, Sort.t list,
      ('positivity_reduction, 'p) on_constructor) rocq_All2

    type on_projections =
      (PCUICEnvironment.projection_body, __) rocq_Alli
      (* singleton inductive, whose constructor was Build_on_projections *)

    val on_projs :
      PCUICEnvironment.mutual_inductive_body -> kername -> int ->
      PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.constructor_body -> on_projections ->
      (PCUICEnvironment.projection_body, __) rocq_Alli

    type constructor_univs = Sort.t list

    val constructor_fields_are_proofs :
      PCUICEnvironment.constructor_body -> bool

    val elim_sort_sprop_ind :
      recursivity_kind -> constructor_univs list -> allowed_eliminations

    val elim_sort_prop_ind :
      recursivity_kind -> constructor_univs list -> allowed_eliminations

    type check_ind_sorts = __ * __

    type ('positivity_reduction, 'p) on_ind_body = ('positivity_reduction, 'p) PCUICGlobalMaps.on_ind_body = { 
    onArity : 'p on_type_rel; ind_cunivs : constructor_univs list;
    onConstructors : ('positivity_reduction, 'p) on_constructors;
    onProjections : __; ind_sorts : check_ind_sorts }

    val onArity :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> 'a2
      on_type_rel

    val ind_cunivs :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
      constructor_univs list

    val onConstructors :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> ('a1,
      'a2) on_constructors

    val onProjections :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> __

    val ind_sorts :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
      check_ind_sorts

    type ('positivity_reduction, 'p) on_inductive = ('positivity_reduction, 'p) PCUICGlobalMaps.on_inductive = { 
    onInductives : (PCUICEnvironment.one_inductive_body,
                   ('positivity_reduction, 'p) on_ind_body) rocq_Alli;
    onParams : 'p on_context }

    val onInductives :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive ->
      (PCUICEnvironment.one_inductive_body, ('a1, 'a2) on_ind_body) rocq_Alli

    val onParams :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive ->
      'a2 on_context

    type 'p on_constant_decl = 'p

    type ('positivity_reduction, 'p) on_global_decl = __

    type ('positivity_reduction, 'p) on_global_decls_data =
      ('positivity_reduction, 'p) on_global_decl
      (* singleton inductive, whose constructor was Build_on_global_decls_data *)

    val udecl :
      ContextSet.t -> Environment.Retroknowledge.t ->
      PCUICEnvironment.global_declarations -> kername ->
      PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data ->
      universes_decl

    val on_global_decl_d :
      ContextSet.t -> Environment.Retroknowledge.t ->
      PCUICEnvironment.global_declarations -> kername ->
      PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data ->
      ('a1, 'a2) on_global_decl

    type ('positivity_reduction, 'p) on_global_decls = ('positivity_reduction,
                                                        'p) PCUICGlobalMaps.on_global_decls =
    | Rocq_globenv_nil
    | Rocq_globenv_decl of PCUICEnvironment.global_declarations * kername
       * PCUICEnvironment.global_decl
       * ('positivity_reduction, 'p) on_global_decls
       * ('positivity_reduction, 'p) on_global_decls_data

    val on_global_decls_rect :
      ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
      (PCUICEnvironment.global_declarations -> kername ->
      PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
      ('a1, 'a2) on_global_decls_data -> 'a3) ->
      PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls ->
      'a3

    val on_global_decls_rec :
      ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
      (PCUICEnvironment.global_declarations -> kername ->
      PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
      ('a1, 'a2) on_global_decls_data -> 'a3) ->
      PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls ->
      'a3

    type ('positivity_reduction, 'p) on_global_decls_sig =
      ('positivity_reduction, 'p) on_global_decls

    val on_global_decls_sig_pack :
      ContextSet.t -> Environment.Retroknowledge.t ->
      PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls ->
      PCUICEnvironment.global_declarations * ('a1, 'a2) on_global_decls

    val on_global_decls_Signature :
      ContextSet.t -> Environment.Retroknowledge.t ->
      PCUICEnvironment.global_declarations -> (('a1, 'a2) on_global_decls,
      PCUICEnvironment.global_declarations, ('a1, 'a2) on_global_decls_sig)
      rocq_Signature

    type ('positivity_reduction, 'p) on_global_env =
      __ * ('positivity_reduction, 'p) on_global_decls

    type ('positivity_reduction, 'p) on_global_env_ext =
      ('positivity_reduction, 'p) on_global_env * __

    val on_global_env_ext_empty_ext :
      checker_flags -> PCUICEnvironment.global_env -> ('a1, 'a2)
      on_global_env -> ('a1, 'a2) on_global_env_ext

    val type_local_ctx_impl_gen :
      checker_flags -> PCUICEnvironment.global_env_ext ->
      PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t -> __
      list -> (__, __ type_local_ctx) sigT -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
      type_local_ctx) rocq_All -> 'a1 type_local_ctx

    val type_local_ctx_impl :
      checker_flags -> PCUICEnvironment.global_env_ext ->
      PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
      PCUICEnvironment.context -> Sort.t -> 'a1 type_local_ctx ->
      (PCUICEnvironment.context -> PCUICEnvironment.judgment -> 'a1 -> 'a2)
      -> 'a2 type_local_ctx

    val sorts_local_ctx_impl_gen :
      PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
      PCUICEnvironment.context -> Sort.t list -> __ list -> (__, __
      sorts_local_ctx) sigT -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
      sorts_local_ctx) rocq_All -> 'a1 sorts_local_ctx

    val sorts_local_ctx_impl :
      PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
      PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t list ->
      'a1 sorts_local_ctx -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> 'a1 -> 'a2) -> 'a2 sorts_local_ctx

    val positive_cstr_arg_red_impl :
      PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
      kername -> PCUICEnvironment.mutual_inductive_body ->
      PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term
      -> term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
      positive_cstr_arg -> 'a1 positive_cstr_arg

    val positive_cstr_red_impl :
      PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
      kername -> PCUICEnvironment.mutual_inductive_body -> int ->
      PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term
      -> term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
      positive_cstr -> 'a1 positive_cstr

    val on_global_decl_impl_full :
      checker_flags -> PCUICEnvironment.global_env_ext ->
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> 'a2 -> 'a3) ->
      (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> __ -> 'a2 -> 'a3) ->
      (PCUICEnvironment.context -> term -> term -> 'a1 positivity_red -> 'a1
      positivity_red) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3)
      on_global_decl

    val on_global_decl_impl_only_config :
      (PCUICEnvironment.global_env * universes_decl) -> kername ->
      PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
      (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
      'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
      'a3) on_global_decl

    val on_global_decl_impl_simple :
      (PCUICEnvironment.global_env * universes_decl) -> kername ->
      PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
      (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
      'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
      'a3) on_global_decl

    val rocq_Alli_map_gen :
      ('a1 -> 'a2) -> int -> 'a1 list -> ('a1, 'a3) rocq_Alli -> ('a2, 'a3)
      rocq_Alli

    val on_global_decl_arities_decl :
      PCUICEnvironment.global_env_ext -> kername ->
      PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
      PCUICEnvironment.judgment -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_decl
      -> ('a1, 'a3) on_global_decl

    val on_global_env_impl_config :
      ((PCUICEnvironment.global_env * universes_decl) ->
      PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
      on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
      PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
      on_global_env

    val on_global_env_impl :
      ((PCUICEnvironment.global_env * universes_decl) ->
      PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
      on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
      PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
      on_global_env

    val lookup_on_global_env :
      PCUICEnvironment.global_env -> kername -> PCUICEnvironment.global_decl
      -> ('a1, 'a2) on_global_env -> (PCUICEnvironment.global_env_ext, ('a1,
      'a2) on_global_env * (PCUICEnvironment.strictly_extends_decls * ('a1,
      'a2) on_global_decl)) sigT
   end

  type 'positivityReduction positivity_red = 'positivityReduction

  type 'p on_context = 'p PCUICEnvTyping.rocq_All_local_env

  type 'p type_local_ctx = __

  type 'p sorts_local_ctx = __

  type 'p on_type = 'p

  type 'p on_type_rel = 'p

  val univs_ext_constraints :
    UnivConstraintSet.t -> universes_decl -> UnivConstraintSet.t

  val ind_realargs : PCUICEnvironment.one_inductive_body -> int

  val abstract_ind_instance :
    PCUICEnvironment.mutual_inductive_body -> Instance.t

  val no_block_occ : kername -> PCUICEnvironment.context -> term -> bool

  type 'positivity_reduction positive_cstr_arg = 'positivity_reduction PCUICAst.PCUICGlobalMaps.positive_cstr_arg =
  | Rocq_pos_arg_closed of term
  | Rocq_pos_arg_concl of term list * inductive
     * PCUICEnvironment.one_inductive_body * (term, __) rocq_All
  | Rocq_pos_arg_let of aname * Sort.t * term * term * term * term
     * 'positivity_reduction positive_cstr_arg
  | Rocq_pos_arg_ass of aname * Sort.t * Sort.t * term * term
     * 'positivity_reduction positive_cstr_arg
  | Rocq_pos_arg_red of term * term * 'positivity_reduction positivity_red
     * 'positivity_reduction positive_cstr_arg

  val positive_cstr_arg_rect :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list -> inductive
    -> PCUICEnvironment.one_inductive_body -> __ -> (term, __) rocq_All -> __
    -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term
    -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term ->
    __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (PCUICEnvironment.context
    -> term -> term -> 'a1 positivity_red -> 'a1 positive_cstr_arg -> 'a2 ->
    'a2) -> PCUICEnvironment.context -> term -> 'a1 positive_cstr_arg -> 'a2

  val positive_cstr_arg_rec :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    term -> __ -> 'a2) -> (PCUICEnvironment.context -> term list -> inductive
    -> PCUICEnvironment.one_inductive_body -> __ -> (term, __) rocq_All -> __
    -> 'a2) -> (PCUICEnvironment.context -> aname -> Sort.t -> term -> term
    -> term -> term -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> Sort.t -> term -> term ->
    __ -> 'a1 positive_cstr_arg -> 'a2 -> 'a2) -> (PCUICEnvironment.context
    -> term -> term -> 'a1 positivity_red -> 'a1 positive_cstr_arg -> 'a2 ->
    'a2) -> PCUICEnvironment.context -> term -> 'a1 positive_cstr_arg -> 'a2

  type 'positivity_reduction positive_cstr = 'positivity_reduction PCUICAst.PCUICGlobalMaps.positive_cstr =
  | Rocq_pos_concl of term list * (term, __) rocq_All
  | Rocq_pos_let of aname * Sort.t * term * term * term * term
     * 'positivity_reduction positive_cstr
  | Rocq_pos_ass of aname * Sort.t * Sort.t * term * term
     * 'positivity_reduction positive_cstr_arg
     * 'positivity_reduction positive_cstr

  val positive_cstr_rect :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term ->
    term -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (PCUICEnvironment.context ->
    aname -> Sort.t -> Sort.t -> term -> term -> 'a1 positive_cstr_arg -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term -> 'a1
    positive_cstr -> 'a2

  val positive_cstr_rec :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    (PCUICEnvironment.context -> term list -> (term, __) rocq_All -> 'a2) ->
    (PCUICEnvironment.context -> aname -> Sort.t -> term -> term -> term ->
    term -> 'a1 positive_cstr -> 'a2 -> 'a2) -> (PCUICEnvironment.context ->
    aname -> Sort.t -> Sort.t -> term -> term -> 'a1 positive_cstr_arg -> 'a1
    positive_cstr -> 'a2 -> 'a2) -> PCUICEnvironment.context -> term -> 'a1
    positive_cstr -> 'a2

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
    kername -> PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.constructor_body -> term

  type ('positivity_reduction, 'p) on_constructor = ('positivity_reduction, 'p) PCUICAst.PCUICGlobalMaps.on_constructor = { 
  on_ctype : 'p on_type_rel; on_cargs : 'p sorts_local_ctx;
  on_cindices : 'p PCUICEnvTyping.ctx_inst;
  on_ctype_positive : 'positivity_reduction positive_cstr }

  val on_ctype :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 on_type_rel

  val on_cargs :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 sorts_local_ctx

  val on_cindices :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a2 PCUICEnvTyping.ctx_inst

  val on_ctype_positive :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> Sort.t list -> ('a1, 'a2)
    on_constructor -> 'a1 positive_cstr

  type ('positivity_reduction, 'p) on_constructors =
    (PCUICEnvironment.constructor_body, Sort.t list, ('positivity_reduction,
    'p) on_constructor) rocq_All2

  type on_projections =
    (PCUICEnvironment.projection_body, __) rocq_Alli
    (* singleton inductive, whose constructor was Build_on_projections *)

  val on_projs :
    PCUICEnvironment.mutual_inductive_body -> kername -> int ->
    PCUICEnvironment.one_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.constructor_body -> on_projections ->
    (PCUICEnvironment.projection_body, __) rocq_Alli

  type constructor_univs = Sort.t list

  val constructor_fields_are_proofs :
    PCUICEnvironment.constructor_body -> bool

  val elim_sort_sprop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations

  val elim_sort_prop_ind :
    recursivity_kind -> constructor_univs list -> allowed_eliminations

  type check_ind_sorts = __ * __

  type ('positivity_reduction, 'p) on_ind_body = ('positivity_reduction, 'p) PCUICAst.PCUICGlobalMaps.on_ind_body = { 
  onArity : 'p on_type_rel; ind_cunivs : constructor_univs list;
  onConstructors : ('positivity_reduction, 'p) on_constructors;
  onProjections : __; ind_sorts : check_ind_sorts }

  val onArity :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> 'a2
    on_type_rel

  val ind_cunivs :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
    constructor_univs list

  val onConstructors :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> ('a1,
    'a2) on_constructors

  val onProjections :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body -> __

  val ind_sorts :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.one_inductive_body -> ('a1, 'a2) on_ind_body ->
    check_ind_sorts

  type ('positivity_reduction, 'p) on_inductive = ('positivity_reduction, 'p) PCUICAst.PCUICGlobalMaps.on_inductive = { 
  onInductives : (PCUICEnvironment.one_inductive_body,
                 ('positivity_reduction, 'p) on_ind_body) rocq_Alli;
  onParams : 'p on_context }

  val onInductives :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive ->
    (PCUICEnvironment.one_inductive_body, ('a1, 'a2) on_ind_body) rocq_Alli

  val onParams :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> ('a1, 'a2) on_inductive -> 'a2
    on_context

  type 'p on_constant_decl = 'p

  type ('positivity_reduction, 'p) on_global_decl = __

  type ('positivity_reduction, 'p) on_global_decls_data =
    ('positivity_reduction, 'p) on_global_decl
    (* singleton inductive, whose constructor was Build_on_global_decls_data *)

  val udecl :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data ->
    universes_decl

  val on_global_decl_d :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls_data -> ('a1,
    'a2) on_global_decl

  type ('positivity_reduction, 'p) on_global_decls = ('positivity_reduction,
                                                      'p) PCUICAst.PCUICGlobalMaps.on_global_decls =
  | Rocq_globenv_nil
  | Rocq_globenv_decl of PCUICEnvironment.global_declarations * kername
     * PCUICEnvironment.global_decl
     * ('positivity_reduction, 'p) on_global_decls
     * ('positivity_reduction, 'p) on_global_decls_data

  val on_global_decls_rect :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
    ('a1, 'a2) on_global_decls_data -> 'a3) ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3

  val on_global_decls_rec :
    ContextSet.t -> Environment.Retroknowledge.t -> 'a3 ->
    (PCUICEnvironment.global_declarations -> kername ->
    PCUICEnvironment.global_decl -> ('a1, 'a2) on_global_decls -> 'a3 ->
    ('a1, 'a2) on_global_decls_data -> 'a3) ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls -> 'a3

  type ('positivity_reduction, 'p) on_global_decls_sig =
    ('positivity_reduction, 'p) on_global_decls

  val on_global_decls_sig_pack :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> ('a1, 'a2) on_global_decls ->
    PCUICEnvironment.global_declarations * ('a1, 'a2) on_global_decls

  val on_global_decls_Signature :
    ContextSet.t -> Environment.Retroknowledge.t ->
    PCUICEnvironment.global_declarations -> (('a1, 'a2) on_global_decls,
    PCUICEnvironment.global_declarations, ('a1, 'a2) on_global_decls_sig)
    rocq_Signature

  type ('positivity_reduction, 'p) on_global_env =
    __ * ('positivity_reduction, 'p) on_global_decls

  type ('positivity_reduction, 'p) on_global_env_ext =
    ('positivity_reduction, 'p) on_global_env * __

  val on_global_env_ext_empty_ext :
    checker_flags -> PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env
    -> ('a1, 'a2) on_global_env_ext

  val type_local_ctx_impl_gen :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t -> __ list
    -> (__, __ type_local_ctx) sigT -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
    type_local_ctx) rocq_All -> 'a1 type_local_ctx

  val type_local_ctx_impl :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
    PCUICEnvironment.context -> Sort.t -> 'a1 type_local_ctx ->
    (PCUICEnvironment.context -> PCUICEnvironment.judgment -> 'a1 -> 'a2) ->
    'a2 type_local_ctx

  val sorts_local_ctx_impl_gen :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.context ->
    PCUICEnvironment.context -> Sort.t list -> __ list -> (__, __
    sorts_local_ctx) sigT -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> (__, __) rocq_All -> 'a1) -> (__, __
    sorts_local_ctx) rocq_All -> 'a1 sorts_local_ctx

  val sorts_local_ctx_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.context -> PCUICEnvironment.context -> Sort.t list ->
    'a1 sorts_local_ctx -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a1 -> 'a2) -> 'a2 sorts_local_ctx

  val positive_cstr_arg_red_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    kername -> PCUICEnvironment.mutual_inductive_body ->
    PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term ->
    term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1
    positive_cstr_arg -> 'a1 positive_cstr_arg

  val positive_cstr_red_impl :
    PCUICEnvironment.global_env_ext -> PCUICEnvironment.global_env_ext ->
    kername -> PCUICEnvironment.mutual_inductive_body -> int ->
    PCUICEnvironment.context -> term -> (PCUICEnvironment.context -> term ->
    term -> 'a1 positivity_red -> 'a1 positivity_red) -> 'a1 positive_cstr ->
    'a1 positive_cstr

  val on_global_decl_impl_full :
    checker_flags -> PCUICEnvironment.global_env_ext ->
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> 'a2 -> 'a3) ->
    (PCUICEnvironment.context -> term -> term -> 'a1 positivity_red -> 'a1
    positivity_red) -> ('a1, 'a2) on_global_decl -> ('a1, 'a3) on_global_decl

  val on_global_decl_impl_only_config :
    (PCUICEnvironment.global_env * universes_decl) -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
    'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
    'a3) on_global_decl

  val on_global_decl_impl_simple :
    (PCUICEnvironment.global_env * universes_decl) -> kername ->
    PCUICEnvironment.global_decl -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> ('a1, 'a2) on_global_env -> 'a2 -> 'a3) ->
    (PCUICEnvironment.mutual_inductive_body -> PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> __ -> ('a1, 'a2) on_global_env -> 'a2 ->
    'a3) -> ('a1, 'a2) on_global_env -> ('a1, 'a2) on_global_decl -> ('a1,
    'a3) on_global_decl

  val rocq_Alli_map_gen :
    ('a1 -> 'a2) -> int -> 'a1 list -> ('a1, 'a3) rocq_Alli -> ('a2, 'a3)
    rocq_Alli

  val on_global_decl_arities_decl :
    PCUICEnvironment.global_env_ext -> kername ->
    PCUICEnvironment.mutual_inductive_body -> (PCUICEnvironment.context ->
    PCUICEnvironment.judgment -> 'a2 -> 'a3) -> ('a1, 'a2) on_global_decl ->
    ('a1, 'a3) on_global_decl

  val on_global_env_impl_config :
    ((PCUICEnvironment.global_env * universes_decl) ->
    PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
    PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
    on_global_env

  val on_global_env_impl :
    ((PCUICEnvironment.global_env * universes_decl) ->
    PCUICEnvironment.context -> PCUICEnvironment.judgment -> ('a1, 'a2)
    on_global_env -> ('a1, 'a3) on_global_env -> 'a2 -> 'a3) ->
    PCUICEnvironment.global_env -> ('a1, 'a2) on_global_env -> ('a1, 'a3)
    on_global_env

  val lookup_on_global_env :
    PCUICEnvironment.global_env -> kername -> PCUICEnvironment.global_decl ->
    ('a1, 'a2) on_global_env -> (PCUICEnvironment.global_env_ext, ('a1, 'a2)
    on_global_env * (PCUICEnvironment.strictly_extends_decls * ('a1, 'a2)
    on_global_decl)) sigT

  type parameter_entry = PCUICAst.parameter_entry = { parameter_entry_type : 
                                                      term;
                                                      parameter_entry_universes : 
                                                      universes_decl }

  val parameter_entry_type : parameter_entry -> term

  val parameter_entry_universes : parameter_entry -> universes_decl

  type definition_entry = PCUICAst.definition_entry = { definition_entry_type : 
                                                        term;
                                                        definition_entry_body : 
                                                        term;
                                                        definition_entry_universes : 
                                                        universes_decl;
                                                        definition_entry_opaque : 
                                                        bool }

  val definition_entry_type : definition_entry -> term

  val definition_entry_body : definition_entry -> term

  val definition_entry_universes : definition_entry -> universes_decl

  val definition_entry_opaque : definition_entry -> bool

  type constant_entry = PCUICAst.constant_entry =
  | ParameterEntry of parameter_entry
  | DefinitionEntry of definition_entry

  val constant_entry_rect :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1

  val constant_entry_rec :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1

  val rocq_NoConfusionPackage_parameter_entry :
    parameter_entry rocq_NoConfusionPackage

  val rocq_NoConfusionPackage_definition_entry :
    definition_entry rocq_NoConfusionPackage

  val rocq_NoConfusionPackage_constant_entry :
    constant_entry rocq_NoConfusionPackage

  type local_entry = PCUICAst.local_entry =
  | LocalDef of term
  | LocalAssum of term

  val local_entry_rect : (term -> 'a1) -> (term -> 'a1) -> local_entry -> 'a1

  val local_entry_rec : (term -> 'a1) -> (term -> 'a1) -> local_entry -> 'a1

  type one_inductive_entry = PCUICAst.one_inductive_entry = { mind_entry_typename : 
                                                              ident;
                                                              mind_entry_arity : 
                                                              term;
                                                              mind_entry_template : 
                                                              bool;
                                                              mind_entry_consnames : 
                                                              ident list;
                                                              mind_entry_lc : 
                                                              term list }

  val mind_entry_typename : one_inductive_entry -> ident

  val mind_entry_arity : one_inductive_entry -> term

  val mind_entry_template : one_inductive_entry -> bool

  val mind_entry_consnames : one_inductive_entry -> ident list

  val mind_entry_lc : one_inductive_entry -> term list

  type mutual_inductive_entry = PCUICAst.mutual_inductive_entry = { mind_entry_record : 
                                                                    ident
                                                                    option
                                                                    option;
                                                                    mind_entry_finite : 
                                                                    recursivity_kind;
                                                                    mind_entry_params : 
                                                                    PCUICEnvironment.context;
                                                                    mind_entry_inds : 
                                                                    one_inductive_entry
                                                                    list;
                                                                    mind_entry_universes : 
                                                                    universes_decl;
                                                                    mind_entry_private : 
                                                                    bool
                                                                    option }

  val mind_entry_record : mutual_inductive_entry -> ident option option

  val mind_entry_finite : mutual_inductive_entry -> recursivity_kind

  val mind_entry_params : mutual_inductive_entry -> PCUICEnvironment.context

  val mind_entry_inds : mutual_inductive_entry -> one_inductive_entry list

  val mind_entry_universes : mutual_inductive_entry -> universes_decl

  val mind_entry_private : mutual_inductive_entry -> bool option

  val rocq_NoConfusionPackage_local_entry :
    local_entry rocq_NoConfusionPackage

  val rocq_NoConfusionPackage_one_inductive_entry :
    one_inductive_entry rocq_NoConfusionPackage

  val rocq_NoConfusionPackage_mutual_inductive_entry :
    mutual_inductive_entry rocq_NoConfusionPackage
 end

module PE :
 sig
  type judgment = (Sort.t, term) judgment_

  val vass : aname -> Sort.t -> term -> (Sort.t, term) BasicAst.context_decl

  val vdef :
    aname -> Sort.t -> term -> term -> (Sort.t, term) BasicAst.context_decl

  type context = (Sort.t, term) BasicAst.context_decl list

  type mark_context = relevance list

  val marks_of_context : context -> mark_context

  val lift_decl :
    int -> int -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl

  val lift_context : int -> int -> context -> context

  val subst_context : term list -> int -> context -> context

  val subst_decl :
    term list -> int -> (Sort.t, term) BasicAst.context_decl -> (Sort.t,
    term) BasicAst.context_decl

  val subst_telescope : term list -> int -> context -> context

  val subst_instance_decl :
    (Sort.t, term) BasicAst.context_decl rocq_UnivSubst

  val subst_instance_context : context rocq_UnivSubst

  val set_binder_name :
    aname -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl

  val context_assumptions : context -> int

  val is_assumption_context : context -> bool

  val smash_context : context -> context -> context

  val extended_subst : context -> int -> term list

  val expand_lets_k : context -> int -> term -> term

  val expand_lets : context -> term -> term

  val expand_lets_k_ctx : context -> int -> context -> context

  val expand_lets_ctx : context -> context -> context

  val fix_context : (Sort.t, term) BasicAst.mfixpoint -> context

  type constructor_body = PCUICEnvironment.constructor_body = { cstr_name : 
                                                                ident;
                                                                cstr_args : 
                                                                context;
                                                                cstr_indices : 
                                                                term list;
                                                                cstr_type : 
                                                                term;
                                                                cstr_arity : 
                                                                int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> term list

  val cstr_type : constructor_body -> term

  val cstr_arity : constructor_body -> int

  type projection_body = PCUICEnvironment.projection_body = { proj_name : 
                                                              ident;
                                                              proj_relevance : 
                                                              relevance;
                                                              proj_type : 
                                                              term;
                                                              proj_sort : 
                                                              Sort.t }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> term

  val proj_sort : projection_body -> Sort.t

  val map_constructor_body :
    int -> (int -> term -> term) -> constructor_body -> constructor_body

  val map_projection_body :
    int -> (int -> term -> term) -> projection_body -> projection_body

  type one_inductive_body = PCUICEnvironment.one_inductive_body = { ind_name : 
                                                                    ident;
                                                                    ind_indices : 
                                                                    context;
                                                                    ind_sort : 
                                                                    Sort.t;
                                                                    ind_type : 
                                                                    term;
                                                                    ind_type_sort : 
                                                                    Sort.t;
                                                                    ind_kelim : 
                                                                    allowed_eliminations
                                                                    option;
                                                                    ind_ctors : 
                                                                    constructor_body
                                                                    list;
                                                                    ind_projs : 
                                                                    projection_body
                                                                    list;
                                                                    ind_relevance : 
                                                                    relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> term

  val ind_type_sort : one_inductive_body -> Sort.t

  val ind_kelim : one_inductive_body -> allowed_eliminations option

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  val map_one_inductive_body :
    int -> (int -> term -> term) -> one_inductive_body -> one_inductive_body

  type mutual_inductive_body = PCUICEnvironment.mutual_inductive_body = { 
  ind_finite : recursivity_kind; ind_npars : int; ind_params : context;
  ind_bodies : one_inductive_body list; ind_universes : universes_decl;
  ind_variance : Variance.t list option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = PCUICEnvironment.constant_body = { cst_type : 
                                                          term;
                                                          cst_body : 
                                                          term option;
                                                          cst_universes : 
                                                          universes_decl;
                                                          cst_relevance : 
                                                          relevance }

  val cst_type : constant_body -> term

  val cst_body : constant_body -> term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  val map_constant_body : (term -> term) -> constant_body -> constant_body

  type global_decl = PCUICEnvironment.global_decl =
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

  type global_env = PCUICEnvironment.global_env = { universes : ContextSet.t;
                                                    declarations : global_declarations;
                                                    retroknowledge : 
                                                    Environment.Retroknowledge.t }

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

  val tImpl : Sort.t -> Sort.t -> term -> term -> term

  val array_uctx : name list * UnivConstraintSet.t

  type global_env_ext = global_env * universes_decl

  val fst_ctx : global_env_ext -> global_env

  val empty_ext : global_env -> global_env_ext

  type program = global_env * term

  val mkLambda_or_LetIn :
    (Sort.t, term) BasicAst.context_decl -> term -> Sort.t -> term -> term

  val type_of_lambda_or_LetIn :
    (Sort.t, term) BasicAst.context_decl -> (term * Sort.t) -> term * Sort.t

  val it_type_of_lambda_or_LetIn : context -> (term * Sort.t) -> term * Sort.t

  val it_mkLambda_or_LetIn : context -> term -> Sort.t -> term -> term

  val mkProd_or_LetIn :
    (Sort.t, term) BasicAst.context_decl -> Sort.t -> term -> term

  val sort_of_prod_or_LetIn :
    (Sort.t, term) BasicAst.context_decl -> Sort.t -> Sort.t

  val it_sort_of_prod : context -> Sort.t -> Sort.t

  val it_mkProd_or_LetIn : context -> Sort.t -> term -> term

  val app_spine_tel :
    (Sort.t, term) BasicAst.context_decl list -> Sort.t -> term -> term list
    -> term list -> term app_annot_ list

  val app_spine :
    context -> Sort.t -> term -> term list -> term app_annot_ list

  val reln :
    term list -> int -> (Sort.t, term) BasicAst.context_decl list -> term list

  val to_extended_list_k :
    (Sort.t, term) BasicAst.context_decl list -> int -> term list

  val to_extended_list :
    (Sort.t, term) BasicAst.context_decl list -> term list

  val reln_alt : int -> context -> term list

  val arities_body : one_inductive_body -> one_inductive_body

  val arities_decl : mutual_inductive_body -> mutual_inductive_body

  val arities_env :
    global_env_ext -> kername -> mutual_inductive_body -> global_env_ext

  val map_mutual_inductive_body :
    (int -> term -> term) -> mutual_inductive_body -> mutual_inductive_body

  val projs :
    inductive -> int -> Instance.t -> term list -> Sort.t list -> int -> term
    list

  type ('p, 'ps) rocq_All_decls = ('p, 'ps) PCUICEnvironment.rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * term * term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * term * term * term * term * 
     'ps * 'p * 'p

  val rocq_All_decls_rect :
    (aname -> Sort.t -> Sort.t -> term -> term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> term -> term -> term -> term -> 'a2 -> 'a1
    -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  val rocq_All_decls_rec :
    (aname -> Sort.t -> Sort.t -> term -> term -> 'a2 -> 'a1 -> 'a3) ->
    (aname -> Sort.t -> Sort.t -> term -> term -> term -> term -> 'a2 -> 'a1
    -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  val rocq_All_decls_sig_pack :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> ((Sort.t, term)
    BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl) * ('a1,
    'a2) rocq_All_decls

  val rocq_All_decls_Signature :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> (('a1, 'a2) rocq_All_decls, (Sort.t, term)
    BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl, ('a1, 'a2)
    rocq_All_decls_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls :
    (((Sort.t, term) BasicAst.context_decl * (Sort.t, term)
    BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls)
    rocq_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha = ('p, 'ps) PCUICEnvironment.rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * term * term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * term * term * term * term * 'ps * 'p * 'p

  val rocq_All_decls_alpha_rect :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> term ->
    term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> term -> term -> term -> term -> __ ->
    'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl ->
    (Sort.t, term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha
    -> 'a3

  val rocq_All_decls_alpha_rec :
    (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> term ->
    term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
    binder_annot -> Sort.t -> Sort.t -> term -> term -> term -> term -> __ ->
    'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, term) BasicAst.context_decl ->
    (Sort.t, term) BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha
    -> 'a3

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  val rocq_All_decls_alpha_sig_pack :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls_alpha -> ((Sort.t,
    term) BasicAst.context_decl * (Sort.t, term)
    BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls_alpha

  val rocq_All_decls_alpha_Signature :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> (('a1, 'a2) rocq_All_decls_alpha, (Sort.t, term)
    BasicAst.context_decl * (Sort.t, term) BasicAst.context_decl, ('a1, 'a2)
    rocq_All_decls_alpha_sig) rocq_Signature

  val rocq_NoConfusionPackage_All_decls_alpha :
    (((Sort.t, term) BasicAst.context_decl * (Sort.t, term)
    BasicAst.context_decl) * ('a1, 'a2) rocq_All_decls_alpha)
    rocq_NoConfusionPackage

  val rocq_All_decls_impl :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a3) rocq_All_decls -> (term -> term ->
    'a1 -> 'a2) -> (Sort.t -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
    rocq_All_decls

  val rocq_All_decls_alpha_impl :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a3) rocq_All_decls_alpha -> (term -> term
    -> 'a1 -> 'a2) -> (Sort.t -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4)
    rocq_All_decls_alpha

  val rocq_All_decls_to_alpha :
    (Sort.t, term) BasicAst.context_decl -> (Sort.t, term)
    BasicAst.context_decl -> ('a1, 'a2) rocq_All_decls -> ('a1, 'a2)
    rocq_All_decls_alpha

  type 'p rocq_All2_fold_over =
    ((Sort.t, term) BasicAst.context_decl, ((Sort.t, term)
    BasicAst.context_decl, (Sort.t, term) BasicAst.context_decl, 'p)
    rocq_All_over) rocq_All2_fold
 end

module T :
 sig
  type 'term predicate = 'term Ast0.predicate = { puinst : Instance.t;
                                                  pparams : 'term list;
                                                  pcontext : aname list;
                                                  preturn : 'term;
                                                  pinvert : 'term list option }

  val puinst : 'a1 predicate -> Instance.t

  val pparams : 'a1 predicate -> 'a1 list

  val pcontext : 'a1 predicate -> aname list

  val preturn : 'a1 predicate -> 'a1

  val pinvert : 'a1 predicate -> 'a1 list option

  val rocq_NoConfusionPackage_predicate :
    'a1 predicate rocq_NoConfusionPackage

  val predicate_eq_dec : 'a1 rocq_EqDec -> 'a1 predicate rocq_EqDec

  val string_of_predicate : ('a1 -> String.t) -> 'a1 predicate -> String.t

  val test_predicate :
    (Instance.t -> bool) -> ('a1 -> bool) -> ('a1 -> bool) -> 'a1 predicate
    -> bool

  val eqb_predicate :
    (Instance.t -> Instance.t -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1
    predicate -> 'a1 predicate -> bool

  val map_predicate :
    (Instance.t -> Instance.t) -> ('a1 -> 'a2) -> ('a1 -> 'a2) -> 'a1
    predicate -> 'a2 predicate

  type ('term, 'pparams, 'preturn) tCasePredProp =
    ('term, 'pparams) rocq_All * ('preturn * ('term list, ('term, 'pparams)
    rocq_All) on_some_or_none)

  val map_predicate_k :
    (Instance.t -> Instance.t) -> (int -> 'a1 -> 'a1) -> int -> 'a1 predicate
    -> 'a1 predicate

  val test_predicate_k :
    (Instance.t -> bool) -> (int -> 'a1 -> bool) -> int -> 'a1 predicate ->
    bool

  type 'term branch = 'term Ast0.branch = { bcontext : aname list;
                                            bbody : 'term }

  val bcontext : 'a1 branch -> aname list

  val bbody : 'a1 branch -> 'a1

  val rocq_NoConfusionPackage_branch : 'a1 branch rocq_NoConfusionPackage

  val branch_eq_dec : 'a1 rocq_EqDec -> 'a1 branch rocq_EqDec

  val string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t

  val pretty_string_of_branch : ('a1 -> String.t) -> 'a1 branch -> String.t

  val test_branch : ('a1 -> bool) -> 'a1 branch -> bool

  val map_branch : ('a1 -> 'a2) -> 'a1 branch -> 'a2 branch

  val map_branches : ('a1 -> 'a2) -> 'a1 branch list -> 'a2 branch list

  type term = Ast0.term =
  | Rocq_tRel of int
  | Rocq_tVar of ident
  | Rocq_tEvar of int * term list
  | Rocq_tSort of Sort.t
  | Rocq_tCast of term * cast_kind * term
  | Rocq_tProd of aname * term * term
  | Rocq_tLambda of aname * term * term
  | Rocq_tLetIn of aname * term * term * term
  | Rocq_tApp of term * term list
  | Rocq_tConst of kername * Instance.t
  | Rocq_tInd of inductive * Instance.t
  | Rocq_tConstruct of inductive * int * Instance.t
  | Rocq_tCase of case_info * term predicate * term * term branch list
  | Rocq_tProj of projection * term
  | Rocq_tFix of term mfixpoint * int
  | Rocq_tCoFix of term mfixpoint * int
  | Rocq_tInt of int
  | Rocq_tFloat of float
  | Rocq_tString of string
  | Rocq_tArray of Universe.t * term list * term * term

  val term_rect :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (term -> 'a1 -> cast_kind -> term -> 'a1 -> 'a1) -> (aname ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> (aname -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 ->
    'a1) -> (term -> 'a1 -> term list -> 'a1) -> (kername -> Instance.t ->
    'a1) -> (inductive -> Instance.t -> 'a1) -> (inductive -> int ->
    Instance.t -> 'a1) -> (case_info -> term predicate -> term -> 'a1 -> term
    branch list -> 'a1) -> (projection -> term -> 'a1 -> 'a1) -> (term
    mfixpoint -> int -> 'a1) -> (term mfixpoint -> int -> 'a1) -> (int ->
    'a1) -> (float -> 'a1) -> (string -> 'a1) -> (Universe.t -> term list ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> term -> 'a1

  val term_rec :
    (int -> 'a1) -> (ident -> 'a1) -> (int -> term list -> 'a1) -> (Sort.t ->
    'a1) -> (term -> 'a1 -> cast_kind -> term -> 'a1 -> 'a1) -> (aname ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> (aname -> term -> 'a1 -> term ->
    'a1 -> 'a1) -> (aname -> term -> 'a1 -> term -> 'a1 -> term -> 'a1 ->
    'a1) -> (term -> 'a1 -> term list -> 'a1) -> (kername -> Instance.t ->
    'a1) -> (inductive -> Instance.t -> 'a1) -> (inductive -> int ->
    Instance.t -> 'a1) -> (case_info -> term predicate -> term -> 'a1 -> term
    branch list -> 'a1) -> (projection -> term -> 'a1 -> 'a1) -> (term
    mfixpoint -> int -> 'a1) -> (term mfixpoint -> int -> 'a1) -> (int ->
    'a1) -> (float -> 'a1) -> (string -> 'a1) -> (Universe.t -> term list ->
    term -> 'a1 -> term -> 'a1 -> 'a1) -> term -> 'a1

  val hole : term

  val mkApps : term -> term list -> term

  val lift : int -> int -> term -> term

  val subst : term list -> int -> term -> term

  val subst1 : term -> int -> term -> term

  val closedn : int -> term -> bool

  val noccur_between : int -> int -> term -> bool

  val subst_instance_constr : term rocq_UnivSubst

  val closedu : int -> term -> bool

  module Env :
   sig
    type context_decl = term TemplateBasicAst.context_decl

    type context = context_decl list

    val vass : aname -> term -> context_decl

    val vdef : aname -> term -> term -> context_decl

    type constructor_body = Env.constructor_body = { cstr_name : ident;
                                                     cstr_args : context;
                                                     cstr_indices : term list;
                                                     cstr_type : term;
                                                     cstr_arity : int }

    val cstr_name : constructor_body -> ident

    val cstr_args : constructor_body -> context

    val cstr_indices : constructor_body -> term list

    val cstr_type : constructor_body -> term

    val cstr_arity : constructor_body -> int

    type projection_body = Env.projection_body = { proj_name : ident;
                                                   proj_relevance : relevance;
                                                   proj_type : term }

    val proj_name : projection_body -> ident

    val proj_relevance : projection_body -> relevance

    val proj_type : projection_body -> term

    type one_inductive_body = Env.one_inductive_body = { ind_name : ident;
                                                         ind_indices : 
                                                         context;
                                                         ind_sort : Sort.t;
                                                         ind_type : term;
                                                         ind_kelim : 
                                                         allowed_eliminations;
                                                         ind_ctors : 
                                                         constructor_body list;
                                                         ind_projs : 
                                                         projection_body list;
                                                         ind_relevance : 
                                                         relevance }

    val ind_name : one_inductive_body -> ident

    val ind_indices : one_inductive_body -> context

    val ind_sort : one_inductive_body -> Sort.t

    val ind_type : one_inductive_body -> term

    val ind_kelim : one_inductive_body -> allowed_eliminations

    val ind_ctors : one_inductive_body -> constructor_body list

    val ind_projs : one_inductive_body -> projection_body list

    val ind_relevance : one_inductive_body -> relevance

    type mutual_inductive_body = Env.mutual_inductive_body = { ind_finite : 
                                                               recursivity_kind;
                                                               ind_npars : 
                                                               int;
                                                               ind_params : 
                                                               context;
                                                               ind_bodies : 
                                                               one_inductive_body
                                                               list;
                                                               ind_universes : 
                                                               universes_decl;
                                                               ind_variance : 
                                                               Variance.t
                                                               list option }

    val ind_finite : mutual_inductive_body -> recursivity_kind

    val ind_npars : mutual_inductive_body -> int

    val ind_params : mutual_inductive_body -> context

    val ind_bodies : mutual_inductive_body -> one_inductive_body list

    val ind_universes : mutual_inductive_body -> universes_decl

    val ind_variance : mutual_inductive_body -> Variance.t list option

    type constant_body = Env.constant_body = { cst_type : term;
                                               cst_body : term option;
                                               cst_universes : universes_decl;
                                               cst_relevance : relevance }

    val cst_type : constant_body -> term

    val cst_body : constant_body -> term option

    val cst_universes : constant_body -> universes_decl

    val cst_relevance : constant_body -> relevance

    type global_decl = Env.global_decl =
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

    type global_env = Env.global_env = { universes : ContextSet.t;
                                         declarations : global_declarations;
                                         retroknowledge : Environment.Retroknowledge.t }

    val universes : global_env -> ContextSet.t

    val declarations : global_env -> global_declarations

    val retroknowledge : global_env -> Environment.Retroknowledge.t

    val empty_global_env : global_env

    type global_env_ext = global_env * universes_decl

    type program = global_env * term
   end

  val tDummy : term

  val mkApp : term -> term -> term

  val isApp : term -> bool

  val isLambda : term -> bool

  type parameter_entry = Ast0.parameter_entry = { parameter_entry_type : 
                                                  term;
                                                  parameter_entry_universes : 
                                                  universes_entry }

  val parameter_entry_type : parameter_entry -> term

  val parameter_entry_universes : parameter_entry -> universes_entry

  type definition_entry = Ast0.definition_entry = { definition_entry_type : 
                                                    term option;
                                                    definition_entry_body : 
                                                    term;
                                                    definition_entry_universes : 
                                                    universes_entry;
                                                    definition_entry_opaque : 
                                                    bool }

  val definition_entry_type : definition_entry -> term option

  val definition_entry_body : definition_entry -> term

  val definition_entry_universes : definition_entry -> universes_entry

  val definition_entry_opaque : definition_entry -> bool

  type constant_entry = Ast0.constant_entry =
  | ParameterEntry of parameter_entry
  | DefinitionEntry of definition_entry

  val constant_entry_rect :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1

  val constant_entry_rec :
    (parameter_entry -> 'a1) -> (definition_entry -> 'a1) -> constant_entry
    -> 'a1

  type one_inductive_entry = Ast0.one_inductive_entry = { mind_entry_typename : 
                                                          ident;
                                                          mind_entry_arity : 
                                                          term;
                                                          mind_entry_consnames : 
                                                          ident list;
                                                          mind_entry_lc : 
                                                          term list }

  val mind_entry_typename : one_inductive_entry -> ident

  val mind_entry_arity : one_inductive_entry -> term

  val mind_entry_consnames : one_inductive_entry -> ident list

  val mind_entry_lc : one_inductive_entry -> term list

  type mutual_inductive_entry = Ast0.mutual_inductive_entry = { mind_entry_record : 
                                                                ident option
                                                                option;
                                                                mind_entry_finite : 
                                                                recursivity_kind;
                                                                mind_entry_params : 
                                                                Env.context;
                                                                mind_entry_inds : 
                                                                one_inductive_entry
                                                                list;
                                                                mind_entry_universes : 
                                                                universes_entry;
                                                                mind_entry_template : 
                                                                bool;
                                                                mind_entry_variance : 
                                                                Variance.t
                                                                option list
                                                                option;
                                                                mind_entry_private : 
                                                                bool option }

  val mind_entry_record : mutual_inductive_entry -> ident option option

  val mind_entry_finite : mutual_inductive_entry -> recursivity_kind

  val mind_entry_params : mutual_inductive_entry -> Env.context

  val mind_entry_inds : mutual_inductive_entry -> one_inductive_entry list

  val mind_entry_universes : mutual_inductive_entry -> universes_entry

  val mind_entry_template : mutual_inductive_entry -> bool

  val mind_entry_variance :
    mutual_inductive_entry -> Variance.t option list option

  val mind_entry_private : mutual_inductive_entry -> bool option
 end

module TE :
 sig
  type context_decl = Ast0.term TemplateBasicAst.context_decl

  type context = context_decl list

  val vass : aname -> Ast0.term -> context_decl

  val vdef : aname -> Ast0.term -> Ast0.term -> context_decl

  type constructor_body = Env.constructor_body = { cstr_name : ident;
                                                   cstr_args : context;
                                                   cstr_indices : Ast0.term
                                                                  list;
                                                   cstr_type : Ast0.term;
                                                   cstr_arity : int }

  val cstr_name : constructor_body -> ident

  val cstr_args : constructor_body -> context

  val cstr_indices : constructor_body -> Ast0.term list

  val cstr_type : constructor_body -> Ast0.term

  val cstr_arity : constructor_body -> int

  type projection_body = Env.projection_body = { proj_name : ident;
                                                 proj_relevance : relevance;
                                                 proj_type : Ast0.term }

  val proj_name : projection_body -> ident

  val proj_relevance : projection_body -> relevance

  val proj_type : projection_body -> Ast0.term

  type one_inductive_body = Env.one_inductive_body = { ind_name : ident;
                                                       ind_indices : 
                                                       context;
                                                       ind_sort : Sort.t;
                                                       ind_type : Ast0.term;
                                                       ind_kelim : allowed_eliminations;
                                                       ind_ctors : constructor_body
                                                                   list;
                                                       ind_projs : projection_body
                                                                   list;
                                                       ind_relevance : 
                                                       relevance }

  val ind_name : one_inductive_body -> ident

  val ind_indices : one_inductive_body -> context

  val ind_sort : one_inductive_body -> Sort.t

  val ind_type : one_inductive_body -> Ast0.term

  val ind_kelim : one_inductive_body -> allowed_eliminations

  val ind_ctors : one_inductive_body -> constructor_body list

  val ind_projs : one_inductive_body -> projection_body list

  val ind_relevance : one_inductive_body -> relevance

  type mutual_inductive_body = Env.mutual_inductive_body = { ind_finite : 
                                                             recursivity_kind;
                                                             ind_npars : 
                                                             int;
                                                             ind_params : 
                                                             context;
                                                             ind_bodies : 
                                                             one_inductive_body
                                                             list;
                                                             ind_universes : 
                                                             universes_decl;
                                                             ind_variance : 
                                                             Variance.t list
                                                             option }

  val ind_finite : mutual_inductive_body -> recursivity_kind

  val ind_npars : mutual_inductive_body -> int

  val ind_params : mutual_inductive_body -> context

  val ind_bodies : mutual_inductive_body -> one_inductive_body list

  val ind_universes : mutual_inductive_body -> universes_decl

  val ind_variance : mutual_inductive_body -> Variance.t list option

  type constant_body = Env.constant_body = { cst_type : Ast0.term;
                                             cst_body : Ast0.term option;
                                             cst_universes : universes_decl;
                                             cst_relevance : relevance }

  val cst_type : constant_body -> Ast0.term

  val cst_body : constant_body -> Ast0.term option

  val cst_universes : constant_body -> universes_decl

  val cst_relevance : constant_body -> relevance

  type global_decl = Env.global_decl =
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

  type global_env = Env.global_env = { universes : ContextSet.t;
                                       declarations : global_declarations;
                                       retroknowledge : Environment.Retroknowledge.t }

  val universes : global_env -> ContextSet.t

  val declarations : global_env -> global_declarations

  val retroknowledge : global_env -> Environment.Retroknowledge.t

  val empty_global_env : global_env

  type global_env_ext = global_env * universes_decl

  type program = global_env * Ast0.term
 end

module TB :
 sig
  type 'term def = 'term TemplateBasicAst.def = { dname : aname;
                                                  dtype : 'term;
                                                  dbody : 'term; rarg : 
                                                  int }

  val dname : 'a1 def -> aname

  val dtype : 'a1 def -> 'a1

  val dbody : 'a1 def -> 'a1

  val rarg : 'a1 def -> int

  val rocq_NoConfusionPackage_def : 'a1 def rocq_NoConfusionPackage

  val def_eq_dec : 'a1 rocq_EqDec -> 'a1 def rocq_EqDec

  val string_of_def : ('a1 -> String.t) -> 'a1 def -> String.t

  val print_def :
    ('a1 -> String.t) -> ('a1 -> String.t) -> 'a1 def -> String.t

  val map_def : ('a1 -> 'a2) -> ('a1 -> 'a2) -> 'a1 def -> 'a2 def

  type 'term mfixpoint = 'term def list

  val test_def : ('a1 -> bool) -> ('a1 -> bool) -> 'a1 def -> bool

  type 'term context_decl = 'term TemplateBasicAst.context_decl = { decl_name : 
                                                                    aname;
                                                                    decl_body : 
                                                                    'term
                                                                    option;
                                                                    decl_type : 
                                                                    'term }

  val decl_name : 'a1 context_decl -> aname

  val decl_body : 'a1 context_decl -> 'a1 option

  val decl_type : 'a1 context_decl -> 'a1

  val rocq_NoConfusionPackage_context_decl :
    'a1 context_decl rocq_NoConfusionPackage

  val map_decl : ('a1 -> 'a2) -> 'a1 context_decl -> 'a2 context_decl

  val map_context :
    ('a1 -> 'a2) -> 'a1 context_decl list -> 'a2 context_decl list

  val forget_types : 'a1 context_decl list -> aname list
 end

val trans_prim : (P.term -> T.term) -> P.term prim_val -> T.term

val trans : P.term -> T.term

val trans_decl : (Sort.t, term) BasicAst.context_decl -> TE.context_decl

val trans_local : PE.context -> TE.context

val abstract_inductive_block :
  kername -> int -> int -> Instance.t -> T.term -> T.term

val abstract_block_context :
  kername -> int -> int -> Instance.t -> TE.context -> TE.context

val trans_constructor_body :
  kername -> int -> int -> Instance.t -> PE.constructor_body ->
  TE.constructor_body

val trans_projection_body : PE.projection_body -> TE.projection_body

val trans_one_ind_body :
  kername -> int -> int -> Instance.t -> PE.one_inductive_body ->
  TE.one_inductive_body option

val trans_constant_body : PE.constant_body -> TE.constant_body

val trans_minductive_body :
  kername -> PE.mutual_inductive_body -> TE.mutual_inductive_body option

val trans_global_decl : kername -> PE.global_decl -> TE.global_decl option

val trans_global_decls :
  PE.global_declarations -> TE.global_declarations option
