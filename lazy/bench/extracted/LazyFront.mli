open All_Forall
open Ast0
open BasicAst
open Bool
open Byte
open Classes0
open Datatypes
open GIdx
open IL
open ILMachine
open ILRed
open Kernames
open LazyIndex
open List0
open ListDef
open MRList
open MROption
open MRString
open Nat0
open PrimFloat
open PrimInt63
open PrimString
open ReflectEq
open TemplateBasicAst
open TemplateRed
open Universes0
open Bytestring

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

module E :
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
                                                             Variance.t list
                                                             option }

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

module B :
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

val lz_lookup : E.global_declarations -> kername -> E.global_decl option

val lz_inductive :
  E.global_declarations -> inductive ->
  (E.mutual_inductive_body * E.one_inductive_body) option

val lz_constructor :
  E.global_declarations -> inductive -> int ->
  (E.mutual_inductive_body * E.constructor_body) option

val lz_fields_context :
  inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body ->
  T.term list -> aname list -> E.context option

type latom =
| AHyp of int
| ASort of Sort.t
| AConst of kername * Instance.t
| AInd of inductive * Instance.t
| ACofix of (aname * int) list * int
| AHole

val eqb_relevance : relevance -> relevance -> bool

val eqb_name : name -> name -> bool

val eqb_aname : aname -> aname -> bool

val eqb_meta : (aname * int) list -> (aname * int) list -> bool

val eqb_dirpath : ident list -> ident list -> bool

val eqb_modpath : modpath -> modpath -> bool

val eqb_kn : kername -> kername -> bool

val eqb_ind : inductive -> inductive -> bool

val eqb_latom : latom -> latom -> bool

val akey : latom -> kername

type leaf =
| Latom of latom
| Lctor of inductive * int * Instance.t
| Lind of inductive * bool
| Linst of Instance.t * int option
| Lproj of projection
| Lbad

val lz_param_rels : int -> int -> T.term list

val ninv : T.term T.predicate -> int option

val case_indices : T.term T.predicate -> T.term list

val case_view :
  E.global_declarations -> case_info -> T.term T.predicate -> T.term T.branch
  list -> (aname * T.term option) list list option

val is_frozen : 'a1 option -> bool

val cofix_meta : T.term B.mfixpoint -> (aname * int) list

val ctx_leaves :
  (int -> T.term -> leaf list) -> int -> (aname * T.term option) list -> leaf
  list

val leaves_at : int -> E.global_declarations -> int -> T.term -> leaf list

val ctx_leaves_acc :
  (int -> T.term -> leaf list -> leaf list) -> int -> (aname * T.term option)
  list -> leaf list -> leaf list

val leaves_acc :
  int -> E.global_declarations -> int -> T.term -> leaf list -> leaf list

val dummy_ind : inductive

val dummy_proj : projection

type tables = { tb_atom : (latom -> gidx);
                tb_ctor : (inductive -> int -> Instance.t -> gidx);
                tb_ind : (inductive -> bool -> gidx);
                tb_inst : (Instance.t -> int option -> gidx);
                tb_proj : (projection -> gidx); tb_atom_of : (gidx -> latom);
                tb_ctor_of : (gidx -> (inductive * int) * Instance.t);
                tb_ind_of : (gidx -> inductive * bool);
                tb_inst_of : (gidx -> Instance.t * int option);
                tb_proj_of : (gidx -> projection) }

val ckey : ((inductive * int) * Instance.t) -> kername

val eq_ctor :
  ((inductive * int) * Instance.t) -> ((inductive * int) * Instance.t) -> bool

val ikey : (inductive * bool) -> kername

val eq_ind : (inductive * bool) -> (inductive * bool) -> bool

val ukey : (Instance.t * int option) -> kername

val eq_onat : int option -> int option -> bool

val eq_inst : (Instance.t * int option) -> (Instance.t * int option) -> bool

val pkey : projection -> kername

val eq_proj : projection -> projection -> bool

type lstate = { st_ctors : (((inductive * int) * Instance.t)
                           list * ((inductive * int) * Instance.t) aset);
                st_inds : ((inductive * bool) list * (inductive * bool) aset);
                st_insts : ((Instance.t * int option)
                           list * (Instance.t * int option) aset);
                st_projs : (projection list * projection aset); st_bad : 
                bool }

val st_empty : lstate

val st_leaf : lstate -> leaf -> lstate

val memo_hit : ('a1 -> 'a1 -> bool) -> 'a1 option -> 'a1 -> bool

val st_leaves :
  ((inductive * int) * Instance.t) option -> (inductive * bool) option ->
  leaf list -> lstate -> lstate

val st_fold : leaf list -> lstate -> lstate

val leaf_atoms : leaf list -> latom list

type lists = { l_atoms : latom list;
               l_ctors : ((inductive * int) * Instance.t) list;
               l_inds : (inductive * bool) list;
               l_insts : (Instance.t * int option) list;
               l_projs : projection list }

type lindex = { ix_atoms : latom index;
                ix_ctors : ((inductive * int) * Instance.t) index;
                ix_inds : (inductive * bool) index;
                ix_insts : (Instance.t * int option) index;
                ix_projs : projection index }

val lindex_of : lists -> lindex

val ix_has :
  ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> bool

val find_or :
  ('a1 -> kername) -> ('a1 -> 'a1 -> bool) -> 'a1 index -> 'a1 -> gidx -> gidx

val get_or : 'a1 arr -> gidx -> 'a1 -> 'a1

val lazy_tables : lists -> tables

val lazy_readings : lists -> tables -> readings

val ctor_shape :
  E.global_declarations -> ((inductive * int) * Instance.t) -> int * int

val lazy_mreadings : E.global_declarations -> lists -> readings -> mreadings

type policy = T.term -> bool

val lazy_policy : policy

val strict_policy : policy

val delay : policy -> T.term -> il -> il

val cinfo_of : tables -> case_info -> T.term T.predicate -> bool -> cinfo

val ctx_trans :
  (int -> T.term -> il) -> int -> (aname * T.term option) list -> (aname * il
  option) list

val hole_lams : int -> aname -> il -> il -> il

val trans_at :
  E.global_declarations -> tables -> int -> policy -> int -> T.term -> il

val atom_body : E.global_declarations -> E.context -> latom -> T.term option

val ctx_dterms : int -> E.context -> (int * T.term) list

val ind_dterms :
  E.mutual_inductive_body -> E.one_inductive_body -> (int * T.term) list

val sib_atoms :
  E.mutual_inductive_body -> inductive -> Instance.t -> latom list

val ind_marks :
  E.mutual_inductive_body -> inductive -> Instance.t -> E.one_inductive_body
  -> leaf list

val atom_dterms : E.global_declarations -> latom -> (int * T.term) list

val atom_marks : E.global_declarations -> latom -> leaf list

val type_leaf : leaf -> bool

val atom_type_leaves :
  (int -> T.term -> leaf list) -> E.global_declarations -> latom -> leaf list

val leaf_inds : leaf list -> latom list

val leaf_kids : leaf list -> latom list

val same_mind : kername -> latom -> bool

val atom_kids : E.global_declarations -> latom -> leaf list -> latom list

type cstate = { cs_seen : latom aset; cs_out : (latom * T.term option) list;
                cs_stack : ((latom * T.term option) option * latom list) list;
                cs_st : lstate }

val cs_done : cstate -> bool

val atom_leaves :
  E.global_declarations -> int -> latom -> T.term option -> leaf list

val closure_step :
  E.global_declarations -> E.context -> int -> cstate -> cstate

val iter_until : ('a1 -> bool) -> ('a1 -> 'a1) -> int -> 'a1 -> 'a1

val closure_bound : int

val closure_iter : ('a1 -> bool) -> ('a1 -> 'a1) -> int -> 'a1 -> 'a1

val closure :
  int -> E.global_declarations -> E.context -> int -> T.term -> cstate

type lazy_prog = { lp_goal : T.term; lp_lists : lists; lp_tb : tables;
                   lp_rd : readings; lp_mr : mreadings; lp_ng : int;
                   lp_F : flags; lp_body : (gidx -> T.term option);
                   lp_gcode : (gidx -> il); lp_glob : (gidx -> il);
                   lp_code : il; lp_ok : bool; lp_ix : lindex; lp_ngi : 
                   gidx }

val lazy_flags : (gidx -> T.term option) -> flags

val lazy_checks : bool -> bool -> gidx -> il -> il option list -> bool

val front_level : E.global_declarations -> int

val mk_lazy_prog :
  int -> E.global_declarations -> E.context -> policy -> T.term -> lazy_prog

val lazy_front :
  int -> E.global_declarations -> E.context -> T.term -> lazy_prog option
