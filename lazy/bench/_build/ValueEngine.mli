open All_Forall
open Ast0
open BasicAst
open Bool
open Classes0
open Datatypes
open Decimal
open IL
open ILLazyMachine
open ILMachine
open ILRed
open Kernames
open LazyFront
open LazyIndex
open LazyReadback
open List0
open ListDef
open MRList
open MROption
open Nat0
open Number
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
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

val ctx_leaves_acc :
  (int -> T.term -> leaf list -> leaf list) -> int -> (aname * T.term option)
  list -> leaf list -> leaf list

val leaves_acc :
  int -> E.global_declarations -> int -> T.term -> leaf list -> leaf list

val ctx_depth : int

val decl_terms : E.context -> T.term list

val ind_type_terms :
  E.mutual_inductive_body -> inductive -> Instance.t -> E.one_inductive_body
  -> T.term list

val atom_type_terms : E.global_declarations -> latom -> T.term list

val extra_inds : leaf list -> latom list

val child_atoms : leaf list -> latom list

val atom_children :
  E.global_declarations -> E.context -> int -> latom -> T.term option * leaf
  list

val vclosure_step :
  E.global_declarations -> E.context -> int -> cstate -> cstate

val vclosure :
  int -> E.global_declarations -> E.context -> int -> T.term list -> cstate

type vprog = { vp__UU03a3_ : E.global_declarations; vp_lvl : int;
               vp_tb : tables; vp_mr : mreadings; vp_ng : int; vp_nhyp : 
               int; vp_body : (int -> T.term option); vp_gcode : (int -> il);
               vp_eager : bool; vp_F : flags; vp_G : gtab; vp_slots : 
               gtab; vp_atype : tvalue option Thunk.Thunk.thunk arr;
               vp_ctype : tvalue option Thunk.Thunk.thunk arr;
               vp_aind : (E.mutual_inductive_body * E.one_inductive_body)
                         option Thunk.Thunk.thunk arr;
               vp_cdecl : (E.mutual_inductive_body * E.constructor_body)
                          option Thunk.Thunk.thunk arr;
               vp_Fon : flags; vp_Gon : gtab }

val nodelta : flags -> flags

val has_body : vprog -> int -> bool

val mk_slots :
  flags -> mreadings -> int -> gtab -> (int -> il) -> (int -> T.term option)
  -> int -> gtab

val vchecks : bool -> bool -> int -> il list -> il option list -> bool

val leaf_in : vprog -> leaf -> bool

val vinject : vprog -> int -> tvalue list -> T.term -> tvalue option

val level_value : vprog -> int -> tvalue

val vinject_at : vprog -> int -> int -> tvalue list -> T.term -> tvalue option

val vinductive_subst :
  inductive -> Instance.t -> E.mutual_inductive_body -> T.term list

val vconstructor_type :
  inductive -> Instance.t -> E.mutual_inductive_body -> E.constructor_body ->
  T.term

val atom_type : vprog -> int -> latom -> tvalue option

val ctor_type :
  vprog -> int -> ((inductive * int) * Instance.t) -> tvalue option

val vload :
  bool -> int -> E.global_declarations -> E.context -> T.term list ->
  (vprog * tvalue list) option

val vfresh : vprog -> int -> tvalue

val vapply : vprog -> int -> tvalue -> tvalue list -> tvalue

val veval : vprog -> int -> il -> tvalue list -> tvalue

val vthunk : vprog -> int -> il -> tvalue list -> tvalue

val fix_rel : (((aname * il) * int) * il) list -> int -> bool

val vunfold1 : int -> vprog -> tvalue -> tvalue option

val vunfold_on : int -> vprog -> tvalue -> tvalue option

val vunfold_all : int -> vprog -> tvalue -> tvalue option

val vloop_cont :
  (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
  tvalue

val vloop_with :
  (int -> vprog -> tvalue -> tvalue option) -> int -> vprog -> tvalue ->
  tvalue option

val vunfold_off_loop : int -> vprog -> tvalue -> tvalue option

val vunfold_on_loop : int -> vprog -> tvalue -> tvalue option

type zfr =
| ZSw of cinfo * il list * il * ((aname * il option) list * il) list
   * tvalue list * tvalue list
| ZProj of int * tvalue list
| ZFix of (((aname * il) * int) * il) list * tvalue list * int * tvalue list
   * tvalue list

val zrerun : int -> vprog -> zfr -> tvalue -> tvalue

val vzloop :
  int -> vprog -> ((zfr * tvalue) * bool) list -> tvalue -> bool -> bool ->
  tvalue option

val vzpop :
  int -> vprog -> ((zfr * tvalue) * bool) list -> tvalue -> bool -> bool ->
  tvalue option

val vunfold_offz : int -> vprog -> tvalue -> tvalue option

val vwhnf : bool -> int -> vprog -> tvalue -> tvalue option

type vhd =
| VSort of Sort.t * int
| VProd of aname * tvalue * tvalue
| VLam of tvalue
| VInd of inductive * Instance.t * int
| VCtor of int
| VLevel of int * int
| VConst of kername * Instance.t * int
| VFix of (((aname * il) * int) * il) list * tvalue list * int
| VCoFix of (aname * int) list * int * int
| VCase of cinfo * il list * il * tvalue
   * ((aname * il option) list * il) list * tvalue list
| VProjCoFix of int * tvalue
| VOther

type vfr =
| VFApp of tvalue list
| VFCase of cinfo * il list * il * ((aname * il option) list * il) list
   * tvalue list
| VFProj of int
| VFFix of tvalue

val cons_app : tvalue list -> vfr list -> vfr list

val atom_head : vprog -> int -> vhd

val is_cofix_value : vprog -> tvalue -> bool

val case_frozen : vprog -> cinfo -> bool

val vspine : int -> vprog -> tvalue -> vfr list -> vhd * vfr list

val view_depth : int

val vview : vprog -> tvalue -> vhd * vfr list

val head_value : vhd -> tvalue

val vapp : tvalue -> tvalue list -> tvalue

val vplug : int -> vprog -> vfr list -> tvalue -> tvalue

val eqb_rel : aname -> aname -> bool

val il_eqb : il -> il -> bool

val fix_code_eqb :
  (((aname * il) * int) * il) list -> (((aname * il) * int) * il) list -> bool

val list_il_eqb : il list -> il list -> bool

val env_agree :
  (tvalue -> tvalue -> bool) -> il -> tvalue list -> tvalue list -> bool

val vfast_eq : int -> tvalue -> tvalue -> bool

type prog = vprog

type value = tvalue

val il_levels : int -> int -> int -> (int -> int option) -> int -> il -> il

val vdecode : prog -> int -> value -> T.term option
