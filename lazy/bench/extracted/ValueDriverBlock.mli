open Ast0
open BasicAst
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open Nat0
open Reflect
open TemplateBasicAst
open TemplateConversion
open TemplateConversionPartial
open Universes0
open ValueSpec
open Monad_utils

module ValueDriverBlock :
 functor (L:VALUE_OPS) ->
 sig
  val vflex : L.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val inj_of :
    L.prog -> Env.context -> int -> int -> L.value list -> L.value option

  val vdecl_ind :
    L.prog -> L.value -> inductive ->
    (Env.mutual_inductive_body * Env.one_inductive_body) option

  val vinductive :
    L.prog -> inductive ->
    (Env.mutual_inductive_body * Env.one_inductive_body) option

  val vsame : L.prog -> L.value -> L.value -> bool

  val vkey_same :
    L.prog -> L.value -> L.value -> (kername, int) sum -> (kername, int) sum
    -> bool

  val level_type : L.value list -> int -> L.value option

  val vprojs :
    L.prog -> int -> inductive -> int -> int -> L.value -> L.value list option

  val vnorm : L.value vframe list -> L.value vframe list

  val vsplit_args : L.value vframe list -> L.value list option

  val vapp_run :
    L.value vframe list -> L.value vframe list * L.value vframe list

  val vconsume :
    L.value vframe -> L.value vframe list -> L.value vframe list * L.value
    vframe list

  val vrels : int -> int -> term list

  val vfresh_env : L.prog -> int -> int -> L.value list

  val vno_lets : Env.context -> bool

  val vframe_lets_ok :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> L.value vframe -> bool

  val vfield_types :
    L.prog -> int -> L.value list -> Env.context -> L.value list option

  val vpred_types :
    L.prog -> int -> case_info -> Instance.t -> Env.mutual_inductive_body ->
    Env.one_inductive_body -> L.value list -> aname list -> L.value list
    option

  val vbranch_type :
    L.prog -> int -> int -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body -> int -> L.value list
    -> L.value -> aname list -> (L.value list * L.value) option

  val vbranches :
    L.prog -> (L.value list -> L.value -> Sort.t -> L.value -> L.value ->
    bool option) -> int -> L.value list -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body list -> L.value list ->
    L.value -> int -> (aname list * L.value) list -> (aname list * L.value)
    list -> bool option

  val vcase_step :
    template_universe_comparison -> L.prog -> (L.value list -> L.value list
    -> Env.context -> (int -> int -> L.value list -> L.value option) -> int
    -> L.value list -> L.value list -> bool option) -> (L.value list ->
    L.value -> Sort.t -> L.value -> L.value -> bool option) -> (L.value list
    -> L.value -> L.value -> bool option) -> (L.value list -> int -> L.value
    -> L.value vframe list -> L.value vframe list -> L.value -> L.value ->
    L.value vframe list -> L.value vframe list -> bool option) -> int ->
    L.value list -> case_info -> Instance.t -> L.value list -> L.value list
    -> aname list -> L.value -> L.value -> (aname list * L.value) list ->
    case_info -> Instance.t -> L.value list -> L.value list -> L.value ->
    L.value -> (aname list * L.value) list -> int -> L.value -> L.value
    vframe list -> L.value vframe list -> bool option

  val vcase_frame :
    template_universe_comparison -> L.prog -> (L.value list -> L.value list
    -> Env.context -> (int -> int -> L.value list -> L.value option) -> int
    -> L.value list -> L.value list -> bool option) -> (L.value list ->
    L.value -> Sort.t -> L.value -> L.value -> bool option) -> (L.value list
    -> L.value -> L.value -> bool option) -> (L.value list -> int -> L.value
    -> L.value vframe list -> L.value vframe list -> L.value -> L.value ->
    L.value vframe list -> L.value vframe list -> bool option) -> int ->
    L.value list -> int -> L.value -> L.value vframe list -> L.value vframe
    list -> L.value -> case_info -> Instance.t -> L.value list -> L.value
    list -> aname list -> L.value -> (aname list * L.value) list -> case_info
    -> Instance.t -> L.value list -> L.value list -> L.value -> (aname
    list * L.value) list -> L.value vframe list -> L.value vframe list ->
    bool option

  val vplain_frame :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> L.value vframe -> bool

  val vplain_head : L.value vhead -> L.value vframe list -> bool

  val vplain :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> (L.value vhead * L.value vframe list) -> bool

  val vreject :
    L.prog -> (L.value vhead * L.value vframe list) -> (L.value
    vhead * L.value vframe list) -> bool option -> bool option

  val vframe_kind : L.value vframe -> int

  val vreduce :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> bool -> L.value -> L.value
    option

  val vsingleton :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value option

  val vcompare :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> Sort.t -> L.value
    -> L.value -> bool option

  val vtypes :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value -> bool
    option

  val vtelescope :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value list -> Env.context
    -> (int -> int -> L.value list -> L.value option) -> int -> L.value list
    -> L.value list -> bool option

  val veqappr :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value -> bool
    option

  val veqwhnf :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value -> bool
    option

  val vrigid :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value ->
    (L.value vhead * L.value vframe list) -> (L.value vhead * L.value vframe
    list) -> bool option

  val vneutral :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value ->
    (L.value vhead * L.value vframe list) -> (L.value vhead * L.value vframe
    list) -> bool option

  val vblock :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list ->
    (((aname * L.value) * int) * L.value) list ->
    (((aname * L.value) * int) * L.value) list -> bool option

  val vframes :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> int -> L.value -> L.value
    vframe list -> L.value vframe list -> L.value -> L.value -> L.value
    vframe list -> L.value vframe list -> bool option

  val vargs :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> L.prog -> int -> L.value list -> L.value -> L.value ->
    L.value list -> L.value list -> (L.value * L.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end
