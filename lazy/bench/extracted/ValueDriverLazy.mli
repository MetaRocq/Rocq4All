open Ast0
open BasicAst
open Datatypes
open Kernames
open TemplateConversion
open Universes0
open ValueLazy
open ValueSpec

module BL :
 sig
  val vflex : LazyValueOperations.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val inj_of :
    LazyValueOperations.prog -> Env.context -> int -> int ->
    LazyValueOperations.value list -> LazyValueOperations.value option

  val vdecl_ind :
    LazyValueOperations.prog -> LazyValueOperations.value -> inductive ->
    (Env.mutual_inductive_body * Env.one_inductive_body) option

  val vinductive :
    LazyValueOperations.prog -> inductive ->
    (Env.mutual_inductive_body * Env.one_inductive_body) option

  val vsame :
    LazyValueOperations.prog -> LazyValueOperations.value ->
    LazyValueOperations.value -> bool

  val vkey_same :
    LazyValueOperations.prog -> LazyValueOperations.value ->
    LazyValueOperations.value -> (kername, int) sum -> (kername, int) sum ->
    bool

  val level_type :
    LazyValueOperations.value list -> int -> LazyValueOperations.value option

  val vprojs :
    LazyValueOperations.prog -> int -> inductive -> int -> int ->
    LazyValueOperations.value -> LazyValueOperations.value list option

  val vnorm :
    LazyValueOperations.value vframe list -> LazyValueOperations.value vframe
    list

  val vsplit_args :
    LazyValueOperations.value vframe list -> LazyValueOperations.value list
    option

  val vapp_run :
    LazyValueOperations.value vframe list -> LazyValueOperations.value vframe
    list * LazyValueOperations.value vframe list

  val vconsume :
    LazyValueOperations.value vframe -> LazyValueOperations.value vframe list
    -> LazyValueOperations.value vframe list * LazyValueOperations.value
    vframe list

  val vrels : int -> int -> term list

  val vfresh_env :
    LazyValueOperations.prog -> int -> int -> LazyValueOperations.value list

  val vno_lets : Env.context -> bool

  val vframe_lets_ok :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> LazyValueOperations.value vframe -> bool

  val vfield_types :
    LazyValueOperations.prog -> int -> LazyValueOperations.value list ->
    Env.context -> LazyValueOperations.value list option

  val vpred_types :
    LazyValueOperations.prog -> int -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.one_inductive_body ->
    LazyValueOperations.value list -> aname list -> LazyValueOperations.value
    list option

  val vbranch_type :
    LazyValueOperations.prog -> int -> int -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body -> int ->
    LazyValueOperations.value list -> LazyValueOperations.value -> aname list
    -> (LazyValueOperations.value list * LazyValueOperations.value) option

  val vbranches :
    LazyValueOperations.prog -> (LazyValueOperations.value list ->
    LazyValueOperations.value -> Sort.t -> LazyValueOperations.value ->
    LazyValueOperations.value -> bool option) -> int ->
    LazyValueOperations.value list -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body list ->
    LazyValueOperations.value list -> LazyValueOperations.value -> int ->
    (aname list * LazyValueOperations.value) list -> (aname
    list * LazyValueOperations.value) list -> bool option

  val vcase_step :
    template_universe_comparison -> LazyValueOperations.prog ->
    (LazyValueOperations.value list -> LazyValueOperations.value list ->
    Env.context -> (int -> int -> LazyValueOperations.value list ->
    LazyValueOperations.value option) -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value list -> bool option) ->
    (LazyValueOperations.value list -> LazyValueOperations.value -> Sort.t ->
    LazyValueOperations.value -> LazyValueOperations.value -> bool option) ->
    (LazyValueOperations.value list -> LazyValueOperations.value ->
    LazyValueOperations.value -> bool option) -> (LazyValueOperations.value
    list -> int -> LazyValueOperations.value -> LazyValueOperations.value
    vframe list -> LazyValueOperations.value vframe list ->
    LazyValueOperations.value -> LazyValueOperations.value ->
    LazyValueOperations.value vframe list -> LazyValueOperations.value vframe
    list -> bool option) -> int -> LazyValueOperations.value list ->
    case_info -> Instance.t -> LazyValueOperations.value list ->
    LazyValueOperations.value list -> aname list -> LazyValueOperations.value
    -> LazyValueOperations.value -> (aname list * LazyValueOperations.value)
    list -> case_info -> Instance.t -> LazyValueOperations.value list ->
    LazyValueOperations.value list -> LazyValueOperations.value ->
    LazyValueOperations.value -> (aname list * LazyValueOperations.value)
    list -> int -> LazyValueOperations.value -> LazyValueOperations.value
    vframe list -> LazyValueOperations.value vframe list -> bool option

  val vcase_frame :
    template_universe_comparison -> LazyValueOperations.prog ->
    (LazyValueOperations.value list -> LazyValueOperations.value list ->
    Env.context -> (int -> int -> LazyValueOperations.value list ->
    LazyValueOperations.value option) -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value list -> bool option) ->
    (LazyValueOperations.value list -> LazyValueOperations.value -> Sort.t ->
    LazyValueOperations.value -> LazyValueOperations.value -> bool option) ->
    (LazyValueOperations.value list -> LazyValueOperations.value ->
    LazyValueOperations.value -> bool option) -> (LazyValueOperations.value
    list -> int -> LazyValueOperations.value -> LazyValueOperations.value
    vframe list -> LazyValueOperations.value vframe list ->
    LazyValueOperations.value -> LazyValueOperations.value ->
    LazyValueOperations.value vframe list -> LazyValueOperations.value vframe
    list -> bool option) -> int -> LazyValueOperations.value list -> int ->
    LazyValueOperations.value -> LazyValueOperations.value vframe list ->
    LazyValueOperations.value vframe list -> LazyValueOperations.value ->
    case_info -> Instance.t -> LazyValueOperations.value list ->
    LazyValueOperations.value list -> aname list -> LazyValueOperations.value
    -> (aname list * LazyValueOperations.value) list -> case_info ->
    Instance.t -> LazyValueOperations.value list -> LazyValueOperations.value
    list -> LazyValueOperations.value -> (aname
    list * LazyValueOperations.value) list -> LazyValueOperations.value
    vframe list -> LazyValueOperations.value vframe list -> bool option

  val vplain_frame :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> LazyValueOperations.value vframe -> bool

  val vplain_head :
    LazyValueOperations.value vhead -> LazyValueOperations.value vframe list
    -> bool

  val vplain :
    (inductive -> (Env.mutual_inductive_body * Env.one_inductive_body)
    option) -> (LazyValueOperations.value vhead * LazyValueOperations.value
    vframe list) -> bool

  val vreject :
    LazyValueOperations.prog -> (LazyValueOperations.value
    vhead * LazyValueOperations.value vframe list) ->
    (LazyValueOperations.value vhead * LazyValueOperations.value vframe list)
    -> bool option -> bool option

  val vframe_kind : LazyValueOperations.value vframe -> int

  val vreduce :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> bool -> LazyValueOperations.value -> LazyValueOperations.value
    option

  val vsingleton :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value option

  val vcompare :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> Sort.t -> LazyValueOperations.value
    -> LazyValueOperations.value -> bool option

  val vtypes :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value -> bool
    option

  val vtelescope :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value list -> Env.context -> (int -> int ->
    LazyValueOperations.value list -> LazyValueOperations.value option) ->
    int -> LazyValueOperations.value list -> LazyValueOperations.value list
    -> bool option

  val veqappr :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value -> bool
    option

  val veqwhnf :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value -> bool
    option

  val vrigid :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value ->
    (LazyValueOperations.value vhead * LazyValueOperations.value vframe list)
    -> (LazyValueOperations.value vhead * LazyValueOperations.value vframe
    list) -> bool option

  val vneutral :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value ->
    (LazyValueOperations.value vhead * LazyValueOperations.value vframe list)
    -> (LazyValueOperations.value vhead * LazyValueOperations.value vframe
    list) -> bool option

  val vblock :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list ->
    (((aname * LazyValueOperations.value) * int) * LazyValueOperations.value)
    list ->
    (((aname * LazyValueOperations.value) * int) * LazyValueOperations.value)
    list -> bool option

  val vframes :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> int -> LazyValueOperations.value -> LazyValueOperations.value
    vframe list -> LazyValueOperations.value vframe list ->
    LazyValueOperations.value -> LazyValueOperations.value ->
    LazyValueOperations.value vframe list -> LazyValueOperations.value vframe
    list -> bool option

  val vargs :
    template_universe_comparison -> ((kername, int) sum -> (kername, int) sum
    -> bool) -> LazyValueOperations.prog -> int -> LazyValueOperations.value
    list -> LazyValueOperations.value -> LazyValueOperations.value ->
    LazyValueOperations.value list -> LazyValueOperations.value list ->
    (LazyValueOperations.value * LazyValueOperations.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end
