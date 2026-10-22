open Ast0
open BasicAst
open Datatypes
open Kernames
open TemplateConversion
open Universes0
open ValueEager
open ValueSpec

module BE :
 sig
  val vflex : EagerValueOperations.value vhead -> (kername, int) sum option

  val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool

  val level_type :
    EagerValueOperations.value list -> int -> EagerValueOperations.value
    option

  val vprojs :
    EagerValueOperations.prog -> int -> inductive -> int -> int ->
    EagerValueOperations.value -> EagerValueOperations.value list option

  val vnorm :
    EagerValueOperations.value vframe list -> EagerValueOperations.value
    vframe list

  val vsplit_args :
    EagerValueOperations.value vframe list -> EagerValueOperations.value list
    option

  val vapp_run :
    EagerValueOperations.value vframe list -> EagerValueOperations.value
    vframe list * EagerValueOperations.value vframe list

  val vconsume :
    EagerValueOperations.value vframe -> EagerValueOperations.value vframe
    list -> EagerValueOperations.value vframe
    list * EagerValueOperations.value vframe list

  val vrels : int -> int -> term list

  val vfresh_env :
    EagerValueOperations.prog -> int -> int -> EagerValueOperations.value list

  val vno_lets : Env.context -> bool

  val vframe_lets_ok :
    Env.global_declarations -> EagerValueOperations.value vframe -> bool

  val vfield_types :
    EagerValueOperations.prog -> int -> EagerValueOperations.value list ->
    Env.context -> EagerValueOperations.value list option

  val vpred_types :
    EagerValueOperations.prog -> int -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.one_inductive_body ->
    EagerValueOperations.value list -> aname list ->
    EagerValueOperations.value list option

  val vbranch_type :
    EagerValueOperations.prog -> int -> int -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body -> int ->
    EagerValueOperations.value list -> EagerValueOperations.value -> aname
    list -> (EagerValueOperations.value list * EagerValueOperations.value)
    option

  val vbranches :
    EagerValueOperations.prog -> (EagerValueOperations.value list ->
    EagerValueOperations.value -> Sort.t -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option) -> int ->
    EagerValueOperations.value list -> case_info -> Instance.t ->
    Env.mutual_inductive_body -> Env.constructor_body list ->
    EagerValueOperations.value list -> EagerValueOperations.value -> int ->
    (aname list * EagerValueOperations.value) list -> (aname
    list * EagerValueOperations.value) list -> bool option

  val vcase_step :
    Env.global_declarations -> template_universe_comparison ->
    EagerValueOperations.prog -> (EagerValueOperations.value list ->
    EagerValueOperations.value list -> Env.context ->
    EagerValueOperations.value list -> EagerValueOperations.value list ->
    bool option) -> (EagerValueOperations.value list ->
    EagerValueOperations.value -> Sort.t -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option) -> (EagerValueOperations.value
    list -> EagerValueOperations.value -> EagerValueOperations.value -> bool
    option) -> (EagerValueOperations.value list -> int ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> EagerValueOperations.value ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> bool option) -> int ->
    EagerValueOperations.value list -> case_info -> Instance.t ->
    EagerValueOperations.value list -> EagerValueOperations.value list ->
    aname list -> EagerValueOperations.value -> EagerValueOperations.value ->
    (aname list * EagerValueOperations.value) list -> case_info -> Instance.t
    -> EagerValueOperations.value list -> EagerValueOperations.value list ->
    EagerValueOperations.value -> EagerValueOperations.value -> (aname
    list * EagerValueOperations.value) list -> int ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> bool option

  val vcase_frame :
    Env.global_declarations -> template_universe_comparison ->
    EagerValueOperations.prog -> (EagerValueOperations.value list ->
    EagerValueOperations.value list -> Env.context ->
    EagerValueOperations.value list -> EagerValueOperations.value list ->
    bool option) -> (EagerValueOperations.value list ->
    EagerValueOperations.value -> Sort.t -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option) -> (EagerValueOperations.value
    list -> EagerValueOperations.value -> EagerValueOperations.value -> bool
    option) -> (EagerValueOperations.value list -> int ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> EagerValueOperations.value ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> bool option) -> int ->
    EagerValueOperations.value list -> int -> EagerValueOperations.value ->
    EagerValueOperations.value vframe list -> EagerValueOperations.value
    vframe list -> EagerValueOperations.value -> case_info -> Instance.t ->
    EagerValueOperations.value list -> EagerValueOperations.value list ->
    aname list -> EagerValueOperations.value -> (aname
    list * EagerValueOperations.value) list -> case_info -> Instance.t ->
    EagerValueOperations.value list -> EagerValueOperations.value list ->
    EagerValueOperations.value -> (aname list * EagerValueOperations.value)
    list -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> bool option

  val vplain_frame :
    Env.global_declarations -> EagerValueOperations.value vframe -> bool

  val vplain_head :
    EagerValueOperations.value vhead -> EagerValueOperations.value vframe
    list -> bool

  val vplain :
    Env.global_declarations -> (EagerValueOperations.value
    vhead * EagerValueOperations.value vframe list) -> bool

  val vreject :
    Env.global_declarations -> EagerValueOperations.prog ->
    EagerValueOperations.value -> EagerValueOperations.value -> bool option
    -> bool option

  val vframe_kind : EagerValueOperations.value vframe -> int

  val vreduce :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> bool ->
    EagerValueOperations.value -> EagerValueOperations.value option

  val vsingleton :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value option

  val vcompare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    Sort.t -> EagerValueOperations.value -> EagerValueOperations.value ->
    bool option

  val vtypes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option

  val vtelescope :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value list
    -> Env.context -> EagerValueOperations.value list ->
    EagerValueOperations.value list -> bool option

  val veqappr :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option

  val veqwhnf :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option

  val vrigid :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option

  val vneutral :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> bool option

  val vblock :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list ->
    (((aname * EagerValueOperations.value) * int) * EagerValueOperations.value)
    list ->
    (((aname * EagerValueOperations.value) * int) * EagerValueOperations.value)
    list -> bool option

  val vframes :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> int ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> EagerValueOperations.value ->
    EagerValueOperations.value -> EagerValueOperations.value vframe list ->
    EagerValueOperations.value vframe list -> bool option

  val vargs :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> EagerValueOperations.prog ->
    int -> EagerValueOperations.value list -> EagerValueOperations.value ->
    EagerValueOperations.value -> EagerValueOperations.value list ->
    EagerValueOperations.value list ->
    (EagerValueOperations.value * EagerValueOperations.value) option option

  val value_goals : Env.context -> term -> term -> term -> term list

  val value_compare :
    Env.global_declarations -> template_universe_comparison -> ((kername,
    int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term ->
    Sort.t -> term -> term -> bool option
 end
