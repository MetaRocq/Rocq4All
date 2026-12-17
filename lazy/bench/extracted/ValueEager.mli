open Ast0
open BasicAst
open Datatypes
open ILLazyMachine
open Kernames
open ListDef
open Nat0
open PCUICAst
open TemplateBasicAst
open Universes0
open ValueCofix
open ValueDecl
open ValueInject
open ValueInstance
open ValueOps
open ValueSpec
open ValueSteps
open ValueView
open ValueWhnf
open Monad_utils

module EagerValueOperations :
 sig
  type prog = vprog

  type value = tvalue

  val load :
    int -> Env.global_declarations -> Env.context -> Ast0.term list ->
    (prog * value list) option

  val inject : prog -> int -> value list -> Ast0.term -> value option

  val fresh : prog -> int -> value

  val whnf : int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option option

  val view : prog -> value -> value vhead * value vframe list

  val head : prog -> value -> value

  val lookup : prog -> kername -> Env.global_decl option

  val decl_of : prog -> value -> (int * Env.global_decl) option

  val tele : prog -> value dref -> Env.context option

  val dinject : prog -> value dref -> int -> int -> value list -> value option

  val plug : int -> prog -> value vframe list -> value -> value option

  val fast : prog -> value -> value -> bool

  val decode : prog -> int -> value -> Ast0.term option

  val decodes : prog -> int -> value list -> Ast0.term list option

  val decode_closure : prog -> int -> int -> value -> Ast0.term option

  val decode_branches :
    prog -> int -> (aname list * value) list -> Ast0.term Ast0.branch list
    option

  val decode_case :
    prog -> int -> case_info -> Instance.t -> value list -> value list option
    -> aname list -> value -> Ast0.term -> (aname list * value) list ->
    Ast0.term option

  val decode_fix :
    prog -> int -> (((aname * value) * int) * value) list -> Ast0.term
    mfixpoint option

  val decode_head : prog -> int -> value vhead -> Ast0.term option

  val decode_frame :
    prog -> int -> value vframe -> Ast0.term -> Ast0.term option

  val decode_frames :
    prog -> int -> value vframe list -> Ast0.term -> Ast0.term option

  val fresh_args : prog -> int -> PCUICEnvironment.context -> value list
 end
