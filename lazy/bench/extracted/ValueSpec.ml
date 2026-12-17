open Ast0
open BasicAst
open Kernames
open PCUICAst
open TemplateBasicAst
open Universes0

type 'value vhead =
| HSort of Sort.t
| HProd of aname * 'value * 'value
| HLambda of aname * 'value * 'value
| HInd of inductive * Instance.t
| HConstruct of inductive * int * Instance.t
| HLevel of int
| HConst of kername * Instance.t
| HFix of (((aname * 'value) * int) * 'value) list * int
| HCoFix of (((aname * 'value) * int) * 'value) list * int
| HCase of case_info * Instance.t * 'value list * 'value list option
   * aname list * 'value * 'value * (aname list * 'value) list

type 'value vframe =
| FApp of 'value list
| FCase of case_info * Instance.t * 'value list * 'value list option
   * aname list * 'value * (aname list * 'value) list
| FProj of projection
| FFix of 'value

(** val strip_lams : int -> Ast0.term -> Ast0.term option **)

let rec strip_lams k t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> Some t0)
    (fun k0 ->
    match t0 with
    | Ast0.Rocq_tLambda (_, _, b) -> strip_lams k0 b
    | _ -> None)
    k

type 'value dref =
| DCtor of 'value
| DInd of 'value
| DRec of 'value
| DConstTy of 'value
| DProjTy of 'value * int

(** val decl_term : Env.context_decl -> Ast0.term **)

let decl_term d =
  match d.decl_body with
  | Some b -> b
  | None -> d.decl_type

module type VALUE_OPS =
 sig
  type prog

  type value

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
