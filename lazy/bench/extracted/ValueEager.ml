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

module EagerValueOperations =
 struct
  type prog = vprog

  type value = tvalue

  (** val load :
      int -> Env.global_declarations -> Env.context -> Ast0.term list ->
      (prog * value list) option **)

  let load =
    vload

  (** val inject : prog -> int -> value list -> Ast0.term -> value option **)

  let inject =
    vinject

  (** val fresh : prog -> int -> value **)

  let fresh =
    vfresh

  (** val whnf : int -> prog -> value -> value option **)

  let whnf =
    vwhnfc

  (** val apply : int -> prog -> value -> value list -> value option **)

  let apply =
    vapply

  (** val unfold1 : int -> prog -> value -> value option option **)

  let unfold1 =
    vunfold1c

  (** val view : prog -> value -> value vhead * value vframe list **)

  let view =
    vview

  (** val head : prog -> value -> value **)

  let head =
    vhead_val

  (** val lookup : prog -> kername -> Env.global_decl option **)

  let lookup =
    vlookup

  (** val decl_of : prog -> value -> (int * Env.global_decl) option **)

  let decl_of =
    vdecl_of

  (** val tele : prog -> value dref -> Env.context option **)

  let tele =
    vtele

  (** val dinject :
      prog -> value dref -> int -> int -> value list -> value option **)

  let dinject =
    vdinject

  (** val plug : int -> prog -> value vframe list -> value -> value option **)

  let plug =
    vplug

  (** val fast : prog -> value -> value -> bool **)

  let fast =
    vfast

  (** val decode : prog -> int -> value -> Ast0.term option **)

  let decode =
    vdec

  (** val decodes : prog -> int -> value list -> Ast0.term list option **)

  let decodes p d vs =
    monad_map (Obj.magic option_monad) (Obj.magic decode p d) vs

  (** val decode_closure : prog -> int -> int -> value -> Ast0.term option **)

  let decode_closure p d k v =
    match decode p d v with
    | Some t0 -> strip_lams k t0
    | None -> None

  (** val decode_branches :
      prog -> int -> (aname list * value) list -> Ast0.term Ast0.branch list
      option **)

  let decode_branches p d brs =
    monad_map (Obj.magic option_monad) (fun pat ->
      let (names, b) = pat in
      (match decode_closure p d (length names) b with
       | Some body -> Some (Obj.magic { T.bcontext = names; T.bbody = body })
       | None -> None))
      brs

  (** val decode_case :
      prog -> int -> case_info -> Instance.t -> value list -> value list
      option -> aname list -> value -> Ast0.term -> (aname list * value) list
      -> Ast0.term option **)

  let decode_case p d ci u pars pinv pnames pred c brs =
    match decodes p d pars with
    | Some pars' ->
      (match decode_closure p d (length pnames) pred with
       | Some pred' ->
         (match decode_branches p d brs with
          | Some brs' ->
            let pinv' =
              match pinv with
              | Some l -> decodes p d l
              | None -> Some []
            in
            (match pinv' with
             | Some pinv'' ->
               Some (Ast0.Rocq_tCase (ci,
                 (Obj.magic { T.puinst = u; T.pparams = pars'; T.pcontext =
                   pnames; T.preturn = pred'; T.pinvert =
                   (option_map (fun _ -> pinv'') pinv) }),
                 c, brs'))
             | None -> None)
          | None -> None)
       | None -> None)
    | None -> None

  (** val decode_fix :
      prog -> int -> (((aname * value) * int) * value) list -> Ast0.term
      mfixpoint option **)

  let decode_fix p d mfix =
    monad_map (Obj.magic option_monad) (fun pat ->
      let (y, body) = pat in
      let (y0, rarg0) = y in
      let (na, ty) = y0 in
      (match decode p d ty with
       | Some ty' ->
         (match decode_closure p d (length mfix) body with
          | Some body' ->
            Some
              (Obj.magic { B.dname = na; B.dtype = ty'; B.dbody = body';
                B.rarg = rarg0 })
          | None -> None)
       | None -> None))
      mfix

  (** val decode_head : prog -> int -> value vhead -> Ast0.term option **)

  let decode_head p d = function
  | HSort s -> Some (Ast0.Rocq_tSort s)
  | HProd (na, dom, cod) ->
    (match decode p d dom with
     | Some a ->
       (match decode_closure p d (Stdlib.Int.succ 0) cod with
        | Some b -> Some (Ast0.Rocq_tProd (na, a, b))
        | None -> None)
     | None -> None)
  | HLambda (na, dom, body) ->
    (match decode p d dom with
     | Some a ->
       (match decode_closure p d (Stdlib.Int.succ 0) body with
        | Some b -> Some (Ast0.Rocq_tLambda (na, a, b))
        | None -> None)
     | None -> None)
  | HInd (i, u) -> Some (Ast0.Rocq_tInd (i, u))
  | HConstruct (i, k, u) -> Some (Ast0.Rocq_tConstruct (i, k, u))
  | HLevel l ->
    if (fun (n : int) (m : int) -> n < m) l d
    then Some (Ast0.Rocq_tRel (sub (sub d (Stdlib.Int.succ 0)) l))
    else None
  | HConst (c, u) -> Some (Ast0.Rocq_tConst (c, u))
  | HFix (mfix, idx) ->
    option_map (fun m -> Ast0.Rocq_tFix (m, idx)) (decode_fix p d mfix)
  | HCoFix (mfix, idx) ->
    option_map (fun m -> Ast0.Rocq_tCoFix (m, idx)) (decode_fix p d mfix)
  | HCase (ci, u, pars, pinv, pnames, pred, c, brs) ->
    (match decode p d c with
     | Some c' -> decode_case p d ci u pars pinv pnames pred c' brs
     | None -> None)

  (** val decode_frame :
      prog -> int -> value vframe -> Ast0.term -> Ast0.term option **)

  let decode_frame p d f x =
    match f with
    | FApp args -> option_map (Ast0.mkApps x) (decodes p d args)
    | FCase (ci, u, pars, pinv, pnames, pred, brs) ->
      decode_case p d ci u pars pinv pnames pred x brs
    | FProj p0 -> Some (Ast0.Rocq_tProj (p0, x))
    | FFix fixapp ->
      option_map (fun f0 -> Ast0.mkApps f0 (x :: [])) (decode p d fixapp)

  (** val decode_frames :
      prog -> int -> value vframe list -> Ast0.term -> Ast0.term option **)

  let rec decode_frames p d k x =
    match k with
    | [] -> Some x
    | f :: k0 ->
      (match decode_frame p d f x with
       | Some y -> decode_frames p d k0 y
       | None -> None)

  (** val fresh_args :
      prog -> int -> PCUICEnvironment.context -> value list **)

  let fresh_args p d _UU0394_ =
    map (fun i -> fresh p ((+) d i)) (seq 0 (length _UU0394_))
 end
