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

module ValueDriverBlock =
 functor (L:VALUE_OPS) ->
 struct
  (** val vflex : L.value vhead -> (kername, int) sum option **)

  let vflex = function
  | HLevel l -> Some (Rocq_inr l)
  | HConst (c, _) -> Some (Rocq_inl c)
  | _ -> None

  (** val vkey_eqb : (kername, int) sum -> (kername, int) sum -> bool **)

  let vkey_eqb k k' =
    match k with
    | Rocq_inl c ->
      (match k' with
       | Rocq_inl c' -> Kername.reflect_kername c c'
       | Rocq_inr _ -> false)
    | Rocq_inr l ->
      (match k' with
       | Rocq_inl _ -> false
       | Rocq_inr l' -> (fun (n : int) (m : int) -> n = m) l l')

  (** val level_type : L.value list -> int -> L.value option **)

  let level_type _UU0393_v l =
    nth_error _UU0393_v (sub (sub (length _UU0393_v) (Stdlib.Int.succ 0)) l)

  (** val vprojs :
      L.prog -> int -> inductive -> int -> int -> L.value -> L.value list
      option **)

  let vprojs p d ind npars count v =
    monad_map (Obj.magic option_monad) (fun k ->
      Obj.magic L.inject p d (v :: []) (Rocq_tProj ({ proj_ind = ind;
        proj_npars = npars; proj_arg = k }, (Rocq_tRel 0))))
      (seq 0 count)

  (** val vnorm : L.value vframe list -> L.value vframe list **)

  let rec vnorm = function
  | [] -> []
  | f :: k0 ->
    (match f with
     | FApp xs ->
       (match vnorm k0 with
        | [] -> (FApp xs) :: []
        | v :: k' ->
          (match v with
           | FApp ys -> (FApp (app xs ys)) :: k'
           | x -> (FApp xs) :: (x :: k')))
     | _ -> f :: (vnorm k0))

  (** val vsplit_args : L.value vframe list -> L.value list option **)

  let vsplit_args = function
  | [] -> Some []
  | v :: l ->
    (match v with
     | FApp a -> (match l with
                  | [] -> Some a
                  | _ :: _ -> None)
     | _ -> None)

  (** val vapp_run :
      L.value vframe list -> L.value vframe list * L.value vframe list **)

  let rec vapp_run k = match k with
  | [] -> ([], k)
  | v :: k0 ->
    (match v with
     | FApp xs -> let (a, b) = vapp_run k0 in (((FApp xs) :: a), b)
     | _ -> ([], k))

  (** val vconsume :
      L.value vframe -> L.value vframe list -> L.value vframe list * L.value
      vframe list **)

  let vconsume f k =
    match f with
    | FApp _ -> vapp_run k
    | _ -> ((firstn (Stdlib.Int.succ 0) k), (skipn (Stdlib.Int.succ 0) k))

  (** val vrels : int -> int -> term list **)

  let vrels m off =
    map (fun i -> Rocq_tRel (sub (sub ((+) off m) (Stdlib.Int.succ 0)) i))
      (seq 0 m)

  (** val vfresh_env : L.prog -> int -> int -> L.value list **)

  let vfresh_env p d o =
    rev (map (fun j -> L.fresh p ((+) d j)) (seq 0 o))

  (** val vno_lets : Env.context -> bool **)

  let vno_lets ctx =
    forallb (fun d -> match d.decl_body with
                      | Some _ -> false
                      | None -> true)
      ctx

  (** val vframe_lets_ok :
      Env.global_declarations -> L.value vframe -> bool **)

  let vframe_lets_ok declarations = function
  | FCase (ci, _, _, _, _, _, _) ->
    (match template_inductive (Obj.magic declarations) ci.ci_ind with
     | Some p ->
       let (md, id) = p in
       (&&)
         ((&&) (vno_lets (Obj.magic md).Env.ind_params)
           (vno_lets (Obj.magic id).Env.ind_indices))
         (forallb (fun cd -> vno_lets cd.Env.cstr_args)
           (Obj.magic id).Env.ind_ctors)
     | None -> false)
  | _ -> true

  (** val vfield_types :
      L.prog -> int -> L.value list -> Env.context -> L.value list option **)

  let rec vfield_types p d pars = function
  | [] -> Some []
  | dcl :: rest ->
    (match L.inject p ((+) d (length rest))
             (app (vfresh_env p d (length rest)) (rev pars)) dcl.decl_type with
     | Some ty ->
       (match vfield_types p d pars rest with
        | Some tys -> Some (ty :: tys)
        | None -> None)
     | None -> None)

  (** val vpred_types :
      L.prog -> int -> case_info -> Instance.t -> Env.mutual_inductive_body
      -> Env.one_inductive_body -> L.value list -> aname list -> L.value list
      option **)

  let vpred_types p d ci u md id pars pn =
    match template_predicate_context ci (Obj.magic md) (Obj.magic id)
            (Obj.magic { T.puinst = u; T.pparams = (vrels (length pars) 0);
              T.pcontext = pn; T.preturn = (Rocq_tRel 0); T.pinvert = None }) with
    | Some pctx -> vfield_types p d pars pctx
    | None -> None

  (** val vbranch_type :
      L.prog -> int -> int -> case_info -> Instance.t ->
      Env.mutual_inductive_body -> Env.constructor_body -> int -> L.value
      list -> L.value -> aname list -> (L.value list * L.value) option **)

  let vbranch_type p n d ci u md cd k pars pred names =
    let m = length pars in
    (match template_fields_context ci.ci_ind u (Obj.magic md) (Obj.magic cd)
             (Obj.magic vrels m 0) names with
     | Some fields ->
       let kf = length fields in
       (match vfield_types p d pars fields with
        | Some tys ->
          (match template_parameter_values (Obj.magic md) u
                   (Obj.magic vrels m 0) with
           | Some values ->
             let envR = app (vfresh_env p d kf) (rev pars) in
             (match monad_map (Obj.magic option_monad) (fun t0 ->
                      L.inject p ((+) d kf) envR
                        (subst (Obj.magic values) kf
                          (subst
                            (Obj.magic template_inductive_subst ci.ci_ind u
                              md)
                            ((+) (length md.Env.ind_params) kf)
                            (subst_instance
                              (Obj.magic T.subst_instance_constr) u t0))))
                      cd.Env.cstr_indices with
              | Some idx ->
                (match L.inject p ((+) d kf) envR
                         (mkApps (Rocq_tConstruct (ci.ci_ind, k, u))
                           (app (map (lift kf 0) (vrels m 0))
                             (Obj.magic template_context_arguments fields 0))) with
                 | Some cstr ->
                   (match L.apply n p pred (app (Obj.magic idx) (cstr :: [])) with
                    | Some vr -> Some (tys, vr)
                    | None -> None)
                 | None -> None)
              | None -> None)
           | None -> None)
        | None -> None)
     | None -> None)

  (** val vbranches :
      L.prog -> (L.value list -> L.value -> Sort.t -> L.value -> L.value ->
      bool option) -> int -> L.value list -> case_info -> Instance.t ->
      Env.mutual_inductive_body -> Env.constructor_body list -> L.value list
      -> L.value -> int -> (aname list * L.value) list -> (aname
      list * L.value) list -> bool option **)

  let rec vbranches p cmp n _UU0393_v ci u md ctors pars pred k bs1 bs2 =
    match bs1 with
    | [] -> (match bs2 with
             | [] -> Some true
             | _ :: _ -> Some false)
    | p0 :: bs3 ->
      let (names, b1) = p0 in
      (match bs2 with
       | [] -> Some false
       | p1 :: bs4 ->
         let (_, b2) = p1 in
         (match nth_error ctors k with
          | Some cd ->
            (match vbranch_type p n (length _UU0393_v) ci u md cd k pars pred
                     names with
             | Some p2 ->
               let (tys, vty) = p2 in
               let ys =
                 map (fun j -> L.fresh p ((+) (length _UU0393_v) j))
                   (seq 0 (length tys))
               in
               (match L.apply n p b1 ys with
                | Some v1 ->
                  (match L.apply n p b2 ys with
                   | Some v2 ->
                     template_and
                       (cmp (app tys _UU0393_v) vty
                         (template_relevance_sort ci.ci_relevance) v1 v2)
                       (fun _ ->
                       vbranches p cmp n _UU0393_v ci u md ctors pars pred
                         (Stdlib.Int.succ k) bs3 bs4)
                   | None -> None)
                | None -> None)
             | None -> None)
          | None -> None))

  (** val vcase_step :
      Env.global_declarations -> template_universe_comparison -> L.prog ->
      (L.value list -> L.value list -> Env.context -> L.value list -> L.value
      list -> bool option) -> (L.value list -> L.value -> Sort.t -> L.value
      -> L.value -> bool option) -> (L.value list -> L.value -> L.value ->
      bool option) -> (L.value list -> int -> L.value -> L.value vframe list
      -> L.value vframe list -> L.value -> L.value -> L.value vframe list ->
      L.value vframe list -> bool option) -> int -> L.value list -> case_info
      -> Instance.t -> L.value list -> L.value list -> aname list -> L.value
      -> L.value -> (aname list * L.value) list -> case_info -> Instance.t ->
      L.value list -> L.value list -> L.value -> L.value -> (aname
      list * L.value) list -> int -> L.value -> L.value vframe list ->
      L.value vframe list -> bool option **)

  let vcase_step declarations universes p tel cmp typs frames n _UU0393_v ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' m w k1 k2 =
    if reflect_case_info ci ci'
    then (match template_inductive (Obj.magic declarations) ci.ci_ind with
          | Some p0 ->
            let (md, id) = p0 in
            if (&&)
                 ((&&) (vno_lets (Obj.magic md).Env.ind_params)
                   (vno_lets (Obj.magic id).Env.ind_indices))
                 (forallb (fun cd -> vno_lets cd.Env.cstr_args)
                   (Obj.magic id).Env.ind_ctors)
            then let d = length _UU0393_v in
                 template_and (universes.template_instance_compare u u')
                   (fun _ ->
                   template_and
                     (tel _UU0393_v [] (template_inductive_telescope u md id)
                       (app pars inv) (app pars' inv'))
                     (fun _ ->
                     match L.inject p d (rev (app pars inv))
                             (mkApps (Rocq_tInd (ci.ci_ind, u))
                               (vrels ((+) (length pars) (length inv)) 0)) with
                     | Some ity ->
                       template_and
                         (cmp _UU0393_v ity
                           (subst_instance subst_instance_sort u
                             (Obj.magic id).Env.ind_sort)
                           c c')
                         (fun _ ->
                         match vpred_types p d ci u (Obj.magic md)
                                 (Obj.magic id) pars pn with
                         | Some ptys ->
                           let xs =
                             map (fun j -> L.fresh p ((+) d j))
                               (seq 0 (length ptys))
                           in
                           (match L.apply n p pred xs with
                            | Some r1 ->
                              (match L.apply n p pred' xs with
                               | Some r2 ->
                                 template_and
                                   (typs (app ptys _UU0393_v) r1 r2)
                                   (fun _ ->
                                   template_and
                                     (vbranches p cmp n _UU0393_v ci u
                                       (Obj.magic md)
                                       (Obj.magic id).Env.ind_ctors pars pred
                                       0 brs brs')
                                     (fun _ ->
                                     match L.apply n p pred
                                             (app inv (c :: [])) with
                                     | Some ty ->
                                       frames _UU0393_v m w [] k1 ty
                                         (L.head p w) (vnorm k1) (vnorm k2)
                                     | None -> None))
                               | None -> None)
                            | None -> None)
                         | None -> None)
                     | None -> None))
            else None
          | None -> None)
    else Some false

  (** val vcase_frame :
      Env.global_declarations -> template_universe_comparison -> L.prog ->
      (L.value list -> L.value list -> Env.context -> L.value list -> L.value
      list -> bool option) -> (L.value list -> L.value -> Sort.t -> L.value
      -> L.value -> bool option) -> (L.value list -> L.value -> L.value ->
      bool option) -> (L.value list -> int -> L.value -> L.value vframe list
      -> L.value vframe list -> L.value -> L.value -> L.value vframe list ->
      L.value vframe list -> bool option) -> int -> L.value list -> int ->
      L.value -> L.value vframe list -> L.value vframe list -> L.value ->
      case_info -> Instance.t -> L.value list -> L.value list -> aname list
      -> L.value -> (aname list * L.value) list -> case_info -> Instance.t ->
      L.value list -> L.value list -> L.value -> (aname list * L.value) list
      -> L.value vframe list -> L.value vframe list -> bool option **)

  let vcase_frame declarations universes p tel cmp typs frames n _UU0393_v m w kw kr cur ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' k1 k2 =
    if reflect_case_info ci ci'
    then (match template_inductive (Obj.magic declarations) ci.ci_ind with
          | Some p0 ->
            let (md, id) = p0 in
            if (&&)
                 ((&&) (vno_lets (Obj.magic md).Env.ind_params)
                   (vno_lets (Obj.magic id).Env.ind_indices))
                 (forallb (fun cd -> vno_lets cd.Env.cstr_args)
                   (Obj.magic id).Env.ind_ctors)
            then let d = length _UU0393_v in
                 template_and (universes.template_instance_compare u u')
                   (fun _ ->
                   template_and
                     (tel _UU0393_v [] (template_inductive_telescope u md id)
                       (app pars inv) (app pars' inv'))
                     (fun _ ->
                     match vpred_types p d ci u (Obj.magic md) (Obj.magic id)
                             pars pn with
                     | Some ptys ->
                       let xs =
                         map (fun j -> L.fresh p ((+) d j))
                           (seq 0 (length ptys))
                       in
                       (match L.apply n p pred xs with
                        | Some r1 ->
                          (match L.apply n p pred' xs with
                           | Some r2 ->
                             template_and (typs (app ptys _UU0393_v) r1 r2)
                               (fun _ ->
                               template_and
                                 (vbranches p cmp n _UU0393_v ci u
                                   (Obj.magic md)
                                   (Obj.magic id).Env.ind_ctors pars pred 0
                                   brs brs')
                                 (fun _ ->
                                 match L.apply n p pred (app inv (cur :: [])) with
                                 | Some ty ->
                                   let kw' =
                                     app kw (firstn (Stdlib.Int.succ 0) kr)
                                   in
                                   (match L.plug m p kw' (L.head p w) with
                                    | Some cur' ->
                                      frames _UU0393_v m w kw'
                                        (skipn (Stdlib.Int.succ 0) kr) ty
                                        cur' k1 k2
                                    | None -> None)
                                 | None -> None))
                           | None -> None)
                        | None -> None)
                     | None -> None))
            else None
          | None -> None)
    else Some false

  (** val vplain_frame : Env.global_declarations -> L.value vframe -> bool **)

  let vplain_frame declarations = function
  | FApp args -> (match args with
                  | [] -> false
                  | _ :: _ -> true)
  | FCase (ci, _, _, pinv, _, _, _) ->
    (match pinv with
     | Some _ ->
       (match template_inductive (Obj.magic declarations) ci.ci_ind with
        | Some p ->
          let (_, id) = p in
          (match (Obj.magic id).Env.ind_relevance with
           | Relevant -> true
           | Irrelevant -> false)
        | None -> false)
     | None -> false)
  | FProj _ -> true
  | FFix _ -> false

  (** val vplain_head : L.value vhead -> L.value vframe list -> bool **)

  let vplain_head h _ =
    match h with
    | HCase (_, _, _, _, _, _, _, _) -> false
    | _ -> true

  (** val vplain :
      Env.global_declarations -> (L.value vhead * L.value vframe list) -> bool **)

  let vplain declarations hK =
    (&&) (vplain_head (fst hK) (snd hK))
      (forallb (vplain_frame declarations) (snd hK))

  (** val vreject :
      Env.global_declarations -> L.prog -> L.value -> L.value -> bool option
      -> bool option **)

  let vreject declarations p v1 v2 r = match r with
  | Some b ->
    if b
    then r
    else if (&&) (vplain declarations (L.view p v1))
              (vplain declarations (L.view p v2))
         then Some false
         else None
  | None -> r

  (** val vframe_kind : L.value vframe -> int **)

  let vframe_kind = function
  | FApp _ -> 0
  | FCase (_, _, _, _, _, _, _) -> Stdlib.Int.succ 0
  | FProj _ -> Stdlib.Int.succ (Stdlib.Int.succ 0)
  | FFix _ -> Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))

  (** val vreduce :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> bool -> L.value -> L.value option **)

  let vreduce declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vreduce0

  (** val vsingleton :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value option **)

  let vsingleton declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vsingleton0

  (** val vcompare :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> Sort.t -> L.value -> L.value -> bool option **)

  let vcompare declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vcompare0

  (** val vtypes :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let vtypes declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vtypes0

  (** val vtelescope :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value list -> Env.context -> L.value list -> L.value list ->
      bool option **)

  let vtelescope declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vtelescope0

  (** val veqappr :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let veqappr declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in veqappr0

  (** val veqwhnf :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let veqwhnf declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in veqwhnf0

  (** val vrigid :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let vrigid declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vrigid0

  (** val vneutral :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let vneutral declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vneutral0

  (** val vblock :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> (((aname * L.value) * int) * L.value) list ->
      (((aname * L.value) * int) * L.value) list -> bool option **)

  let vblock declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vblock0

  (** val vframes :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> int -> L.value -> L.value vframe list -> L.value vframe list ->
      L.value -> L.value -> L.value vframe list -> L.value vframe list ->
      bool option **)

  let vframes declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vframes0

  (** val vargs :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> L.value list -> L.value list ->
      (L.value * L.value) option option **)

  let vargs declarations universes oracle p =
    let rec vreduce0 fuel _UU0393_v delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p v with
        | Some w ->
          if delta
          then (match L.unfold1 n p w with
                | Some o ->
                  (match o with
                   | Some w' -> vreduce0 n _UU0393_v delta w'
                   | None -> Some w)
                | None -> None)
          else vsingleton0 n _UU0393_v w
        | None -> None)
        fuel
    and vsingleton0 fuel _UU0393_v w =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w with
        | Some w0 ->
          let (v, k) = L.view p w0 in
          (match v with
           | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
             (match pinv with
              | Some inv ->
                (match brs with
                 | [] -> Some w
                 | p0 :: l ->
                   let (names, b) = p0 in
                   (match l with
                    | [] ->
                      (match template_inductive (Obj.magic declarations)
                               ci.ci_ind with
                       | Some p1 ->
                         let (md, id) = p1 in
                         (match (Obj.magic id).Env.ind_relevance with
                          | Relevant -> Some w
                          | Irrelevant ->
                            (match (Obj.magic id).Env.ind_ctors with
                             | [] -> Some w
                             | cd :: l0 ->
                               (match l0 with
                                | [] ->
                                  (match (Obj.magic id).Env.ind_kelim with
                                   | IntoAny ->
                                     if (&&)
                                          ((&&)
                                            (vno_lets
                                              (Obj.magic md).Env.ind_params)
                                            (vno_lets
                                              (Obj.magic id).Env.ind_indices))
                                          (vno_lets cd.Env.cstr_args)
                                     then let m = length pars in
                                          let ninv = length inv in
                                          let d = length _UU0393_v in
                                          (match template_fields_context
                                                   ci.ci_ind u md
                                                   (Obj.magic cd)
                                                   (Obj.magic vrels m 0) names with
                                           | Some fields ->
                                             let k0 = length fields in
                                             (match vfield_types p d pars
                                                      fields with
                                              | Some tys ->
                                                (match template_parameter_values
                                                         md u
                                                         (Obj.magic vrels m 0) with
                                                 | Some values ->
                                                   let envR =
                                                     app (vfresh_env p d k0)
                                                       (rev pars)
                                                   in
                                                   (match monad_map
                                                            (Obj.magic
                                                              option_monad)
                                                            (fun t0 ->
                                                            L.inject p
                                                              ((+) d k0) envR
                                                              (subst
                                                                (Obj.magic
                                                                  values)
                                                                k0
                                                                (subst
                                                                  (Obj.magic
                                                                    template_inductive_subst
                                                                    ci.ci_ind
                                                                    u md)
                                                                  ((+)
                                                                    (length
                                                                    (Obj.magic
                                                                    md).Env.ind_params)
                                                                    k0)
                                                                  (subst_instance
                                                                    (Obj.magic
                                                                    T.subst_instance_constr)
                                                                    u t0))))
                                                            cd.Env.cstr_indices with
                                                    | Some idx ->
                                                      (match L.inject p
                                                               ((+) d k0)
                                                               envR
                                                               (mkApps
                                                                 (Rocq_tConstruct
                                                                 (ci.ci_ind,
                                                                 0, u))
                                                                 (app
                                                                   (map
                                                                    (lift k0
                                                                    0)
                                                                    (vrels m
                                                                    0))
                                                                   (Obj.magic
                                                                    template_context_arguments
                                                                    fields 0))) with
                                                       | Some cstr ->
                                                         (match L.apply n p
                                                                  pred
                                                                  (app inv
                                                                    (c :: [])) with
                                                          | Some vl ->
                                                            (match L.apply n
                                                                    p pred
                                                                    (app
                                                                    (Obj.magic
                                                                    idx)
                                                                    (cstr :: [])) with
                                                             | Some vr ->
                                                               (match 
                                                                vtypes0 n
                                                                  (app tys
                                                                    _UU0393_v)
                                                                  vl vr with
                                                                | Some guard ->
                                                                  if 
                                                                    (&&)
                                                                    (template_constructor_fields_are_proofs
                                                                    (Obj.magic
                                                                    cd)) guard
                                                                  then 
                                                                    let envP =
                                                                    c :: 
                                                                    (app
                                                                    (rev inv)
                                                                    (rev pars))
                                                                    in
                                                                    let parsP =
                                                                    vrels m
                                                                    (Stdlib.Int.succ
                                                                    ninv)
                                                                    in
                                                                    (
                                                                    match 
                                                                    template_fields_context
                                                                    ci.ci_ind
                                                                    u md
                                                                    (Obj.magic
                                                                    cd)
                                                                    (Obj.magic
                                                                    parsP)
                                                                    names with
                                                                    | Some fieldsP ->
                                                                    let pP =
                                                                    { T.puinst =
                                                                    u;
                                                                    T.pparams =
                                                                    parsP;
                                                                    T.pcontext =
                                                                    pn;
                                                                    T.preturn =
                                                                    (Rocq_tRel
                                                                    0);
                                                                    T.pinvert =
                                                                    (Some
                                                                    (vrels
                                                                    ninv
                                                                    (Stdlib.Int.succ
                                                                    0))) }
                                                                    in
                                                                    let projs =
                                                                    template_make_projections
                                                                    ci
                                                                    (Obj.magic
                                                                    pP)
                                                                    (Obj.magic
                                                                    (Rocq_tRel
                                                                    0))
                                                                    (map
                                                                    (fun c0 ->
                                                                    c0.decl_name)
                                                                    cd.Env.cstr_args)
                                                                    (length
                                                                    fieldsP)
                                                                    (Obj.magic
                                                                    fieldsP)
                                                                    in
                                                                    (
                                                                    match 
                                                                    monad_map
                                                                    option_monad
                                                                    (Obj.magic
                                                                    L.inject
                                                                    p d envP)
                                                                    projs with
                                                                    | Some pvs ->
                                                                    (match 
                                                                    L.apply n
                                                                    p b
                                                                    (rev
                                                                    (Obj.magic
                                                                    pvs)) with
                                                                    | Some r ->
                                                                    if 
                                                                    forallb
                                                                    (vframe_lets_ok
                                                                    declarations)
                                                                    k
                                                                    then 
                                                                    (match 
                                                                    L.plug n
                                                                    p k r with
                                                                    | Some r' ->
                                                                    vreduce0
                                                                    n
                                                                    _UU0393_v
                                                                    false r'
                                                                    | None ->
                                                                    None)
                                                                    else None
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                    | None ->
                                                                    None)
                                                                  else Some w
                                                                | None -> None)
                                                             | None -> None)
                                                          | None -> None)
                                                       | None -> None)
                                                    | None -> None)
                                                 | None -> None)
                                              | None -> None)
                                           | None -> None)
                                     else None
                                   | _ -> Some w)
                                | _ :: _ -> Some w)))
                       | None -> None)
                    | _ :: _ -> Some w))
              | None -> Some w)
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p v1 v2
        then Some true
        else if Sort.is_sprop s
             then Some true
             else (match vreduce0 n _UU0393_v true a with
                   | Some a' ->
                     if negb (vplain declarations (L.view p a'))
                     then None
                     else let (v, k) = L.view p a' in
                          (match v with
                           | HProd (_, dom, cod) ->
                             (match k with
                              | [] ->
                                let x = L.fresh p (length _UU0393_v) in
                                (match L.apply n p v1 (x :: []) with
                                 | Some w1 ->
                                   (match L.apply n p v2 (x :: []) with
                                    | Some w2 ->
                                      (match L.apply n p cod (x :: []) with
                                       | Some c ->
                                         vcompare0 n (dom :: _UU0393_v) c s
                                           w1 w2
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                              | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                           | HInd (i, u) ->
                             (match template_inductive
                                      (Obj.magic declarations) i with
                              | Some p0 ->
                                let (md, id) = p0 in
                                if template_eta_record id
                                then (match nth_error
                                              (Obj.magic id).Env.ind_ctors 0 with
                                      | Some cd ->
                                        (match vsplit_args k with
                                         | Some args ->
                                           (match vprojs p (length _UU0393_v)
                                                    i
                                                    (Obj.magic md).Env.ind_npars
                                                    (length
                                                      (Obj.magic id).Env.ind_projs)
                                                    v1 with
                                            | Some p1 ->
                                              (match vprojs p
                                                       (length _UU0393_v) i
                                                       (Obj.magic md).Env.ind_npars
                                                       (length
                                                         (Obj.magic id).Env.ind_projs)
                                                       v2 with
                                               | Some p2 ->
                                                 vtelescope0 n _UU0393_v []
                                                   (template_constructor_telescope
                                                     i u md (Obj.magic cd))
                                                   (app args p1) (app args p2)
                                               | None -> None)
                                            | None -> None)
                                         | None -> None)
                                      | None -> None)
                                else veqappr0 n _UU0393_v v1 v2
                              | None -> None)
                           | _ -> veqappr0 n _UU0393_v v1 v2)
                   | None -> None))
        fuel
    and vtypes0 fuel _UU0393_v a b =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if L.fast p a b then Some true else veqappr0 n _UU0393_v a b)
        fuel
    and vtelescope0 fuel _UU0393_v values tel xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match tel with
        | [] ->
          (match xs with
           | [] -> (match ys with
                    | [] -> Some true
                    | _ :: _ -> Some false)
           | _ :: _ -> Some false)
        | d :: tel0 ->
          (match d.decl_body with
           | Some b ->
             (match L.inject p (length _UU0393_v) values b with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values d.decl_type with
                    | Some ty ->
                      template_and
                        (vcompare0 n _UU0393_v ty
                          (template_relevance_sort
                            d.decl_name.binder_relevance)
                          x y)
                        (fun _ ->
                        vtelescope0 n _UU0393_v (x :: values) tel0 xs0 ys0)
                    | None -> None)))))
        fuel
    and veqappr0 fuel _UU0393_v v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vreduce0 n _UU0393_v false v1 with
        | Some w1 ->
          (match vreduce0 n _UU0393_v false v2 with
           | Some w2 -> veqwhnf0 n _UU0393_v w1 w2
           | None -> None)
        | None -> None)
        fuel
    and veqwhnf0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let left = fun _ ->
          match L.unfold1 n p w1 with
          | Some o ->
            (match o with
             | Some w1' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w1' with
                  | Some w1'' -> veqwhnf0 n _UU0393_v w1'' w2
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        let right = fun _ ->
          match L.unfold1 n p w2 with
          | Some o ->
            (match o with
             | Some w2' ->
               Some (Some
                 (match vreduce0 n _UU0393_v false w2' with
                  | Some w2'' -> veqwhnf0 n _UU0393_v w1 w2''
                  | None -> None))
             | None -> Some None)
          | None -> None
        in
        (match vflex (fst (L.view p w1)) with
         | Some k1 ->
           (match vflex (fst (L.view p w2)) with
            | Some k2 ->
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some o ->
                  (match o with
                   | Some r -> r
                   | None ->
                     (match if oracle k1 k2 then right () else left () with
                      | Some o0 ->
                        (match o0 with
                         | Some r -> r
                         | None -> vneutral0 n _UU0393_v w1 w2)
                      | None -> None))
                | None -> None
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v w1 w2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match left () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None))
         | None ->
           (match vflex (fst (L.view p w2)) with
            | Some _ ->
              (match right () with
               | Some o ->
                 (match o with
                  | Some r -> r
                  | None -> vreject declarations p w1 w2 (Some false))
               | None -> None)
            | None -> vrigid0 n _UU0393_v w1 w2)))
        fuel
    and vrigid0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = L.view p w2 in
              (match v0 with
               | HProd (na', dom', cod') ->
                 (match l0 with
                  | [] ->
                    if reflect_relevance na.binder_relevance
                         na'.binder_relevance
                    then template_and (vtypes0 n _UU0393_v dom dom')
                           (fun _ ->
                           let x = L.fresh p (length _UU0393_v) in
                           (match L.apply n p cod (x :: []) with
                            | Some c1 ->
                              (match L.apply n p cod' (x :: []) with
                               | Some c2 -> vtypes0 n (dom :: _UU0393_v) c1 c2
                               | None -> None)
                            | None -> None))
                    else Some false
                  | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
               | _ -> vneutral0 n _UU0393_v w1 w2)
            | _ :: _ -> vneutral0 n _UU0393_v w1 w2)
         | _ -> vneutral0 n _UU0393_v w1 w2))
        fuel
    and vneutral0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf n p w1 with
        | Some w3 ->
          vreject declarations p w3 w2
            (let (v, k1) = L.view p w3 in
             (match v with
              | HSort s1 ->
                (match k1 with
                 | [] ->
                   let (v0, l) = L.view p w2 in
                   (match v0 with
                    | HSort s2 ->
                      (match l with
                       | [] -> universes.template_sort_compare s1 s2
                       | _ :: _ -> Some false)
                    | _ -> Some false)
                 | _ :: _ -> Some false)
              | HInd (i, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HInd (i', u') ->
                   if reflect_eq_inductive i i'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_inductive (Obj.magic declarations) i with
                          | Some p0 ->
                            let (md, id) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_inductive_telescope u md id) a1
                                    a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConstruct (i, k, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConstruct (i', k', u') ->
                   if (&&) (reflect_eq_inductive i i')
                        ((fun (n : int) (m : int) -> n = m) k k')
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_constructor (Obj.magic declarations)
                                  i k with
                          | Some p0 ->
                            let (md, cd) = p0 in
                            (match vsplit_args (vnorm k1) with
                             | Some a1 ->
                               (match vsplit_args (vnorm k2) with
                                | Some a2 ->
                                  vtelescope0 n _UU0393_v []
                                    (template_constructor_telescope i u md cd)
                                    a1 a2
                                | None -> None)
                             | None -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HLevel l ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HLevel l' ->
                   if (fun (n : int) (m : int) -> n = m) l l'
                   then (match level_type _UU0393_v l with
                         | Some ty ->
                           (match L.inject p (length _UU0393_v) [] (Rocq_tRel
                                    (sub
                                      (sub (length _UU0393_v)
                                        (Stdlib.Int.succ 0))
                                      l)) with
                            | Some cur ->
                              vframes0 n _UU0393_v n w3 [] k1 ty cur
                                (vnorm k1) (vnorm k2)
                            | None -> None)
                         | None -> None)
                   else Some false
                 | _ -> Some false)
              | HConst (c, u) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HConst (c', u') ->
                   if Kername.reflect_kername c c'
                   then template_and
                          (universes.template_instance_compare u u')
                          (fun _ ->
                          match template_lookup (Obj.magic declarations) c with
                          | Some d ->
                            (match d with
                             | E.ConstantDecl cb ->
                               (match L.inject p (length _UU0393_v) []
                                        (subst_instance
                                          (Obj.magic T.subst_instance_constr)
                                          u (Obj.magic cb).Env.cst_type) with
                                | Some ty ->
                                  (match L.inject p (length _UU0393_v) []
                                           (Rocq_tConst (c, u)) with
                                   | Some cur ->
                                     vframes0 n _UU0393_v n w3 [] k1 ty cur
                                       (vnorm k1) (vnorm k2)
                                   | None -> None)
                                | None -> None)
                             | E.InductiveDecl _ -> None)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCoFix (m1, i1) ->
                let (v0, k2) = L.view p w2 in
                (match v0 with
                 | HCoFix (m2, i2) ->
                   if (fun (n : int) (m : int) -> n = m) i1 i2
                   then template_and (vblock0 n _UU0393_v m1 m2) (fun _ ->
                          match nth_error m1 i1 with
                          | Some d ->
                            let (p0, _) = d in
                            let (p1, _) = p0 in
                            let (_, ty) = p1 in
                            vframes0 n _UU0393_v n w3 [] k1 ty (L.head p w3)
                              (vnorm k1) (vnorm k2)
                          | None -> None)
                   else Some false
                 | _ -> Some false)
              | HCase (ci, u, pars, pinv, pn, pred, c, brs) ->
                (match pinv with
                 | Some inv ->
                   let (v0, k2) = L.view p w2 in
                   (match v0 with
                    | HCase (ci', u', pars', pinv0, _, pred', c', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_step declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           ci u pars inv pn pred c brs ci' u' pars' inv'
                           pred' c' brs' n w3 k1 k2
                       | None -> Some false)
                    | _ -> Some false)
                 | None -> Some false)
              | _ -> Some false))
        | None -> None)
        fuel
    and vblock0 fuel _UU0393_v m1 m2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let types =
          let rec types ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, _) = p0 in
              let (p2, r) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (p4, _) = p3 in
                 let (p5, r') = p4 in
                 let (na', ty') = p5 in
                 if (&&) ((fun (n : int) (m : int) -> n = m) r r')
                      (reflect_relevance na.binder_relevance
                        na'.binder_relevance)
                 then template_and (vtypes0 n _UU0393_v ty ty') (fun _ ->
                        types ds0 es0)
                 else Some false)
          in types
        in
        let xs =
          map (fun i -> L.fresh p ((+) (length _UU0393_v) i))
            (seq 0 (length m1))
        in
        let _UU0393_v' =
          app
            (rev
              (map (fun pat ->
                let (y, _) = pat in let (y1, _) = y in let (_, ty) = y1 in ty)
                m1))
            _UU0393_v
        in
        let bodies =
          let rec bodies ds es =
            match ds with
            | [] -> (match es with
                     | [] -> Some true
                     | _ :: _ -> Some false)
            | p0 :: ds0 ->
              let (p1, b) = p0 in
              let (p2, _) = p1 in
              let (na, ty) = p2 in
              (match es with
               | [] -> Some false
               | p3 :: es0 ->
                 let (_, b') = p3 in
                 (match L.apply n p b xs with
                  | Some v1 ->
                    (match L.apply n p b' xs with
                     | Some v2 ->
                       template_and
                         (vcompare0 n _UU0393_v' ty
                           (template_relevance_sort na.binder_relevance) v1
                           v2)
                         (fun _ -> bodies ds0 es0)
                     | None -> None)
                  | None -> None))
          in bodies
        in
        template_and (types m1 m2) (fun _ -> bodies m1 m2))
        fuel
    and vframes0 fuel _UU0393_v m w kw kr ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> Some false)
        | f :: k3 ->
          (match f with
           | FApp xs ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              let (ks, kr') = vapp_run kr in
                              vframes0 n _UU0393_v m w (app kw ks) kr' ty'
                                cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FCase (ci, u, pars, pinv, pn, pred, brs) ->
             (match pinv with
              | Some inv ->
                (match k2 with
                 | [] -> Some false
                 | g :: k4 ->
                   (match g with
                    | FCase (ci', u', pars', pinv0, _, pred', brs') ->
                      (match pinv0 with
                       | Some inv' ->
                         vcase_frame declarations universes p (vtelescope0 n)
                           (vcompare0 n) (vtypes0 n) (vframes0 n) n _UU0393_v
                           m w kw kr cur ci u pars inv pn pred brs ci' u'
                           pars' inv' pred' brs' k3 k4
                       | None ->
                         if (&&)
                              ((&&) (vplain_frame declarations f)
                                (vplain_frame declarations g))
                              (negb
                                ((fun (n : int) (m : int) -> n = m)
                                  (vframe_kind f) (vframe_kind g)))
                         then Some false
                         else None)
                    | _ ->
                      if (&&)
                           ((&&) (vplain_frame declarations f)
                             (vplain_frame declarations g))
                           (negb
                             ((fun (n : int) (m : int) -> n = m)
                               (vframe_kind f) (vframe_kind g)))
                      then Some false
                      else None))
              | None ->
                (match k2 with
                 | [] -> Some false
                 | g :: _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FProj p0 ->
             (match k2 with
              | [] -> Some false
              | g :: k4 ->
                (match g with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v, k) = L.view p ty' in
                           (match v with
                            | HInd (i, u) ->
                              (match vsplit_args (vnorm k) with
                               | Some args ->
                                 (match template_inductive
                                          (Obj.magic declarations) i with
                                  | Some p1 ->
                                    let (_, id) = p1 in
                                    (match nth_error
                                             (Obj.magic id).Env.ind_projs
                                             p0.proj_arg with
                                     | Some pd ->
                                       (match L.inject p (length _UU0393_v)
                                                (cur :: (rev
                                                          (firstn
                                                            p0.proj_npars
                                                            args)))
                                                (subst_instance
                                                  (Obj.magic
                                                    T.subst_instance_constr)
                                                  u pd.Env.proj_type) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: []) (Rocq_tProj
                                                   (p0, (Rocq_tRel 0))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v m w
                                               (app kw
                                                 (firstn (Stdlib.Int.succ 0)
                                                   kr))
                                               (skipn (Stdlib.Int.succ 0) kr)
                                               pty cur' k3 k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ ->
                   if (&&)
                        ((&&) (vplain_frame declarations f)
                          (vplain_frame declarations g))
                        (negb
                          ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                            (vframe_kind g)))
                   then Some false
                   else None))
           | FFix _ ->
             (match k2 with
              | [] -> Some false
              | g :: _ ->
                if (&&)
                     ((&&) (vplain_frame declarations f)
                       (vplain_frame declarations g))
                     (negb
                       ((fun (n : int) (m : int) -> n = m) (vframe_kind f)
                         (vframe_kind g)))
                then Some false
                else None)))
        fuel
    and vargs0 fuel _UU0393_v ty cur xs ys =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match xs with
        | [] ->
          (match ys with
           | [] -> Some (Some (ty, cur))
           | _ :: _ -> Some None)
        | x :: xs0 ->
          (match ys with
           | [] -> Some None
           | y :: ys0 ->
             (match vreduce0 n _UU0393_v true ty with
              | Some ty' ->
                let (v, l) = L.view p ty' in
                (match v with
                 | HProd (na, dom, cod) ->
                   (match l with
                    | [] ->
                      (match vcompare0 n _UU0393_v dom
                               (template_relevance_sort na.binder_relevance)
                               x y with
                       | Some b ->
                         if b
                         then (match L.apply n p cod (x :: []) with
                               | Some ty2 ->
                                 (match L.apply n p cur (x :: []) with
                                  | Some cur2 ->
                                    vargs0 n _UU0393_v ty2 cur2 xs0 ys0
                                  | None -> None)
                               | None -> None)
                         else Some None
                       | None -> None)
                    | _ :: _ -> None)
                 | _ -> None)
              | None -> None)))
        fuel
    in vargs0

  (** val value_goals : Env.context -> term -> term -> term -> term list **)

  let value_goals _UU0393_ a t0 u =
    a :: (t0 :: (u :: (mapi (fun j d ->
                        lift (Stdlib.Int.succ j) 0 d.decl_type) _UU0393_)))

  (** val value_compare :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> int -> Env.context -> term
      -> Sort.t -> term -> term -> bool option **)

  let value_compare declarations universes oracle fuel _UU0393_ a s t0 u =
    if TemplateSyntacticComparison.template_syntax_equal fuel (Obj.magic t0)
         (Obj.magic u)
    then Some true
    else if Sort.is_sprop s
         then Some true
         else (match L.load fuel declarations _UU0393_
                       (value_goals _UU0393_ a t0 u) with
               | Some p ->
                 let (p0, l) = p in
                 (match l with
                  | [] -> None
                  | vA :: l0 ->
                    (match l0 with
                     | [] -> None
                     | vt :: l1 ->
                       (match l1 with
                        | [] -> None
                        | vu :: hyps ->
                          vcompare declarations universes oracle p0 fuel hyps
                            vA s vt vu)))
               | None -> None)
 end
