open Ast0
open AstUtils
open BasicAst
open Datatypes
open Kernames
open List0
open ListDef
open TemplateConversion
open TemplateConversionLevel
open Universes0

(** val template_head_readyb : T.term -> bool **)

let rec template_head_readyb = function
| T.Rocq_tCast (_, _, _) -> false
| T.Rocq_tLetIn (_, _, _, _) -> false
| T.Rocq_tApp (f, args) ->
  (&&)
    ((&&)
      ((&&) (negb (T.isApp f))
        (negb (match args with
               | [] -> true
               | _ :: _ -> false)))
      (template_head_readyb f))
    (negb (T.isLambda f))
| T.Rocq_tProj (_, c) -> template_head_readyb c
| _ -> true

type engine_frame =
| Rocq_ef_app of T.term list
| Rocq_ef_fix of T.term * T.term list * T.term list
| Rocq_ef_case of case_info * T.term T.predicate * T.term T.branch list
| Rocq_ef_proj of projection

(** val engine_fill : engine_frame -> T.term -> T.term **)

let engine_fill f x =
  match f with
  | Rocq_ef_app args -> T.mkApps x args
  | Rocq_ef_fix (f0, before, after) ->
    T.Rocq_tApp (f0, (app before (x :: after)))
  | Rocq_ef_case (ci, p, brs) -> T.Rocq_tCase (ci, p, x, brs)
  | Rocq_ef_proj pr -> T.Rocq_tProj (pr, x)

(** val engine_plug : engine_frame list -> T.term -> T.term **)

let rec engine_plug k x =
  match k with
  | [] -> x
  | f :: k0 -> engine_fill f (engine_plug k0 x)

(** val engine_focus :
    E.global_declarations -> T.term -> (T.term * engine_frame list) option **)

let rec engine_focus _UU03a3_ t0 = match t0 with
| T.Rocq_tApp (f, args) ->
  (match f with
   | T.Rocq_tFix (ds, idx) ->
     (match template_unfold false (Obj.magic ds) idx with
      | Some p ->
        let (rarg, _) = p in
        (match template_fix_relevance (Obj.magic ds) idx with
         | Some r ->
           (match r with
            | Relevant ->
              (match nth_error (map (engine_focus _UU03a3_) args) rarg with
               | Some o ->
                 (match o with
                  | Some p0 ->
                    let (h, k) = p0 in
                    Some (h, ((Rocq_ef_fix (f, (firstn rarg args),
                    (skipn (Stdlib.Int.succ rarg) args))) :: k))
                  | None -> None)
               | None -> None)
            | Irrelevant -> None)
         | None -> None)
      | None -> None)
   | _ ->
     option_map (fun pat ->
       let (h, k) = pat in (h, ((Rocq_ef_app args) :: k)))
       (engine_focus _UU03a3_ f))
| T.Rocq_tCase (ci, p, c, brs) ->
  (match template_inductive _UU03a3_ ci.ci_ind with
   | Some p0 ->
     let (_, id) = p0 in
     (match E.ind_relevance id with
      | Relevant ->
        option_map (fun pat ->
          let (h, k) = pat in (h, ((Rocq_ef_case (ci, p, brs)) :: k)))
          (engine_focus _UU03a3_ c)
      | Irrelevant -> Some (t0, []))
   | None -> None)
| T.Rocq_tProj (pr, c) ->
  let (t1, _) = decompose_app (Obj.magic c) in
  (match t1 with
   | Rocq_tCoFix (_, _) -> Some (t0, [])
   | _ ->
     option_map (fun pat ->
       let (h, k) = pat in (h, ((Rocq_ef_proj pr) :: k)))
       (engine_focus _UU03a3_ c))
| _ -> None

(** val engine_driver_step :
    E.global_declarations -> (E.context -> T.term -> Sort.t -> T.term ->
    T.term -> bool option) -> E.context -> T.term -> T.term option option **)

let engine_driver_step _UU03a3_ compare _UU0393_ = function
| T.Rocq_tCase (ci, p, c, brs) ->
  (match template_inductive _UU03a3_ ci.ci_ind with
   | Some p0 ->
     let (md, id) = p0 in
     (match E.ind_relevance id with
      | Relevant -> None
      | Irrelevant ->
        (match E.ind_ctors id with
         | [] -> Some None
         | cd :: l ->
           (match l with
            | [] ->
              (match brs with
               | [] -> Some None
               | br :: l0 ->
                 (match l0 with
                  | [] ->
                    (match E.ind_kelim id with
                     | IntoAny ->
                       (match T.pinvert p with
                        | Some indices ->
                          (match template_motive_application ci md id p
                                   indices c with
                           | Some result ->
                             (match template_branch_application ci md id p cd
                                      0 (T.bcontext br) with
                              | Some p1 ->
                                let (fields, branchType) = p1 in
                                let branch_UU0393_ = app fields _UU0393_ in
                                let result0 = T.lift (length fields) 0 result
                                in
                                (match template_compare_types compare
                                         branch_UU0393_ result0 branchType with
                                 | Some guard ->
                                   if (&&)
                                        (template_constructor_fields_are_proofs
                                          cd)
                                        guard
                                   then let projections =
                                          template_make_projections ci p c
                                            (map (Obj.magic B.decl_name)
                                              (E.cstr_args cd))
                                            (length fields) (Obj.magic fields)
                                        in
                                        (match template_context_values fields
                                                 (rev projections) with
                                         | Some values ->
                                           Some (Some
                                             (T.subst values 0 (T.bbody br)))
                                         | None -> None)
                                   else Some None
                                 | None -> None)
                              | None -> None)
                           | None -> None)
                        | None -> None)
                     | _ -> Some None)
                  | _ :: _ -> Some None))
            | _ :: _ -> Some None)))
   | None -> None)
| T.Rocq_tProj (pr, c) ->
  let (head, args) = decompose_app (Obj.magic c) in
  (match head with
   | Rocq_tCoFix (ds, idx) ->
     (match template_unfold true (Obj.magic ds) idx with
      | Some p ->
        let (_, body) = p in
        Some (Some (T.Rocq_tProj (pr, (T.mkApps body (Obj.magic args)))))
      | None -> None)
   | _ -> None)
| _ -> None

(** val engine_whnf_step :
    (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
    E.global_declarations -> int -> (E.context -> T.term -> T.term option) ->
    (E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option) ->
    E.context -> T.term -> T.term option **)

let engine_whnf_step reduce _UU03a3_ n whnf compare _UU0393_ t0 = match t0 with
| T.Rocq_tSort _ -> Some t0
| _ ->
  (match reduce n _UU03a3_ _UU0393_ t0 with
   | Some t' ->
     if template_head_readyb t'
     then (match engine_focus _UU03a3_ t' with
           | Some p ->
             let (h, k) = p in
             (match engine_driver_step _UU03a3_ compare _UU0393_ h with
              | Some o ->
                (match o with
                 | Some h' -> whnf _UU0393_ (engine_plug k h')
                 | None -> Some t')
              | None -> None)
           | None -> Some t')
     else None
   | None -> None)

(** val engine_compare_worker :
    (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
    E.global_declarations -> template_universe_comparison -> int -> E.context
    -> T.term -> Sort.t -> T.term -> T.term -> bool option **)

let engine_compare_worker reduce _UU03a3_ universes =
  let rec engine_whnf fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      engine_whnf_step reduce _UU03a3_ n (engine_whnf n)
        (template_compare_with n (engine_compare_worker0 n)) _UU0393_ t0)
      fuel
  and engine_infer fuel _UU0393_ t0 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_infer_step _UU03a3_ (engine_whnf n) (engine_sort n)
        (engine_infer n) _UU0393_ t0)
      fuel
  and engine_sort fuel _UU0393_ a =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_sort_step (engine_whnf n) (engine_infer n) _UU0393_ a)
      fuel
  and engine_compare_worker0 fuel _UU0393_ a s t0 u =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      template_compare_step _UU03a3_ universes (engine_whnf n)
        (template_compare_with n (engine_compare_worker0 n))
        (engine_compare_neutral n) _UU0393_ a s t0 u)
      fuel
  and engine_compare_neutral fuel _UU0393_ t0 u =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ ->
      if TemplateSyntacticComparison.template_syntax_equal 0 t0 u
      then Some true
      else None)
      (fun n ->
      template_compare_neutral_level _UU03a3_ universes n (engine_whnf n)
        (engine_infer n) (engine_sort n) (engine_compare_worker0 n)
        (engine_compare_neutral n) _UU0393_ t0 u)
      fuel
  in engine_compare_worker0

(** val engine_compare :
    (int -> E.global_declarations -> E.context -> T.term -> T.term option) ->
    E.global_declarations -> template_universe_comparison -> int -> E.context
    -> T.term -> Universe.t Sort.t_ -> T.term -> T.term -> bool option **)

let engine_compare reduce _UU03a3_ universes fuel _UU0393_ a s t0 u =
  template_compare_with fuel
    (engine_compare_worker reduce _UU03a3_ universes fuel) _UU0393_ a s t0 u
