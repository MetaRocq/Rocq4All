open BasicAst
open Datatypes
open Kernames
open List0
open Reflect
open TemplateConversion
open Universes0

(** val template_sort_step :
    (E.context -> T.term -> T.term option) -> (E.context -> T.term -> T.term
    option) -> E.context -> T.term -> Sort.t option **)

let template_sort_step head infer _UU0393_ a =
  match infer _UU0393_ a with
  | Some sortType ->
    (match head _UU0393_ sortType with
     | Some sortHead ->
       (match sortHead with
        | T.Rocq_tSort s -> Some s
        | _ -> None)
     | None -> None)
  | None -> None

(** val template_compare_neutral_level :
    E.global_declarations -> template_universe_comparison -> int ->
    (E.context -> T.term -> T.term option) -> (E.context -> T.term -> T.term
    option) -> (E.context -> T.term -> Sort.t option) -> (E.context -> T.term
    -> Sort.t -> T.term -> T.term -> bool option) -> (E.context -> T.term ->
    T.term -> bool option) -> E.context -> T.term -> T.term -> bool option **)

let template_compare_neutral_level _UU03a3_ universes n head infer sort_of worker neutral _UU0393_ t0 u =
  if TemplateSyntacticComparison.template_syntax_equal (Stdlib.Int.succ n) t0
       u
  then Some true
  else let compare = template_compare_with n worker in
       let compare_typed = template_compare_typed n infer sort_of compare in
       (match t0 with
        | T.Rocq_tRel k ->
          (match u with
           | T.Rocq_tRel l -> Some ((fun (n : int) (m : int) -> n = m) k l)
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tSort _ ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tProd (_, _, _) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tApp (f, xs) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tApp (g, ys) ->
             template_and (neutral _UU0393_ f g) (fun _ ->
               match infer _UU0393_ f with
               | Some ftype ->
                 let rec arguments ftype0 xs0 ys0 =
                   match xs0 with
                   | [] ->
                     (match ys0 with
                      | [] -> Some true
                      | _ :: _ -> Some false)
                   | x :: xs1 ->
                     (match ys0 with
                      | [] -> Some false
                      | y :: ys1 ->
                        (match head _UU0393_ ftype0 with
                         | Some ty ->
                           (match ty with
                            | T.Rocq_tProd (na, dom, cod) ->
                              template_and
                                (compare _UU0393_ dom
                                  (template_relevance_sort
                                    na.binder_relevance)
                                  x y)
                                (fun _ ->
                                arguments (T.subst (x :: []) 0 cod) xs1 ys1)
                            | _ -> None)
                         | None -> None))
                 in arguments ftype xs ys
               | None -> None)
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tConst (c, inst) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tConst (c', inst') ->
             if Kername.reflect_kername c c'
             then universes.template_instance_compare inst inst'
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tInd (i, inst) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tInd (j, inst') ->
             if reflect_eq_inductive i j
             then universes.template_instance_compare inst inst'
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tConstruct (i, k, inst) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tConstruct (j, l, inst') ->
             if (&&) (reflect_eq_inductive i j)
                  ((fun (n : int) (m : int) -> n = m) k l)
             then universes.template_instance_compare inst inst'
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tCase (ci, p, c, brs) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tCase (ci', p', c', brs') ->
             if reflect_case_info ci ci'
             then (match template_inductive _UU03a3_ ci.ci_ind with
                   | Some p0 ->
                     let (md, id) = p0 in
                     (match T.pinvert p with
                      | Some indices ->
                        (match T.pinvert p' with
                         | Some indices' ->
                           template_and
                             (universes.template_instance_compare
                               (T.puinst p) (T.puinst p'))
                             (fun _ ->
                             template_and
                               (template_compare_telescope (compare _UU0393_)
                                 []
                                 (template_inductive_telescope (T.puinst p)
                                   md id)
                                 (app (T.pparams p) indices)
                                 (app (T.pparams p') indices'))
                               (fun _ ->
                               template_and
                                 (compare _UU0393_
                                   (T.mkApps (T.Rocq_tInd (ci.ci_ind,
                                     (T.puinst p)))
                                     (app (T.pparams p) indices))
                                   (subst_instance subst_instance_sort
                                     (T.puinst p) (E.ind_sort id))
                                   c c')
                                 (fun _ ->
                                 match template_predicate_context ci md id p with
                                 | Some predctx ->
                                   template_and
                                     (template_compare_types compare
                                       (app predctx _UU0393_) (T.preturn p)
                                       (T.preturn p'))
                                     (fun _ ->
                                     let rec branches k xs ys =
                                       match xs with
                                       | [] ->
                                         (match ys with
                                          | [] -> Some true
                                          | _ :: _ -> Some false)
                                       | x :: xs0 ->
                                         (match ys with
                                          | [] -> Some false
                                          | y :: ys0 ->
                                            (match nth_error (E.ind_ctors id)
                                                     k with
                                             | Some cd ->
                                               (match template_branch_application
                                                        ci md id p cd k
                                                        (T.bcontext x) with
                                                | Some p1 ->
                                                  let (fields, result) = p1 in
                                                  (match template_context_names
                                                           (T.bcontext y)
                                                           fields with
                                                   | Some _ ->
                                                     template_and
                                                       (compare
                                                         (app fields _UU0393_)
                                                         result
                                                         (template_relevance_sort
                                                           ci.ci_relevance)
                                                         (T.bbody x)
                                                         (T.bbody y))
                                                       (fun _ ->
                                                       branches
                                                         (Stdlib.Int.succ k)
                                                         xs0 ys0)
                                                   | None -> None)
                                                | None -> None)
                                             | None -> None))
                                     in branches 0 brs brs')
                                 | None -> None)))
                         | None ->
                           template_and
                             (universes.template_instance_compare
                               (T.puinst p) (T.puinst p'))
                             (fun _ ->
                             template_and
                               (template_compare_list
                                 (compare_typed _UU0393_) (T.pparams p)
                                 (T.pparams p'))
                               (fun _ ->
                               template_and (compare_typed _UU0393_ c c')
                                 (fun _ ->
                                 match template_predicate_context ci md id p with
                                 | Some predctx ->
                                   template_and
                                     (compare_typed (app predctx _UU0393_)
                                       (T.preturn p) (T.preturn p'))
                                     (fun _ ->
                                     let rec branches k xs ys =
                                       match xs with
                                       | [] ->
                                         (match ys with
                                          | [] -> Some true
                                          | _ :: _ -> Some false)
                                       | x :: xs0 ->
                                         (match ys with
                                          | [] -> Some false
                                          | y :: ys0 ->
                                            (match nth_error (E.ind_ctors id)
                                                     k with
                                             | Some cd ->
                                               (match template_branch_application
                                                        ci md id p cd k
                                                        (T.bcontext x) with
                                                | Some p1 ->
                                                  let (fields, _) = p1 in
                                                  (match template_context_names
                                                           (T.bcontext y)
                                                           fields with
                                                   | Some _ ->
                                                     template_and
                                                       (compare_typed
                                                         (app fields _UU0393_)
                                                         (T.bbody x)
                                                         (T.bbody y))
                                                       (fun _ ->
                                                       branches
                                                         (Stdlib.Int.succ k)
                                                         xs0 ys0)
                                                   | None -> None)
                                                | None -> None)
                                             | None -> None))
                                     in branches 0 brs brs')
                                 | None -> None))))
                      | None ->
                        template_and
                          (universes.template_instance_compare (T.puinst p)
                            (T.puinst p'))
                          (fun _ ->
                          template_and
                            (template_compare_list (compare_typed _UU0393_)
                              (T.pparams p) (T.pparams p'))
                            (fun _ ->
                            template_and (compare_typed _UU0393_ c c')
                              (fun _ ->
                              match template_predicate_context ci md id p with
                              | Some predctx ->
                                template_and
                                  (compare_typed (app predctx _UU0393_)
                                    (T.preturn p) (T.preturn p'))
                                  (fun _ ->
                                  let rec branches k xs ys =
                                    match xs with
                                    | [] ->
                                      (match ys with
                                       | [] -> Some true
                                       | _ :: _ -> Some false)
                                    | x :: xs0 ->
                                      (match ys with
                                       | [] -> Some false
                                       | y :: ys0 ->
                                         (match nth_error (E.ind_ctors id) k with
                                          | Some cd ->
                                            (match template_branch_application
                                                     ci md id p cd k
                                                     (T.bcontext x) with
                                             | Some p1 ->
                                               let (fields, _) = p1 in
                                               (match template_context_names
                                                        (T.bcontext y) fields with
                                                | Some _ ->
                                                  template_and
                                                    (compare_typed
                                                      (app fields _UU0393_)
                                                      (T.bbody x) (T.bbody y))
                                                    (fun _ ->
                                                    branches (Stdlib.Int.succ
                                                      k) xs0 ys0)
                                                | None -> None)
                                             | None -> None)
                                          | None -> None))
                                  in branches 0 brs brs')
                              | None -> None))))
                   | None -> None)
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tProj (pr, c) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tProj (pr', c') ->
             if reflect_eq_projection pr pr'
             then neutral _UU0393_ c c'
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tFix (ds, k) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tFix (es, l) ->
             if (fun (n : int) (m : int) -> n = m) k l
             then template_compare_recursive_block compare _UU0393_
                    (Obj.magic ds) (Obj.magic es)
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | T.Rocq_tCoFix (ds, k) ->
          (match u with
           | T.Rocq_tVar _ -> None
           | T.Rocq_tEvar (_, _) -> None
           | T.Rocq_tCast (_, _, _) -> None
           | T.Rocq_tLambda (_, _, _) -> None
           | T.Rocq_tLetIn (_, _, _, _) -> None
           | T.Rocq_tCoFix (es, l) ->
             if (fun (n : int) (m : int) -> n = m) k l
             then template_compare_recursive_block compare _UU0393_
                    (Obj.magic ds) (Obj.magic es)
             else Some false
           | T.Rocq_tInt _ -> None
           | T.Rocq_tFloat _ -> None
           | T.Rocq_tString _ -> None
           | T.Rocq_tArray (_, _, _, _) -> None
           | _ -> Some false)
        | _ -> None)
