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
open Universes0
open ValueEngine
open ValueEngineView
open ValueSpec
open Monad_utils

module Block =
 functor (L:ValueEngineView.VALUE_OPS) ->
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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

  (** val vfinal :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> bool option **)

  let vfinal declarations universes oracle p =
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
    in vfinal0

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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
      list -> L.value -> L.value -> L.value vframe list -> L.value vframe
      list -> bool option **)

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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
          else Some w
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
                     let (v, k) = L.view p a' in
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
                                    vcompare0 n (dom :: _UU0393_v) c s w1 w2
                                  | None -> None)
                               | None -> None)
                            | None -> None)
                         | _ :: _ -> veqappr0 n _UU0393_v v1 v2)
                      | HInd (i, u) ->
                        (match template_inductive (Obj.magic declarations) i with
                         | Some p0 ->
                           let (md, id) = p0 in
                           if template_eta_record id
                           then (match nth_error (Obj.magic id).Env.ind_ctors
                                         0 with
                                 | Some cd ->
                                   (match vsplit_args k with
                                    | Some args ->
                                      (match vprojs p (length _UU0393_v) i
                                               (Obj.magic md).Env.ind_npars
                                               (length
                                                 (Obj.magic id).Env.ind_projs)
                                               v1 with
                                       | Some p1 ->
                                         (match vprojs p (length _UU0393_v) i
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
             (match L.inject p (length _UU0393_v) values (Obj.magic b) with
              | Some bv -> vtelescope0 n _UU0393_v (bv :: values) tel0 xs ys
              | None -> None)
           | None ->
             (match xs with
              | [] -> Some false
              | x :: xs0 ->
                (match ys with
                 | [] -> Some false
                 | y :: ys0 ->
                   (match L.inject p (length _UU0393_v) values
                            (Obj.magic d).decl_type with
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
        match vflex (fst (L.view p w1)) with
        | Some k1 ->
          (match vflex (fst (L.view p w2)) with
           | Some k2 ->
             let left = fun _ ->
               match L.unfold1 n p w1 with
               | Some o ->
                 (match o with
                  | Some w1' ->
                    (match vreduce0 n _UU0393_v false w1' with
                     | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let right = fun _ ->
               match L.unfold1 n p w2 with
               | Some o ->
                 (match o with
                  | Some w2' ->
                    (match vreduce0 n _UU0393_v false w2' with
                     | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                     | None -> None)
                  | None -> None)
               | None -> None
             in
             let unfold_one = fun _ ->
               match if oracle k1 k2 then left () else right () with
               | Some r -> r
               | None ->
                 (match if oracle k1 k2 then right () else left () with
                  | Some r -> r
                  | None -> vneutral0 n _UU0393_v w1 w2)
             in
             if vkey_eqb k1 k2
             then (match vneutral0 n _UU0393_v w1 w2 with
                   | Some b -> if b then Some true else unfold_one ()
                   | None -> unfold_one ())
             else unfold_one ()
           | None ->
             (match vreduce0 n _UU0393_v true w1 with
              | Some w1' -> vfinal0 n _UU0393_v w1' w2
              | None -> None))
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ ->
             (match vreduce0 n _UU0393_v true w2 with
              | Some w2' -> vfinal0 n _UU0393_v w1 w2'
              | None -> None)
           | None -> vrigid0 n _UU0393_v w1 w2))
        fuel
    and vfinal0 fuel _UU0393_v w1 w2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst (L.view p w1)) with
        | Some _ ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> vneutral0 n _UU0393_v w1 w2
           | None -> Some false)
        | None ->
          (match vflex (fst (L.view p w2)) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v w1 w2))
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
        let (v, k1) = L.view p w1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = L.view p w2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args (vnorm k1) with
                        | Some a1 ->
                          (match vsplit_args (vnorm k2) with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_constructor_telescope i u md cd) a1
                               a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HLevel l ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty ->
                      (match L.inject p (length _UU0393_v) []
                               (Obj.magic (Rocq_tRel
                                 (sub
                                   (sub (length _UU0393_v) (Stdlib.Int.succ
                                     0))
                                   l))) with
                       | Some cur ->
                         vframes0 n _UU0393_v ty cur (vnorm k1) (vnorm k2)
                       | None -> None)
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = L.view p w2 in
           (match v0 with
            | HConst (c', u') ->
              if Kername.reflect_kername c c'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_lookup (Obj.magic declarations) c with
                     | Some d ->
                       (match d with
                        | TemplateConversion.E.ConstantDecl cb ->
                          (match L.inject p (length _UU0393_v) []
                                   (subst_instance T.subst_instance_constr u
                                     (Obj.magic (Obj.magic cb).Env.cst_type)) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Obj.magic (Rocq_tConst (c, u))) with
                              | Some cur ->
                                vframes0 n _UU0393_v ty cur (vnorm k1)
                                  (vnorm k2)
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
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
                       vframes0 n _UU0393_v ty (L.head p w1) (vnorm k1)
                         (vnorm k2)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    and vframes0 fuel _UU0393_v ty cur k1 k2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match k1 with
        | [] -> (match k2 with
                 | [] -> Some true
                 | _ :: _ -> None)
        | v :: k3 ->
          (match v with
           | FApp xs ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FApp ys ->
                   if (fun (n : int) (m : int) -> n = m) (length xs)
                        (length ys)
                   then (match vargs0 n _UU0393_v ty cur xs ys with
                         | Some o ->
                           (match o with
                            | Some p0 ->
                              let (ty', cur') = p0 in
                              vframes0 n _UU0393_v ty' cur' k3 k4
                            | None -> Some false)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | FProj p0 ->
             (match k2 with
              | [] -> None
              | v0 :: k4 ->
                (match v0 with
                 | FProj q ->
                   if reflect_eq_projection p0 q
                   then (match vreduce0 n _UU0393_v true ty with
                         | Some ty' ->
                           let (v1, k) = L.view p ty' in
                           (match v1 with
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
                                                  T.subst_instance_constr u
                                                  (Obj.magic pd.Env.proj_type)) with
                                        | Some pty ->
                                          (match L.inject p
                                                   (length _UU0393_v)
                                                   (cur :: [])
                                                   (Obj.magic (Rocq_tProj
                                                     (p0, (Rocq_tRel 0)))) with
                                           | Some cur' ->
                                             vframes0 n _UU0393_v pty cur' k3
                                               k4
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | None -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                   else Some false
                 | _ -> None))
           | _ -> None))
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
         else (match L.load fuel (Obj.magic declarations) _UU0393_
                       (Obj.magic value_goals _UU0393_ a t0 u) with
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

module VL = Block(LazyValueOps)

module VE = Block(EagerValueOps)

module VO = Block(LazyOnValueOps)

module VOL = Block(LazyOffLoopValueOps)

module VOZ = Block(LazyOffZValueOps)

module VNL = Block(LazyOnLoopValueOps)

(** val v4_kernel_oracle :
    (kername, int) sum -> (kername, int) sum -> bool **)

let v4_kernel_oracle k1 k2 =
  match k1 with
  | Rocq_inl _ -> false
  | Rocq_inr _ -> (match k2 with
                   | Rocq_inl _ -> true
                   | Rocq_inr _ -> false)
