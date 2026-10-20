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

module type VALUE_OPS =
 sig
  type prog

  type value

  val load :
    int -> Env.global_declarations -> Env.context -> term list ->
    (prog * value list) option

  val inject : prog -> int -> value list -> term -> value option

  val fresh : prog -> int -> value

  val whnf : bool -> int -> prog -> value -> value option

  val apply : int -> prog -> value -> value list -> value option

  val unfold1 : int -> prog -> value -> value option

  val view : prog -> value -> value vhead * value vframe list
 end

module Block =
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

  let vreduce _ _ _ p fuel _ delta v =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match L.whnf delta n p v with
      | Some w ->
        let (v0, _) = L.view p w in
        (match v0 with
         | HProjCoFix (_, _) -> None
         | _ -> Some w)
      | None -> None)
      fuel

  (** val vcompare :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> Sort.t -> L.value -> L.value -> bool option **)

  let vcompare declarations universes oracle p =
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
      list -> (L.value vhead * L.value vframe list) -> (L.value
      vhead * L.value vframe list) -> bool option **)

  let vfinal declarations universes oracle p =
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
      list -> (L.value vhead * L.value vframe list) -> (L.value
      vhead * L.value vframe list) -> bool option **)

  let vrigid declarations universes oracle p =
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
      list -> (L.value vhead * L.value vframe list) -> (L.value
      vhead * L.value vframe list) -> bool option **)

  let vneutral declarations universes oracle p =
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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

  (** val vframes :
      Env.global_declarations -> template_universe_comparison -> ((kername,
      int) sum -> (kername, int) sum -> bool) -> L.prog -> int -> L.value
      list -> L.value -> L.value -> L.value vframe list -> L.value vframe
      list -> bool option **)

  let vframes declarations universes oracle p =
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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
    let rec vreduce0 fuel _ delta v =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match L.whnf delta n p v with
        | Some w ->
          let (v0, _) = L.view p w in
          (match v0 with
           | HProjCoFix (_, _) -> None
           | _ -> Some w)
        | None -> None)
        fuel
    and vcompare0 fuel _UU0393_v a s v1 v2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        if Sort.is_sprop s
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
                      then (match nth_error (Obj.magic id).Env.ind_ctors 0 with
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
                                         (template_constructor_telescope i u
                                           md (Obj.magic cd))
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
        (fun n -> veqappr0 n _UU0393_v a b)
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
        let hk1 = L.view p w1 in
        let hk2 = L.view p w2 in
        (match vflex (fst hk1) with
         | Some k1 ->
           (match vflex (fst hk2) with
            | Some k2 ->
              let left = fun _ ->
                match L.unfold1 n p w1 with
                | Some w1' ->
                  (match vreduce0 n _UU0393_v false w1' with
                   | Some w1'' -> Some (veqwhnf0 n _UU0393_v w1'' w2)
                   | None -> None)
                | None -> None
              in
              let right = fun _ ->
                match L.unfold1 n p w2 with
                | Some w2' ->
                  (match vreduce0 n _UU0393_v false w2' with
                   | Some w2'' -> Some (veqwhnf0 n _UU0393_v w1 w2'')
                   | None -> None)
                | None -> None
              in
              let unfold_one = fun _ ->
                match if oracle k1 k2 then left () else right () with
                | Some r -> r
                | None ->
                  (match if oracle k1 k2 then right () else left () with
                   | Some r -> r
                   | None -> vneutral0 n _UU0393_v hk1 hk2)
              in
              if vkey_eqb k1 k2
              then (match vneutral0 n _UU0393_v hk1 hk2 with
                    | Some b -> if b then Some true else unfold_one ()
                    | None -> unfold_one ())
              else unfold_one ()
            | None ->
              (match vreduce0 n _UU0393_v true w1 with
               | Some w1' -> vfinal0 n _UU0393_v (L.view p w1') hk2
               | None -> None))
         | None ->
           (match vflex (fst hk2) with
            | Some _ ->
              (match vreduce0 n _UU0393_v true w2 with
               | Some w2' -> vfinal0 n _UU0393_v hk1 (L.view p w2')
               | None -> None)
            | None -> vrigid0 n _UU0393_v hk1 hk2)))
        fuel
    and vfinal0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match vflex (fst hk1) with
        | Some _ ->
          (match vflex (fst hk2) with
           | Some _ -> vneutral0 n _UU0393_v hk1 hk2
           | None -> Some false)
        | None ->
          (match vflex (fst hk2) with
           | Some _ -> Some false
           | None -> vrigid0 n _UU0393_v hk1 hk2))
        fuel
    and vrigid0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, l) = hk1 in
        (match v with
         | HSort s1 ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l0 with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | HProd (na, dom, cod) ->
           (match l with
            | [] ->
              let (v0, l0) = hk2 in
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
                  | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
               | _ -> vneutral0 n _UU0393_v hk1 hk2)
            | _ :: _ -> vneutral0 n _UU0393_v hk1 hk2)
         | _ -> vneutral0 n _UU0393_v hk1 hk2))
        fuel
    and vneutral0 fuel _UU0393_v hk1 hk2 =
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        let (v, k1) = hk1 in
        (match v with
         | HSort s1 ->
           (match k1 with
            | [] ->
              let (v0, l) = hk2 in
              (match v0 with
               | HSort s2 ->
                 (match l with
                  | [] -> universes.template_sort_compare s1 s2
                  | _ :: _ -> None)
               | _ -> None)
            | _ :: _ -> None)
         | HInd (i, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HInd (i', u') ->
              if reflect_eq_inductive i i'
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_inductive (Obj.magic declarations) i with
                     | Some p0 ->
                       let (md, id) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
                           | Some a2 ->
                             vtelescope0 n _UU0393_v []
                               (template_inductive_telescope u md id) a1 a2
                           | None -> None)
                        | None -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | HConstruct (i, k, u) ->
           let (v0, k2) = hk2 in
           (match v0 with
            | HConstruct (i', k', u') ->
              if (&&) (reflect_eq_inductive i i')
                   ((fun (n : int) (m : int) -> n = m) k k')
              then template_and (universes.template_instance_compare u u')
                     (fun _ ->
                     match template_constructor (Obj.magic declarations) i k with
                     | Some p0 ->
                       let (md, cd) = p0 in
                       (match vsplit_args k1 with
                        | Some a1 ->
                          (match vsplit_args k2 with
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
           let (v0, k2) = hk2 in
           (match v0 with
            | HLevel l' ->
              if (fun (n : int) (m : int) -> n = m) l l'
              then (match level_type _UU0393_v l with
                    | Some ty -> vframes0 n _UU0393_v ty (L.fresh p l) k1 k2
                    | None -> None)
              else Some false
            | _ -> None)
         | HConst (c, u) ->
           let (v0, k2) = hk2 in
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
                                   (subst_instance
                                     (Obj.magic T.subst_instance_constr) u
                                     (Obj.magic cb).Env.cst_type) with
                           | Some ty ->
                             (match L.inject p (length _UU0393_v) []
                                      (Rocq_tConst (c, u)) with
                              | Some cur -> vframes0 n _UU0393_v ty cur k1 k2
                              | None -> None)
                           | None -> None)
                        | TemplateConversion.E.InductiveDecl _ -> None)
                     | None -> None)
              else Some false
            | _ -> None)
         | _ -> None))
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

module LazyOps =
 struct
  type prog = ValueEngine.prog

  type value = ValueEngine.value

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (ValueEngine.prog * ValueEngine.value list) option **)

  let load =
    load

  (** val inject :
      ValueEngine.prog -> int -> ValueEngine.value list -> T.term ->
      ValueEngine.value option **)

  let inject =
    inject

  (** val fresh : ValueEngine.prog -> int -> ValueEngine.value **)

  let fresh =
    fresh

  (** val whnf :
      bool -> int -> ValueEngine.prog -> ValueEngine.value ->
      ValueEngine.value option **)

  let whnf =
    whnf

  (** val apply :
      int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value list
      -> ValueEngine.value option **)

  let apply =
    apply

  (** val unfold1 :
      int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value option **)

  let unfold1 =
    unfold1

  (** val view :
      ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
      vhead * ValueEngine.value vframe list **)

  let view =
    view
 end

module EagerOps =
 struct
  type prog = ValueEngine.prog

  type value = ValueEngine.value

  (** val load :
      int -> E.global_declarations -> E.context -> T.term list ->
      (ValueEngine.prog * ValueEngine.value list) option **)

  let load =
    load_eager

  (** val inject :
      ValueEngine.prog -> int -> ValueEngine.value list -> T.term ->
      ValueEngine.value option **)

  let inject =
    inject

  (** val fresh : ValueEngine.prog -> int -> ValueEngine.value **)

  let fresh =
    fresh

  (** val whnf :
      bool -> int -> ValueEngine.prog -> ValueEngine.value ->
      ValueEngine.value option **)

  let whnf =
    whnf

  (** val apply :
      int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value list
      -> ValueEngine.value option **)

  let apply =
    apply

  (** val unfold1 :
      int -> ValueEngine.prog -> ValueEngine.value -> ValueEngine.value option **)

  let unfold1 =
    unfold1

  (** val view :
      ValueEngine.prog -> ValueEngine.value -> ValueEngine.value
      vhead * ValueEngine.value vframe list **)

  let view =
    view
 end

module BL = Block(LazyOps)

module BE = Block(EagerOps)

(** val v4_kernel_oracle :
    (kername, int) sum -> (kername, int) sum -> bool **)

let v4_kernel_oracle k1 k2 =
  match k1 with
  | Rocq_inl _ -> false
  | Rocq_inr _ -> (match k2 with
                   | Rocq_inl _ -> true
                   | Rocq_inr _ -> false)
