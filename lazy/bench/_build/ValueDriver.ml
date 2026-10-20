open All_Forall
open Ast0
open BasicAst
open Classes0
open Datatypes
open IL
open ILLazyMachine
open ILMachine
open Kernames
open LazyFront
open LazyIndex
open List0
open ListDef
open MRList
open MROption
open Nat0
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open TemplateConversion
open Universes0
open ValueEngine
open Bytestring

module T = Ast0

module E = Env

module B = TemplateBasicAst

(** val kernel_oracle : kername option -> kername option -> bool **)

let kernel_oracle k1 k2 =
  match k1 with
  | Some _ -> false
  | None -> (match k2 with
             | Some _ -> true
             | None -> false)

type vctx = tvalue list

(** val level_type : vctx -> int -> tvalue option **)

let level_type _UU0393_ l =
  nth_error _UU0393_ (sub (sub (length _UU0393_) (Stdlib.Int.succ 0)) l)

(** val fast : tvalue -> tvalue -> bool **)

let fast v w =
  vfast_eq view_depth v w

(** val flex_key : vprog -> vhd -> kername option option **)

let flex_key p h =
  if p.vp_eager
  then None
  else (match h with
        | VLevel (_, g) ->
          if (&&) ((fun (n : int) (m : int) -> n < m) g p.vp_ng)
               (has_body p g)
          then Some None
          else None
        | VConst (c, _, g) -> if has_body p g then Some (Some c) else None
        | _ -> None)

(** val same_flex : vhd -> vhd -> bool **)

let same_flex h1 h2 =
  match h1 with
  | VLevel (l, _) ->
    (match h2 with
     | VLevel (l', _) -> (fun (n : int) (m : int) -> n = m) l l'
     | _ -> false)
  | VConst (c, _, _) ->
    (match h2 with
     | VConst (c', _, _) -> Kername.reflect_kername c c'
     | _ -> false)
  | _ -> false

(** val ctor_of : vprog -> int -> (inductive * int) * Instance.t **)

let ctor_of p r =
  p.vp_tb.tb_ctor_of r

(** val vheads :
    template_universe_comparison -> vprog -> vhd -> vhd -> bool option **)

let vheads universes0 p h1 h2 =
  let icmp = universes0.template_instance_compare in
  (match h1 with
   | VSort (s, _) ->
     (match h2 with
      | VSort (s', _) -> universes0.template_sort_compare s s'
      | VLam _ -> None
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VProd (_, _, _) ->
     (match h2 with
      | VLam _ -> None
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VInd (i, u, _) ->
     (match h2 with
      | VLam _ -> None
      | VInd (i', u', _) ->
        if reflect_eq_inductive i i' then icmp u u' else Some false
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VCtor r ->
     (match h2 with
      | VLam _ -> None
      | VCtor r' ->
        let (p0, u) = ctor_of p r in
        let (i, k) = p0 in
        let (p1, u') = ctor_of p r' in
        let (i', k') = p1 in
        if (&&) (reflect_eq_inductive i i')
             ((fun (n : int) (m : int) -> n = m) k k')
        then icmp u u'
        else Some false
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VLevel (l, _) ->
     (match h2 with
      | VLam _ -> None
      | VLevel (l', _) -> Some ((fun (n : int) (m : int) -> n = m) l l')
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VConst (c, u, _) ->
     (match h2 with
      | VLam _ -> None
      | VConst (c', u', _) ->
        if Kername.reflect_kername c c' then icmp u u' else Some false
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | VFix (m, rho, i) ->
     (match h2 with
      | VLam _ -> None
      | VFix (m', rho', i') ->
        if (fun (n : int) (m : int) -> n = m) i i'
        then if (&&) (fix_code_eqb m m')
                  (env_agree fast (Ifix (m, 0)) rho rho')
             then Some true
             else None
        else Some false
      | VCoFix (_, _, _) -> None
      | VCase (_, _, _, _, _, _) -> None
      | VProjCoFix (_, _) -> None
      | VOther -> None
      | _ -> Some false)
   | _ -> None)

(** val vinfer_head : vprog -> int -> vctx -> vhd -> tvalue option **)

let vinfer_head p n _UU0393_ = function
| VSort (_, g) ->
  (match arr_get p.vp_atype g with
   | Some th -> Lazy.force th
   | None -> None)
| VInd (_, _, g) ->
  (match arr_get p.vp_atype g with
   | Some th -> Lazy.force th
   | None -> None)
| VCtor r ->
  (match arr_get p.vp_ctype r with
   | Some th -> Lazy.force th
   | None -> None)
| VLevel (l, _) -> level_type _UU0393_ l
| VConst (_, _, g) ->
  (match arr_get p.vp_atype g with
   | Some th -> Lazy.force th
   | None -> None)
| VFix (mfix, rho, i) ->
  (match nth_error mfix i with
   | Some d -> Some (vthunk p n (fd_type d) rho)
   | None -> None)
| _ -> None

(** val vind_decl :
    vprog -> int -> (E.mutual_inductive_body * E.one_inductive_body) option **)

let vind_decl p g =
  match arr_get p.vp_aind g with
  | Some th -> Lazy.force (Obj.magic th)
  | None -> None

(** val vcase_fast :
    cinfo -> il list -> il -> ((aname * il option) list * il) list -> tvalue
    list -> cinfo -> il list -> il -> ((aname * il option) list * il) list ->
    tvalue list -> bool option **)

let vcase_fast ci pars pr brs env ci' pars' pr' brs' env' =
  let c = Icase (ci, pars, pr, (Irel 0), brs) in
  if (&&) (il_eqb c (Icase (ci', pars', pr', (Irel 0), brs')))
       (env_agree fast c env env')
  then Some true
  else None

(** val case_split :
    vprog -> int -> cinfo -> il list -> tvalue list -> (Instance.t * tvalue
    list) * tvalue list option **)

let case_split p n ci pars env =
  let (u, o) = p.vp_tb.tb_inst_of ci.ci_inst_i in
  let vs = map (fun c -> vthunk p n c env) pars in
  (match o with
   | Some m ->
     let k = sub (length vs) m in ((u, (firstn k vs)), (Some (skipn k vs)))
   | None -> ((u, vs), None))

(** val vcofix_step : vprog -> int -> int -> tvalue -> tvalue option **)

let vcofix_step p n p0 sc =
  match force_val sc with
  | Taccu (t0, cargs) ->
    (match t0 with
     | TAid g ->
       if (fun (n : int) (m : int) -> n < m) g p.vp_ng
       then (match p.vp_tb.tb_atom_of g with
             | ACofix (meta, i) ->
               let m = length meta in
               let blk =
                 firstn (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) m) cargs
               in
               let rest =
                 skipn (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) m) cargs
               in
               (match nth_error cargs
                        ((+) (( * ) (Stdlib.Int.succ (Stdlib.Int.succ 0)) i)
                          (Stdlib.Int.succ 0)) with
                | Some body ->
                  let comps =
                    map (fun k ->
                      let g' = p.vp_tb.tb_atom (ACofix (meta, k)) in
                      if (fun (n : int) (m : int) -> n < m) g' p.vp_ng
                      then Some (Taccu ((TAid g'), blk))
                      else None) (seq 0 m)
                  in
                  if forallb (fun o ->
                       match o with
                       | Some _ -> true
                       | None -> false) comps
                  then let comps0 =
                         flat_map (fun o ->
                           match o with
                           | Some v -> v :: []
                           | None -> []) comps
                       in
                       let unfolded = vapply p n (vapply p n body comps0) rest
                       in
                       Some
                       (veval p n (Iproj (p0, (Irel 0))) (unfolded :: []))
                  else None
                | None -> None)
             | _ -> None)
       else None
     | _ -> None)
  | _ -> None

(** val ind_values :
    vprog -> int -> inductive -> Instance.t -> E.mutual_inductive_body ->
    tvalue list option **)

let ind_values p n i u md =
  let ts =
    rev
      (mapi (fun k _ -> T.Rocq_tInd ({ inductive_mind = i.inductive_mind;
        inductive_ind = k }, u)) (E.ind_bodies md))
  in
  let vs = map (Obj.magic vinject p n []) ts in
  if forallb (fun o -> match o with
                       | Some _ -> true
                       | None -> false) vs
  then Some
         (flat_map (fun o -> match o with
                             | Some v -> v :: []
                             | None -> []) vs)
  else None

(** val vcompare :
    template_universe_comparison -> (kername option -> kername option ->
    bool) -> vprog -> int -> vctx -> tvalue -> Sort.t -> tvalue -> tvalue ->
    bool option **)

let vcompare universes0 oracle p =
  let rec vreduce fuel _UU0393_ delta v =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match vwhnf delta n p v with
      | Some w ->
        let (h, k) = vview p w in
        (match h with
         | VCase (ci, pars, pr, sc, brs, env) ->
           (match vcase_step n _UU0393_ ci pars pr sc brs env with
            | Some o ->
              (match o with
               | Some h' -> vreduce n _UU0393_ delta (vplug n p k h')
               | None -> Some w)
            | None -> None)
         | VProjCoFix (p0, sc) ->
           (match vcofix_step p n p0 sc with
            | Some h' -> vreduce n _UU0393_ delta (vplug n p k h')
            | None -> None)
         | _ -> Some w)
      | None -> None)
      fuel
  and vcase_step fuel _UU0393_ ci pars pr sc brs env =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      let _UU03a3_ = p.vp__UU03a3_ in
      let (ind, _) = p.vp_tb.tb_ind_of ci.ci_ind_i in
      (match lz_inductive (Obj.magic _UU03a3_) ind with
       | Some p0 ->
         let (md, id) = p0 in
         (match E.ind_relevance (Obj.magic id) with
          | Relevant -> None
          | Irrelevant ->
            (match E.ind_ctors (Obj.magic id) with
             | [] -> Some None
             | cd :: l ->
               (match l with
                | [] ->
                  (match brs with
                   | [] -> Some None
                   | p1 :: l0 ->
                     let (ctx, body) = p1 in
                     (match l0 with
                      | [] ->
                        (match E.ind_kelim (Obj.magic id) with
                         | IntoAny ->
                           if has_let ctx
                           then None
                           else let (p2, oinv) = case_split p n ci pars env in
                                let (u, params) = p2 in
                                (match oinv with
                                 | Some indices ->
                                   (match ind_values p n ind u (Obj.magic md) with
                                    | Some inds ->
                                      let penv = app (rev params) inds in
                                      let fields =
                                        let rec fields ds _UU0393_' lv =
                                          match ds with
                                          | [] -> Some (_UU0393_', lv)
                                          | d :: ds' ->
                                            (match B.decl_body d with
                                             | Some _ -> None
                                             | None ->
                                               (match vinject p n
                                                        (app (rev lv) penv)
                                                        (subst_instance
                                                          (Obj.magic
                                                            T.subst_instance_constr)
                                                          u (B.decl_type d)) with
                                                | Some ty ->
                                                  let x =
                                                    vfresh p
                                                      (length _UU0393_')
                                                  in
                                                  fields ds'
                                                    (ty :: _UU0393_')
                                                    (app lv (x :: []))
                                                | None -> None))
                                        in fields
                                      in
                                      (match Obj.magic fields
                                               (rev (E.cstr_args cd))
                                               _UU0393_ [] with
                                       | Some p3 ->
                                         let (_UU0393_', flv) = p3 in
                                         let r = p.vp_tb.tb_ctor ind 0 u in
                                         if negb
                                              (eq_ctor (ctor_of p r) ((ind,
                                                0), u))
                                         then None
                                         else let cidx =
                                                map (fun t0 ->
                                                  vinject p n
                                                    (app (rev flv) penv)
                                                    (subst_instance
                                                      (Obj.magic
                                                        T.subst_instance_constr)
                                                      u (Obj.magic t0)))
                                                  (E.cstr_indices cd)
                                              in
                                              if negb
                                                   (forallb (fun o ->
                                                     match o with
                                                     | Some _ -> true
                                                     | None -> false) cidx)
                                              then None
                                              else let cidx0 =
                                                     flat_map (fun o ->
                                                       match o with
                                                       | Some v -> v :: []
                                                       | None -> []) cidx
                                                   in
                                                   let ctor = Taccu ((TActor
                                                     r), (app params flv))
                                                   in
                                                   let result =
                                                     vthunk p n pr
                                                       (app
                                                         (rev
                                                           (app indices
                                                             (sc :: [])))
                                                         env)
                                                   in
                                                   let btype =
                                                     vthunk p n pr
                                                       (app
                                                         (rev
                                                           (app cidx0
                                                             (ctor :: [])))
                                                         env)
                                                   in
                                                   (match vtypes n _UU0393_'
                                                            result btype with
                                                    | Some guard ->
                                                      if negb
                                                           ((fun (n : int) (m : int) -> n = m)
                                                             (length flv) 0)
                                                      then None
                                                      else if guard
                                                           then let m =
                                                                  length flv
                                                                in
                                                                let projs =
                                                                  map
                                                                    (fun j ->
                                                                    Taccu
                                                                    ((TAswitch
                                                                    (ci,
                                                                    pars, pr,
                                                                    sc,
                                                                    ((ctx,
                                                                    (Irel
                                                                    (sub
                                                                    (sub m
                                                                    (Stdlib.Int.succ
                                                                    0)) j))) :: []),
                                                                    env)),
                                                                    []))
                                                                    (seq 0 m)
                                                                in
                                                                let reduct =
                                                                  veval p n
                                                                    body
                                                                    (app
                                                                    (rev
                                                                    projs)
                                                                    env)
                                                                in
                                                                if fast
                                                                    reduct
                                                                    (Taccu
                                                                    ((TAswitch
                                                                    (ci,
                                                                    pars, pr,
                                                                    sc, brs,
                                                                    env)),
                                                                    []))
                                                                then Some None
                                                                else 
                                                                  Some (Some
                                                                    reduct)
                                                           else Some None
                                                    | None -> None)
                                       | None -> None)
                                    | None -> None)
                                 | None -> None)
                         | _ -> Some None)
                      | _ :: _ -> Some None))
                | _ :: _ -> Some None)))
       | None -> None))
      fuel
  and vcompare0 fuel _UU0393_ a s v1 v2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      if fast v1 v2
      then Some true
      else if Sort.is_sprop s
           then Some true
           else (match vreduce n _UU0393_ true a with
                 | Some a' ->
                   let (v, k) = vview p a' in
                   (match v with
                    | VProd (_, dom, cod) ->
                      (match k with
                       | [] ->
                         let x = vfresh p (length _UU0393_) in
                         vcompare0 n (dom :: _UU0393_)
                           (vapply p n cod (x :: [])) s
                           (vapply p n v1 (x :: [])) (vapply p n v2 (x :: []))
                       | _ :: _ -> None)
                    | VLam _ -> None
                    | VInd (i, u, g) ->
                      (match vind_decl p g with
                       | Some p0 ->
                         let (md, id) = p0 in
                         if template_eta_record (Obj.magic id)
                         then (match nth_error (E.ind_ctors id) 0 with
                               | Some cd ->
                                 (match k with
                                  | [] ->
                                    let args = [] in
                                    let qs =
                                      map (fun k0 ->
                                        let pr = { proj_ind = i; proj_npars =
                                          (E.ind_npars md); proj_arg = k0 }
                                        in
                                        let q = p.vp_tb.tb_proj pr in
                                        if eq_proj (p.vp_tb.tb_proj_of q) pr
                                        then Some q
                                        else None)
                                        (seq 0 (length (E.ind_projs id)))
                                    in
                                    if negb
                                         (forallb (fun o ->
                                           match o with
                                           | Some _ -> true
                                           | None -> false) qs)
                                    then None
                                    else let qs0 =
                                           flat_map (fun o ->
                                             match o with
                                             | Some q -> q :: []
                                             | None -> []) qs
                                         in
                                         let projs = fun v0 ->
                                           map (fun q ->
                                             vthunk p n (Iproj (q, (Irel 0)))
                                               (v0 :: []))
                                             qs0
                                         in
                                         vtelescope n _UU0393_ []
                                           (template_constructor_telescope i
                                             u (Obj.magic md) (Obj.magic cd))
                                           (app args (projs v1))
                                           (app args (projs v2))
                                  | v0 :: l ->
                                    (match v0 with
                                     | VFApp a0 ->
                                       (match l with
                                        | [] ->
                                          let qs =
                                            map (fun k0 ->
                                              let pr = { proj_ind = i;
                                                proj_npars =
                                                (E.ind_npars md); proj_arg =
                                                k0 }
                                              in
                                              let q = p.vp_tb.tb_proj pr in
                                              if eq_proj
                                                   (p.vp_tb.tb_proj_of q) pr
                                              then Some q
                                              else None)
                                              (seq 0
                                                (length (E.ind_projs id)))
                                          in
                                          if negb
                                               (forallb (fun o ->
                                                 match o with
                                                 | Some _ -> true
                                                 | None -> false) qs)
                                          then None
                                          else let qs0 =
                                                 flat_map (fun o ->
                                                   match o with
                                                   | Some q -> q :: []
                                                   | None -> []) qs
                                               in
                                               let projs = fun v3 ->
                                                 map (fun q ->
                                                   vthunk p n (Iproj (q,
                                                     (Irel 0))) (v3 :: []))
                                                   qs0
                                               in
                                               vtelescope n _UU0393_ []
                                                 (template_constructor_telescope
                                                   i u (Obj.magic md)
                                                   (Obj.magic cd))
                                                 (app a0 (projs v1))
                                                 (app a0 (projs v2))
                                        | _ :: _ -> None)
                                     | _ -> None))
                               | None -> None)
                         else veqappr n _UU0393_ v1 v2
                       | None -> None)
                    | VCtor _ -> None
                    | VCoFix (_, _, _) -> None
                    | VOther -> None
                    | _ -> veqappr n _UU0393_ v1 v2)
                 | None -> None))
      fuel
  and vtypes fuel _UU0393_ a b =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n -> if fast a b then Some true else veqappr n _UU0393_ a b)
      fuel
  and vtelescope fuel _UU0393_ values tel xs ys =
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
        (match B.decl_body (Obj.magic d) with
         | Some b ->
           (match vinject p n values b with
            | Some bv -> vtelescope n _UU0393_ (bv :: values) tel0 xs ys
            | None -> None)
         | None ->
           (match xs with
            | [] -> Some false
            | x :: xs0 ->
              (match ys with
               | [] -> Some false
               | y :: ys0 ->
                 (match vinject p n values (B.decl_type (Obj.magic d)) with
                  | Some ty ->
                    template_and
                      (vcompare0 n _UU0393_ ty
                        (template_relevance_sort
                          (B.decl_name (Obj.magic d)).binder_relevance)
                        x y)
                      (fun _ ->
                      vtelescope n _UU0393_ (x :: values) tel0 xs0 ys0)
                  | None -> None)))))
      fuel
  and veqappr fuel _UU0393_ v1 v2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match vreduce n _UU0393_ false v1 with
      | Some w1 ->
        (match vreduce n _UU0393_ false v2 with
         | Some w2 -> veqwhnf n _UU0393_ w1 w2
         | None -> None)
      | None -> None)
      fuel
  and veqwhnf fuel _UU0393_ w1 w2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      let (h1, k1) = vview p w1 in
      let (h2, k2) = vview p w2 in
      (match flex_key p h1 with
       | Some k3 ->
         (match flex_key p h2 with
          | Some k4 ->
            let r =
              if same_flex h1 h2
              then vneutral n _UU0393_ h1 k1 h2 k2
              else Some false
            in
            (match r with
             | Some b ->
               if b
               then Some true
               else if oracle k3 k4
                    then (match vunfold1 n p w1 with
                          | Some w1' ->
                            (match vreduce n _UU0393_ false w1' with
                             | Some w1'0 -> veqwhnf n _UU0393_ w1'0 w2
                             | None -> None)
                          | None -> None)
                    else (match vunfold1 n p w2 with
                          | Some w2' ->
                            (match vreduce n _UU0393_ false w2' with
                             | Some w2'0 -> veqwhnf n _UU0393_ w1 w2'0
                             | None -> None)
                          | None -> None)
             | None ->
               if oracle k3 k4
               then (match vunfold1 n p w1 with
                     | Some w1' ->
                       (match vreduce n _UU0393_ false w1' with
                        | Some w1'0 -> veqwhnf n _UU0393_ w1'0 w2
                        | None -> None)
                     | None -> None)
               else (match vunfold1 n p w2 with
                     | Some w2' ->
                       (match vreduce n _UU0393_ false w2' with
                        | Some w2'0 -> veqwhnf n _UU0393_ w1 w2'0
                        | None -> None)
                     | None -> None))
          | None ->
            (match vreduce n _UU0393_ true w1 with
             | Some w1' -> veqwhnf n _UU0393_ w1' w2
             | None -> None))
       | None ->
         (match flex_key p h2 with
          | Some _ ->
            (match vreduce n _UU0393_ true w2 with
             | Some w2' -> veqwhnf n _UU0393_ w1 w2'
             | None -> None)
          | None -> vrigid n _UU0393_ h1 k1 h2 k2)))
      fuel
  and vrigid fuel _UU0393_ h1 k1 h2 k2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match h1 with
      | VSort (s1, _) ->
        (match h2 with
         | VSort (s2, _) ->
           (match k1 with
            | [] ->
              (match k2 with
               | [] -> universes0.template_sort_compare s1 s2
               | _ :: _ -> None)
            | _ :: _ -> None)
         | _ -> vneutral n _UU0393_ h1 k1 h2 k2)
      | VProd (na, d, c) ->
        (match h2 with
         | VProd (nb, d', c') ->
           (match k1 with
            | [] ->
              (match k2 with
               | [] ->
                 if eqb_rel na nb
                 then template_and (vtypes n _UU0393_ d d') (fun _ ->
                        let x = vfresh p (length _UU0393_) in
                        vtypes n (d :: _UU0393_) (vapply p n c (x :: []))
                          (vapply p n c' (x :: [])))
                 else Some false
               | _ :: _ -> None)
            | _ :: _ -> None)
         | _ -> vneutral n _UU0393_ h1 k1 h2 k2)
      | _ -> vneutral n _UU0393_ h1 k1 h2 k2)
      fuel
  and vneutral fuel _UU0393_ h1 k1 h2 k2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match vheads universes0 p h1 h2 with
      | Some b ->
        if b
        then let args = fun k ->
               match k with
               | [] -> Some []
               | y :: l ->
                 (match y with
                  | VFApp a -> (match l with
                                | [] -> Some a
                                | _ :: _ -> None)
                  | _ -> None)
             in
             (match h1 with
              | VInd (_, u, g) ->
                (match vind_decl p g with
                 | Some p0 ->
                   let (md, id) = p0 in
                   (match args k1 with
                    | Some a1 ->
                      (match args k2 with
                       | Some a2 ->
                         vtelescope n _UU0393_ []
                           (template_inductive_telescope u (Obj.magic md)
                             (Obj.magic id))
                           a1 a2
                       | None -> None)
                    | None -> None)
                 | None -> None)
              | VCtor r ->
                let (p0, u) = ctor_of p r in
                let (i, _) = p0 in
                (match match arr_get p.vp_cdecl r with
                       | Some th -> Lazy.force th
                       | None -> None with
                 | Some p1 ->
                   let (md, cd) = p1 in
                   (match args k1 with
                    | Some a1 ->
                      (match args k2 with
                       | Some a2 ->
                         vtelescope n _UU0393_ []
                           (template_constructor_telescope i u (Obj.magic md)
                             (Obj.magic cd))
                           a1 a2
                       | None -> None)
                    | None -> None)
                 | None -> None)
              | _ ->
                (match vinfer_head p n _UU0393_ h1 with
                 | Some ty -> vframes n _UU0393_ ty (head_value h1) k1 k2
                 | None -> None))
        else Some false
      | None -> None)
      fuel
  and vframes fuel _UU0393_ ty cur k1 k2 =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match k1 with
      | [] -> (match k2 with
               | [] -> Some true
               | _ :: _ -> Some false)
      | v :: k1' ->
        (match v with
         | VFApp xs ->
           (match k2 with
            | [] -> Some false
            | v0 :: k2' ->
              (match v0 with
               | VFApp ys ->
                 if (fun (n : int) (m : int) -> n = m) (length xs) (length ys)
                 then (match vargs n _UU0393_ ty cur xs ys with
                       | Some o ->
                         (match o with
                          | Some p0 ->
                            let (ty', cur') = p0 in
                            vframes n _UU0393_ ty' cur' k1' k2'
                          | None -> Some false)
                       | None -> None)
                 else Some false
               | _ -> Some false))
         | VFCase (ci, pars, pr, brs, env) ->
           (match k2 with
            | [] -> Some false
            | v0 :: k2' ->
              (match v0 with
               | VFCase (ci', pars', pr', brs', env') ->
                 if (fun (n : int) (m : int) -> n = m) ci.ci_ind_i
                      ci'.ci_ind_i
                 then template_and
                        (vcase_fast ci pars pr brs env ci' pars' pr' brs'
                          env')
                        (fun _ ->
                        match vmotive n _UU0393_ ty ci pars pr env cur with
                        | Some ty' ->
                          vframes n _UU0393_ ty' (Taccu ((TAswitch (ci, pars,
                            pr, cur, brs, env)), [])) k1' k2'
                        | None -> None)
                 else Some false
               | _ -> Some false))
         | VFProj p0 ->
           (match k2 with
            | [] -> Some false
            | v0 :: k2' ->
              (match v0 with
               | VFProj q ->
                 if (fun (n : int) (m : int) -> n = m) p0 q
                 then (match vproj_type n _UU0393_ ty p0 cur with
                       | Some ty' ->
                         vframes n _UU0393_ ty' (Taccu ((TAproj (p0, cur)),
                           [])) k1' k2'
                       | None -> None)
                 else Some false
               | _ -> Some false))
         | VFFix fp ->
           (match k2 with
            | [] -> Some false
            | v0 :: k2' ->
              (match v0 with
               | VFFix fp' ->
                 (match fp with
                  | Tpap (t0, pre, b) ->
                    (match t0 with
                     | Tfix (m, rho, i) ->
                       if b
                       then (match fp' with
                             | Tpap (t1, pre', b0) ->
                               (match t1 with
                                | Tfix (m', rho', i') ->
                                  if b0
                                  then if (&&)
                                            ((fun (n : int) (m : int) -> n = m)
                                              i i')
                                            ((fun (n : int) (m : int) -> n = m)
                                              (length pre) (length pre'))
                                       then if (&&) (fix_code_eqb m m')
                                                 (env_agree fast (Ifix (m,
                                                   0)) rho rho')
                                            then (match nth_error m i with
                                                  | Some d ->
                                                    (match vargs n _UU0393_
                                                             (vthunk p n
                                                               (fd_type d)
                                                               rho)
                                                             (Tfix (m, rho,
                                                             i)) pre pre' with
                                                     | Some o ->
                                                       (match o with
                                                        | Some p0 ->
                                                          let (ty1, _) = p0 in
                                                          (match vreduce n
                                                                   _UU0393_
                                                                   true ty1 with
                                                           | Some ty1' ->
                                                             let (v1, l) =
                                                               vview p ty1'
                                                             in
                                                             (match v1 with
                                                              | VProd (
                                                                  _, _, cod) ->
                                                                (match l with
                                                                 | [] ->
                                                                   vframes n
                                                                    _UU0393_
                                                                    (vapply p
                                                                    n cod
                                                                    (cur :: []))
                                                                    (Taccu
                                                                    ((TAfix
                                                                    (cur,
                                                                    fp)),
                                                                    [])) k1'
                                                                    k2'
                                                                 | _ :: _ ->
                                                                   None)
                                                              | _ -> None)
                                                           | None -> None)
                                                        | None -> Some false)
                                                     | None -> None)
                                                  | None -> None)
                                            else None
                                       else Some false
                                  else None
                                | _ -> None)
                             | _ -> None)
                       else None
                     | _ -> None)
                  | _ -> None)
               | _ -> Some false))))
      fuel
  and vargs fuel _UU0393_ ty cur xs ys =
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
           (match vreduce n _UU0393_ true ty with
            | Some ty' ->
              let (v, l) = vview p ty' in
              (match v with
               | VProd (na, dom, cod) ->
                 (match l with
                  | [] ->
                    (match vcompare0 n _UU0393_ dom
                             (template_relevance_sort na.binder_relevance) x y with
                     | Some b ->
                       if b
                       then vargs n _UU0393_ (vapply p n cod (x :: []))
                              (vapp cur (x :: [])) xs0 ys0
                       else Some None
                     | None -> None)
                  | _ :: _ -> None)
               | _ -> None)
            | None -> None)))
      fuel
  and vproj_type fuel _UU0393_ ty p0 cur =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      match vreduce n _UU0393_ true ty with
      | Some ty' ->
        let (v, k) = vview p ty' in
        (match v with
         | VInd (i, u, g) ->
           let args =
             match k with
             | [] -> []
             | v0 :: l ->
               (match v0 with
                | VFApp a -> (match l with
                              | [] -> a
                              | _ :: _ -> [])
                | _ -> [])
           in
           let pr = p.vp_tb.tb_proj_of p0 in
           if reflect_eq_inductive i pr.proj_ind
           then (match vind_decl p g with
                 | Some p1 ->
                   let (_, id) = p1 in
                   (match nth_error (E.ind_projs id) pr.proj_arg with
                    | Some pd ->
                      vinject p n (cur :: (rev (firstn pr.proj_npars args)))
                        (subst_instance (Obj.magic T.subst_instance_constr) u
                          (Obj.magic E.proj_type pd))
                    | None -> None)
                 | None -> None)
           else None
         | _ -> None)
      | None -> None)
      fuel
  and vmotive fuel _UU0393_ ty ci pars pr env cur =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> None)
      (fun n ->
      let (_, oinv) = case_split p n ci pars env in
      (match oinv with
       | Some l -> Some (vthunk p n pr (app (rev (app l (cur :: []))) env))
       | None ->
         (match vreduce n _UU0393_ true ty with
          | Some ty' ->
            let (v, l) = vview p ty' in
            (match v with
             | VInd (_, _, _) ->
               (match l with
                | [] ->
                  let indices = [] in
                  Some
                  (vthunk p n pr (app (rev (app indices (cur :: []))) env))
                | v0 :: l0 ->
                  (match v0 with
                   | VFApp a ->
                     (match l0 with
                      | [] ->
                        let indices = skipn ci.ci_npar_i a in
                        Some
                        (vthunk p n pr
                          (app (rev (app indices (cur :: []))) env))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None)
          | None -> None)))
      fuel
  in vcompare0

(** val value_goals :
    E.context -> T.term -> T.term -> T.term -> T.term list **)

let value_goals _UU0393_ a t0 u =
  a :: (t0 :: (u :: (mapi (fun j d ->
                      T.lift (Stdlib.Int.succ j) 0 (B.decl_type (Obj.magic d)))
                      _UU0393_)))

(** val value_load :
    bool -> int -> E.global_declarations -> E.context -> T.term -> T.term ->
    T.term -> (vprog * tvalue list) option **)

let value_load eager fuel _UU03a3_ _UU0393_ a t0 u =
  vload eager fuel (Obj.magic _UU03a3_) _UU0393_
    (Obj.magic value_goals _UU0393_ a t0 u)

(** val value_run :
    template_universe_comparison -> int -> Sort.t -> (vprog * tvalue list) ->
    bool option **)

let value_run universes0 fuel s = function
| (p, l0) ->
  (match l0 with
   | [] -> None
   | vA :: l1 ->
     (match l1 with
      | [] -> None
      | vt :: l2 ->
        (match l2 with
         | [] -> None
         | vu :: hyps ->
           vcompare universes0 kernel_oracle p fuel hyps vA s vt vu)))

(** val value_compare :
    bool -> E.global_declarations -> template_universe_comparison -> int ->
    E.context -> T.term -> Sort.t -> T.term -> T.term -> bool option **)

let value_compare eager _UU03a3_ universes0 fuel _UU0393_ a s t0 u =
  if TemplateSyntacticComparison.template_syntax_equal fuel (Obj.magic t0)
       (Obj.magic u)
  then Some true
  else if Sort.is_sprop s
       then Some true
       else (match value_load eager fuel _UU03a3_ _UU0393_ a t0 u with
             | Some l -> value_run universes0 fuel s l
             | None -> None)
