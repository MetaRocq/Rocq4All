    exception Ld_fb of string
    (* Round 3: the fast checker's whnf_core / whnf / deq / lazy_delta / finish over LN terms,
       with its own three caches keyed by (term identity, identity of the context prefix the term can mention). *)
    module L3 = struct
      module KC = TemplateLNKernelConversion.TemplateLNKernelConversion
      module HS = TemplateLNKernelSubstitution.TemplateLNKernelSubstitution
      module K = TemplateLNKernelReadback.TemplateLNKernelReadback
      let sw_key = Dbg.envi "DBG_LD3KEY" 1        (* 1: prefix-keyed caches; 0: whole-context-identity keyed *)
      let sw_reciota = Dbg.envi "DBG_LD3RECIOTA" 1
      let sw_finish = Dbg.envi "DBG_LD3FINISH" 1
      let sw_closed = Dbg.envi "DBG_LD3CLOSEDEVAL" 1
      let sw_check = Dbg.envi "DBG_LD3CHECK" 0
      let n_mismatch = ref 0 and n_agree = ref 0
      let sw_irr = Dbg.envi "DBG_LD3IRR" 1
      let budget = Dbg.envi "DBG_LD3BUD" 3000000
      let natbig = Z.of_int (Dbg.envi "DBG_LD3NATBIG" 4096)
      let slow = float_of_int (Dbg.envi "DBG_LD3SLOW" 0) /. 1000.
      let now = Unix.gettimeofday
      (* counters *)
      let n_att = ref 0 and n_true = ref 0 and n_false = ref 0 and n_unf = ref 0 and n_core = ref 0
      let n_beta = ref 0 and n_reciota = ref 0 and n_natop = ref 0 and n_irr = ref 0 and n_deq = ref 0
      let wc_hit = ref 0 and wc_miss = ref 0 and wh_hit = ref 0 and wh_miss = ref 0
      let eq_hit = ref 0 and neq_hit = ref 0 and eq_miss = ref 0
      let t_true = ref 0. and t_false = ref 0. and t_exn = ref 0. and t_whnf = ref 0. and whnf_depth = ref 0
      let t_irr = ref 0. and t_ctx = ref 0.
      let reasons : (string, int) Hashtbl.t = Hashtbl.create 16
      let fbs : (string, int * float) Hashtbl.t = Hashtbl.create 16
      let note r = Hashtbl.replace reasons r (1 + try Hashtbl.find reasons r with Not_found -> 0)
      let last_reason = ref ""
      let unsupported r = note r; last_reason := r; false
      let steps = ref 0
      let tick () = incr steps; if !steps > budget then raise (Ld_fb "budget")
      let rec i2n k = if k <= 0 then Datatypes.O else Datatypes.S (i2n (k - 1))
      (* ---------- contexts ---------- *)
      type cx = { l : Obj.t; n : int; sz : Datatypes.nat; ids : int list }
      let ctx_tbl : (int * int, (Obj.t * Obj.t * int) list) Hashtbl.t = Hashtbl.create 1024
      let ctx_next = ref 0
      let decl_id parent (d : Ast.term TemplateBasicAst.context_decl) =
        let ty = d.TemplateBasicAst.decl_type in
        let extra = Obj.repr (d.TemplateBasicAst.decl_body, d.TemplateBasicAst.decl_name.BasicAst.binder_relevance) in
        let key = (parent, Ast.cached_hash ty) in
        let bucket = try Hashtbl.find ctx_tbl key with Not_found -> [] in
        let same_extra (a : Obj.t) =
          let (b1, r1) : Ast.term option * BasicAst.relevance = Obj.obj a
          and (b2, r2) : Ast.term option * BasicAst.relevance = Obj.obj extra in
          r1 = r2 && (match b1, b2 with None, None -> true | Some x, Some y -> x == y | _ -> false) in
        match Stdlib.List.find_opt (fun (t, e, _) -> t == Obj.repr ty && same_extra e) bucket with
        | Some (_, _, id) -> id
        | None -> incr ctx_next; Hashtbl.replace ctx_tbl key ((Obj.repr ty, extra, !ctx_next) :: bucket); !ctx_next
      let rec ids_of (l : Ast.term TemplateBasicAst.context_decl list) = match l with
        | [] -> []
        | d :: tl -> let r = ids_of tl in decl_id (match r with [] -> 0 | i :: _ -> i) d :: r
      let last_cx : cx option ref = ref None
      let mk_cx (l : Obj.t) =
        match !last_cx with
        | Some c when c.l == l -> c
        | _ ->
          let t0 = now () in
          let ids = ids_of (Obj.obj l) in
          let n = Stdlib.List.length ids in
          let c = { l; n; sz = i2n n; ids } in
          t_ctx := !t_ctx +. now () -. t0;
          last_cx := Some c; c
      let push cx na (dom : Ast.term) =
        let d = { TemplateBasicAst.decl_name = na; decl_body = None; decl_type = dom } in
        let id = decl_id (match cx.ids with [] -> 0 | i :: _ -> i) d in
        { l = Obj.repr (d :: (Obj.obj cx.l : Ast.term TemplateBasicAst.context_decl list)); n = cx.n + 1; sz = Datatypes.S cx.sz; ids = id :: cx.ids }
      (* number of outer context entries a term can mention *)
      let mof cx (t : Ast.term) =
        let s = Ast.cached_summary t in
        if s < 0 || s = max_int then cx.n else if s <= 1 then 0 else min (s - 1) cx.n
      let pid cx m =
        if sw_key = 0 then (match cx.ids with [] -> 0 | i :: _ -> i)
        else if m <= 0 then 0 else Stdlib.List.nth cx.ids (cx.n - m)
      let closed (t : Ast.term) = Ast.cached_summary t = 0
      (* ---------- caches ---------- *)
      let wc_tbl : (int * int, Ast.term * Ast.term) Hashtbl.t = Hashtbl.create 65536
      let wh_tbl : (int * int, Ast.term * Ast.term) Hashtbl.t = Hashtbl.create 65536
      let eq_tbl : (int * int * int, Ast.term * Ast.term) Hashtbl.t = Hashtbl.create 65536
      let neq_tbl : (int * int * int, Ast.term * Ast.term) Hashtbl.t = Hashtbl.create 65536
      let ci_tbl : (int, Ast.term * Obj.t) Hashtbl.t = Hashtbl.create 4096
      let flags_tbl : (Obj.t * Obj.t) list ref = ref []
      let natind_tbl : (Obj.t * bool) list ref = ref []
      let find1 tbl key (t : Ast.term) =
        let rec go = function [] -> None | (a, r) :: tl -> if a == t then Some r else go tl in
        go (Hashtbl.find_all tbl key)
      let find2 tbl key (t : Ast.term) (s : Ast.term) =
        Stdlib.List.exists (fun (a, b) -> a == t && b == s) (Hashtbl.find_all tbl key)
      let reset () =
        Hashtbl.reset wc_tbl; Hashtbl.reset wh_tbl; Hashtbl.reset eq_tbl; Hashtbl.reset neq_tbl;
        Hashtbl.reset ci_tbl; Hashtbl.reset ctx_tbl; ctx_next := 0; last_cx := None; flags_tbl := []; natind_tbl := []
      let () = Dbg.ld3_reset := reset
      (* ---------- constants ---------- *)
      type cinfo = { unf : bool; height : int; abbrev : bool; fixhead : bool; natop : bool; quot : int option }
      let all_flags = { TemplateNatOracleRegistry.flag_add = true; flag_mul = true; flag_pow = true; flag_shl = true; flag_sub = true;
                        flag_beq = true; flag_ble = true; flag_div = true; flag_mod = true; flag_shr = true }
      let rec fixpoint_head = function
        | Ast.Rocq_tLambda (_, _, _, _, body) | Ast.Rocq_tCast (_, _, body, _, _) -> fixpoint_head body
        | Ast.Rocq_tFix _ -> true
        | _ -> false
      type env = { decls : Obj.t; univ : TemplateConversion.template_universe_comparison; unfolds : Kernames.kername -> bool;
                   vs : Obj.t; vi : Obj.t }
      let cinfo env (c : Ast.term) : cinfo =
        let h = Ast.cached_hash c in
        match find1 ci_tbl h c with
        | Some r -> Obj.obj r
        | None ->
          let r = (match c with
            | Ast.Rocq_tConst (_, _, kn, inst) ->
              let natop = TemplateNatOracleRegistry.oracle_ops { Kernames.inductive_mind = kn; inductive_ind = Datatypes.O } all_flags kn <> None in
              let quot = (match HS.quotient_eliminator (Obj.magic env.decls) env.univ kn inst with Some k -> Some (Dbg.n2i k) | None -> None) in
              (match TemplateConversion.template_lookup (Obj.magic env.decls) kn with
               | Some (TemplateConversion.E.ConstantDecl body) ->
                 let b : Env.constant_body = Obj.magic body in
                 (match b.Env.cst_body with
                  | Some bd when env.unfolds kn && b.Env.cst_relevance = BasicAst.Relevant ->
                    { unf = true; height = (if b.Env.cst_abbrev then max_int else Dbg.n2i b.Env.cst_height);
                      abbrev = b.Env.cst_abbrev; fixhead = fixpoint_head (Obj.magic bd); natop; quot }
                  | _ -> { unf = false; height = 0; abbrev = false; fixhead = false; natop; quot })
               | _ -> { unf = false; height = 0; abbrev = false; fixhead = false; natop; quot })
            | _ -> { unf = false; height = 0; abbrev = false; fixhead = false; natop = false; quot = None }) in
          Hashtbl.add ci_tbl h (c, Obj.repr r); r
      let nat_ind env (ind : Kernames.inductive) =
        match Stdlib.List.find_opt (fun (i, _) -> (Obj.obj i : Kernames.inductive) = ind) !natind_tbl with
        | Some (_, b) -> b
        | None ->
          let b = TemplateNatLiteralInference.template_nat_literal_type (Obj.magic env.decls) ind <> None in
          natind_tbl := (Obj.repr ind, b) :: !natind_tbl; b
      let flags_of env (ind : Kernames.inductive) : TemplateNatOracleRegistry.oracle_flags option =
        match Stdlib.List.find_opt (fun (i, _) -> (Obj.obj i : Kernames.inductive) = ind) !flags_tbl with
        | Some (_, f) -> Obj.obj f
        | None ->
          let f = if not (nat_ind env ind) then None else
              (try Some ((shortcut_register (Obj.magic env.decls) env.univ (Obj.magic env.vs) (Obj.magic env.vi) ind).Partial.value (Obj.repr ()))
               with Ld_fb _ as e -> raise e | _ -> None) in
          flags_tbl := (Obj.repr ind, Obj.repr f) :: !flags_tbl; f
      let op_kind env kn ind = match flags_of env ind with
        | Some f -> TemplateNatOracleRegistry.oracle_ops ind f kn
        | None -> None
      (* ---------- single steps ---------- *)
      let root env cx (t : Ast.term) : Ast.term option =
        incr n_core; tick ();
        Obj.magic (HS.contract_redex (Obj.magic env.decls) env.univ (fun _ -> false) (Obj.magic cx.l) BasicAst.Relevant (Obj.magic t))
      let unfold1 env cx (t : Ast.term) : Ast.term option =
        incr n_unf; tick ();
        Obj.magic (HS.contract_global (Obj.magic env.decls) env.unfolds cx.sz BasicAst.Relevant (Obj.magic t))
      let ctorize (t : Ast.term) = match t with
        | Ast.Rocq_tNat (_, _, ind, z) -> Ast.native_nat_constructor ind (Obj.magic z)
        | _ -> t
      let is_ctor_app (t : Ast.term) = match t with
        | Ast.Rocq_tConstruct _ | Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct _, _) -> true
        | _ -> false
      let rec replace k x = function
        | [] -> []
        | a :: tl -> if k = 0 then x :: tl else a :: replace (k - 1) x tl
      let head_const (t : Ast.term) = match t with
        | Ast.Rocq_tConst _ -> Some t
        | Ast.Rocq_tApp (_, _, (Ast.Rocq_tConst _ as c), _) -> Some c
        | _ -> None
      let inst_eq env u u' = u == u' || env.univ.TemplateConversion.template_instance_compare u u' = Some true
      (* ---------- whnf_core / whnf ---------- *)
      let rec whnf_core env cx (t : Ast.term) : Ast.term =
        match t with
        | Ast.Rocq_tRel _ | Ast.Rocq_tCast _ | Ast.Rocq_tLetIn _ ->
          (match root env cx t with Some t' -> whnf_core env cx t' | None -> t)
        | Ast.Rocq_tApp _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _ ->
          let key = (Ast.cached_hash t, pid cx (mof cx t)) in
          (match find1 wc_tbl key t with
           | Some r -> incr wc_hit; r
           | None -> incr wc_miss; let r = core_step env cx t in Hashtbl.add wc_tbl key (t, r); r)
        | _ -> t
      and core_step env cx (t : Ast.term) : Ast.term =
        match t with
        | Ast.Rocq_tApp (_, _, f, args) ->
          (match f with
           | Ast.Rocq_tLambda _ ->
             incr n_beta;
             (match root env cx t with Some r -> whnf_core env cx r | None -> t)
           | Ast.Rocq_tFix (_, _, defs, idx) ->
             (match HS.fix_argument_index (Obj.magic defs) idx with
              | Some k ->
                let k = Dbg.n2i k in
                (match Stdlib.List.nth_opt args k with
                 | Some a ->
                   let a' = ctorize (whnf env cx a) in
                   if is_ctor_app a' then
                     (match root env cx (Ast.cached_Rocq_tApp f (replace k a' args)) with
                      | Some r -> whnf_core env cx r | None -> t)
                   else t
                 | None -> t)
              | None -> t)
           | Ast.Rocq_tConst _ ->
             let ci = cinfo env f in
             (match ci.quot with
              | Some k ->
                (match Stdlib.List.nth_opt args k with
                 | Some a ->
                   let a' = whnf env cx a in
                   (match root env cx (if a' == a then t else Ast.cached_Rocq_tApp f (replace k a' args)) with
                    | Some r -> whnf_core env cx r | None -> t)
                 | None -> t)
              | None ->
                if sw_reciota <> 0 && ci.unf && ci.fixhead then
                  (match unfold1 env cx t with
                   | Some u ->
                     let r = whnf_core env cx u in
                     (match r with
                      | Ast.Rocq_tFix _ | Ast.Rocq_tApp (_, _, Ast.Rocq_tFix _, _) | Ast.Rocq_tLambda _ -> t
                      | _ -> incr n_reciota; r)
                   | None -> t)
                else t)
           | Ast.Rocq_tRel _ | Ast.Rocq_tCast _ | Ast.Rocq_tLetIn _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _ | Ast.Rocq_tApp _ ->
             let f' = whnf_core env cx f in
             if f' == f then t else whnf_core env cx (Ast.mkApps f' args)
           | _ -> t)
        | Ast.Rocq_tCase (_, _, ci, p, r, brs) ->
          if not (HS.relevant_case (Obj.magic env.decls) ci) then t else begin
            let r' = ctorize (whnf env cx r) in
            if is_ctor_app r' then
              (match root env cx (if r' == r then t else Ast.cached_Rocq_tCase ci p r' brs) with
               | Some x -> whnf_core env cx x | None -> t)
            else t
          end
        | Ast.Rocq_tProj (_, _, p, r) ->
          let r' = whnf env cx r in
          if is_ctor_app r' then
            (match root env cx (if r' == r then t else Ast.cached_Rocq_tProj p r') with
             | Some x -> whnf_core env cx x | None -> t)
          else t
        | _ -> t
      and whnf env cx (t : Ast.term) : Ast.term =
        match t with
        | Ast.Rocq_tSort _ | Ast.Rocq_tProd _ | Ast.Rocq_tLambda _ | Ast.Rocq_tInd _ | Ast.Rocq_tConstruct _
        | Ast.Rocq_tNat _ | Ast.Rocq_tFix _ | Ast.Rocq_tStr _ | Ast.Rocq_tInt _ | Ast.Rocq_tFloat _ | Ast.Rocq_tString _ -> t
        | _ ->
          let key = (Ast.cached_hash t, pid cx (mof cx t)) in
          (match find1 wh_tbl key t with
           | Some r -> incr wh_hit; r
           | None ->
             incr wh_miss;
             let t0 = if !whnf_depth = 0 then now () else 0. in
             incr whnf_depth;
             let r = (try whnf_loop env cx t with e -> decr whnf_depth; (if !whnf_depth = 0 then t_whnf := !t_whnf +. now () -. t0); raise e) in
             decr whnf_depth;
             if !whnf_depth = 0 then t_whnf := !t_whnf +. now () -. t0;
             Hashtbl.add wh_tbl key (t, r); r)
      and whnf_loop env cx t =
        let t1 = whnf_core env cx t in
        match reduce_nat env cx t1 with
        | Some t2 -> whnf_loop env cx t2
        | None ->
          (match unfold env cx t1 with
           | Some t2 -> whnf_loop env cx t2
           | None -> t1)
      and unfoldable env cx (t : Ast.term) : cinfo option =
        match head_const t with
        | Some c -> let ci = cinfo env c in if ci.unf && not (natop_stuck env cx ci t) then Some ci else None
        | None -> None
      and unfold env cx t =
        match unfoldable env cx t with
        | Some _ -> unfold1 env cx t
        | None -> None
      and lit_whnf env cx (t : Ast.term) : (Kernames.inductive * Z.t) option =
        let rec go k (v : Ast.term) = match v with
          | Ast.Rocq_tNat (_, _, ind, z) -> Some (ind, (Obj.magic z : Z.t))
          | Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct (_, _, ind, Datatypes.S Datatypes.O, _), [x]) when k < 256 && nat_ind env ind ->
            (match go (k + 1) (whnf env cx x) with Some (i, z) when i = ind -> Some (i, Z.succ z) | _ -> None)
          | Ast.Rocq_tConstruct (_, _, ind, Datatypes.O, _) when nat_ind env ind -> Some (ind, Z.zero)
          | _ -> None in
        go 0 (whnf env cx t)
      and natop_stuck env cx ci (t : Ast.term) =
        ci.natop && (match t with
          | Ast.Rocq_tApp (_, _, _, [a; b]) when not (closed a && closed b) ->
            (match lit_whnf env cx a with
             | Some _ -> false
             | None -> (match lit_whnf env cx b with Some (_, z) -> Z.geq z natbig | None -> false))
          | _ -> false)
      and reduce_nat env cx (t : Ast.term) : Ast.term option =
        match t with
        | Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct (_, _, ind, Datatypes.S Datatypes.O, _), [Ast.Rocq_tNat (_, _, i, z)]) when i = ind ->
          Some (Ast.cached_Rocq_tNat i (Obj.magic (Z.succ (Obj.magic z : Z.t))))
        | Ast.Rocq_tApp (_, _, (Ast.Rocq_tConst (_, _, kn, []) as c), [a; b]) when (cinfo env c).natop ->
          (match lit_whnf env cx a with
           | Some (i, x) ->
             (match lit_whnf env cx b with
              | Some (i', y) when i' = i ->
                (match op_kind env kn i with
                 | Some (OracleNatRule.Rocq_op_nat f) ->
                   (match f x y with Some r -> incr n_natop; Some (Ast.cached_Rocq_tNat i (Obj.magic r)) | None -> None)
                 | Some (OracleNatRule.Rocq_op_bool f) ->
                   (match f x y with
                    | Some r -> incr n_natop;
                      Some (Ast.cached_Rocq_tConstruct (TemplateNatOracleProposal.oracle_boolean i) (if r then Datatypes.S Datatypes.O else Datatypes.O) [])
                    | None -> None)
                 | None -> None)
              | _ -> None)
           | None -> None)
        | _ -> None
      (* ---------- deq ---------- *)
      let irrelevant env cx (t : Ast.term) =
        sw_irr <> 0 &&
        (match t with
         | Ast.Rocq_tSort _ | Ast.Rocq_tProd _ | Ast.Rocq_tInd _ | Ast.Rocq_tNat _ -> false
         | _ ->
           let t0 = now () in
           let r = HS.term_relevance (Obj.magic env.decls) (Obj.magic cx.l) (Obj.magic t) = Some BasicAst.Irrelevant in
           t_irr := !t_irr +. now () -. t0; r)
      let rec deq env cx (t : Ast.term) (s : Ast.term) : bool =
        t == s || begin
          tick (); incr n_deq;
          let p = pid cx (max (mof cx t) (mof cx s)) in
          let ht = Ast.cached_hash t and hs = Ast.cached_hash s in
          if find2 eq_tbl (ht, hs, p) t s || find2 eq_tbl (hs, ht, p) s t then (incr eq_hit; true)
          else if find2 neq_tbl (ht, hs, p) t s then (incr neq_hit; false)
          else begin
            incr eq_miss;
            let r = deq_main env cx t s in
            Hashtbl.add (if r then eq_tbl else neq_tbl) (ht, hs, p) (t, s); r
          end
        end
      and deq_main env cx t s =
        if irrelevant env cx t then (incr n_irr; true) else
        let t' = whnf_core env cx t and s' = whnf_core env cx s in
        continue_ env cx t' s'
      and continue_ env cx t s =
        t == s || (match quick env cx t s with Some b -> b | None -> lazy_delta env cx t s)
      and under env cx na dom b b' =
        let cx' = push cx na dom in
        deq env cx' (Obj.magic (K.open_binder cx.sz (Obj.magic b))) (Obj.magic (K.open_binder cx.sz (Obj.magic b')))
      and quick env cx (t : Ast.term) (s : Ast.term) : bool option =
        match t, s with
        | Ast.Rocq_tSort (_, _, a), Ast.Rocq_tSort (_, _, b) ->
          (match env.univ.TemplateConversion.template_sort_compare a b with
           | Some r -> Some r
           | None -> Some (unsupported "sort-compare-none"))
        | Ast.Rocq_tLambda (_, _, na, a, b), Ast.Rocq_tLambda (_, _, _, a', b') ->
          Some ((a == a' || deq env cx a a') && under env cx na a b b')
        | Ast.Rocq_tProd (_, _, na, a, b), Ast.Rocq_tProd (_, _, na', a', b') ->
          Some (na.BasicAst.binder_relevance = na'.BasicAst.binder_relevance && (a == a' || deq env cx a a') && under env cx na a b b')
        | Ast.Rocq_tNat (_, _, i, z), Ast.Rocq_tNat (_, _, i', z') -> Some (i = i' && Z.equal (Obj.magic z) (Obj.magic z'))
        | _ -> None
      and lazy_delta env cx (t : Ast.term) (s : Ast.term) : bool =
        tick ();
        match reduce_nat env cx t with
        | Some t' -> continue_ env cx (whnf_core env cx t') s
        | None ->
        match reduce_nat env cx s with
        | Some s' -> continue_ env cx t (whnf_core env cx s')
        | None ->
        let step x = match unfold1 env cx x with Some y -> whnf_core env cx y | None -> raise (Ld_fb "unfold-none") in
        match unfoldable env cx t, unfoldable env cx s with
        | None, None -> finish env cx t s
        | Some _, None -> continue_ env cx (step t) s
        | None, Some _ -> continue_ env cx t (step s)
        | Some ct, Some cs ->
          if ct.height > cs.height then continue_ env cx (step t) s
          else if cs.height > ct.height then continue_ env cx t (step s)
          else begin
            let hd x = match x with Ast.Rocq_tApp (_, _, f, a) -> (f, a) | _ -> (x, []) in
            let (f, a) = hd t and (g, b) = hd s in
            let same_const = f == g || (match f, g with
                | Ast.Rocq_tConst (_, _, k, u), Ast.Rocq_tConst (_, _, k', u') -> k = k' && inst_eq env u u'
                | _ -> false) in
            let same_name = f == g || (match f, g with
                | Ast.Rocq_tConst (_, _, k, _), Ast.Rocq_tConst (_, _, k', _) -> k = k' | _ -> false) in
            let same () = same_const && Stdlib.List.compare_lengths a b = 0 && Stdlib.List.for_all2 (fun x y -> deq env cx x y) a b in
            let reduce () =
              if sw_closed <> 0 && same_name && closed t && closed s then begin
                let t' = whnf env cx t and s' = whnf env cx s in
                if t' != t || s' != s then continue_ env cx t' s'
                else continue_ env cx (step t) (step s)
              end else continue_ env cx (step t) (step s) in
            if ct.abbrev && same_name then
              (same_const && Stdlib.List.compare_lengths a b = 0 && Stdlib.List.for_all2 (==) a b) || reduce () || same ()
            else same () || reduce ()
          end
      and finish env cx (t : Ast.term) (s : Ast.term) : bool =
        if sw_finish = 0 then unsupported "finish-off" else
        congr env cx t s || eta env cx t s || eta env cx s t || nat_ctor env cx t s || nat_ctor env cx s t
        || struct_eta env cx t s || struct_eta env cx s t || add_peel env cx t s || add_peel env cx s t
        || unsupported "finish-false(no unit_eta/typed_eta)"
      and congr env cx (t : Ast.term) (s : Ast.term) : bool =
        match t, s with
        | Ast.Rocq_tConst (_, _, k, u), Ast.Rocq_tConst (_, _, k', u') -> k = k' && inst_eq env u u'
        | Ast.Rocq_tInd (_, _, i, u), Ast.Rocq_tInd (_, _, i', u') ->
          i = i' && (u == u' || TemplateConversion.template_masked_compare env.univ i u u' = Some true)
        | Ast.Rocq_tConstruct (_, _, i, k, u), Ast.Rocq_tConstruct (_, _, i', k', u') ->
          i = i' && k = k' && (u == u' || TemplateConversion.template_masked_compare env.univ i u u' = Some true)
        | Ast.Rocq_tProj (_, _, p, c), Ast.Rocq_tProj (_, _, p', c') -> p = p' && deq env cx c c'
        | Ast.Rocq_tApp (_, _, f, a), Ast.Rocq_tApp (_, _, g, b) ->
          Stdlib.List.compare_lengths a b = 0 && (f == g || congr env cx f g) && Stdlib.List.for_all2 (fun x y -> deq env cx x y) a b
        | Ast.Rocq_tCase (_, _, ci, p, c, brs), Ast.Rocq_tCase (_, _, ci', p', c', brs') ->
          ci.BasicAst.ci_ind = ci'.BasicAst.ci_ind
          && (p == p' || (inst_eq env p.Ast.puinst p'.Ast.puinst
                          && Stdlib.List.compare_lengths p.Ast.pparams p'.Ast.pparams = 0
                          && Stdlib.List.for_all2 (fun x y -> deq env cx x y) p.Ast.pparams p'.Ast.pparams
                          && (p.Ast.pinvert == p'.Ast.pinvert || unsupported "case-invert")
                          && (p.Ast.preturn == p'.Ast.preturn || unsupported "case-return-binders")))
          && deq env cx c c'
          && (brs == brs' || (Stdlib.List.compare_lengths brs brs' = 0
                              && (Stdlib.List.for_all2 (fun x y -> x.Ast.bbody == y.Ast.bbody) brs brs' || unsupported "case-branch-binders")))
        | Ast.Rocq_tFix (_, _, ds, i), Ast.Rocq_tFix (_, _, ds', i') ->
          i = i' && Stdlib.List.compare_lengths ds ds' = 0
          && Stdlib.List.for_all2 (fun d e -> d.TemplateBasicAst.rarg = e.TemplateBasicAst.rarg
                                              && d.TemplateBasicAst.dname.BasicAst.binder_relevance = e.TemplateBasicAst.dname.BasicAst.binder_relevance
                                              && deq env cx d.TemplateBasicAst.dtype e.TemplateBasicAst.dtype) ds ds'
          && (let l' : Ast.term TemplateBasicAst.context_decl list = Obj.magic (K.recursive_context (Obj.magic cx.l) (Obj.magic ds)) in
              let cx' = { l = Obj.repr l'; n = Stdlib.List.length l'; sz = i2n (Stdlib.List.length l'); ids = ids_of l' } in
              let k = i2n (Stdlib.List.length ds) in
              let op d : Ast.term = Obj.magic (K.open_binders cx.sz k (Obj.magic d.TemplateBasicAst.dbody)) in
              Stdlib.List.for_all2 (fun d e -> deq env cx' (op d) (op e)) ds ds')
        | _ -> false
      and eta env cx (t : Ast.term) (s : Ast.term) =
        match t, s with
        | Ast.Rocq_tLambda _, Ast.Rocq_tLambda _ -> false
        | Ast.Rocq_tLambda (_, _, na, a, b), _ ->
          (match s with
           | Ast.Rocq_tSort _ | Ast.Rocq_tProd _ | Ast.Rocq_tInd _ | Ast.Rocq_tNat _ -> false
           | _ -> under env cx na a b (Obj.magic (HS.eta_body (Obj.magic s))))
        | _ -> false
      and nat_ctor env cx (t : Ast.term) (s : Ast.term) =
        match t, s with
        | Ast.Rocq_tNat (_, _, i, z), Ast.Rocq_tConstruct (_, _, i', Datatypes.O, _) -> i = i' && Z.sign (Obj.magic z) = 0
        | Ast.Rocq_tNat (_, _, i, z), Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct (_, _, i', Datatypes.S Datatypes.O, _), [x]) ->
          i = i' && Z.sign (Obj.magic z) > 0 && deq env cx (Ast.cached_Rocq_tNat i (Obj.magic (Z.pred (Obj.magic z)))) x
        | _ -> false
      and struct_eta env cx (t : Ast.term) (s : Ast.term) =
        match t with
        | Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct (_, _, ind, Datatypes.O, _), args) when not (is_ctor_app s) ->
          (match TemplateConversion.template_inductive (Obj.magic env.decls) ind with
           | Some (m, o) when TemplateConversion.template_eta_record o ->
             let m : Env.mutual_inductive_body = Obj.magic m and o : Env.one_inductive_body = Obj.magic o in
             let npar = Dbg.n2i m.Env.ind_npars in
             let nf = Stdlib.List.length args - npar in
             nf > 0 && nf = Stdlib.List.length o.Env.ind_projs &&
             (let rec go i = i >= nf ||
                             (deq env cx (Stdlib.List.nth args (npar + i))
                                (Ast.cached_Rocq_tProj { Kernames.proj_ind = ind; proj_npars = m.Env.ind_npars; proj_arg = i2n i } s) && go (i + 1)) in
              go 0)
           | _ -> false)
        | _ -> false
      and add_peel env cx (t : Ast.term) (s : Ast.term) =
        match t with
        | Ast.Rocq_tApp (_, _, (Ast.Rocq_tConst (_, _, kn, []) as hd), [a; b]) when (cinfo env hd).natop ->
          (match lit_whnf env cx b with
           | Some (i, n) when Z.sign n > 0 && (match op_kind env kn i with
               | Some (OracleNatRule.Rocq_op_nat f) ->
                 let z = Z.of_int in f (z 3) (z 2) = Some (z 5) && f (z 2) (z 3) = Some (z 5) && f (z 0) (z 0) = Some (z 0)
               | _ -> false) ->
             let add_lit (z : Z.t) = Ast.cached_Rocq_tApp hd [a; Ast.cached_Rocq_tNat i (Obj.magic z)] in
             (match s with
              | Ast.Rocq_tApp (_, _, Ast.Rocq_tConstruct (_, _, i', Datatypes.S Datatypes.O, _), [y]) when i' = i ->
                deq env cx (add_lit (Z.pred n)) y
              | Ast.Rocq_tApp (_, _, (Ast.Rocq_tConst (_, _, kn', []) as hd'), [a'; b']) when hd' == hd ->
                (match lit_whnf env cx b' with
                 | Some (i', m) when i' = i && Z.sign m > 0 && Z.lt m n -> deq env cx (add_lit (Z.sub n m)) a'
                 | _ -> false)
              | _ -> false)
           | _ -> false)
        | _ -> false
      let fb reason dt = let (n, t) = try Hashtbl.find fbs reason with Not_found -> (0, 0.) in Hashtbl.replace fbs reason (n + 1, t +. dt)
      let () = at_exit (fun () -> if Dbg.ld_mode <> 0 then begin
        Printf.eprintf "LD3 key=%d reciota=%d finish=%d closedeval=%d budget=%d attempts=%d true=%d false_fallback=%d t_true=%.2f t_false=%.2f t_exn=%.2f t_whnf_outermost=%.2f t_irr=%.2f t_ctxid=%.2f\n"
          sw_key sw_reciota sw_finish sw_closed budget !n_att !n_true !n_false !t_true !t_false !t_exn !t_whnf !t_irr !t_ctx;
        Printf.eprintf "LD3C whnf_core hit=%d miss=%d | whnf hit=%d miss=%d | deq calls=%d eq_hit=%d neq_hit=%d miss=%d | unfold_steps=%d root_steps=%d beta=%d rec_iota=%d natop=%d irrelevant_true=%d\n"
          !wc_hit !wc_miss !wh_hit !wh_miss !n_deq !eq_hit !neq_hit !eq_miss !n_unf !n_core !n_beta !n_reciota !n_natop !n_irr;
        if sw_check <> 0 then Printf.eprintf "LD3CHECK kernel_agrees=%d kernel_disagrees=%d\n" !n_agree !n_mismatch;
        Hashtbl.iter (fun k (n, t) -> Printf.eprintf "LD3FB %s n=%d t_frontend=%.2f\n" k n t) fbs;
        Hashtbl.iter (fun k n -> Printf.eprintf "LD3R %s n=%d\n" k n) reasons; flush stderr end)
    end
    let ld_wrap declarations universes unfolds valid_sort valid_instance raw = fun (request, m) ->
      let module KC = TemplateLNKernelConversion.TemplateLNKernelConversion in
      match request with
      | KC.Rocq_comparison_request (KC.Rocq_compare (l, x, y)) ->
        let x : Ast.term = Obj.magic x and y : Ast.term = Obj.magic y in
        if x == y then raw (request, m) else begin
          incr L3.n_att;
          L3.steps := 0; L3.last_reason := "";
          let t0 = L3.now () in
          let env = { L3.decls = Obj.repr declarations; univ = universes; unfolds; vs = Obj.repr valid_sort; vi = Obj.repr valid_instance } in
          let res = (try
                       let cx = L3.mk_cx (Obj.repr l) in
                       if L3.deq env cx x y then `True else `False
                     with
                     | Ld_fb r -> `Exn r
                     | Stack_overflow -> `Exn "stack-overflow"
                     | Not_found -> `Exn "not-found"
                     | Invalid_argument s -> `Exn ("invalid-arg:" ^ s)
                     | Failure s -> `Exn ("failure:" ^ s)) in
          let dt = L3.now () -. t0 in
          if L3.slow > 0. && dt >= L3.slow then
            Printf.eprintf "LD3SLOW decl=%s dt=%.3f steps=%d res=%s ctx=%d\n  L=%s\n  R=%s\n%!" !Dbg.cur_decl dt !L3.steps
              (match res with `True -> "true" | `False -> "false:" ^ !L3.last_reason | `Exn r -> "exn:" ^ r)
              (Stdlib.List.length (Obj.magic l)) (Dbg.show ~md:6 x) (Dbg.show ~md:6 y);
          match res with
          | `True -> incr L3.n_true; L3.t_true := !L3.t_true +. dt;
            if L3.sw_check <> 0 then
              dbg_omap (fun (v, m') ->
                  (if (Obj.magic v : bool option) <> Some true then begin
                     incr L3.n_mismatch;
                     if !L3.n_mismatch <= 20 then
                       Printf.eprintf "LD3MISMATCH decl=%s kernel=%s ctx=%d\n  L=%s\n  R=%s\n%!" !Dbg.cur_decl
                         (match (Obj.magic v : bool option) with Some false -> "false" | None -> "none" | Some true -> "true")
                         (Stdlib.List.length (Obj.magic l)) (Dbg.show ~md:6 x) (Dbg.show ~md:6 y) end
                   else incr L3.n_agree);
                  (v, m')) (raw (request, m))
            else Rocq_o_ret (Obj.magic (Some true), m)
          | `False -> incr L3.n_false; L3.t_false := !L3.t_false +. dt;
            L3.fb ("false:" ^ (if !L3.last_reason = "" then "plain" else !L3.last_reason)) dt; raw (request, m)
          | `Exn r -> L3.t_exn := !L3.t_exn +. dt; L3.fb ("unsupported:" ^ r) dt; raw (request, m)
        end
      | _ -> raw (request, m)
