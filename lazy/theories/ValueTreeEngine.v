(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEngine.v — the fuel-free lazy and eager engines: op table, [ebody], entry points (WP-U7e)

    [LAZY_URP_NOFUEL.md] §1.2, §3 WP-U7e, §5.  This file holds only the
    computational part (what is extracted); the proofs are in
    [ValueTreeLazy.v] / [ValueTreeEager.v].

    - [otree : optree]: the driver's op table (WP-U7d open point 1), ONE
      table for both engines (an eager program is a [pprog] at δ on whose
      δ-on table is its table, so every reading through [pF] serves both):
      * tree fragments whose values hold suspensions at the program's load
        fuel, i.e. [o_lazy LTop] calls of the evaluator ([psusp_t], the
        tree reading of [VGView.vsusp] / [ValueView.vsusp]):
        [ot_inject] ([pinject_t]: [VGInject.vinject]), [ot_view]
        ([pspine_t]: [VGView.vspine], every [vsusp] of the view a deferred
        call), [ot_dinject] ([pdinject_t]: [VGDecl.vdinject]; the cache's
        fallback entry, for a handle outside the cache, is the deferred
        call [Cdc … (DQentry h)] forced at once, as [step_t]'s forced
        thunk);
      * plain functions of the [pprog]: [pfresh] ([vfresh]), [phead_val]
        ([vhead_val]), [plookup] ([vlookup]), [pfast] ([false]),
        [pdecl_of]/[ptele] ([vdecl_of]/[vtele]: they read the cache entry's
        declaration and the first component of its telescope only, so the
        fallback entry is built at a dummy suspension, which neither reads;
        they agree with the fuelled ones pointwise, [ValueDriverTreeEq.ops_agree]).
    - [ebody]: the body of every call ([ops_ebody] of U7c with U7b's
      evaluator and U7d's driver on [otree]).
    - [value_compare_pw delta oracle]: the entry, [ValueDriverBlock.value_compare]'s
      text with the structural syntactic test ([template_syntax_equal_s]) and
      the two runs [computational_pfix_fast ebody ev_sel ev_fast] (with the
      direct-style evaluator, §2b; the load, then the comparison):
      no fuel; [value_compare_p_lazy] ([delta = false]) and
      [value_compare_p_eager] ([delta = true]) at [kernel_oracle]: U3's
      [partial_comparator]s. *)
From Stdlib Require Import List PArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require Thunk IL ILRed ILMachine ILLazyMachine ILLazyTree GIdx.
From MetaRocq.Lazy Require LazyIndex LazyFront LazyReadback ValueDepth ValueDeclCache ValueSpec VGView VGInject VGDecl
  TemplateSyntacticShortcut ValueDirectModel.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree.
From MetaRocq.Lazy Require ValueTreeEval.
From MetaRocq.Lazy Require Import PartialDirect ValueDriverDirect.
From Stdlib Require Import Program.
From Partial Require Import Util Partial.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. The op table *)

Section Ops.
Import ILLazyMachine ValueSpec.
Variable P : pprog.
Local Abbreviation P0 := (pp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ngi := (LazyFront.lp_ngi P0).
Local Abbreviation nctx := #|pp_ctx P|.

(** [VGView.vsusp P c env]: a suspension of a code in an environment at
    the program's flags and load fuel: a deferred [LTop] call. *)
Definition psusp_t (c : IL.il) (env : list tvalue) : tree tvalue :=
  o_lazy LTop (Cev (pF P) (pmr P) (Eeval (pp_G P) c env [])) (fun th =>
    o_ret (Tthunk (None, c, env) (Thunk.Thunk.delay (fun _ => force_val (Thunk.Thunk.force th))))).

Definition pclos_t (k : nat) (c : IL.il) (env : list tvalue) : tree tvalue :=
  match k with 0 => psusp_t c env | _ => o_ret (Tclos (VGView.lams k (IL.Iforce c)) env) end.

Definition patom_view_t (g : GIdx.gidx) (args : list tvalue) (acc : list (vframe tvalue)) : tree vview :=
  if GIdx.gidx_leb ngi g then o_ret (HLevel (nctx + GIdx.gidx_diff g ngi), VGView.cons_app args acc)
  else match LazyFront.tb_atom_of T g with
       | LazyFront.AHyp j => o_ret (HLevel (nctx - 1 - j), VGView.cons_app args acc)
       | LazyFront.ASort s => o_ret (HSort s, VGView.cons_app args acc)
       | LazyFront.AConst c u => o_ret (HConst c u, VGView.cons_app args acc)
       | LazyFront.AInd i u => o_ret (HInd i u, VGView.cons_app args acc)
       end.

Definition pfix_vals_t (mfix : list (aname * IL.il * nat * IL.il)) (rho : list tvalue)
  : tree (list (aname * tvalue * nat * tvalue)) :=
  map_t (fun '(na, ty, ra, b) =>
    orec_bind (psusp_t ty rho) (fun vty => orec_bind (pclos_t #|mfix| b rho) (fun vb => o_ret (na, vty, ra, vb)))) mfix.

Definition pcase_info_of (ci : IL.cinfo) : case_info :=
  {| ci_ind := fst (LazyFront.tb_ind_of T (IL.ci_ind_i ci)); ci_npar := IL.ci_npar_i ci; ci_relevance := IL.ci_rel_i ci |}.

Definition pcase_pred_t (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : tree tvalue :=
  match #|IL.ci_pnames ci| with
  | 0 => psusp_t pr rho
  | S k => o_ret (Tclos (IL.Ilam VGView.vanon (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) (VGView.lams k pr)) rho)
  end.

Definition pcase_frame_t (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : tree (vframe tvalue) :=
  let '(u, o) := LazyFront.tb_inst_of T (IL.ci_inst_i ci) in
  orec_bind (map_t (fun p => psusp_t p rho) pars) (fun vals =>
  let '(pv, pinv) := VGView.split_pars o vals in
  orec_bind (pcase_pred_t ci pars pr brs rho) (fun pred =>
  orec_bind (map_t (fun br => orec_bind (pclos_t #|fst br| (snd br) rho) (fun vb => o_ret (map fst (fst br), vb))) brs)
    (fun bv => o_ret (FCase (pcase_info_of ci) u pv pinv (IL.ci_pnames ci) pred bv)))).

Definition pcase_head_t (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il) (sc : tvalue)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : tree (vhead tvalue) :=
  orec_bind (pcase_frame_t ci pars pr brs rho) (fun Fr =>
    o_ret (match Fr with FCase ci' u pv pinv pn pred bv => HCase ci' u pv pinv pn pred sc bv | _ => VGView.vdummy end)).

Definition pfrozen (ci : IL.cinfo) : bool := snd (LazyFront.tb_ind_of T (IL.ci_ind_i ci)).

(** [VGView.pap_dom]: the domain over the extended environment (GF-4). *)
Definition ppap_dom_t (v : tvalue) : tree tvalue :=
  match v with
  | Tpap (Tclos t rho) args false =>
      match LazyReadback.drop_lams #|args| t with
      | IL.Ilam _ A _ => psusp_t A (List.rev args ++ rho)
      | _ => o_ret Tbot
      end
  | Tpap (Tfix mfix rho i) args true =>
      match nth_error mfix i with
      | Some d =>
          match LazyReadback.drop_lams #|args| (IL.fd_body d) with
          | IL.Ilam _ A _ => psusp_t A (List.rev args ++ ILLazyMachine.tfix_env_from mfix rho #|mfix|)
          | _ => o_ret Tbot
          end
      | None => o_ret Tbot
      end
  | _ => o_ret Tbot
  end.

(** [VGView.vspine], its suspensions deferred calls. *)
Fixpoint pspine_t (v : tvalue) (acc : list (vframe tvalue)) {struct v} : tree vview :=
  match v with
  | Taccu a args =>
      match a with
      | TAid g => patom_view_t g args acc
      | TActor r => let '(i, k, u) := LazyFront.tb_ctor_of T r in o_ret (HConstruct i k u, VGView.cons_app args acc)
      | TAclos w => pspine_t w (VGView.cons_app args acc)
      | TAapp w => pspine_t w (VGView.cons_app args acc)
      | TAlet _ _ _ _ _ => o_ret (VGView.vdummy, acc)
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) pre true =>
              if ILRed.fix_rel_ok mfix i then pspine_t r (FFix (Tpap (Tfix mfix rho i) pre false) :: VGView.cons_app args acc)
              else orec_bind (pfix_vals_t mfix rho) (fun fv => o_ret (HFix fv i, VGView.cons_app (pre ++ r :: args) acc))
          | _ => pspine_t r (FFix fp :: VGView.cons_app args acc)
          end
      | TAproj p w => pspine_t w (FProj (LazyFront.tb_proj_of T p) :: VGView.cons_app args acc)
      | TAswitch ci pars pr w brs rho =>
          if pfrozen ci then orec_bind (pcase_head_t ci pars pr w brs rho) (fun h => o_ret (h, VGView.cons_app args acc))
          else orec_bind (pcase_frame_t ci pars pr brs rho) (fun Fr => pspine_t w (Fr :: VGView.cons_app args acc))
      end
  | Tblock r np bt prho fs =>
      let '(i, k, u) := LazyFront.tb_ctor_of T r in
      orec_bind (map_t (fun p => psusp_t p prho) (tblock_pars np bt)) (fun ps =>
        o_ret (HConstruct i k u, VGView.cons_app (ps ++ fs) acc))
  | Tclos t rho =>
      match t with
      | IL.Ilam na A b => orec_bind (psusp_t A rho) (fun vA => o_ret (HLambda na vA v, acc))
      | _ => o_ret (VGView.vdummy, acc)
      end
  | Tpap f args skip =>
      match f, skip with
      | Tclos t rho, false =>
          match LazyReadback.drop_lams #|args| t with
          | IL.Ilam na _ _ => orec_bind (ppap_dom_t v) (fun dv => o_ret (HLambda na dv v, acc))
          | _ => o_ret (VGView.vdummy, acc)
          end
      | Tfix mfix rho i, true =>
          match nth_error mfix i with
          | Some d =>
              match LazyReadback.drop_lams #|args| (IL.fd_body d) with
              | IL.Ilam na _ _ => orec_bind (ppap_dom_t v) (fun dv => o_ret (HLambda na dv v, acc))
              | _ => o_ret (VGView.vdummy, acc)
              end
          | None => o_ret (VGView.vdummy, acc)
          end
      | Tfix mfix rho i, false => orec_bind (pfix_vals_t mfix rho) (fun fv => o_ret (HFix fv i, VGView.cons_app args acc))
      | _, _ => o_ret (VGView.vdummy, acc)
      end
  | Tfix mfix rho i => orec_bind (pfix_vals_t mfix rho) (fun fv => o_ret (HFix fv i, acc))
  | Tprod na vA vB => o_ret (HProd na vA vB, acc)
  | Tthunk _ _ | Tbot => o_ret (VGView.vdummy, acc)
  end.

Definition pview_t (v : tvalue) : tree vview := pspine_t v [].

(** [VGInject.vinject]. *)
Definition pinject_t (d : nat) (env : list tvalue) (t : Ast.term) : tree (option tvalue) :=
  let c := LazyFront.trans_at (pp_decls P) (ValueDepth.tb_at T ngi (d - nctx))
             (LazyFront.front_level (pp_decls P)) LazyFront.strict_policy #|env| t in
  if forallb (VGInject.memb_at P0 (d - nctx))
       (LazyFront.leaves_at (LazyFront.front_level (pp_decls P)) (pp_decls P) #|env| t)
     && IL.iclosed #|env| c && IL.ifix_ok c
  then orec_bind (psusp_t c env) (fun v => o_ret (Some v)) else o_ret None.

(** The plain readings. *)
Definition pfresh (d : nat) : tvalue := Taccu (TAid (GIdx.gidx_add_nat ngi (d - nctx))) [].

Fixpoint phead_val (v : tvalue) : tvalue :=
  match v with
  | Taccu a args =>
      match a with
      | TAid g => Taccu (TAid g) []
      | TActor r => Taccu (TActor r) []
      | TAclos w => phead_val w
      | TAapp w => phead_val w
      | TAlet _ _ _ _ _ => v
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) _ true => if ILRed.fix_rel_ok mfix i then phead_val r else Tfix mfix rho i
          | _ => phead_val r
          end
      | TAproj _ w => phead_val w
      | TAswitch ci pars pr w brs rho =>
          if pfrozen ci then Taccu (TAswitch ci pars pr w brs rho) [] else phead_val w
      end
  | Tpap (Tfix mfix rho i) _ false => Tfix mfix rho i
  | _ => v
  end.

Definition plookup (c : kername) : option Ast.Env.global_decl :=
  ValueDeclCache.dc_lookup (pp_dc P) (pp_decls P) c.

Definition pfast (v w : tvalue) : bool := false.

(** [VGDecl.vhandle]. *)
Fixpoint phandle (v : tvalue) : option ValueDeclCache.hdl :=
  match v with
  | Taccu a _ =>
      match a with
      | TAid g =>
          if GIdx.gidx_leb ngi g then None
          else match LazyFront.tb_atom_of T g with
               | LazyFront.AConst _ _ | LazyFront.AInd _ _ => Some (ValueDeclCache.HdAtom g)
               | _ => None
               end
      | TActor r => Some (ValueDeclCache.HdCtor r)
      | TAclos w => phandle w
      | TAapp w => phandle w
      | TAlet _ _ _ _ _ => None
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) pre true => if ILRed.fix_rel_ok mfix i then phandle r else None
          | _ => phandle r
          end
      | TAproj _ w => phandle w
      | TAswitch ci _ _ w _ _ => if pfrozen ci then None else phandle w
      end
  | Tblock r _ _ _ _ => Some (ValueDeclCache.HdCtor r)
  | _ => None
  end.

(** The cache entry with a fallback at a dummy suspension (read for the
    declaration and the telescope's context only). *)
Definition pentry_pure (h : ValueDeclCache.hdl) : ValueDeclCache.dentry :=
  ValueDeclCache.dc_entry (pp_dc P) (ValueDeclCache.mk_entry (pp_decls P) P0 (fun _ => Tbot)) h.

Definition pdecl_of (w : tvalue) : option (positive * Ast.Env.global_decl) :=
  match phandle w with
  | Some h => option_map (fun D => (VGDecl.hnum h, D)) (ValueDeclCache.de_decl (pentry_pure h))
  | None => None
  end.

Definition ptele (r : dref tvalue) : option Ast.Env.context :=
  match r with
  | DCtor w => match phandle w with
               | Some (ValueDeclCache.HdCtor _ as h) => option_map fst (ValueDeclCache.de_tel (pentry_pure h)) | _ => None end
  | DInd w => match phandle w with
              | Some (ValueDeclCache.HdAtom _ as h) => option_map fst (ValueDeclCache.de_tel (pentry_pure h)) | _ => None end
  | DRec w => match phandle w with
              | Some (ValueDeclCache.HdAtom _ as h) => option_map fst (ValueDeclCache.de_rec (pentry_pure h)) | _ => None end
  | DConstTy _ | DProjTy _ _ => None
  end.

(** [VGDecl.dentry_of]: the cached entry, or the fallback entry built by a
    deferred [Cdc] call forced at once (a handle outside the cache). *)
Definition pentry_t (h : ValueDeclCache.hdl) : tree ValueDeclCache.dentry :=
  let fallback := o_lazy LTop (Cdc (pp_decls P) P0 (pF P) (pmr P) (pp_G P) (DQentry h))
                    (fun th => o_ret (Thunk.Thunk.force th)) in
  match h with
  | ValueDeclCache.HdCtor r =>
      match LazyIndex.arr_get (ValueDeclCache.dc_ctors (pp_dc P)) r with
      | Some th => o_ret (Thunk.Thunk.force th) | None => fallback end
  | ValueDeclCache.HdAtom g =>
      match LazyIndex.arr_get (ValueDeclCache.dc_atoms (pp_dc P)) g with
      | Some th => o_ret (Thunk.Thunk.force th) | None => fallback end
  end.

(** [VGDecl.vdcode]. *)
Definition pdcode_t (r : dref tvalue) (j : nat) : tree (option ValueDeclCache.dcode) :=
  match r with
  | DCtor w => match phandle w with
               | Some (ValueDeclCache.HdCtor _ as h) =>
                   orec_bind (pentry_t h) (fun e => o_ret (VGDecl.dcodes_at (ValueDeclCache.de_tel e) j))
               | _ => o_ret None end
  | DInd w => match phandle w with
              | Some (ValueDeclCache.HdAtom _ as h) =>
                  orec_bind (pentry_t h) (fun e => o_ret (VGDecl.dcodes_at (ValueDeclCache.de_tel e) j))
              | _ => o_ret None end
  | DRec w => match phandle w with
              | Some (ValueDeclCache.HdAtom _ as h) =>
                  orec_bind (pentry_t h) (fun e => o_ret (VGDecl.dcodes_at (ValueDeclCache.de_rec e) j))
              | _ => o_ret None end
  | DConstTy w =>
      match phandle w, j with
      | Some (ValueDeclCache.HdAtom _ as h), 0 => orec_bind (pentry_t h) (fun e => o_ret (ValueDeclCache.de_ty e))
      | _, _ => o_ret None end
  | DProjTy w p =>
      match phandle w, j with
      | Some (ValueDeclCache.HdAtom _ as h), 0 =>
          orec_bind (pentry_t h) (fun e => o_ret (nth_error (ValueDeclCache.de_projs e) p))
      | _, _ => o_ret None end
  end.

(** [VGDecl.dc_use]. *)
Definition pdc_use_t (dc : ValueDeclCache.dcode) (d : nat) (env : list tvalue) : tree (option tvalue) :=
  let '(t, oc) := dc in
  match oc with
  | Some (k, c, os) =>
      if Nat.eqb #|env| k then
        match env, os with [], Some s => o_ret (Some s) | _, _ => orec_bind (psusp_t c env) (fun v => o_ret (Some v)) end
      else pinject_t d env t
  | None => pinject_t d env t
  end.

(** [VGDecl.vdinject]. *)
Definition pdinject_t (r : dref tvalue) (j d : nat) (env : list tvalue) : tree (option tvalue) :=
  orec_bind (pdcode_t r j) (fun o => match o with Some dc => pdc_use_t dc d env | None => o_ret None end).

End Ops.

Definition otree : optree :=
  {| ot_inject := pinject_t; ot_dinject := pdinject_t; ot_view := pview_t;
     ot_fresh := pfresh; ot_head := phead_val; ot_lookup := plookup;
     ot_decl_of := pdecl_of; ot_tele := ptele; ot_fast := fun _ => pfast |}.

(** ** 2. The body of every call *)

Definition ebody (c : ecall) : tree (eresult c) :=
  ops_ebody ILLazyTree.ev_body (fun c' =>
    match c' return tree (eresult c') with
    | Ckev F mr gr hd e => ILLazyTree.kev_body F mr gr hd e
    | Cdr U oracle m P d => drbody otree U oracle m P d
    | c'' => o_ret (ebot c'')
    end) c.

(** ** 2b. The direct-style evaluator (WP-U8perf)

    Every evaluator call [Cev F mr c] is answered by
    [ValueTreeEval.ev_d] (the Bove–Capretta block, structural on the
    accessibility given by the call's domain proof, result with its
    graph) instead of interpreting [ev_body]: the entry runs
    [computational_pfix_fast ebody ev_sel ev_fast], with the same
    domain and graph as [computational_pfix ebody]. *)
Definition ebody_ev_agrees : ILLazyTree.ev_agrees ebody := fun F mr c => eq_refl.
Definition ebody_kev_agrees : ILLazyTree.kev_agrees ebody := fun F mr gr hd c => eq_refl.

Definition ebody_dr_agrees U oracle m P c : ebody (Cdr U oracle m P c) = drbody otree U oracle m P c :=
  eq_refl.

(** ** 2c. The direct-style driver and ops (WP-U8drv)

    [ValueDriverDirect]: the driver calls [Cdr] are answered by [dr_d]
    (structural on the accessibility given by the call's domain, result
    with its graph), the op calls [Cwhnf]/[Capply] by its
    direct-style ops, the evaluator calls by [ValueTreeEval]; every other
    call is interpreted ([fast_image]).  The view of the table, [pview_t],
    in direct style for the common heads ([pview_d], the others run
    through [run_t]). *)
Definition ops_dd : forall y, domain ebody y -> {v : eresult y | graph ebody y v} :=
  ValueDriverDirect.ops_d ebody ebody_kev_agrees (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl).

Section ViewD.
Import ILLazyMachine ValueSpec ValueDriverDirect.
Import ValueTreeEval (Insp, inspect).
Local Unset Program Cases.
Local Obligation Tactic := frag_pre; cbn [ot_view otree pview_t pspine_t]; frag_post.

Program Definition pview_d (P : pprog) (w : tvalue) (hd : forall y, tlt ebody y (ot_view otree P w) -> domain ebody y)
    : {hw : vview | orec_returns ebody (ot_view otree P w) hw} :=
  match inspect w with
  | Insp (Tblock r np bt prho fs) Hw =>
      match inspect (LazyFront.tb_ctor_of (LazyFront.lp_tb (pp_P P)) r) with
      | Insp (i, k, u) Hc =>
        match rt (run_t ebody (map_t (fun p => psusp_t P p prho) (tblock_pars np bt)) (fun y h => ops_dd y (hd y _))) with
        | Ret ps Hp => (HConstruct i k u, VGView.cons_app (ps ++ fs) [])
        end
      end
  | Insp (Taccu (TActor r) args) Hw =>
      match inspect (LazyFront.tb_ctor_of (LazyFront.lp_tb (pp_P P)) r) with
      | Insp (i, k, u) Hc => (HConstruct i k u, VGView.cons_app args [])
      end
  | Insp (Taccu (TAid g) args) Hw =>
      run_t ebody (patom_view_t P g args []) (fun y h => ops_dd y (hd y _))
  | Insp (Tprod na vA vB) Hw => (HProd na vA vB, [])
  | Insp _ Hw => run_t ebody (ot_view otree P w) (fun y h => ops_dd y (hd y h))
  end.
End ViewD.

Section DinjD.
Import ILLazyMachine ValueSpec ValueDriverDirect.
Import ValueTreeEval (Insp, inspect).
Local Unset Program Cases.
Local Obligation Tactic := frag_pre; unfold psusp_t; frag_post.

Program Definition psusp_d (P : pprog) (c : IL.il) (env : list tvalue)
    (hd : forall y, tlt ebody y (psusp_t P c env) -> domain ebody y)
    : {v : tvalue | orec_returns ebody (psusp_t P c env) v} :=
  Tthunk (None, c, env) (Thunk.Thunk.delay (fun _ => force_val (Thunk.Thunk.force
    (Thunk.Thunk.delay (fun _ => proj1_sig (ops_dd (Cev (pF P) (pmr P) (Eeval (pp_G P) c env [])) (hd _ _))))))).

Local Obligation Tactic := frag_pre; unfold pentry_t; frag_post.

Program Definition pentry_d (P : pprog) (h : ValueDeclCache.hdl)
    (hd : forall y, tlt ebody y (pentry_t P h) -> domain ebody y)
    : {e : ValueDeclCache.dentry | orec_returns ebody (pentry_t P h) e} :=
  match inspect h with
  | Insp (ValueDeclCache.HdCtor r) Hh =>
    match inspect (LazyIndex.arr_get (ValueDeclCache.dc_ctors (pp_dc P)) r) with
    | Insp (Some th) Ha => Thunk.Thunk.force th
    | Insp None Ha => run_t ebody (pentry_t P h) (fun y h' => ops_dd y (hd y h'))
    end
  | Insp (ValueDeclCache.HdAtom g) Hh =>
    match inspect (LazyIndex.arr_get (ValueDeclCache.dc_atoms (pp_dc P)) g) with
    | Insp (Some th) Ha => Thunk.Thunk.force th
    | Insp None Ha => run_t ebody (pentry_t P h) (fun y h' => ops_dd y (hd y h'))
    end
  end.

Local Obligation Tactic := frag_pre; unfold pdcode_t; frag_post.

Program Definition pdcode_d (P : pprog) (r : dref tvalue) (j : nat)
    (hd : forall y, tlt ebody y (pdcode_t P r j) -> domain ebody y)
    : {o : option ValueDeclCache.dcode | orec_returns ebody (pdcode_t P r j) o} :=
  match inspect r with
  | Insp (DCtor w) Hr =>
    match inspect (phandle P w) with
    | Insp (Some (ValueDeclCache.HdCtor r0)) Hp =>
      match rt (pentry_d P (ValueDeclCache.HdCtor r0) (fun y h => _)) with
      | Ret e He => VGDecl.dcodes_at (ValueDeclCache.de_tel e) j
      end
    | Insp _ Hp => None
    end
  | Insp (DInd w) Hr =>
    match inspect (phandle P w) with
    | Insp (Some (ValueDeclCache.HdAtom g)) Hp =>
      match rt (pentry_d P (ValueDeclCache.HdAtom g) (fun y h => _)) with
      | Ret e He => VGDecl.dcodes_at (ValueDeclCache.de_tel e) j
      end
    | Insp _ Hp => None
    end
  | Insp (DRec w) Hr =>
    match inspect (phandle P w) with
    | Insp (Some (ValueDeclCache.HdAtom g)) Hp =>
      match rt (pentry_d P (ValueDeclCache.HdAtom g) (fun y h => _)) with
      | Ret e He => VGDecl.dcodes_at (ValueDeclCache.de_rec e) j
      end
    | Insp _ Hp => None
    end
  | Insp _ Hr => run_t ebody (pdcode_t P r j) (fun y h => ops_dd y (hd y h))
  end.

Local Obligation Tactic := frag_pre; unfold pdc_use_t; frag_post.

Program Definition pdc_use_d (P : pprog) (dc : ValueDeclCache.dcode) (k0 : nat) (env : list tvalue)
    (hd : forall y, tlt ebody y (pdc_use_t P dc k0 env) -> domain ebody y)
    : {o : option tvalue | orec_returns ebody (pdc_use_t P dc k0 env) o} :=
  match inspect dc with
  | Insp (t, Some (k, c, os)) Hdc =>
    match inspect (Nat.eqb #|env| k) with
    | Insp true Hk =>
      match inspect env, inspect os with
      | Insp [] He, Insp (Some s) Ho => Some s
      | Insp _ He, Insp _ Ho =>
        match rt (psusp_d P c env (fun y h => _)) with
        | Ret v Hv => Some v
        end
      end
    | Insp false Hk => run_t ebody (pdc_use_t P dc k0 env) (fun y h => ops_dd y (hd y h))
    end
  | Insp (t, None) Hdc => run_t ebody (pdc_use_t P dc k0 env) (fun y h => ops_dd y (hd y h))
  end.

Local Obligation Tactic := frag_pre; cbv beta iota delta [ot_dinject otree pdinject_t]; frag_post.

Program Definition pdinject_d (P : pprog) (r : dref tvalue) (j k0 : nat) (env : list tvalue)
    (hd : forall y, tlt ebody y (ot_dinject otree P r j k0 env) -> domain ebody y)
    : {o : option tvalue | orec_returns ebody (ot_dinject otree P r j k0 env) o} :=
  match rt (pdcode_d P r j (fun y h => _)) with
  | Ret o Ho =>
    match inspect o with
    | Insp (Some dc) Hc =>
      match rt (pdc_use_d P dc k0 env (fun y h => _)) with
      | Ret v Hv => v
      end
    | Insp None Hc => None
    end
  end.
End DinjD.

Definition ev_sel (x : ecall) : bool :=
  match x with Cdr _ _ _ _ _ => true | _ => ValueDriverDirect.ops_sel x end.

Definition ev_fast (x : ecall) : ev_sel x = true -> domain ebody x -> oimage ebody (ebody x) :=
  match x as x0 return ev_sel x0 = true -> domain ebody x0 -> oimage ebody (ebody x0) with
  | Cdr U oracle m P c => fun _ h =>
      ValueDriverDirect.dr_d ebody ebody_kev_agrees (fun _ _ => eq_refl) otree ebody_dr_agrees
        (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
        pview_d
        pdinject_d
        U oracle m P c (partial_lt_acc ebody _ h) h
  | x0 => fun e h =>
      ValueDriverDirect.ops_fast ebody ebody_kev_agrees (fun _ _ => eq_refl) (fun _ _ => eq_refl)
        (fun _ _ _ => eq_refl) x0 e h
  end.

(** ** 3. The entry points: no fuel *)

Definition value_compare_pw (delta : bool) (oracle : kername + nat -> kername + nat -> bool)
  (decls : Ast.Env.global_declarations) (U : TemplateConversion.template_universe_comparison)
  (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term) : partial (option bool) :=
  if TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s t u then p_ret (Some true) else
  if Sort.is_sprop s then p_ret (Some true) else
  p_bind (computational_pfix_fast ebody ev_sel ev_fast (Cload delta decls Γ (value_goals Γ A t u))) (fun r =>
    match r with
    | Some (P, vA :: vt :: vu :: hyps) =>
        computational_pfix_fast ebody ev_sel ev_fast (Cdr U oracle true P (Dcompare hyps vA s vt vu))
    | _ => p_ret None
    end).

Definition value_compare_p_lazy : ValueDirectModel.partial_comparator :=
  value_compare_pw false ValueDirectModel.kernel_oracle.

Definition value_compare_p_eager : ValueDirectModel.partial_comparator :=
  value_compare_pw true ValueDirectModel.kernel_oracle.
