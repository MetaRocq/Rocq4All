(* Distributed under the terms of the MIT license. *)
(** * VGTree.v — the fuel-free op and front bodies (WP-U7c, [LAZY_URP_NOFUEL.md] §1.2–1.3)

    The bodies of the op and front calls of [ValueCall.ecall], as [lorec]
    trees, ONE text for both engines (they dispatch on [pp_delta]: [pF]
    is [vF], the eager program is the δ-on program whose δ-on table is its
    table; [unfold1_body] answers [Some None] at δ on, as
    [ValueWhnf.vunfold1c]).  Each body is a function of its call's
    arguments, and, where the op runs the evaluator at its own depth, of
    the evaluator's bodies [evb : evbody_t] (U7b), inlined:
    - [load_body delta decls Γ ts]   ([Cload]; [VGInstance.vload delta] / [ValueInstance.vload])
    - [dc_body decls P0 F mr G q]    ([Cdc], NEW constructor: the declaration cache's
                                       deferred entries and fields, [ValueDeclCache.mk_entry])
    - [whnf_body P v]                           ([Cwhnf]; [vwhnfc])
    - [apply_body evb P v vs], [plug_body evb P K h]  ([Capply], [Cplug]; [vapply], [vplug])
    - [unfold1_body evb P v], [ul_body evb P v] ([Cunfold1], [Cul]; [vunfold1], [vul])
    and [ops_ebody evb rest] dispatches them (U7e's [ebody]).

    Suspensions at the program's fuel ([vsthunk], [vsusp0],
    [tlink_slot]) are [LTop] deferred calls of [Eeval] ([susp_t],
    [link_slot_t]).  The cache's entries and fields are
    [LTop] deferred [Cdc] calls (one suspension per entry and per field,
    as WP-KP review 3.4).

    ** Equalities with the fuelled ops (section [Eq]; [f] any body with
    these bodies, [Hev_eval]/[Hev_apply] U7b's evaluator equalities at
    every [top])
    - LITERAL at every depth [n] (with [vp_fuel P = N] where suspensions
      are forced): [whnf_fuel_lazy]
      ([vwhnfc n]), [apply_fuel_lazy]
      ([vapply n]), [plug_fuel_lazy] ([vplug n]); eager: [ValueTree].
      The [ebot] clauses of [Cwhnf], [Capply], [Cplug],
      [Cunfold1] were changed for this ([ValueCall]: [vwhnfc 0] is
      the forcing; C0 deleted the cofixpoint loop [Cloop]).
    - At the load fuel [N >= 3] ([f_fuel N N]), for a DEFINED answer of the
      tree: [load_some_lazy] ([VGInstance.vload delta N], through
      [strip_lazy]); [3]: the [LTop] nesting entry/field/[susp] (U7a
      deviation 2).  E1: the front end's sweep is a structural walk inside
      the load's body (no call, no step bound), the same in [vload].

    ** Shift list (where a literal equality cannot hold)
    1. [vwhnfc n] is the forcing (C0: no cofixpoint loop): NOT a shift,
       [f_fuel N n (Cwhnf _ v) = vwhnfc n] literally.
    2. [VGUnfold1.vul k n] keeps its inner fuel [n] fixed while it peels
       [k]; the tree's iterations are calls, each one level deeper.  The
       tree's fuelled reading is the DIAGONAL [vul_d k] ([vunf (S k)],
       [vwhnfc k], [vul_d k]; [ul_fuel_lazy]) and [vunfold1_d n]
       ([unfold1_fuel_lazy]); one-sided transfer [vunfold1_d_transfer] /
       [unfold1_transfer_lazy]: a defined answer at depth [n] is
       [VGUnfold1.vunfold1 n]'s up to the readback ([unfold1_rel], the
       relation of [VGUnfold1.unfold1c_mono]), from [vul_mono]'s proof
       ([ValueUnfold.unf_mono_tle], [vwhnfc_tle], [unf_none_spine]).
       Lazy only; the eager [unfold1] is literal.
    3. [ValueDriverBlock.vframes]' [L.plug m] at a stored fuel [m]: not
       an op shift; [Cplug] is literal at the depth it is called at
       ([plug_fuel_lazy]); the driver (U7d) relates its depth to [m]
       ([VGSteps.vplug_mono_le]).
    4. [load]: the link runs at one fuel in [vload N]; the tree runs it at
       [LTop]: equal at [f_fuel N N] on a defined answer ([load_some_lazy];
       not at [f_fuel N n] for [n <> N]). *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require IL ILRed ILMachine ILLazyMachine ILDecode ILLazyMono ILLazySound ILLazyInv GIdx.
From IL2 Require Thunk.
From MetaRocq.Lazy Require LazyIndex ValueDepth LazyFront LazyFrontTotal LazyFrontOk LazyEngine LazyReadback LazyReadbackFacts ValueDeclCache ValueSpec ValueOrigin
  ValueWhnf ValueUnfold VGInstance VGOps VGSteps VGWhnf VGUnfold1.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel ValueCall.
Import ListNotations.

Set Default Goal Selector "!".

Abbreviation tree C := (lorec ecall eresult C).
Abbreviation tvalue := ILLazyMachine.tvalue.

(** The evaluator's bodies (U7b), a parameter of the op bodies that run
    the evaluator at their own depth ([Capply], [Cplug], [unf]). *)
Definition evbody_t : Type := forall (F : ILRed.flags) (mr : ILMachine.mreadings) (c : evcall), tree (evresult c).

(** ** 1. Tree combinators and their interpretation *)

Lemma interp_bind {C D} (top r : forall c, eresult c) (t : tree C) (d : C -> tree D) :
  interp top r (orec_bind t d) = interp top r (d (interp top r t)).
Proof. induction t as [v|x k IH|m x k IH|x e]; cbn; [reflexivity|apply IH|apply IH|reflexivity]. Qed.

Fixpoint map_t {X Y} (h : X -> tree Y) (l : list X) : tree (list Y) :=
  match l with
  | [] => o_ret []
  | x :: l => orec_bind (h x) (fun y => orec_bind (map_t h l) (fun ys => o_ret (y :: ys)))
  end.

Lemma interp_map {X Y} top r (h : X -> tree Y) l :
  interp top r (map_t h l) = map (fun x => interp top r (h x)) l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map_t map].
  rewrite interp_bind, interp_bind, IH. reflexivity.
Qed.

(** The suspension of a closed code at [LTop] (the program's load fuel):
    [VGInstance.vsusp0] / [ValueInstance.vsusp0], [tlink_slot]'s thunk,
    [vsthunk]. *)
Definition susp_t (F : ILRed.flags) (mr : ILMachine.mreadings) (G : ILLazyMachine.gtab) (c : IL.il) : tree tvalue :=
  o_lazy LTop (Cev F mr (Eeval G c [] [])) (fun th =>
    o_ret (ILLazyMachine.Tthunk (None, c, [])
             (Thunk.Thunk.delay (fun _ => ILLazyMachine.force_val (Thunk.Thunk.force th))))).

(** ** 2. (E1: no search call; the front end's sweep runs inside the load, §5) *)

(** ** 3. [vwhnfc] ([Cwhnf]) *)

(** [vwhnfc n] = force (C0: the cofixpoint loop after it is deleted). *)
Definition whnf_body (P : pprog) (v : tvalue) : tree (option tvalue) :=
  let w := ILLazyMachine.force_val v in
  o_ret (if ILLazyMachine.is_bot w then None else Some w).

(** ** 4. [vapply], [vplug] ([Capply], [Cplug]): the evaluator inlined *)

Definition apply_body (evb : evbody_t) (P : pprog) (v : tvalue) (vs : list tvalue) : tree (option tvalue) :=
  orec_bind (evb (pF P) (pmr P) (Eapply (pp_G P) v vs)) (fun w => o_ret (pdef w)).

Definition plug_frame_t (evb : evbody_t) (P : pprog) (Fr : ValueSpec.vframe tvalue) (h : tvalue) : tree tvalue :=
  let G := pp_G P in let ev := evb (pF P) (pmr P) in
  match Fr with
  | ValueSpec.FApp args => ev (Eapply G h args)
  | ValueSpec.FProj p =>
      orec_bind (ev (Eeval G (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (pp_P P)) p) (IL.Irel 0)) [h] []))
        (fun w => o_ret (ILLazyMachine.force_val w))
  | ValueSpec.FFix fp => ev (Eapply G fp [h])
  | ValueSpec.FCase _ _ _ _ _ pred _ =>
      match VGSteps.case_code pred with
      | Some (ci, pars, pr, brs, rho) =>
          match LazyReadback.trbws rho with
          | Some es =>
              orec_bind (ev (Eeval G (ILDecode.dsubst es 0 (IL.Icase ci pars pr (IL.Irel #|rho|) brs)) [h] []))
                (fun w => o_ret (ILLazyMachine.force_val w))
          | None => o_ret ILLazyMachine.Tbot
          end
      | None => o_ret ILLazyMachine.Tbot
      end
  end.

Fixpoint plug_body (evb : evbody_t) (P : pprog) (K : list (ValueSpec.vframe tvalue)) (h : tvalue)
  : tree (option tvalue) :=
  match K with
  | [] => o_ret (Some h)
  | Fr :: K => orec_bind (plug_frame_t evb P Fr h) (fun w =>
                 if ILLazyMachine.is_bot w then o_ret None else plug_body evb P K w)
  end.

Lemma pplug_ext ev ev' P K h : (forall c, ev c = ev' c) -> pplug ev P K h = pplug ev' P K h.
Proof.
  intros E. induction K as [|Fr K IH] in h |- *; [reflexivity|]. cbn [pplug].
  assert (Ef : pplug_frame ev P Fr h = pplug_frame ev' P Fr h).
  { destruct Fr; cbn [pplug_frame]; rewrite ?E; try reflexivity.
    destruct (VGSteps.case_code _) as [[[[[? ?] ?] ?] ?]|]; [|reflexivity].
    destruct (LazyReadback.trbws _); [|reflexivity]. rewrite E. reflexivity. }
  rewrite Ef. destruct (ILLazyMachine.is_bot _); [reflexivity|apply IH].
Qed.

Lemma interp_plug evb top r P K h :
  interp top r (plug_body evb P K h) = pplug (fun c => interp top r (evb (pF P) (pmr P) c)) P K h.
Proof.
  induction K as [|Fr K IH] in h |- *; [reflexivity|]. cbn [plug_body pplug]. rewrite interp_bind.
  assert (Ef : interp top r (plug_frame_t evb P Fr h) = pplug_frame (fun c => interp top r (evb (pF P) (pmr P) c)) P Fr h).
  { destruct Fr; cbn [plug_frame_t pplug_frame]; rewrite ?interp_bind; try reflexivity.
    destruct (VGSteps.case_code _) as [[[[[? ?] ?] ?] ?]|]; [|reflexivity].
    destruct (LazyReadback.trbws _); [|reflexivity]. rewrite interp_bind. reflexivity. }
  rewrite Ef. destruct (ILLazyMachine.is_bot _); [reflexivity|apply IH].
Qed.

(** ** 5. The load ([Cload]): front end, link, declaration cache, goals *)

(** [ILLazyMachine.tlink]: one [LTop] call per δ slot, on the table so far.
    E2-il2: the call is [Egeval G gcode g] (the slot's code is read when the
    call runs, i.e. when the slot is first forced), the header the atom. *)
Definition link_slot_t (F : ILRed.flags) (mr : ILMachine.mreadings) (gcode : GIdx.gidx -> IL.il)
    (G : ILLazyMachine.gtab) (g : GIdx.gidx) : tree tvalue :=
  if ILRed.f_delta F g then
    o_lazy LTop (Cev F mr (Egeval G gcode g)) (fun th =>
      o_ret (ILLazyMachine.Tthunk (Some g, IL.Iatom g, [])
               (Thunk.Thunk.delay (fun _ => ILLazyMachine.force_val (Thunk.Thunk.force th)))))
  else o_ret (ILLazyMachine.Taccu (ILLazyMachine.TAid g) []).

Fixpoint link_fold_t (F : ILRed.flags) (mr : ILMachine.mreadings) (gcode : GIdx.gidx -> IL.il)
    (l : list GIdx.gidx) (G : ILLazyMachine.gtab) : tree ILLazyMachine.gtab :=
  match l with
  | [] => o_ret G
  | g :: l => orec_bind (link_slot_t F mr gcode G g) (fun s => link_fold_t F mr gcode l (ILLazyMachine.gset G g s))
  end.

Definition link_t (F : ILRed.flags) (mr : ILMachine.mreadings) (P0 : LazyFront.lazy_prog) : tree ILLazyMachine.gtab :=
  link_fold_t F mr (LazyFront.lp_gcode P0) (GIdx.gidx_seq (LazyFront.lp_ng P0)) ILLazyMachine.PLeaf.

(** The declaration cache ([ValueDeclCache.dc_build]): the entries and
    their fields are [Cdc] calls, deferred ([LTop]), as the suspensions of
    the fuelled cache; their [susp] is [susp_t]. *)
Definition dc_mk_t (decls : Ast.Env.global_declarations) (P0 : LazyFront.lazy_prog) (susp : IL.il -> tree tvalue)
    (sus : bool) (k : nat) (t : Ast.term) : tree ValueDeclCache.dcode :=
  let lvl := LazyFront.front_level decls in
  if forallb (ValueDeclCache.memb0 P0) (LazyFront.leaves_at lvl decls k t) then
    let c := LazyFront.trans_at decls (ValueDepth.tb_at (LazyFront.lp_tb P0) (LazyFront.lp_ngi P0) 0) lvl
               LazyFront.strict_policy k t in
    if (IL.iclosed k c && IL.ifix_ok c)%bool then
      (if sus then orec_bind (susp c) (fun sv => o_ret (t, Some (k, c, Some sv))) else o_ret (t, Some (k, c, None)))
    else o_ret (t, None)
  else o_ret (t, None).

Fixpoint mapi_rec_t {X Y} (h : nat -> X -> tree Y) (l : list X) (n : nat) : tree (list Y) :=
  match l with
  | [] => o_ret []
  | x :: l => orec_bind (h n x) (fun y => orec_bind (mapi_rec_t h l (S n)) (fun ys => o_ret (y :: ys)))
  end.

Definition dc_tel_t decls P0 susp (tel : Ast.Env.context) : tree (list ValueDeclCache.dcode) :=
  mapi_rec_t (fun j d => dc_mk_t decls P0 susp false j (ValueSpec.decl_term d)) tel 0.

Definition tel_of_t decls P0 susp (tel : Ast.Env.context) : tree (option (Ast.Env.context * list ValueDeclCache.dcode)) :=
  orec_bind (dc_tel_t decls P0 susp tel) (fun l => o_ret (Some (tel, l))).

Definition dc_body (decls : Ast.Env.global_declarations) (P0 : LazyFront.lazy_prog) (F : ILRed.flags)
    (mr : ILMachine.mreadings) (G : ILLazyMachine.gtab) (q : dcq) : tree (dcqresult q) :=
  let susp := susp_t F mr G in
  let call q := Cdc decls P0 F mr G q in
  match q return tree (dcqresult q) with
  | DQentry (ValueDeclCache.HdCtor r) =>
      let '(i, k, u) := LazyFront.tb_ctor_of (LazyFront.lp_tb P0) r in
      o_lazy LTop (call (DQtel (ValueDeclCache.HdCtor r))) (fun tel =>
        o_ret (ValueDeclCache.mkdentry (TemplateConversion.template_lookup decls (inductive_mind i)) tel
                 (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure [])))
  | DQentry (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AConst c u =>
          o_lazy LTop (call (DQty (ValueDeclCache.HdAtom g))) (fun ty =>
            o_ret (ValueDeclCache.mkdentry (TemplateConversion.template_lookup decls c)
                     (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) ty (Thunk.Thunk.pure [])))
      | LazyFront.AInd i u =>
          o_lazy LTop (call (DQtel (ValueDeclCache.HdAtom g))) (fun tel =>
          o_lazy LTop (call (DQrec (ValueDeclCache.HdAtom g))) (fun rc =>
          o_lazy LTop (call (DQprojs (ValueDeclCache.HdAtom g))) (fun pj =>
            o_ret (ValueDeclCache.mkdentry (TemplateConversion.template_lookup decls (inductive_mind i))
                     tel rc (Thunk.Thunk.pure None) pj))))
      | _ => o_ret ValueDeclCache.de_empty
      end
  | DQtel (ValueDeclCache.HdCtor r) =>
      let '(i, k, u) := LazyFront.tb_ctor_of (LazyFront.lp_tb P0) r in
      match TemplateConversion.template_constructor decls i k with
      | Some (md, cd) => tel_of_t decls P0 susp (TemplateConversion.template_constructor_telescope i u md cd)
      | None => o_ret None
      end
  | DQtel (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          match TemplateConversion.template_inductive decls i with
          | Some (md, id) => tel_of_t decls P0 susp (TemplateConversion.template_inductive_telescope u md id)
          | None => o_ret None
          end
      | _ => o_ret None
      end
  | DQrec (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          match TemplateConversion.template_inductive decls i with
          | Some (md, id) =>
              match nth_error id.(Ast.Env.ind_ctors) 0 with
              | Some cd => tel_of_t decls P0 susp (TemplateConversion.template_constructor_telescope i u md cd)
              | None => o_ret None
              end
          | None => o_ret None
          end
      | _ => o_ret None
      end
  | DQty (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AConst c u =>
          match TemplateConversion.template_lookup decls c with
          | Some (Ast.Env.ConstantDecl cb) =>
              orec_bind (dc_mk_t decls P0 susp true 0 (subst_instance u cb.(Ast.Env.cst_type))) (fun d => o_ret (Some d))
          | _ => o_ret None
          end
      | _ => o_ret None
      end
  | DQprojs (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          match TemplateConversion.template_inductive decls i with
          | Some (md, id) =>
              map_t (fun pd => dc_mk_t decls P0 susp false (S md.(Ast.Env.ind_npars)) (subst_instance u pd.(Ast.Env.proj_type)))
                id.(Ast.Env.ind_projs)
          | None => o_ret []
          end
      | _ => o_ret []
      end
  | DQrec (ValueDeclCache.HdCtor _) | DQty (ValueDeclCache.HdCtor _) => o_ret None
  | DQprojs (ValueDeclCache.HdCtor _) => o_ret []
  end.

Fixpoint entries_t decls P0 F mr G (hs : list ValueDeclCache.hdl) : tree (list (Thunk.Thunk.thunk ValueDeclCache.dentry)) :=
  match hs with
  | [] => o_ret []
  | h :: hs => o_lazy LTop (Cdc decls P0 F mr G (DQentry h)) (fun th =>
                 orec_bind (entries_t decls P0 F mr G hs) (fun ths => o_ret (th :: ths)))
  end.

Definition dc_build_t (decls : Ast.Env.global_declarations) (P0 : LazyFront.lazy_prog) (F : ILRed.flags)
    (mr : ILMachine.mreadings) (G : ILLazyMachine.gtab) : tree ValueDeclCache.dcache :=
  orec_bind (entries_t decls P0 F mr G (map ValueDeclCache.HdCtor (GIdx.gidx_seq #|LazyFront.l_ctors (LazyFront.lp_lists P0)|)))
    (fun cs =>
  orec_bind (entries_t decls P0 F mr G (map ValueDeclCache.HdAtom (GIdx.gidx_seq (LazyFront.lp_ng P0))))
    (fun ats =>
  o_ret (ValueDeclCache.mkdcache (LazyIndex.arr_of cs) (LazyIndex.arr_of ats)
           (ValueDeclCache.dc_names_of decls (ValueDeclCache.dc_keys (LazyFront.lp_lists P0)))))).

(** The values of the cache's deferred computations, at a [susp]: the
    fields of [ValueDeclCache.mk_entry] (text copied). *)
Definition dcq_val (decls : Ast.Env.global_declarations) (P0 : LazyFront.lazy_prog) (susp : IL.il -> tvalue)
    (q : dcq) : dcqresult q :=
  let tel_of tel := (tel, ValueDeclCache.dc_tel decls P0 susp tel) in
  match q return dcqresult q with
  | DQentry h => ValueDeclCache.mk_entry decls P0 susp h
  | DQtel (ValueDeclCache.HdCtor r) =>
      let '(i, k, u) := LazyFront.tb_ctor_of (LazyFront.lp_tb P0) r in
      option_map (fun '(md, cd) => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
        (TemplateConversion.template_constructor decls i k)
  | DQtel (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          option_map (fun '(md, id) => tel_of (TemplateConversion.template_inductive_telescope u md id))
            (TemplateConversion.template_inductive decls i)
      | _ => None
      end
  | DQrec (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          match TemplateConversion.template_inductive decls i with
          | Some (md, id) => option_map (fun cd => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
                               (nth_error id.(Ast.Env.ind_ctors) 0)
          | None => None
          end
      | _ => None
      end
  | DQty (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AConst c u =>
          match TemplateConversion.template_lookup decls c with
          | Some (Ast.Env.ConstantDecl cb) => Some (ValueDeclCache.dc_mk decls P0 susp true 0 (subst_instance u cb.(Ast.Env.cst_type)))
          | _ => None
          end
      | _ => None
      end
  | DQprojs (ValueDeclCache.HdAtom g) =>
      match LazyFront.tb_atom_of (LazyFront.lp_tb P0) g with
      | LazyFront.AInd i u =>
          match TemplateConversion.template_inductive decls i with
          | Some (md, id) => map (fun pd => ValueDeclCache.dc_mk decls P0 susp false (S md.(Ast.Env.ind_npars))
                                              (subst_instance u pd.(Ast.Env.proj_type))) id.(Ast.Env.ind_projs)
          | None => []
          end
      | _ => []
      end
  | DQrec (ValueDeclCache.HdCtor _) | DQty (ValueDeclCache.HdCtor _) => None
  | DQprojs (ValueDeclCache.HdCtor _) => []
  end.

Definition dcq_field (q : dcq) : bool := match q with DQentry _ => false | _ => true end.

(** The load: [VGInstance.vload delta] ([delta = false]: the lazy
    engine's [load]) and [ValueInstance.vload] ([delta = true]); the
    eager program's δ-on table IS its table. *)
Definition load_body (delta : bool) (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context)
    (ts : list Ast.term) : tree (option (pprog * list tvalue)) :=
  let t := VGInstance.goal_of ts in
  let P0 := LazyFront.mk_lazy_prog decls Γ LazyFront.lazy_policy t in
  if LazyFront.lp_ok P0 then
    let Fon := LazyFront.lp_F P0 in
    let F := if delta then Fon else ValueOrigin.nodelta Fon in
    let mr := LazyFront.lp_mr P0 in
    orec_bind (link_t F mr P0) (fun G =>
    orec_bind (if delta then o_ret G else link_t Fon mr P0) (fun Gon =>
    orec_bind (dc_build_t decls P0 F mr G) (fun dc =>
    orec_bind (map_t (susp_t F mr G) (VGInstance.goal_codes ts (LazyFront.lp_code P0))) (fun vs =>
    o_ret (Some (mkpprog P0 decls Γ t delta Gon G dc, vs))))))
  else o_ret None.

(** ** 6. [unfold1] ([Cunfold1], [Cul]): the δ-on step [unf] as a
    fragment with the evaluator inlined *)

Section UnfT.
Import ILLazyMachine.
Variables (evb : evbody_t) (F F' : ILRed.flags) (mr : ILMachine.mreadings) (bt : gtab).
(** NF-PERF D: the deep step on the frame's subject ([unf_p]: a [Cul]
    call, [Tbot] on failure). *)
Variable (dpt : tvalue -> tree tvalue).

(** [ValueUnfold.unf] (text copied, the evaluator's runs as [evb]). *)
Fixpoint unf_t (G : gtab) (v : tvalue) {struct v} : tree (option tvalue) :=
  match v with
  | Tthunk _ th => o_ret (Some (Thunk.Thunk.force th))
  | Taccu (TAid g) args =>
      if ILRed.f_delta F g then
        orec_bind (evb F' mr (Eapply G (ValueUnfold.bget bt g) args)) (fun w => o_ret (Some (force_val w)))
      else o_ret None
  | Taccu (TAswitch ci pars pr sc brs env) args =>
      orec_bind (unf_t G sc) (fun o =>
        match o with
        | Some sc' =>
            if is_bot sc' then o_ret (Some Tbot) else
            orec_bind (dpt sc') (fun sc2 =>
            if is_bot sc2 then o_ret (Some Tbot)
            else orec_bind (evb F' mr (Eeval G (IL.Icase ci pars pr (IL.Irel (length env)) brs) (env ++ [sc2]) args))
                   (fun w => o_ret (Some (force_val w))))
        | None => o_ret None
        end)
  | Taccu (TAproj p sc) args =>
      orec_bind (unf_t G sc) (fun o =>
        match o with
        | Some sc' =>
            if is_bot sc' then o_ret (Some Tbot) else
            orec_bind (dpt sc') (fun sc2 =>
            if is_bot sc2 then o_ret (Some Tbot)
            else orec_bind (evb F' mr (Eeval G (IL.Iproj p (IL.Irel 0)) [sc2] args)) (fun w => o_ret (Some (force_val w))))
        | None => o_ret None
        end)
  | Taccu (TAfix r (Tpap fn pre true)) args =>
      orec_bind (unf_t G r) (fun o =>
        match o with
        | Some r' =>
            if is_bot r' then o_ret (Some Tbot) else
            orec_bind (dpt r') (fun r2 =>
            if is_bot r2 then o_ret (Some Tbot)
            else orec_bind (evb F' mr (Eapply G fn (pre ++ r2 :: args))) (fun w => o_ret (Some (force_val w))))
        | None => o_ret None
        end)
  | _ => o_ret None
  end.

End UnfT.

(** The deep step of [unf_p]: the δ loop [Cul] on the frame's subject
    ([VGUnfold1.vdeep]). *)
Definition dp_p (P : pprog) (x : tvalue) : tree tvalue :=
  if VGUnfold1.vdnorm (LazyFront.lp_F (pp_P P)) x
  then o_ret (if VGUnfold1.vspine_ok x then x else ILLazyMachine.Tbot)
  else o_rec (Cul P x) (fun o => o_ret (ValueUnfold.vdp o)).

(** [VGUnfold1.vunf]: at the δ-on flags, on the δ-on table. *)
Definition unf_p (evb : evbody_t) (P : pprog) (v : tvalue) : tree (option tvalue) :=
  unf_t evb (LazyFront.lp_F (pp_P P)) (LazyFront.lp_F (pp_P P)) (pmr P) (pp_Gon P) (dp_p P) (pp_Gon P) v.

(** [VGUnfold1.vexit_ok]. *)
Definition pexit_ok (P : pprog) (w : tvalue) : bool := VGUnfold1.vspine_ok w.

(** [VGUnfold1.vul]: one call per iteration (the fuelled loop keeps its
    inner fuel [n] fixed while it peels [k]; here every iteration is one
    level deeper: SHIFT, [vul_d] below). *)
Definition ul_body (evb : evbody_t) (P : pprog) (v : tvalue) : tree (option tvalue) :=
  orec_bind (unf_p evb P v) (fun o =>
    match o with
    | Some w => if ILLazyMachine.is_bot w then o_ret None else o_tail (Cul P w) eq_refl
    | None =>
        o_rec (Cwhnf P v) (fun ow =>
          match ow with
          | Some w' =>
              orec_bind (unf_p evb P w') (fun o2 =>
                match o2 with
                | Some w2 => if ILLazyMachine.is_bot w2 then o_ret None else o_tail (Cul P w2) eq_refl
                | None => o_ret (if pexit_ok P w' then Some w' else None)
                end)
          | None => o_ret None
          end)
    end).

(** [VGUnfold1.vunfold1] (lazy) / [ValueWhnf.vunfold1c] (eager: nothing
    to unfold at δ on). *)
Definition unfold1_body (evb : evbody_t) (P : pprog) (v : tvalue) : tree (option (option tvalue)) :=
  if pp_delta P then o_ret (Some None) else
  orec_bind (unf_p evb P v) (fun o =>
    match o with
    | None => o_ret (Some None)
    | Some w =>
        if ILLazyMachine.is_bot w then o_ret None
        else o_rec (Cul P w) (fun r => o_ret (match r with Some w' => Some (Some w') | None => None end))
    end).

(** The fuelled reading of the trees (the diagonal: every iteration of
    the loop one fuel lower), and its transfer to [VGUnfold1.vul]/[vunfold1]
    ([vul_d_mono], [vunfold1_d_transfer]). *)
Fixpoint vul_d (k : nat) (P : VGInstance.vprog) (v : tvalue) : option tvalue :=
  match k with
  | 0 => None
  | S k =>
      match VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P v with
      | Some w => if ILLazyMachine.is_bot w then None else vul_d k P w
      | None =>
          match VGWhnf.vwhnfc k P v with
          | Some w' =>
              match VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P w' with
              | Some w2 => if ILLazyMachine.is_bot w2 then None else vul_d k P w2
              | None => if VGUnfold1.vexit_ok P w' then Some w' else None
              end
          | None => None
          end
      end
  end.

Definition vdeep_d (k : nat) (P : VGInstance.vprog) : tvalue -> tvalue :=
  VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x)).

Definition vunfold1_d (n : nat) (P : VGInstance.vprog) (v : tvalue) : option (option tvalue) :=
  match n with
  | 0 => None
  | S k =>
      match VGUnfold1.vunf (vdeep_d k P) (S k) P v with
      | None => Some None
      | Some w =>
          if ILLazyMachine.is_bot w then None else
          match vul_d k P w with Some w' => Some (Some w') | None => None end
      end
  end.

Lemma vul_d_decline_exit k P a v' : ILLazyMachine.is_bot a = false -> VGUnfold1.vunf (vdeep_d k P) (S k) P a = None ->
  vul_d (S k) P a = Some v' -> VGUnfold1.vexit P a.
Proof.
  intros Eb Eu E. destruct (LazyReadback.trbw a) as [x|] eqn:Ex; [exact (VGUnfold1.trbw_exit P a x Ex)|].
  cbn [vul_d] in E. rewrite (VGUnfold1.vunf_none_any _ _ (S k) (S k) P a Eu) in E.
  assert (Ew : VGWhnf.vwhnfc k P a = Some a).
  { pose proof (VGUnfold1.unf_not_thunk _ (S k) P a Eu) as Ht.
    assert (Ef : ILLazyMachine.force_val a = a) by (destruct a; try reflexivity; discriminate).
    unfold VGWhnf.vwhnfc, VGInstance.vwhnf', ValueOrigin.vwhnf. cbv zeta. rewrite Ef, Eb. reflexivity. }
  rewrite Ew, (VGUnfold1.vunf_none_any _ _ (S k) (S k) P a Eu) in E.
  destruct (VGUnfold1.vexit_ok P a) eqn:Ev; [exact (VGUnfold1.vexit_ok_spec P a Ev)|discriminate].
Qed.

Lemma vul_d_mono : forall k k' n' P a a2 v', k <= k' -> k <= n' -> ILLazyMachine.is_bot a = false ->
  ILLazyMono.tle a a2 -> vul_d k P a = Some v' ->
  exists v'', VGUnfold1.vul k' n' P a2 = Some v'' /\ ILLazyMono.tle v' v''.
Proof.
  induction k as [|k IH]; intros k' n' P a a2 v' Hk Hn Eb Hle E; [discriminate|].
  destruct k' as [|k']; [lia|].
  pose proof E as E0. cbn [vul_d] in E. cbn [VGUnfold1.vul].
  assert (Hdpm : forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false ->
     ILLazyMono.tle (ValueUnfold.vdp (vul_d k P x)) (ValueUnfold.vdp (VGUnfold1.vul k' n' P x2))).
  { intros x x2 Hx Ebx. destruct (vul_d k P x) as [y|] eqn:Ey; [|constructor].
    destruct (IH k' n' P x x2 y ltac:(lia) ltac:(lia) Ebx Hx Ey) as (y2 & Ey2 & Hy). rewrite Ey2. exact Hy. }
  pose proof (VGUnfold1.vskip_mono P _ _ Hdpm) as Hdpm'. clear Hdpm. rename Hdpm' into Hdpm.
  set (dp := VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) in *.
  set (dp2 := VGUnfold1.vskip P (fun x => ValueUnfold.vdp (VGUnfold1.vul k' n' P x))) in *.
  change (forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false -> ILLazyMono.tle (dp x) (dp2 x2)) in Hdpm.
  destruct (VGUnfold1.vunf dp (S k) P a) as [w|] eqn:Eu.
  - destruct (ValueUnfold.unf_mono_tle _ _ _ dp dp2 Hdpm _ _ (S k) n' _ _ a a2 w Hn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hle Eu)
      as (w2 & Eu2 & Hlw). unfold VGUnfold1.vunf. rewrite Eu2.
    destruct (ILLazyMachine.is_bot w) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw Ebw).
    exact (IH k' n' P w w2 v' ltac:(lia) ltac:(lia) Ebw Hlw E).
  - pose proof (vul_d_decline_exit k P a v' Eb Eu E0) as Ex.
    assert (Eu2 : VGUnfold1.vunf dp2 n' P a2 = None).
    { unfold VGUnfold1.vunf in Eu |- *. exact (VGUnfold1.unf_none_spine _ _ _ _ _ dp dp2 (S k) n' _ _ a a2 Ex Hle Eu). }
    rewrite Eu2.
    destruct (VGWhnf.vwhnfc k P a) as [w'|] eqn:Ew; [|discriminate].
    destruct (VGUnfold1.vwhnfc_tle k n' P a a2 w' ltac:(lia) Eb (VGUnfold1.unf_not_thunk _ (S k) P a Eu) Ex Hle Ew)
      as (w'2 & Ew2 & Hlw).
    rewrite Ew2.
    destruct (VGUnfold1.vunf dp (S k) P w') as [w2|] eqn:Eu3.
    + destruct (ValueUnfold.unf_mono_tle _ _ _ dp dp2 Hdpm _ _ (S k) n' _ _ w' w'2 w2 Hn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hlw Eu3)
        as (w3 & Eu4 & Hlw2). unfold VGUnfold1.vunf. rewrite Eu4.
      destruct (ILLazyMachine.is_bot w2) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw2 Ebw).
      exact (IH k' n' P w2 w3 v' ltac:(lia) ltac:(lia) Ebw Hlw2 E).
    + destruct (VGUnfold1.vexit_ok P w') eqn:Ev; [|discriminate]. injection E as <-.
      pose proof (VGUnfold1.vexit_ok_spec P w' Ev) as Hx'.
      assert (Eu4 : VGUnfold1.vunf dp2 n' P w'2 = None).
      { unfold VGUnfold1.vunf in Eu3 |- *. exact (VGUnfold1.unf_none_spine _ _ _ _ _ dp dp2 (S k) n' _ _ w' w'2 Hx' Hlw Eu3). }
      rewrite Eu4, (proj2 (VGUnfold1.vexit_ok_iff P w'2) (VGUnfold1.vexit_tle P w' w'2 Hx' Hlw)).
      exists w'2. split; [reflexivity|exact Hlw].
Qed.

(** The one-sided transfer of [unfold1]: a defined answer of the tree's
    fuelled reading at depth [m] is, up to the readback, [vunfold1]'s at
    every [n >= m] (the relation of [VGUnfold1.unfold1c_mono]). *)
Definition unfold1_rel (r r' : option tvalue) : Prop :=
  match r, r' with
  | None, None => True
  | Some v', Some v'' => forall y, LazyReadback.trbw v' = Some y -> LazyReadback.trbw v'' = Some y
  | _, _ => False
  end.

Theorem vunfold1_d_transfer m n P v r : m <= n -> vunfold1_d m P v = Some r ->
  exists r', VGUnfold1.vunfold1 n P v = Some r' /\ unfold1_rel r r'.
Proof.
  intros Hmn E. destruct m as [|k]; [discriminate|]. cbn [vunfold1_d] in E. unfold VGUnfold1.vunfold1.
  assert (Hdpm : forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false ->
     ILLazyMono.tle (vdeep_d k P x) (VGUnfold1.vdeep n n P x2)).
  { unfold vdeep_d, VGUnfold1.vdeep. apply VGUnfold1.vskip_mono.
    intros x x2 Hx Ebx. destruct (vul_d k P x) as [y|] eqn:Ey; [|constructor].
    destruct (vul_d_mono k n n P x x2 y ltac:(lia) ltac:(lia) Ebx Hx Ey) as (y2 & Ey2 & Hy). rewrite Ey2. exact Hy. }
  destruct (VGUnfold1.vunf (vdeep_d k P) (S k) P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (vul_d k P w) as [w'|] eqn:Ew; [|discriminate]. injection E as <-.
    destruct (ValueUnfold.unf_mono _ _ _ _ _ Hdpm _ _ (S k) n _ _ v w Hmn (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Eu)
      as (w2 & Eu2 & Hle).
    unfold VGUnfold1.vunf at 1. rewrite Eu2, (ILLazyMono.tle_is_bot _ _ Hle Eb).
    destruct (vul_d_mono k n n P w w2 w' ltac:(lia) ltac:(lia) Eb Hle Ew) as (v'' & Ew2 & Hv).
    rewrite Ew2. eexists; split; [reflexivity|]. intros y Ey. exact (LazyReadbackFacts.trbw_mono w' v'' y Ey Hv).
  - injection E as <-. rewrite (VGUnfold1.vunf_none_any _ (VGUnfold1.vdeep n n P) (S k) n P v Eu).
    eexists; split; [reflexivity|exact I].
Qed.

(** ** 7. The op part of [ebody] (U7e)

    [ops_ebody evb rest c]: the bodies of this file on the op and front
    constructors, [rest c] on the others ([Cev]: U7b's [evb]; [Cdr]:
    U7d's driver).  U7e: [ebody c := ops_ebody evbody (fun c => match c
    with Cev F mr e => evbody F mr e | Cdr U o P d => ... | _ => o_ret
    (ebot c) end) c]; every [Hf_*] hypothesis below is then [reflexivity]. *)
Definition ops_ebody (evb : evbody_t) (rest : forall c : ecall, tree (eresult c)) (c : ecall) : tree (eresult c) :=
  match c return tree (eresult c) with
  | Cload delta decls Γ ts => load_body delta decls Γ ts
  | Cwhnf P v => whnf_body P v
  | Cunfold1 P v => unfold1_body evb P v
  | Cul P v => ul_body evb P v
  | Capply P v vs => apply_body evb P v vs
  | Cplug P K h => plug_body evb P K h
  | Cdc decls P0 F mr G q => dc_body decls P0 F mr G q
  | c' => rest c'
  end.

(** ** 8. Equalities with the fuelled functions (for any body [f] that has
    these bodies, and an evaluator body equal to [ILLazyMachine]'s) *)

Section Eq.
Variables (evb : evbody_t) (f : forall c : ecall, tree (eresult c)).
Hypothesis Hf_ev : forall F mr c, f (Cev F mr c) = evb F mr c.
Hypothesis Hf_whnf : forall P v, f (Cwhnf P v) = whnf_body P v.
Hypothesis Hf_apply : forall P v vs, f (Capply P v vs) = apply_body evb P v vs.
Hypothesis Hf_plug : forall P K h, f (Cplug P K h) = plug_body evb P K h.
Hypothesis Hf_load : forall delta decls Γ ts, f (Cload delta decls Γ ts) = load_body delta decls Γ ts.
Hypothesis Hf_dc : forall decls P0 F mr G q, f (Cdc decls P0 F mr G q) = dc_body decls P0 F mr G q.
Hypothesis Hf_ul : forall P v, f (Cul P v) = ul_body evb P v.
Hypothesis Hf_unfold1 : forall P v, f (Cunfold1 P v) = unfold1_body evb P v.
(** U7b's literal equalities, at every interpretation [top] of the
    [LTop] calls (the evaluator makes none). *)
Hypothesis Hev_eval : forall top n F mr G t env args,
  f_depth f ebot top n (Cev F mr (Eeval G t env args)) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G t env args.
Hypothesis Hev_apply : forall top n F mr G v args,
  f_depth f ebot top n (Cev F mr (Eapply G v args)) = ILLazyMachine.apply F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G v args.
(** E2-il2: a global slot's run is its code's evaluation one step down. *)
Hypothesis Hev_geval : forall top n F mr G gcode g,
  f_depth f ebot top n (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred n) G (gcode g) [] [].

Local Abbreviation fd := (f_depth f ebot).

Lemma fd_S top n x : fd top (S n) x = interp top (fd top n) (f x).
Proof. reflexivity. Qed.

Lemma fd_ev top n F mr c : interp top (fd top n) (evb F mr c) = fd top (S n) (Cev F mr c).
Proof. rewrite fd_S, Hf_ev. reflexivity. Qed.

(** The [LTop] interpretation runs the evaluator at the load fuel. *)
Lemma f_top_eval L N F mr G t env args :
  f_top f ebot L N (Cev F mr (Eeval G t env args)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (match L with 0 => 0 | S _ => N end) G t env args.
Proof. destruct L as [|L]; cbn [f_top]; [exact (Hev_eval ebot 0 F mr G t env args)|apply Hev_eval]. Qed.

Lemma f_fuel_top_geval N F mr G gcode g :
  f_top f ebot N N (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred N) G (gcode g) [] [].
Proof. destruct N as [|N]; cbn [f_top]; [cbn [Nat.pred]; rewrite ILLazyMachine.M.eval_0; reflexivity|apply Hev_geval]. Qed.

Lemma f_fuel_top_eval N F mr G t env args :
  f_top f ebot N N (Cev F mr (Eeval G t env args)) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none N G t env args.
Proof. rewrite f_top_eval. destruct N; reflexivity. Qed.



(** *** Apply and plug: literal, at every depth (the evaluator inlined) *)

Lemma apply_ev top n P v vs :
  fd top n (Capply P v vs) = pdef (fd top n (Cev (pF P) (pmr P) (Eapply (pp_G P) v vs))).
Proof.
  destruct n as [|n]; [reflexivity|].
  rewrite fd_S, Hf_apply. unfold apply_body. rewrite interp_bind, fd_ev. reflexivity.
Qed.

Lemma plug_ev top n P K h :
  fd top n (Cplug P K h) = pplug (fun c => fd top n (Cev (pF P) (pmr P) c)) P K h.
Proof.
  destruct n as [|n]; [reflexivity|].
  rewrite fd_S, Hf_plug, interp_plug. apply pplug_ext. intros c. apply fd_ev.
Qed.

Section Lazy.
Variable (P : VGInstance.vprog).
Variable (top : forall c, eresult c).

Lemma whnf_eq n v : fd top n (Cwhnf (strip_lazy P) v) = VGWhnf.vwhnfc n P v.
Proof.
  unfold VGWhnf.vwhnfc, VGInstance.vwhnf', ValueOrigin.vwhnf. cbv zeta.
  destruct n as [|n].
  - cbn [f_depth ebot]. unfold pwhnf0. reflexivity.
  - rewrite fd_S, Hf_whnf. unfold whnf_body. cbv zeta. destruct (ILLazyMachine.is_bot _); reflexivity.
Qed.

End Lazy.

(** [pplug] at the evaluator of fuel [n] is [VGSteps.vplug n]. *)
Lemma pplug_vplug (ev : forall c : evcall, evresult c) n P K h :
  (forall G v args, ev (Eapply G v args) = ILLazyMachine.apply (VGInstance.vF P) (LazyFront.lp_mr (VGInstance.vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none n G v args) ->
  (forall G t env args, ev (Eeval G t env args) = ILLazyMachine.eval (VGInstance.vF P) (LazyFront.lp_mr (VGInstance.vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none n G t env args) ->
  pplug ev (strip_lazy P) K h = VGSteps.vplug n P K h.
Proof.
  intros Ea Ee. induction K as [|Fr K IH] in h |- *; [reflexivity|]. cbn [pplug VGSteps.vplug].
  assert (Ef : pplug_frame ev (strip_lazy P) Fr h = VGSteps.plug_frame n P Fr h).
  { destruct Fr; cbn [pplug_frame VGSteps.plug_frame]; unfold ILLazyMachine.whnf; rewrite ?Ea, ?Ee; try reflexivity.
    destruct (VGSteps.case_code _) as [[[[[? ?] ?] ?] ?]|]; [|reflexivity].
    destruct (LazyReadback.trbws _); [|reflexivity]. rewrite Ee. reflexivity. }
  rewrite Ef. destruct (ILLazyMachine.is_bot _); [reflexivity|apply IH].
Qed.

Theorem apply_eq_lazy top n P v vs : fd top n (Capply (strip_lazy P) v vs) = VGOps.vapply n P v vs.
Proof. rewrite apply_ev, Hev_apply. reflexivity. Qed.

Theorem plug_eq_lazy top n P K h : fd top n (Cplug (strip_lazy P) K h) = VGSteps.vplug n P K h.
Proof. rewrite plug_ev. apply pplug_vplug; intros; [apply Hev_apply|apply Hev_eval]. Qed.


(** *** The load: literal at the load fuel [N >= 3]

    The nesting of [LTop] calls in a load is three: a cache entry, its
    field, the field's [susp]; [f_top L N] interprets them at depth [N]
    when [L >= 3] (U7a deviation 2), hence [3 <= N] (the transfer takes
    [N] large). *)

Lemma interp_susp (top' r : forall c, eresult c) F mr N G c :
  top' (Cev F mr (Eeval G c [] [])) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none N G c [] [] ->
  interp top' r (susp_t F mr G c) = VGInstance.vsusp0 F mr N G c.
Proof. intros E. cbn [susp_t interp lsel]. rewrite E. reflexivity. Qed.

Section Top.
Variables (top' r : forall c, eresult c) (N : nat) (F : ILRed.flags) (mr : ILMachine.mreadings).
Hypothesis Htop' : forall G c, top' (Cev F mr (Eeval G c [] [])) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none N G c [] [].

Hypothesis Htopg : forall G gcode g, top' (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred N) G (gcode g) [] [].

Lemma interp_link_fold gcode l G :
  interp top' r (link_fold_t F mr gcode l G) =
  fold_left (fun G g => ILLazyMachine.gset G g (ILLazyMachine.tlink_slot F mr ILLazyMachine.gr_none ILLazyMachine.hk_none gcode N G g)) l G.
Proof.
  induction l as [|g l IH] in G |- *; [reflexivity|]. cbn [link_fold_t fold_left]. rewrite interp_bind.
  replace (interp top' r (link_slot_t F mr gcode G g)) with (ILLazyMachine.tlink_slot F mr ILLazyMachine.gr_none ILLazyMachine.hk_none gcode N G g); [apply IH|].
  unfold link_slot_t, ILLazyMachine.tlink_slot. destruct (ILRed.f_delta F g); [|reflexivity].
  cbn [interp lsel]. rewrite Htopg. reflexivity.
Qed.

Lemma interp_link P0 : mr = LazyFront.lp_mr P0 -> interp top' r (link_t F mr P0) = VGInstance.vlink F N P0.
Proof. intros E. unfold link_t, VGInstance.vlink, ILLazyMachine.tlink. rewrite interp_link_fold, E. reflexivity. Qed.

Lemma interp_dc_mk decls P0 G sus k t :
  interp top' r (dc_mk_t decls P0 (susp_t F mr G) sus k t) = ValueDeclCache.dc_mk decls P0 (VGInstance.vsusp0 F mr N G) sus k t.
Proof.
  unfold dc_mk_t, ValueDeclCache.dc_mk. cbv zeta.
  destruct (forallb _ _); [|reflexivity]. destruct (_ && _)%bool; [|reflexivity].
  destruct sus; [|reflexivity].
  rewrite interp_bind, (interp_susp _ _ _ _ N); [reflexivity|apply Htop'].
Qed.

Lemma interp_tel decls P0 G tel :
  interp top' r (dc_tel_t decls P0 (susp_t F mr G) tel) = ValueDeclCache.dc_tel decls P0 (VGInstance.vsusp0 F mr N G) tel.
Proof.
  unfold dc_tel_t, ValueDeclCache.dc_tel, mapi. generalize 0 as j.
  induction tel as [|d tel IH]; intros j; [reflexivity|]. cbn [mapi_rec_t mapi_rec].
  rewrite !interp_bind, interp_dc_mk, IH. reflexivity.
Qed.

Lemma interp_dc_field decls P0 G q : dcq_field q = true ->
  interp top' r (dc_body decls P0 F mr G q) = dcq_val decls P0 (VGInstance.vsusp0 F mr N G) q.
Proof.
  intros Hq. destruct q as [h|h|h|h|h]; try discriminate Hq; destruct h as [r0|g]; cbn [dc_body dcq_val];
    repeat match goal with
    | |- context [match ?x with _ => _ end] =>
        lazymatch x with interp _ _ _ => fail | _ => destruct x end
    end; cbn [interp]; unfold tel_of_t;
    rewrite ?interp_bind, ?interp_tel, ?interp_dc_mk, ?interp_map; try reflexivity.
  etransitivity; [exact (interp_map top' r _ _)|]. apply map_ext. intros pd. apply interp_dc_mk.
Qed.

End Top.

Lemma interp_dc_entry (top' r : forall c, eresult c) decls P0 F mr N G h :
  (forall q, dcq_field q = true -> top' (Cdc decls P0 F mr G q) = dcq_val decls P0 (VGInstance.vsusp0 F mr N G) q) ->
  interp top' r (dc_body decls P0 F mr G (DQentry h)) = ValueDeclCache.mk_entry decls P0 (VGInstance.vsusp0 F mr N G) h.
Proof.
  intros Hq. destruct h as [r0|g]; cbn [dc_body].
  - unfold ValueDeclCache.mk_entry. destruct (LazyFront.tb_ctor_of _ r0) as [[i k] u] eqn:E.
    cbn [interp lsel]. rewrite (Hq (DQtel _) eq_refl). cbn [dcq_val]. rewrite E. reflexivity.
  - unfold ValueDeclCache.mk_entry. destruct (LazyFront.tb_atom_of _ g) eqn:E; try reflexivity.
    + cbn [interp lsel]. rewrite (Hq (DQty _) eq_refl). cbn [dcq_val]. rewrite E. reflexivity.
    + cbn [interp lsel]. rewrite (Hq (DQtel _) eq_refl), (Hq (DQrec _) eq_refl), (Hq (DQprojs _) eq_refl).
      cbn [dcq_val]. rewrite E. reflexivity.
Qed.

Lemma f_top_S L N x : f_top f ebot (S L) N x = fd (f_top f ebot L N) N x.
Proof. reflexivity. Qed.

Lemma f_top_dc_field L N decls P0 F mr G q : 1 <= N -> dcq_field q = true ->
  f_top f ebot (S (S L)) N (Cdc decls P0 F mr G q) = dcq_val decls P0 (VGInstance.vsusp0 F mr N G) q.
Proof.
  intros HN Hq. destruct N as [|n]; [lia|]. rewrite f_top_S, fd_S, Hf_dc.
  apply interp_dc_field; [|exact Hq]. intros. rewrite f_top_eval. reflexivity.
Qed.

Lemma f_top_dc_entry L N decls P0 F mr G h : 1 <= N ->
  f_top f ebot (S (S (S L))) N (Cdc decls P0 F mr G (DQentry h)) = ValueDeclCache.mk_entry decls P0 (VGInstance.vsusp0 F mr N G) h.
Proof.
  intros HN. destruct N as [|n]; [lia|]. rewrite f_top_S, fd_S, Hf_dc.
  apply interp_dc_entry. intros q Hq. apply f_top_dc_field; [lia|exact Hq].
Qed.

Lemma interp_entries (top' r : forall c, eresult c) decls P0 F mr G hs :
  interp top' r (entries_t decls P0 F mr G hs) =
  map (fun h => Thunk.Thunk.delay (A := ValueDeclCache.dentry) (fun _ => top' (Cdc decls P0 F mr G (DQentry h)))) hs.
Proof.
  induction hs as [|h hs IH]; [reflexivity|]. cbn [entries_t interp lsel map].
  rewrite interp_bind, IH. reflexivity.
Qed.

Lemma interp_dc_build L N (r : forall c, eresult c) decls P0 F mr G : 1 <= N ->
  interp (f_top f ebot (S (S (S L))) N) r (dc_build_t decls P0 F mr G) =
  ValueDeclCache.dc_build decls P0 (VGInstance.vsusp0 F mr N G).
Proof.
  intros HN. unfold dc_build_t, ValueDeclCache.dc_build. rewrite !interp_bind, !interp_entries. cbn [interp].
  rewrite !map_map. f_equal; f_equal; apply map_ext; intros g; rewrite f_top_dc_entry by exact HN; reflexivity.
Qed.

(** The load transfer: a defined answer of the tree's load is [vload]'s at
    the same fuel (E1: the sweep is the same structural walk in both). *)
Theorem load_some_lazy N delta decls Γ ts r : 3 <= N ->
  f_fuel f ebot N N (Cload delta decls Γ ts) = Some r ->
  option_map (fun p => (strip_lazy (fst p), snd p)) (VGInstance.vload delta N decls Γ ts) = Some r.
Proof.
  intros HN. destruct N as [|[|[|n]]]; [lia|lia|lia|]. unfold f_fuel. rewrite fd_S, Hf_load. unfold load_body.
  intros E. cbv beta zeta in E.
  set (P0 := LazyFront.mk_lazy_prog decls Γ LazyFront.lazy_policy (VGInstance.goal_of ts)) in E.
  destruct (LazyFront.lp_ok P0) eqn:Hok; [|discriminate E].
  rewrite <- E. symmetry. unfold VGInstance.vload, LazyEngine.reduce_front, LazyFront.lazy_front.
  fold P0. rewrite Hok. clearbody P0.
  assert (Ht : forall F mr G c, f_top f ebot (S (S (S n))) (S (S (S n))) (Cev F mr (Eeval G c [] [])) =
                 ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (S (S (S n))) G c [] [])
    by (intros; apply f_fuel_top_eval).
  assert (Htg : forall F mr G gcode g, f_top f ebot (S (S (S n))) (S (S (S n))) (Cev F mr (Egeval G gcode g)) =
                 ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred (S (S (S n)))) G (gcode g) [] [])
    by (intros; apply f_fuel_top_geval).
  rewrite interp_bind. erewrite interp_link; [|intros; apply Htg|reflexivity].
  rewrite interp_bind.
  replace (interp _ _ (if delta then o_ret _ else link_t _ _ P0))
    with (VGInstance.vlink (LazyFront.lp_F P0) (S (S (S n))) P0)
    by (destruct delta; [reflexivity|symmetry; apply interp_link; [intros; apply Htg|reflexivity]]).
  rewrite interp_bind, interp_dc_build by lia.
  rewrite interp_bind, interp_map. cbn [interp].
  erewrite map_ext by (intros c; apply (interp_susp _ _ _ _ (S (S (S n)))); apply Ht).
  destruct delta; reflexivity.
Qed.


(** *** [unfold1]: the tree's fuelled reading is the diagonal [vunfold1_d]
    (literal), hence below [vunfold1] (one-sided) *)

Lemma interp_unf (top r : forall c, eresult c) n F F' mr bt dpt dp G v :
  (forall x, interp top r (dpt x) = dp x) ->
  (forall G a args, interp top r (evb F' mr (Eapply G a args)) = ILLazyMachine.apply F' mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G a args) ->
  (forall G t env args, interp top r (evb F' mr (Eeval G t env args)) = ILLazyMachine.eval F' mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G t env args) ->
  interp top r (unf_t evb F F' mr bt dpt G v) = ValueUnfold.unf F F' mr bt dp n G v.
Proof.
  intros Ed Ea Ee. revert v. fix IH 1. intros v.
  destruct v as [t rho|f0 args skip|mfix rho i|ope th|r0 np bt0 prho fs|na vA vB|a args|];
    cbn [unf_t ValueUnfold.unf]; try reflexivity.
  destruct a as [g|r0|v0|na d A b env|r0 fp|p sc|ci pars pr sc brs env|v0]; cbn [unf_t ValueUnfold.unf]; try reflexivity.
  - destruct (ILRed.f_delta F g); [|reflexivity]. rewrite interp_bind, Ea. reflexivity.
  - destruct fp as [| f0 pre [|] | | | | | |]; cbn [unf_t ValueUnfold.unf]; try reflexivity.
    rewrite interp_bind, IH. destruct (ValueUnfold.unf _ _ _ _ _ _ _ r0) as [r'|]; [|reflexivity].
    cbn [interp]. destruct (ILLazyMachine.is_bot r'); [reflexivity|]. rewrite interp_bind, Ed. cbv zeta.
    destruct (ILLazyMachine.is_bot (dp r')); [reflexivity|]. rewrite interp_bind, Ea. reflexivity.
  - rewrite interp_bind, IH. destruct (ValueUnfold.unf _ _ _ _ _ _ _ sc) as [sc'|]; [|reflexivity].
    cbn [interp]. destruct (ILLazyMachine.is_bot sc'); [reflexivity|]. rewrite interp_bind, Ed. cbv zeta.
    destruct (ILLazyMachine.is_bot (dp sc')); [reflexivity|]. rewrite interp_bind, Ee. reflexivity.
  - rewrite interp_bind, IH. destruct (ValueUnfold.unf _ _ _ _ _ _ _ sc) as [sc'|]; [|reflexivity].
    cbn [interp]. destruct (ILLazyMachine.is_bot sc'); [reflexivity|]. rewrite interp_bind, Ed. cbv zeta.
    destruct (ILLazyMachine.is_bot (dp sc')); [reflexivity|]. rewrite interp_bind, Ee. reflexivity.
Qed.

Lemma interp_unf_p top n P v :
  interp top (fd top n) (unf_p evb (strip_lazy P) v) =
  VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (fd top n (Cul (strip_lazy P) x)))) (S n) P v.
Proof.
  apply interp_unf; [intros x; unfold dp_p, VGUnfold1.vskip; cbn [strip_lazy pp_P];
    destruct (VGUnfold1.vdnorm _ x); reflexivity| |]; intros; rewrite fd_ev; [apply Hev_apply|apply Hev_eval].
Qed.

Section LazyUnfold.
Variable (P : VGInstance.vprog).
Variable (top : forall c, eresult c).

Lemma ul_eq k v : fd top k (Cul (strip_lazy P) v) = vul_d k P v.
Proof.
  induction k as [|k IH] in v |- *; [reflexivity|].
  assert (Edp : forall w, VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (fd top k (Cul (strip_lazy P) x)))) (S k) P w =
                          VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P w)
    by (intros w; apply ValueUnfold.unf_ext; intros x; unfold VGUnfold1.vskip; cbv beta; rewrite IH; reflexivity).
  rewrite fd_S, Hf_ul. unfold ul_body. rewrite interp_bind, interp_unf_p, Edp. cbn [vul_d].
  destruct (VGUnfold1.vunf _ (S k) P v) as [w|].
  - cbn [interp]. destruct (ILLazyMachine.is_bot w); [reflexivity|]. cbn [interp]. exact (IH w).
  - cbn [interp]. rewrite (whnf_eq P top k v). destruct (VGWhnf.vwhnfc k P v) as [w'|]; [|reflexivity].
    rewrite interp_bind, interp_unf_p, Edp. destruct (VGUnfold1.vunf _ (S k) P w') as [w2|].
    + cbn [interp]. destruct (ILLazyMachine.is_bot w2); [reflexivity|]. cbn [interp]. exact (IH w2).
    + reflexivity.
Qed.

Lemma unfold1_eq n v : VGInstance.vp_delta P = false ->
  fd top n (Cunfold1 (strip_lazy P) v) = vunfold1_d n P v.
Proof.
  intros Hd. destruct n as [|k].
  - cbn [f_depth ebot strip_lazy pp_delta]. rewrite Hd. reflexivity.
  - assert (Edp : forall w, VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (fd top k (Cul (strip_lazy P) x)))) (S k) P w =
                            VGUnfold1.vunf (vdeep_d k P) (S k) P w)
      by (intros w; apply ValueUnfold.unf_ext; intros x; unfold vdeep_d, VGUnfold1.vskip; cbv beta; rewrite ul_eq; reflexivity).
    rewrite fd_S, Hf_unfold1. unfold unfold1_body. cbn [strip_lazy pp_delta]. rewrite Hd.
    rewrite interp_bind, interp_unf_p, Edp. cbn [vunfold1_d].
    destruct (VGUnfold1.vunf (vdeep_d k P) (S k) P v) as [w|]; [|reflexivity].
    cbn [interp]. destruct (ILLazyMachine.is_bot w); [reflexivity|]. cbn [interp].
    rewrite (ul_eq k w). destruct (vul_d k P w); reflexivity.
Qed.

End LazyUnfold.

(** The transfer U7d/U7e use: a defined [Cunfold1] answer of [f_fuel N n]
    is, up to the readback, the lazy [vunfold1 n]'s ([VALUE_OPS.unfold1]
    of [LazyValueOperations]). *)
Theorem unfold1_transfer_lazy N n P v r :
  VGInstance.vp_delta P = false -> VGInstance.vp_fuel P = N ->
  f_fuel f ebot N n (Cunfold1 (strip_lazy P) v) = Some r ->
  exists r', VGUnfold1.vunfold1 n P v = Some r' /\ unfold1_rel r r'.
Proof.
  intros Hd HN E. unfold f_fuel in E. subst N.
  rewrite (unfold1_eq P _ n v Hd) in E.
  exact (vunfold1_d_transfer n n P v r (le_n n) E).
Qed.


(** *** The statements at [f_fuel] (what U7d/U7e use) *)



Theorem whnf_fuel_lazy N n P v : VGInstance.vp_fuel P = N ->
  f_fuel f ebot N n (Cwhnf (strip_lazy P) v) = VGWhnf.vwhnfc n P v.
Proof. intros _. apply whnf_eq. Qed.

Theorem apply_fuel_lazy N n P v vs : f_fuel f ebot N n (Capply (strip_lazy P) v vs) = VGOps.vapply n P v vs.
Proof. apply apply_eq_lazy. Qed.

Theorem plug_fuel_lazy N n P K h : f_fuel f ebot N n (Cplug (strip_lazy P) K h) = VGSteps.vplug n P K h.
Proof. apply plug_eq_lazy. Qed.

Theorem ul_fuel_lazy N k P v : VGInstance.vp_fuel P = N -> f_fuel f ebot N k (Cul (strip_lazy P) v) = vul_d k P v.
Proof. intros _. apply ul_eq. Qed.

Theorem unfold1_fuel_lazy N n P v : VGInstance.vp_delta P = false -> VGInstance.vp_fuel P = N ->
  f_fuel f ebot N n (Cunfold1 (strip_lazy P) v) = vunfold1_d n P v.
Proof. intros Hd _. apply unfold1_eq; exact Hd. Qed.

End Eq.
