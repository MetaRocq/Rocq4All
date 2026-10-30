(* Distributed under the terms of the MIT license. *)
(** * ValueTreeOps.v — the op table [otree] reads as the fuelled ops (WP-U7e)

    For every [VGInstance.vprog] [P] (lazy, or an eager program through
    [ValueTree.to_vg]) and every interpretation [top] of the [LTop] calls
    that runs the evaluator at the program's load fuel ([Htop]):
    - the tree fragments of [ValueTreeEngine.otree] interpret to the fuelled
      ops: [interp_pview] ([VGView.vview]), [interp_pinject]
      ([VGInject.vinject]), [interp_pdinject] ([VGDecl.vdinject]; also
      needs [top] on the cache's fallback entries, [Htop_dc]);
    - its plain readings are the fuelled ones: [pfresh], [phead_val],
      [plookup], [pfast] as functions (by computation), [pdecl_of]/[ptele]
      pointwise ([pdecl_of_eq], [ptele_eq]: the fallback entry's
      declaration and telescope context do not read its suspensions).
    Then the concrete body: [ebody_*] (the [Hf_*] hypotheses of U7b/U7c/U7d,
    all by [reflexivity]), [ebody_eval]/[ebody_apply] (U7b's literal
    equalities at every [top]), [top_eval], [top_dc_entry] (the [LTop]
    interpretation at load fuel [N]). *)
From Stdlib Require Import List Arith Lia PArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From IL2 Require Thunk IL ILRed ILMachine ILLazyMachine ILLazyTree GIdx.
From MetaRocq.Lazy Require LazyIndex LazyFront LazyReadback ValueDepth ValueDeclCache ValueSpec VGInstance VGView VGInject
  VGDecl VGSteps VGOps.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel ValueCall VGTree ValueDriverTree ValueTreeEngine.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. The body: its equations *)

Lemma ebody_ev : ILLazyTree.ev_agrees ebody.
Proof. intros F mr c. reflexivity. Qed.

Lemma ebody_eval top n F mr G t env args :
  f_depth ebody ebot top n (Cev F mr (Eeval G t env args)) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G t env args.
Proof. exact (ILLazyTree.ev_depth_eq ebody ebody_ev F mr top n (Eeval G t env args)). Qed.

Lemma ebody_apply top n F mr G v args :
  f_depth ebody ebot top n (Cev F mr (Eapply G v args)) = ILLazyMachine.apply F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G v args.
Proof. exact (ILLazyTree.ev_depth_eq ebody ebody_ev F mr top n (Eapply G v args)). Qed.

(** E2-il2: a global slot's run, one step above its code's evaluation. *)
Lemma ebody_geval top n F mr G gcode g :
  f_depth ebody ebot top n (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred n) G (gcode g) [] [].
Proof. rewrite (ILLazyTree.ev_depth_eq ebody ebody_ev F mr top n (Egeval G gcode g)). apply ILLazyMachine.M.geval_def. Qed.

Lemma ebody_dr U oracle m P c : ebody (Cdr U oracle m P c) = drbody otree U oracle m P c.
Proof. reflexivity. Qed.

(** The [LTop] interpretation at the load fuel [N]. *)
Lemma top_eval N F mr G c env :
  f_top ebody ebot N N (Cev F mr (Eeval G c env [])) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none N G c env [].
Proof.
  exact (VGTree.f_fuel_top_eval ebody ebody_eval N F mr G c env []).
Qed.

Lemma top_geval N F mr G gcode g :
  f_top ebody ebot N N (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred N) G (gcode g) [] [].
Proof. destruct N as [|N]; cbn [f_top]; [cbn [Nat.pred]; rewrite ILLazyMachine.M.eval_0; reflexivity|apply ebody_geval]. Qed.

Lemma top_dc_entry N decls P0 F mr G h : 3 <= N ->
  f_top ebody ebot N N (Cdc decls P0 F mr G (DQentry h)) = ValueDeclCache.mk_entry decls P0 (VGInstance.vsusp0 F mr N G) h.
Proof.
  intros HN. destruct N as [|[|[|n]]]; [lia|lia|lia|].
  exact (VGTree.f_top_dc_entry ebody (fun _ _ _ _ _ _ => eq_refl) ebody_eval
    n (S (S (S n))) decls P0 F mr G h ltac:(lia)).
Qed.

(** ** 2. The table, read on a [VGInstance] program *)

Section Readings.
Import ILLazyMachine ValueSpec.
Context (P : VGInstance.vprog) (top r : forall c, eresult c).
Hypothesis Htop : forall F mr G c env, top (Cev F mr (Eeval G c env [])) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (VGInstance.vp_fuel P) G c env [].
Local Abbreviation Q := (strip_lazy P).

Lemma interp_psusp c env : interp top r (psusp_t Q c env) = VGView.vsusp P c env.
Proof. cbn [psusp_t interp lsel]. rewrite Htop. reflexivity. Qed.

Lemma interp_pclos k c env : interp top r (pclos_t Q k c env) = VGView.vclos P k c env.
Proof. destruct k; [apply interp_psusp|reflexivity]. Qed.

Lemma interp_patom_view g args acc : interp top r (patom_view_t Q g args acc) = VGView.atom_view P g args acc.
Proof.
  unfold patom_view_t, VGView.atom_view. cbn [strip_lazy pp_P pp_ctx].
  destruct (GIdx.gidx_leb _ g); [reflexivity|].
  destruct (LazyFront.tb_atom_of _ g); reflexivity.
Qed.

Lemma interp_pfix_vals mfix rho : interp top r (pfix_vals_t Q mfix rho) = VGView.fix_vals P mfix rho.
Proof.
  unfold pfix_vals_t, VGView.fix_vals. rewrite interp_map. apply map_ext.
  intros [[[na ty] ra] b]. rewrite interp_bind, interp_psusp, interp_bind, interp_pclos. reflexivity.
Qed.

Lemma interp_pcase_pred ci pars pr brs rho : interp top r (pcase_pred_t Q ci pars pr brs rho) = VGView.case_pred P ci pars pr brs rho.
Proof. unfold pcase_pred_t, VGView.case_pred. destruct #|IL.ci_pnames ci|; [apply interp_psusp|reflexivity]. Qed.

Lemma interp_pcase_frame ci pars pr brs rho : interp top r (pcase_frame_t Q ci pars pr brs rho) = VGView.case_frame P ci pars pr brs rho.
Proof.
  unfold pcase_frame_t, VGView.case_frame. cbn [strip_lazy pp_P].
  destruct (LazyFront.tb_inst_of _ _) as [u o].
  rewrite interp_bind, interp_map. erewrite map_ext by (intros p; apply interp_psusp).
  destruct (VGView.split_pars o _) as [pv pinv].
  rewrite interp_bind, interp_pcase_pred, interp_bind, interp_map.
  erewrite map_ext by (intros br; rewrite interp_bind, interp_pclos; reflexivity).
  reflexivity.
Qed.

Lemma interp_pcase_head ci pars pr sc brs rho : interp top r (pcase_head_t Q ci pars pr sc brs rho) = VGView.case_head P ci pars pr sc brs rho.
Proof. unfold pcase_head_t, VGView.case_head. rewrite interp_bind, interp_pcase_frame. destruct (VGView.case_frame _ _ _ _ _ _); reflexivity. Qed.

Lemma interp_ppap_dom v : interp top r (ppap_dom_t Q v) = VGView.pap_dom P v.
Proof.
  unfold ppap_dom_t, VGView.pap_dom.
  destruct v as [| [] args [] | | | | | |]; try reflexivity.
  - destruct (LazyReadback.drop_lams _ _); try reflexivity. apply interp_psusp.
  - destruct (nth_error _ _); [|reflexivity]. destruct (LazyReadback.drop_lams _ _); try reflexivity. apply interp_psusp.
Qed.

Lemma interp_pspine : forall v acc, interp top r (pspine_t Q v acc) = VGView.vspine P v acc.
Proof.
  fix IH 1. intros v acc.
  destruct v as [t rho|f args skip|mfix rho i|ope th|rr np bt prho fs|na vA vB|a args|]; cbn [pspine_t VGView.vspine].
  - destruct t; try reflexivity. rewrite interp_bind, interp_psusp. reflexivity.
  - destruct f; try reflexivity; destruct skip; try reflexivity.
    + destruct (LazyReadback.drop_lams _ _); try reflexivity. rewrite interp_bind, interp_ppap_dom. reflexivity.
    + destruct (nth_error _ _); [|reflexivity]. destruct (LazyReadback.drop_lams _ _); try reflexivity.
      rewrite interp_bind, interp_ppap_dom. reflexivity.
    + rewrite interp_bind, interp_pfix_vals. reflexivity.
  - rewrite interp_bind, interp_pfix_vals. reflexivity.
  - reflexivity.
  - cbn [strip_lazy pp_P]. destruct (LazyFront.tb_ctor_of _ rr) as [[i k] u].
    rewrite interp_bind, interp_map. erewrite map_ext by (intros p; apply interp_psusp). reflexivity.
  - reflexivity.
  - destruct a as [g|r0|w|na b0 A0 t0 rho|r0 fp|p w|ci pars pr w brs rho|w]; cbn [pspine_t VGView.vspine].
    + apply interp_patom_view.
    + cbn [strip_lazy pp_P]. destruct (LazyFront.tb_ctor_of _ r0) as [[i k] u]. reflexivity.
    + apply IH.
    + reflexivity.
    + destruct fp as [|f0 pre b| | | | | |]; try apply IH. destruct f0; try apply IH. destruct b; try apply IH.
      destruct (ILRed.fix_rel_ok _ _); [apply IH|]. rewrite interp_bind, interp_pfix_vals. reflexivity.
    + apply IH.
    + unfold pfrozen. cbn [strip_lazy pp_P]. change (snd (LazyFront.tb_ind_of _ _)) with (VGView.frozen P ci).
      destruct (VGView.frozen P ci).
      * rewrite interp_bind, interp_pcase_head. reflexivity.
      * rewrite interp_bind, interp_pcase_frame. apply IH.
    + apply IH.
  - reflexivity.
Qed.

Lemma interp_pview w : interp top r (pview_t Q w) = VGView.vview P w.
Proof. apply interp_pspine. Qed.

Lemma interp_pinject d env t : interp top r (pinject_t Q d env t) = VGInject.vinject P d env t.
Proof.
  unfold pinject_t, VGInject.vinject, VGInject.icode, VGInstance.vtbd. cbn [strip_lazy pp_P pp_ctx pp_decls].
  destruct (_ && _ && _); [|reflexivity]. rewrite interp_bind, interp_psusp. reflexivity.
Qed.

(** The plain readings. *)
Lemma pfresh_eq : pfresh Q = VGInstance.vfresh P.
Proof. reflexivity. Qed.
Lemma phead_eq : phead_val Q = VGSteps.vhead_val P.
Proof. reflexivity. Qed.
Lemma plookup_eq : plookup Q = VGDecl.vlookup P.
Proof. reflexivity. Qed.
Lemma pfast_eq : (fun _ : pprog => pfast) Q = VGOps.vfast P.
Proof. reflexivity. Qed.
Lemma phandle_eq : phandle Q = VGDecl.vhandle P.
Proof. reflexivity. Qed.

Lemma pentry_decl h : ValueDeclCache.de_decl (pentry_pure Q h) = ValueDeclCache.de_decl (VGDecl.dentry_of P h).
Proof.
  unfold pentry_pure, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc pp_decls pp_P].
  destruct h as [r0|g].
  - destruct (LazyIndex.arr_get _ r0); [reflexivity|].
    unfold ValueDeclCache.mk_entry. destruct (LazyFront.tb_ctor_of _ r0) as [[i k] u]. reflexivity.
  - destruct (LazyIndex.arr_get _ g); [reflexivity|].
    unfold ValueDeclCache.mk_entry. destruct (LazyFront.tb_atom_of _ g); reflexivity.
Qed.

Lemma pentry_tel h : option_map fst (ValueDeclCache.de_tel (pentry_pure Q h)) = option_map fst (ValueDeclCache.de_tel (VGDecl.dentry_of P h)).
Proof.
  unfold pentry_pure, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc pp_decls pp_P].
  destruct h as [r0|g].
  - destruct (LazyIndex.arr_get _ r0); [reflexivity|].
    unfold ValueDeclCache.mk_entry, ValueDeclCache.de_tel. destruct (LazyFront.tb_ctor_of _ r0) as [[i k] u].
    cbn. destruct (TemplateConversion.template_constructor _ _ _) as [[md cd]|]; reflexivity.
  - destruct (LazyIndex.arr_get _ g); [reflexivity|].
    unfold ValueDeclCache.mk_entry, ValueDeclCache.de_tel. destruct (LazyFront.tb_atom_of _ g); try reflexivity.
    all: cbn; destruct (TemplateConversion.template_inductive _ _) as [[md id]|]; reflexivity.
Qed.

Lemma pentry_rec h : option_map fst (ValueDeclCache.de_rec (pentry_pure Q h)) = option_map fst (ValueDeclCache.de_rec (VGDecl.dentry_of P h)).
Proof.
  unfold pentry_pure, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc pp_decls pp_P].
  destruct h as [r0|g].
  - destruct (LazyIndex.arr_get _ r0); [reflexivity|].
    unfold ValueDeclCache.mk_entry, ValueDeclCache.de_rec. destruct (LazyFront.tb_ctor_of _ r0) as [[i k] u]. reflexivity.
  - destruct (LazyIndex.arr_get _ g); [reflexivity|].
    unfold ValueDeclCache.mk_entry, ValueDeclCache.de_rec. destruct (LazyFront.tb_atom_of _ g); try reflexivity.
    all: cbn; destruct (TemplateConversion.template_inductive _ _) as [[md id]|]; [|reflexivity].
    all: destruct (ValueDeclCache.E.ind_ctors id); reflexivity.
Qed.

Lemma pdecl_of_eq w : pdecl_of Q w = VGDecl.vdecl_of P w.
Proof.
  unfold pdecl_of, VGDecl.vdecl_of. rewrite phandle_eq. destruct (VGDecl.vhandle P w); [|reflexivity].
  rewrite pentry_decl. reflexivity.
Qed.

Lemma ptele_eq rf : ptele Q rf = VGDecl.vtele P rf.
Proof.
  unfold ptele, VGDecl.vtele. rewrite phandle_eq.
  destruct rf as [w|w|w|w|w p]; try reflexivity;
    destruct (VGDecl.vhandle P w) as [[]|]; try reflexivity; first [apply pentry_tel|apply pentry_rec].
Qed.

(** The fragments over the cache: also the fallback entries at [top]. *)
Hypothesis Htop_dc : forall h, top (Cdc (VGInstance.vp_decls P) (VGInstance.vp_P P) (VGInstance.vF P)
    (LazyFront.lp_mr (VGInstance.vp_P P)) (VGInstance.vp_G P) (DQentry h)) =
  ValueDeclCache.mk_entry (VGInstance.vp_decls P) (VGInstance.vp_P P) (VGDecl.dsusp P) h.

Lemma interp_pentry h : interp top r (pentry_t Q h) = VGDecl.dentry_of P h.
Proof.
  unfold pentry_t, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc].
  destruct h as [r0|g].
  - destruct (LazyIndex.arr_get _ r0); [reflexivity|]. cbn [interp lsel]. rewrite <- Htop_dc. reflexivity.
  - destruct (LazyIndex.arr_get _ g); [reflexivity|]. cbn [interp lsel]. rewrite <- Htop_dc. reflexivity.
Qed.

Lemma interp_pdcode rf j : interp top r (pdcode_t Q rf j) = VGDecl.vdcode P rf j.
Proof.
  unfold pdcode_t, VGDecl.vdcode. rewrite phandle_eq.
  destruct rf as [w|w|w|w|w p]; destruct (VGDecl.vhandle P w) as [[]|]; try reflexivity;
    try (destruct j; reflexivity);
    try (rewrite interp_bind, interp_pentry; reflexivity).
  all: destruct j; [rewrite interp_bind, interp_pentry; reflexivity|reflexivity].
Qed.

Lemma interp_pdc_use dc d env : interp top r (pdc_use_t Q dc d env) = VGDecl.dc_use P dc d env.
Proof.
  unfold pdc_use_t, VGDecl.dc_use. destruct dc as [t [[[k c] os]|]]; [|apply interp_pinject].
  destruct (Nat.eqb _ _); [|apply interp_pinject].
  destruct env, os; try reflexivity; rewrite interp_bind, interp_psusp; reflexivity.
Qed.

Lemma interp_pdinject rf j d env : interp top r (pdinject_t Q rf j d env) = VGDecl.vdinject P rf j d env.
Proof.
  unfold pdinject_t, VGDecl.vdinject. rewrite interp_bind, interp_pdcode.
  destruct (VGDecl.vdcode P rf j); [apply interp_pdc_use|reflexivity].
Qed.

End Readings.
