(* Distributed under the terms of the MIT license. *)
(** * OriginSyntacticNb.v — the origin lemma for the non-block fragment
      (W2-WIRING-PLAN §3 item 3, packet F1b / urp-cnb)

    [origin_gen_cnb]: a [TemplateRedNb.red1t_cnb] step of the erasure of a
    ready term lifts to a [Red1aNb.red1a_nb] step.  A copy of
    [OriginSyntactic.origin_gen] ([red1t] → [red1t_cnb], [red1a] →
    [red1a_nb], [ra_*] → [rn_*]) without the cases [red1t_cnb] does not
    have ([rt_cofix_proj], [rt_fix_ty]/[_body], [rt_cofix_ty]/[_body]);
    the cofixpoint-free copy uses no cofixpoint lemma. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
  PCUICLiftSubst PCUICOnOne PCUICContextSubst PCUICSigmaCalculus PCUICTyping PCUICEquality.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec TemplateRed.
From MetaRocq.Lazy Require StagedAgree.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Lazy Require Import OriginSyntactic TemplateRedNb Red1aNb.

(** ** [red1a_nb] along a spine *)

Section Red1aNbSpine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Lemma rnb_mkApps_l Γ f f' l :
  red1a_nb Σ Γ f f' -> red1a_nb Σ Γ (mkApps f l) (mkApps f' l).
Proof.
  induction l as [|x l ih] in f, f' |- *; cbn; intro step; [exact step|].
  apply ih. unfold mkApp. apply rn_app_l. exact step.
Qed.

Lemma rnb_mkApps_r Γ h s1 x s2 v :
  red1a_nb Σ Γ x.(aa_arg) v ->
  red1a_nb Σ Γ (mkApps h (s1 ++ x :: s2)) (mkApps h (s1 ++ tred_set_arg x v :: s2)).
Proof.
  intro step. rw !mkApps_app. cbn [mkApps]. apply rnb_mkApps_l.
  unfold mkApp, tred_set_arg. cbn. apply rn_app_r. exact step.
Qed.
End Red1aNbSpine.

Section OriginNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Theorem origin_gen_cnb Γt raw raw' : red1t_cnb decls Γt raw raw' ->
  forall Γ t, bodies_agree Γt (trans_local Γ) -> trans t = raw -> origin_ready Σ t ->
  ∑ u, (trans u = raw') × red1a_nb Σ Γ t u.
Proof.
  induction 1 as [Γt na A b a args|Γt na b A t|Γt i d body nth body_eq|Γt c u cb body found body_eq
    |Γt ci p c u args brs md id cd br fields values found relevant ctor branch fields_eq npars values_eq
    |Γt mfix idx args narg fn arg unfolded selected constructor relevant
    |Γt p u args arg selected
    |Γt na A A' B r IH|Γt na A B B' r IH|Γt na A A' t r IH|Γt na A t t' r IH
    |Γt na b b' A t r IH|Γt na b A A' t r IH|Γt na b A t t' r IH
    |Γt f f' args r IH|Γt f l1 a a' l2 r IH
    |Γt ci p l1 a a' l2 c brs params r IH|Γt ci p l1 a a' l2 c brs indices r IH
    |Γt ci p md id Δ ret' c brs found context r IH|Γt ci p c c' brs r IH
    |Γt ci p c l1 br b' l2 md id cd Δ found ctor context r IH
    |Γt p c c' r IH];
    intros Γ t0 agree e ready.
  - (* beta *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      exact (tred_head_contradiction e ltac:(discriminate) eq_refl).
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (tred_lambda_inv eh) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]].
    destruct sp as [|x sp]; [discriminate|]. cbn [map] in esp. injection esp as ea eargs.
    exists (mkApps (b0 {0 := x.(aa_arg)}) sp). split.
    + rw trans_mkApps tred_trans_subst. cbn [map]. now rw ea eargs.
    + cbn [mkApps]. apply rnb_mkApps_l. unfold mkApp. apply rn_beta.
  - (* zeta *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]].
    exists (t1 {0 := b0}). split; [now rw tred_trans_subst|]. apply rn_zeta.
  - (* rel *)
    rw (tred_rel_inv e).
    destruct (nth_error Γ i) as [decl|] eqn:nthΓ.
    2:{ exfalso. pose proof (Forall2_length agree) as size. rw trans_local_length in size.
        apply nth_error_None in nthΓ. pose proof (nth_error_Some_length nth) as bound.
        unfold Ast.Env.context, Ast.Env.context_decl in *. lia. }
    assert (same : d.(TemplateBasicAst.decl_body) = (trans_decl decl).(TemplateBasicAst.decl_body)).
    { destruct (Forall2_nth_error_Some_l _ _ _ _ _ _ _ nth agree) as [d' [nth' same]].
      unfold trans_local in nth'. rw nth_error_map nthΓ in nth'. injection nth' as <-. exact same. }
    rw body_eq in same. unfold trans_decl in same. cbn in same.
    destruct (decl_body decl) as [b0|] eqn:bodyΓ; cbn in same; [|discriminate].
    injection same as ->.
    exists (lift0 (S i) b0). split; [now rw tred_trans_lift|]. eapply rn_rel; eassumption.
  - (* delta *)
    rw (tred_const_inv e).
    destruct (tred_constant_trans translated found) as [cb0 [declared <-]].
    cbn in body_eq. destruct (cst_body cb0) as [b0|] eqn:body0; cbn in body_eq; [|discriminate].
    injection body_eq as <-.
    exists (b0@[u]). split; [now rw tred_trans_subst_instance|]. eapply rn_delta; eassumption.
  - (* iota *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [ec ->]]]]]].
    inversion ready; subst.
    destruct (tred_construct_scrutinee (Σ := Σ) (c := c0) ltac:(assumption) (eq_sym ec)) as [nargs [-> <-]].
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [ectors [erel _]].
    rw erel in relevant.
    rw ectors nth_error_map in ctor.
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:ctor0; cbn in ctor; [|discriminate].
    injection ctor as <-.
    rw nth_error_map in branch.
    destruct (nth_error brs0 c) as [br0|] eqn:branch0; cbn in branch; [|discriminate].
    injection branch as <-.
    cbn [tred_erased_predicate tred_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in fields_eq |- *.
    pose proof (tred_branch_context_trans block _ _ _ _ _ fields_eq) as efields.
    match goal with H : case_shape_ready _ _ _ |- _ =>
      pose proof (H mdecl idecl declared relevant c br0 cdecl branch0 ctor0) as shape end.
    change (case_branch_context_gen (ci_ind ci) mdecl (pparams p0) (puinst p0) (map decl_name (bcontext br0)) cdecl)
      with (case_branch_context (ci_ind ci) mdecl p0 (forget_types (bcontext br0)) cdecl) in efields.
    rw (case_branch_context_eq shape) in efields. subst fields.
    rw -map_skipn tred_context_values_trans in values_eq.
    destruct (make_context_subst _ _ _) as [s|] eqn:made; cbn in values_eq; [|discriminate].
    injection values_eq as <-.
    pose proof (make_context_subst_spec _ _ _ made) as sub. rw List.rev_involutive in sub.
    exists (iota_red ci.(ci_npar) p0 nargs br0). split.
    + unfold iota_red. rw -(context_subst_subst_expand_lets _ _ _ _ _ sub). now rw tred_trans_subst.
    + eapply rn_iota; try eassumption.
      pose proof (context_subst_length2 sub) as size.
      rw length_skipn /inst_case_branch_context inst_case_context_assumptions in size.
      rw length_map in npars. lia.
  - (* fix *)
    pose proof ready as ready_t0.
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      exact (tred_head_contradiction e ltac:(discriminate) eq_refl).
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (tred_fix_inv eh) as [mfix0 [-> ->]].
    destruct (ready_mkApps_inv ready) as [_ ready_args].
    rw tred_trans_unfold_fix in unfolded.
    destruct (unfold_fix mfix0 idx) as [[narg0 fn0]|] eqn:uf; cbn in unfolded; [|discriminate].
    injection unfolded as <- <-.
    rw -esp nth_error_map in selected.
    destruct (nth_error sp narg0) as [x|] eqn:sel; cbn in selected; [|discriminate].
    injection selected as <-.
    pose proof (All_nth_error _ _ _ _ _ ready_args sel) as ready_x. cbn in ready_x.
    rw tred_construct_head_trans (ready_construct_head ready_x) in constructor.
    destruct sp as [|y sp']; [destruct narg0; discriminate|].
    pose proof (ready_top_fix ready_t0 (isApp_mkApps_cons _ _ _)) as fixready.
    pose proof uf as uf'. unfold unfold_fix in uf'.
    destruct (nth_error mfix0 idx) as [dd|] eqn:nd; [|discriminate]. injection uf' as rarg_eq _.
    rw -rarg_eq in sel.
    pose proof (fixready mfix0 idx (y :: sp') dd x eq_refl nd sel relevant) as rel.
    exists (mkApps fn0 (y :: sp')). split.
    + rw trans_mkApps. now rw esp.
    + eapply rn_fix; try eassumption.
      * unfold is_constructor. rw nth_error_map -rarg_eq sel. exact constructor.
      * now rw -rarg_eq.
  - (* proj *)
    destruct (tred_proj_inv e) as [u0 [pars [s [c0 [-> ec]]]]].
    inversion ready; subst.
    destruct (tred_construct_scrutinee (Σ := Σ) (c := c0) ltac:(assumption) (eq_sym ec)) as [nargs [-> <-]].
    rw nth_error_map in selected.
    destruct (nth_error nargs (proj_npars p + proj_arg p)) as [a0|] eqn:sel; cbn in selected; [|discriminate].
    injection selected as <-.
    exists a0. split; [reflexivity|]. eapply rn_proj; eassumption.
  - (* prod_l *)
    destruct (tred_prod_inv e) as [sA [sB [A0 [B0 [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProd na sA sB v B0). split; [cbn; now rw ev|]. now apply rn_prod_l.
  - (* prod_r *)
    destruct (tred_prod_inv e) as [sA [sB [A0 [B0 [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vass na sA A0) B0 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProd na sA sB A0 v). split; [cbn; now rw ev|]. now apply rn_prod_r.
  - (* lam_l *)
    destruct (tred_lambda_inv e) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLambda na sA sB v B0 b0). split; [cbn; now rw ev|]. now apply rn_lam_l.
  - (* lam_r *)
    destruct (tred_lambda_inv e) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vass na sA A0) b0 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLambda na sA sB A0 B0 v). split; [cbn; now rw ev|]. now apply rn_lam_r.
  - (* let_d *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH Γ b0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA v A0 t1 B0). split; [cbn; now rw ev|]. now apply rn_let_d.
  - (* let_ty *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA b0 v t1 B0). split; [cbn; now rw ev|]. now apply rn_let_ty.
  - (* let_b *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vdef na sA b0 A0) t1 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA b0 A0 v B0). split; [cbn; now rw ev|]. now apply rn_let_b.
  - (* app_l *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      apply tred_mkApps_tApp_inv in e; [|reflexivity]; destruct e as [<- _]; inversion r.
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (ready_mkApps_inv ready) as [ready_h _].
    destruct (IH Γ h agree eh ready_h) as [v [ev step]].
    exists (mkApps v sp). split; [rw trans_mkApps; now rw ev esp|].
    now apply rnb_mkApps_l.
  - (* app_r *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (ready_mkApps_inv ready) as [ready_h ready_sp].
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    + (* an inductive node: the argument is the node's or the spine's *)
      cbn [trans] in e. rw AstUtils.mkApps_app in e.
      apply tred_mkApps_tApp_inv in e; [|reflexivity]. destruct e as [<- e].
      inversion ready_h; subst.
      destruct (tred_app_split _ _ _ _ _ e) as [[k [el ->]]|[k [esp ->]]].
      * destruct (tred_map_split _ _ _ _ _ el) as [n1 [y [n2 [-> [<- [ey <-]]]]]].
        destruct (All_app X) as [_ ready_y]. inversion ready_y; subst.
        destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tInd i u (n1 ++ v :: n2)) sp). split.
        -- rw trans_mkApps. cbn [trans]. rw AstUtils.mkApps_app !map_app /= -app_assoc /= ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- apply rnb_mkApps_l. apply rn_ind_arg. now apply tred_OnOne2_middle.
      * destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
        destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
        destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tInd i u l) (s1 ++ tred_set_arg x v :: s2)). split.
        -- rw tred_trans_spine_set. cbn [trans]. rw AstUtils.mkApps_app -app_assoc ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- now apply rnb_mkApps_r.
    + (* a constructor node *)
      cbn [trans] in e. rw AstUtils.mkApps_app in e.
      apply tred_mkApps_tApp_inv in e; [|reflexivity]. destruct e as [<- e].
      inversion ready_h; subst.
      destruct (tred_app_split _ _ _ _ _ e) as [[k' [el ->]]|[k' [esp ->]]].
      * destruct (tred_map_split _ _ _ _ _ el) as [n1 [y [n2 [-> [<- [ey <-]]]]]].
        destruct (All_app X) as [_ ready_y]. inversion ready_y; subst.
        destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tConstruct i k u (n1 ++ v :: n2)) sp). split.
        -- rw trans_mkApps. cbn [trans]. rw AstUtils.mkApps_app !map_app /= -app_assoc /= ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- apply rnb_mkApps_l. apply rn_construct_arg. now apply tred_OnOne2_middle.
      * destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
        destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
        destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tConstruct i k u l) (s1 ++ tred_set_arg x v :: s2)). split.
        -- rw tred_trans_spine_set. cbn [trans]. rw AstUtils.mkApps_app -app_assoc ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- now apply rnb_mkApps_r.
    + (* any other head: the argument is the spine's *)
      destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
      destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
      destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
      destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
      exists (mkApps h (s1 ++ tred_set_arg x v :: s2)). split.
      * rw tred_trans_spine_set ev. apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
      * now apply rnb_mkApps_r.
  - (* case_par *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    cbn in params. destruct (tred_map_split _ _ _ _ _ params) as [n1 [y [n2 [ep [<- [<- <-]]]]]].
    rw ep in X0. destruct (All_app X0) as [_ ready_y]. inversion ready_y; subst.
    destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci (set_pparams p0 (n1 ++ v :: n2)) c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_pparams, set_pparams. cbn.
      rw map_app /= ev. reflexivity.
    + apply rn_case_par. rw ep. now apply tred_OnOne2_middle.
  - (* case_ind *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    cbn in indices. injection indices as indices.
    destruct (tred_map_split _ _ _ _ _ indices) as [n1 [y [n2 [ep [<- [<- <-]]]]]].
    rw ep in X1. destruct (All_app X1) as [_ ready_y]. inversion ready_y; subst.
    destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci {| pparams := p0.(pparams); pindices := n1 ++ v :: n2; psort := p0.(psort);
      puinst := p0.(puinst); pcontext := p0.(pcontext); preturn := p0.(preturn) |} c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_pinvert. cbn.
      rw map_app /= ev. reflexivity.
    + apply rn_case_ind. rw ep. now apply tred_OnOne2_middle.
  - (* case_ret *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    pose proof (tred_predicate_context_agree block ci idecl id p0 Δ eq_refl body context) as agreeΔ.
    destruct (IH (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p0) p0.(preturn)
      (tred_agree_app _ _ _ _ agreeΔ agree) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci (set_preturn p0 v) c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_preturn, set_preturn. cbn.
      rw ev. reflexivity.
    + eapply rn_case_ret; eassumption.
  - (* case_scr *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH Γ c0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci p0 v brs0). split; [rw tred_trans_case; now rw ev|]. now apply rn_case_scr.
  - (* case_br *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ebrs]]]]]]. inversion ready; subst.
    destruct (tred_map_split _ _ _ _ _ (eq_sym ebrs)) as [b1 [bb [b2 [-> [<- [<- <-]]]]]].
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [ectors _].
    rw length_map ectors nth_error_map in ctor.
    destruct (nth_error (ind_ctors idecl) #|b1|) as [cdecl|] eqn:ctor0; cbn in ctor; [|discriminate].
    injection ctor as <-.
    cbn [tred_erased_predicate tred_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in context, IH |- *.
    pose proof (tred_branch_context_trans block _ _ _ _ _ context) as eΔ. subst Δ.
    match goal with H : All (fun br => origin_ready _ (bbody br)) _ |- _ =>
      destruct (All_app H) as [_ ready_b]; inversion ready_b; subst end.
    destruct (IH (Γ ,,, case_branch_context ci.(ci_ind) mdecl p0 (forget_types bb.(bcontext)) cdecl) bb.(bbody)
      (tred_agree_app _ _ _ _ (bodies_agree_refl _) agree) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci p0 c0 (b1 ++ {| bcontext := bb.(bcontext); bbody := v |} :: b2)). split.
    + rw !tred_trans_case map_app /=. unfold tred_erased_branch at 2. cbn. now rw ev.
    + assert (E : tCase ci p0 c0 (b1 ++ {| bcontext := bb.(bcontext); bbody := v |} :: b2) =
        tCase ci p0 c0 (firstn #|b1| (b1 ++ bb :: b2) ++ {| bcontext := bb.(bcontext); bbody := v |}
          :: skipn (S #|b1|) (b1 ++ bb :: b2))).
      { now rw tred_firstn_middle tred_skipn_middle. }
      rw E. eapply rn_case_br; try eassumption. apply tred_nth_middle.
  - (* proj_c *)
    destruct (tred_proj_inv e) as [u0 [pars [s [c0 [-> ->]]]]]. inversion ready; subst.
    destruct (IH Γ c0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProj p u0 pars s v). split; [cbn; now rw ev|]. now apply rn_proj_c.
Qed.

Theorem origin_syntactic_cnb Γ t raw' :
  origin_ready Σ t ->
  red1t_cnb decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a_nb Σ Γ t u.
Proof.
  intros ready step. exact (origin_gen_cnb _ _ _ step Γ t (bodies_agree_refl _) eq_refl ready).
Qed.
End OriginNb.
