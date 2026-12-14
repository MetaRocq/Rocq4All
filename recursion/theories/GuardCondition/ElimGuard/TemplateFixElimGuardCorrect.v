(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils MROption.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAnnotationSkeleton PCUICClosed PCUICInduction
  PCUICAstUtils PCUICNamelessDef PCUICTyping PCUICGuardSpecification PCUICSubstCongr
  PCUICSigmaCalculus PCUICLiftSubst PCUICConversionBoundary PCUICGlobalEnv
  PCUICCumulativitySpec PCUICUnivSubst PCUICAlphaAdmissible PCUICTelescopeWf
  PCUICUnivSubstitutionConv PCUICWeakeningEnvTyp PCUICCases PCUICInstDef PCUICWeakeningTyp
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine
  PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICAnnotatedBeta PCUICCtxInst
  PCUICSubstitution PCUICSubslet PCUICWfUniverses PCUICWeakeningEnv PCUICClosedTyp PCUICReflect
  PCUICEquality PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICAlphaCase
  PCUICNormalComplete PCUICNormalCertificate PCUICContextSelfInstantiation PCUICInstConv
  PCUICNormalComparisonInduction PCUICUnivSubstitutionConv PCUICComputationalNormalSound
  PCUICNormalSound.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateStagedEnvironment
  TemplateRecursiveWellformed TemplateConversionFoundations TemplateAnnotationCompleteness
  PCUICConversionCongruence TemplateElaborationCompleteness TemplateFixpointCompleteness
  TemplateConversionPartial TemplateConversionSplitNeutrals TemplateSyntaxEquality
  TemplateGuardSpecification TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Stdlib Require ssreflect ssrbool Lia.
From Equations.Prop Require DepElim.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require
  PCUICEliminators PCUICUniformParameters TemplateEliminators TemplateUniformParameters
  PCUICEliminatorsCorrect.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require
  PCUICSyntacticPositivityCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require PCUICFixElimGuard TemplateFixElimGuard
  PCUICFixElimGuardCorrect PCUICFixElimGuardEliminators.
From MetaRocq.Recursion.Specification Require RecursionHelpers.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.

(** Supporting proofs are grouped by the facts they establish. The guard
    correspondence theorems are at the end of the file. *)

Module SyntaxReadback.

Import utils.
Import config.
Import PCUICAst PCUICAnnotationSkeleton PCUICClosed PCUICInduction PCUICAstUtils
  PCUICNamelessDef PCUICTyping PCUICGuardSpecification PCUICSubstCongr.
Import PCUICNormalInjectivity.
Import TemplateConversionSimulations.

Import PCUICToTemplate.
Import ssreflect ssrbool.
Import DepElim.
Import PCUICEnvironment.

Local Definition placeholder := tSort Sort.type0.

Local Definition skeleton_app (head arg : term) :=
  tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 placeholder placeholder head arg.

Local Definition skeleton_context (names : list aname) : context :=
  map (fun binder => vass binder Sort.type0 placeholder) names.

(** Recover PCUIC's annotation skeleton from flattened Template syntax.
    Inductive and constructor spines become saturated nodes, while other
    spines become a sequence of ordinary applications. *)
Fixpoint recover_skeleton (t : Ast.term) : term :=
  let recover_def (definition : TemplateBasicAst.def Ast.term) : def sort term :=
    {| dname := definition.(TemplateBasicAst.dname);
       dtype := recover_skeleton definition.(TemplateBasicAst.dtype);
       dbody := recover_skeleton definition.(TemplateBasicAst.dbody);
       dsort := Sort.type0;
       rarg := definition.(TemplateBasicAst.rarg) |} in
  match t with
  | Ast.tRel n => tRel n
  | Ast.tVar id => tVar id
  | Ast.tEvar e args => tEvar e (map recover_skeleton args)
  | Ast.tSort s => tSort s
  | Ast.tCast value _ _ => recover_skeleton value
  | Ast.tProd binder domain codomain =>
      tProd binder Sort.type0 Sort.type0
        (recover_skeleton domain) (recover_skeleton codomain)
  | Ast.tLambda binder domain body =>
      tLambda binder Sort.type0 Sort.type0
        (recover_skeleton domain) placeholder (recover_skeleton body)
  | Ast.tLetIn binder value ty body =>
      tLetIn binder Sort.type0 (recover_skeleton value) (recover_skeleton ty)
        (recover_skeleton body) placeholder
  | Ast.tApp (Ast.tInd ind u) args =>
      tInd ind u (map recover_skeleton args)
  | Ast.tApp (Ast.tConstruct ind k u) args =>
      tConstruct ind k u (map recover_skeleton args)
  | Ast.tApp head args =>
      fold_left skeleton_app (map recover_skeleton args) (recover_skeleton head)
  | Ast.tConst kn u => tConst kn u
  | Ast.tInd ind u => tInd ind u []
  | Ast.tConstruct ind k u => tConstruct ind k u []
  | Ast.tCase info pred scrutinee branches =>
      let recovered_pred :=
        {| puinst := pred.(Ast.puinst);
           psort := Sort.type0;
           pparams := map recover_skeleton pred.(Ast.pparams);
           pindices := option_default (map recover_skeleton) pred.(Ast.pinvert) [];
           pcontext := skeleton_context pred.(Ast.pcontext);
           preturn := recover_skeleton pred.(Ast.preturn) |} in
      let recovered_branches := map (fun branch =>
        {| bcontext := skeleton_context branch.(Ast.bcontext);
           bbody := recover_skeleton branch.(Ast.bbody) |}) branches in
      tCase info recovered_pred (recover_skeleton scrutinee) recovered_branches
  | Ast.tProj p value =>
      tProj p Instance.empty [] Sort.type0 (recover_skeleton value)
  | Ast.tFix defs focus => tFix (map recover_def defs) focus
  | Ast.tCoFix defs focus => tCoFix (map recover_def defs) focus
  | Ast.tInt i => tInt i
  | Ast.tFloat f => tFloat f
  | Ast.tString s => tString s
  | Ast.tArray u values default ty =>
      tPrim (prim_array {| array_universe := u; array_value := map recover_skeleton values;
        array_default := recover_skeleton default; array_type := recover_skeleton ty |})
  end.

(** The Template application head indicates whether the arguments belong to
    a saturated global node. *)
Definition is_global_spine (t : Ast.term) : bool :=
  match t with
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ |
    Ast.tApp (Ast.tInd _ _) _ | Ast.tApp (Ast.tConstruct _ _ _) _ => true
  | _ => false
  end.

Lemma recover_skeleton_mkApp head arg :
  is_global_spine head = false ->
  recover_skeleton (Ast.mkApps head [arg]) =
  skeleton_app (recover_skeleton head) (recover_skeleton arg).
Proof.
  destruct head; try reflexivity; try discriminate.
  destruct head; try discriminate; cbn [Ast.mkApps recover_skeleton];
    now rw map_app fold_left_app.
Qed.


Fixpoint global_application_head (t : term) : bool :=
  match t with
  | tInd _ _ _ | tConstruct _ _ _ _ => true
  | tApp _ _ _ _ _ head _ => global_application_head head
  | _ => false
  end.

Lemma is_global_spine_mkApp head arg :
  is_global_spine (Ast.mkApps head [arg]) = is_global_spine head.
Proof.
  destruct head; reflexivity.
Qed.

Lemma global_application_head_trans t :
  is_global_spine (trans t) = global_application_head t.
Proof.
  induction t; cbn [trans global_application_head];
    try reflexivity; try now rw is_global_spine_mkApp.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

(** Ordinary applications must have a head distinct from the inductive and
    constructor nodes that already contain their arguments. The predicate
    examines just the fields retained by annotation erasure. *)
Fixpoint recoverable_spines (t : term) : bool :=
  let recoverable_def := test_def recoverable_spines recoverable_spines in
  match t with
  | tEvar _ args | tInd _ _ args | tConstruct _ _ _ args =>
      forallb recoverable_spines args
  | tProd _ _ _ A B | tLambda _ _ _ A _ B =>
      recoverable_spines A && recoverable_spines B
  | tLetIn _ _ value A body _ =>
      recoverable_spines value && recoverable_spines A && recoverable_spines body
  | tApp _ _ _ _ _ head arg =>
      negb (global_application_head head) &&
      recoverable_spines head && recoverable_spines arg
  | tCase _ pred scrutinee branches =>
      forallb recoverable_spines pred.(pparams) &&
      forallb recoverable_spines pred.(pindices) &&
      recoverable_spines pred.(preturn) &&
      recoverable_spines scrutinee &&
      forallb (fun branch => recoverable_spines branch.(bbody)) branches
  | tProj _ _ _ _ value => recoverable_spines value
  | tFix defs _ | tCoFix defs _ => forallb recoverable_def defs
  | tPrim p => test_prim recoverable_spines p
  | _ => true
  end.

Local Lemma map_agrees {A B} (f g : A -> B) values :
  All (fun x => f x = g x) values -> map f values = map g values.
Proof. induction 1; cbn; congruence. Qed.

Lemma recover_skeleton_trans t :
  recoverable_spines t ->
  recover_skeleton (trans t) = annotation_skeleton t.
Proof.
  induction t using term_forall_list_ind;
    cbn [recoverable_spines recover_skeleton trans annotation_skeleton];
    try reflexivity.
  - intro args_ok. f_equal.
    rw map_map. apply map_agrees. solve_all.
  - move/andP => [domain codomain]. now rw (IHt1 domain) (IHt2 codomain).
  - move/andP => [domain body]. now rw (IHt1 domain) (IHt3 body).
  - move/andP => [/andP [value domain] body]. now rw (IHt1 value) (IHt2 domain) (IHt3 body).
  - move/andP => [/andP [head_kind head] arg].
    have raw_head : is_global_spine (trans t3) = false by
      now rw global_application_head_trans (negbTE head_kind).
    rw (recover_skeleton_mkApp _ _ raw_head).
    now rw (IHt3 head) (IHt4 arg).
  - intro args_ok. destruct args as [|arg args]; [reflexivity|].
    cbn [map Ast.mkApps recover_skeleton trans]. f_equal.
    change (map recover_skeleton (map trans (arg :: args)) =
      map annotation_skeleton (arg :: args)).
    rw map_map. apply map_agrees. solve_all.
  - intro args_ok. destruct args as [|arg args]; [reflexivity|].
    cbn [map Ast.mkApps recover_skeleton trans]. f_equal.
    change (map recover_skeleton (map trans (arg :: args)) =
      map annotation_skeleton (arg :: args)).
    rw map_map. apply map_agrees. solve_all.
  - move/andP => [/andP [/andP [/andP [params indices] return_ok] discr] branch_ok].
    rw IHt //.
    destruct X as [IHparams [IHindices [_ IHreturn]]].
    rw IHreturn //.
    assert (params' : map recover_skeleton (map trans p.(pparams)) = map annotation_skeleton p.(pparams)).
    { rw map_map. apply map_agrees. solve_all. }
    assert (indices' : map recover_skeleton (map trans p.(pindices)) = map annotation_skeleton p.(pindices)).
    { rw map_map. apply map_agrees. solve_all. }
    cbn [Ast.pinvert option_default]. rw params' indices'.
    unfold skeleton_context, erased_context. rw !map_map.
    f_equal. apply map_agrees. solve_all.
  - intro value. now rw IHt.
  - intro defs_ok. f_equal. rw map_map. apply map_agrees. solve_all.
    move/andP: b => [type_ok body_ok].
    unfold map_def_su. now rw (a0 type_ok) (b0 body_ok).
  - intro defs_ok. f_equal. rw map_map. apply map_agrees. solve_all.
    move/andP: b => [type_ok body_ok].
    unfold map_def_su. now rw (a0 type_ok) (b0 body_ok).
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [type_ih [default_ih values_ih]].
    move/andP => [/andP [values_ok default_ok] type_ok].
    change (tPrim (prim_array {| array_universe := u;
      array_type := recover_skeleton (trans ty);
      array_default := recover_skeleton (trans default);
      array_value := map recover_skeleton (map trans values) |}) =
      tPrim (prim_array {| array_universe := u;
        array_type := annotation_skeleton ty;
        array_default := annotation_skeleton default;
        array_value := map annotation_skeleton values |})).
    rw (type_ih type_ok) (default_ih default_ok). f_equal. f_equal. f_equal.
    rw map_map. apply map_agrees. solve_all.
Qed.

Lemma global_application_head_nl t :
  global_application_head (nl t) = global_application_head t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Local Lemma forallb_agrees {A} (f g : A -> bool) values :
  All (fun x => f x = g x) values -> forallb f values = forallb g values.
Proof. induction 1; cbn; congruence. Qed.

Lemma recoverable_spines_nl t :
  recoverable_spines (nl t) = recoverable_spines t.
Proof.
  induction t using term_forall_list_ind;
    cbn [nl recoverable_spines nl_predicate nl_branch];
    rw ?global_application_head_nl;
    autorewrite with map; try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now apply forallb_agrees.
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    cbn [nl_predicate nl_branch pparams pindices preturn bbody] in *.
    autorewrite with map.
    rw (forallb_agrees _ _ _ IHparams) (forallb_agrees _ _ _ IHindices) IHreturn IHt.
    f_equal. apply forallb_agrees. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_anon. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_anon. now solve_all.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => recoverable_spines (nl x)) values &&
      recoverable_spines (nl default) && recoverable_spines (nl ty) =
      forallb recoverable_spines values && recoverable_spines default && recoverable_spines ty).
    cbn in IHtype, IHdefault, IHvalues.
    now rw (forallb_agrees _ _ _ IHvalues) IHtype IHdefault.
Qed.

Lemma annotation_skeleton_nl t :
  annotation_skeleton (nl t) = nl (annotation_skeleton t).
Proof.
  have erase_context_nl Γ :
    erased_context (map (map_decl_anon nl) Γ) =
    map (map_decl_anon nl) (erased_context Γ).
  { unfold erased_context. now rw !map_map. }
  induction t using term_forall_list_ind;
    cbn [annotation_skeleton nl];
    try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now (rw !map_map; f_equal; apply map_agrees).
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    unfold nl_predicate. cbn [pparams pindices psort puinst pcontext preturn].
    rw IHt IHreturn erase_context_nl !map_map.
    pose proof (map_agrees _ _ _ IHparams) as params.
    pose proof (map_agrees _ _ _ IHindices) as indices.
    cbn in params, indices. rw params indices.
    f_equal. apply map_agrees. solve_all.
    unfold nl_branch. cbn [bcontext bbody]. now rw erase_context_nl b.
  - rw !map_map. f_equal. apply map_agrees. solve_all.
    unfold map_def_su, map_def_anon. cbn. now rw a b.
  - rw !map_map. f_equal. apply map_agrees. solve_all.
    unfold map_def_su, map_def_anon. cbn. now rw a b.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (tPrim (prim_array {| array_universe := u;
      array_type := annotation_skeleton (nl ty);
      array_default := annotation_skeleton (nl default);
      array_value := map annotation_skeleton (map nl values) |}) =
      tPrim (prim_array {| array_universe := u;
        array_type := nl (annotation_skeleton ty);
        array_default := nl (annotation_skeleton default);
        array_value := map nl (map annotation_skeleton values) |})).
    cbn in IHtype, IHdefault, IHvalues.
    rw IHtype IHdefault !map_map. now rw (map_agrees _ _ _ IHvalues).
Qed.

Local Lemma closed_template_apps depth head args :
  Ast.closedn depth (Ast.mkApps head args) =
  Ast.closedn depth head && forallb (Ast.closedn depth) args.
Proof.
  destruct args as [|arg args]; [cbn; now rw Bool.andb_true_r|].
  destruct head; cbn; try reflexivity.
  now rw forallb_app Bool.andb_assoc.
Qed.

Local Lemma closed_erased_context depth Γ :
  closedn_ctx depth (erased_context Γ) = true.
Proof.
  induction Γ as [|decl Γ ih]; [reflexivity|].
  cbn [erased_context map]. now rw closedn_ctx_cons ih.
Qed.

Local Lemma erased_context_length Γ : #|erased_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma closed_skeleton_trans t depth :
  closedn depth (annotation_skeleton t) = Ast.closedn depth (trans t).
Proof.
  induction t using term_forall_list_ind in depth |- *;
    cbn [annotation_skeleton trans];
    rw ?closed_template_apps;
    cbn [closedn Ast.closedn test_predicate_k Ast.test_predicate test_branch_k Ast.test_branch
      test_def TemplateBasicAst.test_def];
    rw ?closed_erased_context ?erased_context_length;
    autorewrite with map; try reflexivity;
    repeat (progress rw ?Bool.andb_true_r ?Bool.andb_true_l);
    try (now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4);
    try now (apply forallb_agrees; solve_all).
  - cbn [forallb]. now rw Bool.andb_true_r IHt3 IHt4.
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    unfold test_predicate_k, Ast.test_predicate.
    cbn [pparams pindices preturn pcontext Ast.pparams Ast.preturn Ast.pcontext Ast.pinvert option_default].
    autorewrite with map. rw erased_context_length closed_erased_context !Bool.andb_true_r IHreturn IHt.
    have params : forallb (fun x => closedn depth (annotation_skeleton x)) p.(pparams) =
        forallb (fun x => Ast.closedn depth (trans x)) p.(pparams).
    { apply forallb_agrees. now solve_all. }
    have indices : forallb (fun x => closedn depth (annotation_skeleton x)) p.(pindices) =
        forallb (fun x => Ast.closedn depth (trans x)) p.(pindices).
    { apply forallb_agrees. now solve_all. }
    rw params indices -!Bool.andb_assoc.
    rw (andbCA (forallb (fun x => Ast.closedn depth (trans x)) p.(pindices))
      (Ast.closedn (#|p.(pcontext)| + depth) (trans p.(preturn)))).
    do 5 f_equal. apply forallb_agrees. solve_all.
    unfold test_branch_k, Ast.test_branch. cbn [pparams bcontext bbody Ast.bcontext Ast.bbody].
    rw length_map erased_context_length closed_erased_context. exact (b _).
  - apply forallb_agrees. solve_all.
    unfold test_def, TemplateBasicAst.test_def, map_def_su. cbn. now rw a b.
  - apply forallb_agrees. solve_all.
    unfold test_def, TemplateBasicAst.test_def, map_def_su. cbn. now rw a b.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => closedn depth (annotation_skeleton x)) values &&
      closedn depth (annotation_skeleton default) && closedn depth (annotation_skeleton ty) =
      forallb (Ast.closedn depth) (map trans values) &&
      Ast.closedn depth (trans default) && Ast.closedn depth (trans ty)).
    rw IHtype IHdefault forallb_map. f_equal. f_equal.
    apply forallb_agrees. now solve_all.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Local Definition recoverable_judgment (Σ : global_env_ext) (_ : context) (j : judgment) :=
  Property1 Σ -> lift_wfb_term recoverable_spines j.

Local Definition recoverable_typing (Σ : global_env_ext) (_ : context) (t _ : term) :=
  Property1 Σ -> recoverable_spines t.

Local Lemma recoverable_application_head (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) Γ t na sa sb A B :
  typing Σ Γ t (tProd na sa sb A B) ->
  recoverable_spines t ->
  global_application_head t = false.
Proof.
  intro typed. pose proof (immediate := template_product_head_not_saturated wfΣ injectivity typed).
  destruct t; try contradiction; try reflexivity.
  cbn [recoverable_spines]. move/andP => [/andP [head_kind _] _].
  exact (negbTE head_kind).
Qed.

Local Lemma recoverable_ctx_inst (Σ : global_env_ext) Γ args Δ (hInj : Property1 Σ) :
  ctx_inst (Prop_conj typing recoverable_typing Σ) Γ args Δ ->
  forallb recoverable_spines args.
Proof.
  intro typed. apply ctx_inst_All in typed. apply All_forallb.
  eapply All_impl; [exact typed|]. intros x [T [_ ih]]. exact (ih hInj).
Qed.

Local Lemma recoverable_typed_defs (Σ : global_env_ext) Γ Δ defs (hInj : Property1 Σ) :
  All (on_def_type (recoverable_judgment Σ) Γ) defs ->
  All (on_def_body (recoverable_judgment Σ) Δ Γ) defs ->
  forallb (test_def recoverable_spines recoverable_spines) defs.
Proof.
  intros types bodies. apply All_forallb.
  eapply All_impl; [exact (All_prod _ _ _ _ types bodies)|].
  intros d [type_ok body_ok].
  unfold recoverable_judgment, on_def_type, on_def_body, lift_wfb_term in type_ok, body_ok.
  specialize (type_ok hInj). specialize (body_ok hInj).
  unfold test_def. apply/andP. split.
  - exact type_ok.
  - now move/andP: body_ok => [body_ok _].
Qed.

Local Lemma recoverable_typing_environment :
  env_prop recoverable_typing recoverable_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env; intros; unfold recoverable_typing, recoverable_judgment in *;
    try exact tt; try (intros; reflexivity).
  - destruct X as [term_ok [s [[_ type_ok] _]]].
    intro injective. unfold lift_wfb_term.
    apply/andP. split; [|exact (type_ok injective)].
    destruct j.(j_term); [exact (term_ok.2 injective)|reflexivity].
  - intro injective. cbn [recoverable_spines]. apply/andP; split.
    + exact (H0 injective).
    + exact (H1 injective).
  - intro injective. cbn [recoverable_spines]. apply/andP; split.
    + exact (H0 injective).
    + auto.
  - intro injective.
    pose proof (decl := H0 injective).
    cbn [recoverable_spines]. apply/andP; split; [exact decl|auto].
  - intro injective. cbn [recoverable_spines]. apply/andP; split; [|auto].
    apply/andP. split; [|auto].
    apply Bool.negb_true_iff.
    eapply recoverable_application_head; [exact wfΣ|exact injective|eassumption|auto].
  - intro injective. now eapply recoverable_ctx_inst.
  - intro injective. now eapply recoverable_ctx_inst.
  - intro injective. cbn [recoverable_spines].
    match goal with H : p.(pindices) = indices |- _ => rw H end.
    have arguments_ok : forallb recoverable_spines (p.(pparams) ++ indices)
      by eapply recoverable_ctx_inst; eassumption.
    rw forallb_app in arguments_ok.
    rw arguments_ok /=. clear arguments_ok.
    rw (H3 injective) (H7 injective).
    cbn. apply All_forallb.
    eapply All2i_All_right; [eassumption|].
    intros q source branch [_ [_ [[_ branch_ih] _]]].
    exact (branch_ih injective).
  - auto.
  - intro injective. eapply recoverable_typed_defs; eassumption.
  - intro injective. eapply recoverable_typed_defs; eassumption.
  - intro injective.
    rename X0 into parts.
    destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    depelim parts.
    cbn [recoverable_spines]. change ((forallb recoverable_spines values &&
      recoverable_spines default && recoverable_spines ty) = true).
    rw (hty injective) (hdef injective) !Bool.andb_true_r.
    apply All_forallb. eapply All_impl; [exact hvalue|].
    intros arg ih. exact (ih injective).
  - auto.
Qed.

(** A derivation determines application boundaries in the erased syntax.
    The definition types and bodies suffice for a fixpoint block. *)
Lemma typed_recoverable_spines (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) Γ t T :
  typing Σ Γ t T -> recoverable_spines t.
Proof.
  intro typed. exact ((recoverable_typing_environment Σ wfΣ Γ t T typed).2.2 injectivity).
Qed.

Lemma typed_definitions_recoverable_spines (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) Γ defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  recoverable_spines (tFix defs 0).
Proof.
  intros types bodies. apply All_forallb.
  eapply All_impl; [exact (All_prod _ _ _ _ types bodies)|].
  intros d [type_ok body_ok].
  unfold on_def_type, on_def_body, lift_typing0, lift_sorting in *.
  destruct type_ok as [_ [r [sorted _]]].
  destruct body_ok as [typed _].
  unfold test_def. apply/andP.
  split.
  - exact (typed_recoverable_spines Σ wfΣ injectivity _ _ _ sorted).
  - exact (typed_recoverable_spines Σ wfΣ injectivity _ _ _ typed).
Qed.
End Typing.

End SyntaxReadback.

Module GeneratedSpines.

Import utils MROption.
Import PCUICAst PCUICSigmaCalculus PCUICInduction PCUICAstUtils PCUICLiftSubst
  PCUICAnnotationSkeleton.
Import SyntaxReadback.
Import PCUICEliminators.
Import ssreflect ssrbool.

Import PCUICEnvironment OptionMonadNotation.

(** Erasure flattens applications with inductive or constructor heads. These
    lemmas show that the generated block can be read back uniquely from the
    erased application spines. The generator inserts relative heads and
    relocates declaration terms without changing their application heads. *)

Local Lemma global_application_head_rename f t :
  global_application_head (rename f t) = global_application_head t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Local Lemma forallb_agrees {A} (f g : A -> bool) values :
  All (fun x => f x = g x) values -> forallb f values = forallb g values.
Proof. induction 1; cbn; congruence. Qed.

Local Lemma recoverable_spines_rename f t :
  recoverable_spines (rename f t) = recoverable_spines t.
Proof.
  induction t using term_forall_list_ind in f |- *;
    cbn [rename recoverable_spines];
    rw ?global_application_head_rename;
    autorewrite with map; try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now (apply forallb_agrees; solve_all).
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    cbn [map_predicate_shift map_branch_shift pparams pindices preturn bbody].
    autorewrite with map.
    have param_ok : forallb (fun x => recoverable_spines (rename f x)) p.(pparams) =
      forallb recoverable_spines p.(pparams) by apply forallb_agrees; solve_all.
    have index_ok : forallb (fun x => recoverable_spines (rename f x)) p.(pindices) =
      forallb recoverable_spines p.(pindices) by apply forallb_agrees; solve_all.
    rw param_ok index_ok IHreturn IHt.
    f_equal. apply forallb_agrees. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def. now solve_all.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => recoverable_spines (rename f x)) values &&
      recoverable_spines (rename f default) && recoverable_spines (rename f ty) =
      forallb recoverable_spines values && recoverable_spines default && recoverable_spines ty).
    cbn in IHtype, IHdefault, IHvalues.
    rw IHtype IHdefault. f_equal. f_equal. apply forallb_agrees. now solve_all.
Qed.

Local Lemma recoverable_spines_lift n k t :
  recoverable_spines (lift n k t) = recoverable_spines t.
Proof. now rw lift_rename recoverable_spines_rename. Qed.

Local Lemma recoverable_spines_subst_rels positions k t :
  recoverable_spines (subst (map tRel positions) k t) = recoverable_spines t.
Proof.
  rw subst_inst_aux.
  have reindex : subst_fn (map tRel positions) ≐1 ren
    (fun i => option_default id (nth_error positions i) (i - #|positions|)).
  { intros i. unfold subst_fn, ren. rw nth_error_map length_map.
    now destruct (nth_error positions i). }
  rw (inst_ext (up k (subst_fn (map tRel positions))) _
    (up_ext k _ _ reindex) t).
  rw (inst_ext _ _ (ren_shiftn k _) t).
  now rw -rename_inst recoverable_spines_rename.
Qed.

Local Lemma global_application_head_subst_instance u t :
  global_application_head (subst_instance u t) = global_application_head t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Local Lemma recoverable_spines_subst_instance u t :
  recoverable_spines (subst_instance u t) = recoverable_spines t.
Proof.
  induction t using term_forall_list_ind;
    cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr PCUICAst.subst_instance_constr recoverable_spines] in *;
    rw ?global_application_head_subst_instance;
    autorewrite with map; try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now (apply forallb_agrees; solve_all).
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    cbn [map_predicate map_branch pparams pindices preturn bbody].
    autorewrite with map.
    rw (forallb_agrees _ _ _ IHparams) (forallb_agrees _ _ _ IHindices) IHreturn IHt.
    f_equal. apply forallb_agrees. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_su. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_su. now solve_all.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u' ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => recoverable_spines (subst_instance u x)) values &&
      recoverable_spines (subst_instance u default) && recoverable_spines (subst_instance u ty) =
      forallb recoverable_spines values && recoverable_spines default && recoverable_spines ty).
    cbn in IHtype, IHdefault, IHvalues.
    now rw (forallb_agrees _ _ _ IHvalues) IHtype IHdefault.
Qed.

Local Lemma global_application_head_annotation_skeleton t :
  global_application_head (annotation_skeleton t) = global_application_head t.
Proof. induction t; cbn; try reflexivity; assumption. Qed.

Lemma recoverable_spines_annotation_skeleton t :
  recoverable_spines (annotation_skeleton t) = recoverable_spines t.
Proof.
  induction t using term_forall_list_ind;
    cbn [annotation_skeleton recoverable_spines];
    rw ?global_application_head_annotation_skeleton;
    autorewrite with map; try reflexivity;
    try now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4;
    try now (apply forallb_agrees; solve_all).
  - destruct X as [IHparams [IHindices [_ IHreturn]]].
    cbn [pparams pindices preturn bbody].
    autorewrite with map.
    rw (forallb_agrees _ _ _ IHparams) (forallb_agrees _ _ _ IHindices) IHreturn IHt.
    f_equal. apply forallb_agrees. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_su. now solve_all.
  - apply forallb_agrees. unfold test_def, map_def_su. now solve_all.
  - destruct p as [tag value]. destruct value; try reflexivity.
    destruct a as [u' ty default values].
    destruct X as [IHtype [IHdefault IHvalues]].
    change (forallb (fun x => recoverable_spines (annotation_skeleton x)) values &&
      recoverable_spines (annotation_skeleton default) && recoverable_spines (annotation_skeleton ty) =
      forallb recoverable_spines values && recoverable_spines default && recoverable_spines ty).
    cbn in IHtype, IHdefault, IHvalues.
    now rw (forallb_agrees _ _ _ IHvalues) IHtype IHdefault.
Qed.

Local Definition recoverable_context (Γ : context) : bool :=
  forallb (test_decl recoverable_spines) Γ.

Local Lemma forallb_flat_map {A B} (f : A -> list B) (ok : B -> bool) xs :
  forallb ok (flat_map f xs) = forallb (fun x => forallb ok (f x)) xs.
Proof.
  induction xs; [reflexivity|]. cbn [flat_map forallb]. now rw forallb_app IHxs.
Qed.

Local Lemma recoverable_context_app Γ Δ :
  recoverable_context (Γ ++ Δ) = (recoverable_context Γ && recoverable_context Δ).
Proof. apply forallb_app. Qed.

Local Lemma recoverable_context_rev Γ :
  recoverable_context (List.rev Γ) = recoverable_context Γ.
Proof. unfold recoverable_context. now rw forallb_rev. Qed.

Local Lemma context_arguments_recoverable Γ k :
  forallb recoverable_spines (context_arguments Γ k).
Proof.
  unfold context_arguments.
  rw forallb_rev forallb_flat_map.
  apply forallb_Forall. apply Forall_forall. intros [i [binder [value|] ty s]] _; reflexivity.
Qed.

Local Lemma close_prods_recoverable Γ s ty :
  recoverable_context Γ ->
  recoverable_spines ty ->
  recoverable_spines (close_prods Γ s ty).1.
Proof.
  unfold close_prods, recoverable_context.
  induction Γ as [|[na val ty' sd] Γ ih] in s, ty |- *; [easy|].
  destruct val; cbn [it_mkProd_or_LetIn mkProd_or_LetIn decl_body decl_type test_decl];
    move/andP => [decl_ok Γok] tyok; apply ih => //.
  - unfold test_decl in decl_ok. cbn in decl_ok.
    move/andP: decl_ok => [valueok decl_ok].
    change (recoverable_spines t && recoverable_spines ty' && recoverable_spines ty = true).
    now rw valueok decl_ok tyok.
  - unfold test_decl in decl_ok. cbn in decl_ok.
    change (recoverable_spines ty' && recoverable_spines ty = true).
    now rw decl_ok tyok.
Qed.

Local Lemma close_lambdas_recoverable Γ data :
  recoverable_context Γ ->
  recoverable_spines data.(generated_value) ->
  recoverable_spines (close_lambdas Γ data).(generated_value).
Proof.
  unfold close_lambdas, recoverable_context.
  destruct data as [value ty s]. cbn.
  induction Γ as [|[na val ty' sd] Γ ih] in s, value, ty |- *; [easy|].
  destruct val; cbn [it_mkLambda_or_LetIn mkLambda_or_LetIn decl_body decl_type test_decl];
    move/andP => [decl_ok Γok] bodyok; apply ih => //.
  - unfold test_decl in decl_ok. cbn in decl_ok.
    move/andP: decl_ok => [valueok decl_ok].
    change (recoverable_spines t && recoverable_spines ty' && recoverable_spines value = true).
    now rw valueok decl_ok bodyok.
  - unfold test_decl in decl_ok. cbn in decl_ok.
    change (recoverable_spines ty' && recoverable_spines value = true).
    now rw decl_ok bodyok.
Qed.

Local Lemma decompose_prod_decls_recoverable ty s Γ h hs :
  recoverable_spines ty ->
  decompose_prod_decls ty s = (Γ, h, hs) ->
  recoverable_context Γ /\ recoverable_spines h.
Proof.
  induction ty in s, Γ, h, hs |- *; cbn [decompose_prod_decls];
    try (intros ok [= <- <- <-]; now split).
  - destruct (decompose_prod_decls ty2 sB) as [[Γ' h'] s'] eqn:split.
    move/andP => [domain codomain] generated. inversion generated; subst.
    destruct (IHty2 _ _ _ _ codomain split) as [Γok hok].
    split; [|exact hok]. unfold recoverable_context in Γok |- *. rw forallb_app Γok /=.
    change (recoverable_spines ty1 && true = true). apply/andP; split; [exact domain|reflexivity].
  - destruct (decompose_prod_decls ty3 s) as [[Γ' h'] s'] eqn:split.
    move/andP => [/andP [value domain] body] generated. inversion generated; subst.
    destruct (IHty3 _ _ _ _ body split) as [Γok hok].
    split; [|exact hok]. unfold recoverable_context in Γok |- *. rw forallb_app Γok /=.
    change ((recoverable_spines ty1 && recoverable_spines ty2) && true = true). apply/andP; split; [apply/andP; split; assumption|reflexivity].
Qed.

Local Lemma apply_telescope_recoverable Γ result s fn values args data :
  global_application_head fn = false ->
  recoverable_spines fn ->
  forallb recoverable_spines args ->
  apply_telescope Γ result s fn values args = Some data ->
  global_application_head data.(generated_value) = false /\
  recoverable_spines data.(generated_value).
Proof.
  induction Γ as [|[na val ty sd] Γ ih] in fn, values, args |- *; cbn.
  - destruct args; [now intros ? ? _ [= <-]|discriminate].
  - destruct val; [intros; eapply ih; eassumption|].
    destruct args as [|arg args]; [discriminate|].
    move=> fn_head fn_ok /andP [arg_ok args_ok] application.
    eapply ih; [| |exact args_ok|exact application].
    { cbn [global_application_head]. exact fn_head. }
    cbn [recoverable_spines global_application_head]. now rw fn_head fn_ok arg_ok.
Qed.

Local Lemma apply_source_type_recoverable ty s fn values args data :
  global_application_head fn = false ->
  recoverable_spines fn ->
  forallb recoverable_spines args ->
  apply_source_type ty s fn values args = Some data ->
  recoverable_spines data.(generated_value).
Proof.
  induction ty in s, fn, values, args |- *; cbn [apply_source_type];
    try (destruct args; [now intros _ ? _ [= <-]|discriminate]).
  - destruct args as [|arg args]; [discriminate|].
    move=> fn_head fn_ok /andP [arg_ok args_ok] application.
    eapply IHty2; [| |exact args_ok|exact application].
    { cbn [global_application_head]. exact fn_head. }
    cbn [recoverable_spines global_application_head]. now rw fn_head fn_ok arg_ok.
  - intros. eapply IHty3; eassumption.
Qed.

Local Lemma apply_rel_recoverable Γ k args data :
  forallb recoverable_spines args ->
  apply_rel Γ k args = Some data ->
  recoverable_spines data.(generated_value).
Proof.
  unfold apply_rel. destruct (nth_error Γ k) as [decl|]; [|discriminate].
  destruct (decompose_prod_decls _ _) as [[? ?] ?].
  intros args_ok made.
  eapply apply_telescope_recoverable in made; [exact (proj2 made)|reflexivity|reflexivity|exact args_ok].
Qed.

Local Lemma apply_source_rel_recoverable Γ k args data :
  forallb recoverable_spines args ->
  apply_source_rel Γ k args = Some data ->
  recoverable_spines data.(generated_value).
Proof.
  unfold apply_source_rel. destruct (nth_error Γ k) as [decl|]; [|discriminate].
  intros args_ok made. eapply apply_source_type_recoverable; [| |exact args_ok|exact made]; reflexivity.
Qed.

Local Lemma make_pred_recoverable Γ k pars indices value data :
  forallb recoverable_spines pars ->
  forallb recoverable_spines indices ->
  recoverable_spines value ->
  make_pred Γ k pars indices value = Some data ->
  recoverable_spines data.(generated_value).
Proof.
  unfold make_pred. intros pars_ok indices_ok value_ok made.
  eapply apply_rel_recoverable; [|exact made].
  now rw !forallb_app /= pars_ok indices_ok value_ok.
Qed.

Local Lemma make_rec_call_proof_recoverable kn mib n Γ shared offset k ty sd call :
  forallb recoverable_spines shared ->
  recoverable_spines ty ->
  make_rec_call_proof kn mib n Γ shared offset k ty sd = Some call ->
  option_default recoverable_spines call true.
Proof.
  unfold make_rec_call_proof.
  destruct (decompose_prod_decls ty sd) as [[locals head] s] eqn:decomposed.
  intros shared_ok ty_ok made.
  destruct (decompose_prod_decls_recoverable _ _ _ _ _ ty_ok decomposed) as [locals_ok head_ok].
  destruct head; try (now inversion made).
  destruct (eqb kn (inductive_mind ind)); [|now inversion made].
  destruct (nth_error mib.(ind_bodies) (inductive_ind ind)); [|discriminate].
  destruct (apply_source_rel _ _ _) as [field|] eqn:field_app; [|discriminate].
  destruct (apply_rel _ _ _) as [recursive_call|] eqn:call_app; [|discriminate].
  inversion made; subst call. cbn [option_default].
  apply close_lambdas_recoverable; [exact locals_ok|].
  eapply apply_rel_recoverable; [|exact call_app].
  rw !forallb_app /=. apply/andP. split.
  - rw forallb_map. erewrite forallb_ext; [exact shared_ok|].
    intros arg. apply recoverable_spines_lift.
  - apply/andP. split.
    + apply All_forallb, All_skipn, forallb_All. exact head_ok.
    + rw Bool.andb_true_r. eapply apply_source_rel_recoverable;
        [apply context_arguments_recoverable|exact field_app].
Qed.

Local Lemma make_rec_call_hyp_recoverable kn mib s n Γ k pos ty sd hyp :
  recoverable_spines ty ->
  make_rec_call_hyp kn mib s n Γ k pos ty sd = Some hyp ->
  option_default (fun data => recoverable_spines data.1) hyp true.
Proof.
  unfold make_rec_call_hyp.
  destruct (decompose_prod_decls ty sd) as [[locals head] hs] eqn:decomposed.
  intros ty_ok made.
  destruct (decompose_prod_decls_recoverable _ _ _ _ _ ty_ok decomposed) as [locals_ok head_ok].
  destruct head; try (now inversion made).
  destruct (eqb kn (inductive_mind ind)); [|now inversion made].
  destruct (nth_error mib.(ind_bodies) (inductive_ind ind)); [|discriminate].
  destruct (apply_source_rel _ _ _) as [field|] eqn:field_app; [|discriminate].
  destruct (make_pred _ _ _ _ _) as [hyp_data|] eqn:hyp_app; [|discriminate].
  inversion made; subst hyp. cbn [option_default].
  apply close_prods_recoverable; [exact locals_ok|].
  eapply make_pred_recoverable; [| | |exact hyp_app].
  - apply All_forallb, All_skipn, All_firstn, forallb_All. exact head_ok.
  - apply All_forallb, All_skipn, forallb_All. exact head_ok.
  - eapply apply_source_rel_recoverable; [apply context_arguments_recoverable|exact field_app].
Qed.

Local Lemma relocate_fields_recoverable positions depth t :
  recoverable_spines (relocate_fields positions depth t) = recoverable_spines t.
Proof. unfold relocate_fields. now rw recoverable_spines_subst_rels recoverable_spines_lift. Qed.

Local Lemma lift_context_recoverable n k Γ :
  recoverable_context (lift_context n k Γ) = recoverable_context Γ.
Proof.
  induction Γ as [|decl Γ ih]; [reflexivity|].
  rw lift_context_snoc0.
  change ((test_decl recoverable_spines (lift_decl n (#|Γ| + k) decl) &&
    recoverable_context (lift_context n k Γ)) =
    (test_decl recoverable_spines decl && recoverable_context Γ)).
  rw ih. f_equal.
  destruct decl as [binder [value|] ty s];
    unfold test_decl, lift_decl, map_decl; cbn [decl_type decl_body option_map option_default];
    now rw !recoverable_spines_lift.
Qed.

Local Lemma interleave_recoverable build s depth args Γ positions Γ' positions' :
  (forall ctx src d ty,
    test_decl recoverable_spines d ->
    build ctx src d = Some (Some ty) ->
    recoverable_spines ty.1) ->
  forallb (fun pair => test_decl recoverable_spines pair.2) args ->
  recoverable_context Γ ->
  interleave_induction_hypotheses build s depth args Γ positions = Some (Γ', positions') ->
  recoverable_context Γ'.
Proof.
  intros hyp_ok. induction args as [|[source relocated] args ih] in Γ, positions |- *.
  - cbn. now intros _ Γok [= <- <-].
  - cbn. move/andP => [relocated_ok tail_ok] Γok.
    set updated := map_decl _ relocated.
    have updated_ok : test_decl recoverable_spines updated.
    { subst updated. rw test_decl_map_decl.
      set f := fun t => recoverable_spines (relocate_fields positions (#|Γ| - depth) t).
      have same : f ≐1 recoverable_spines by (intro t; apply relocate_fields_recoverable).
      rw (test_decl_proper _ _ same _ _ eq_refl). exact relocated_ok. }
    destruct (build Γ source updated) as [[j|]|] eqn:built; [| |discriminate].
    + intros result. eapply ih; [exact tail_ok| |exact result].
      change ((recoverable_spines j.1 && (test_decl recoverable_spines updated &&
        recoverable_context Γ)) = true).
      now rw (hyp_ok _ _ _ _ updated_ok built) updated_ok Γok.
    + intros result. eapply ih; [exact tail_ok| |exact result].
      change ((test_decl recoverable_spines updated && recoverable_context Γ) = true).
      now rw updated_ok Γok.
Qed.

Local Lemma make_args_and_rec_calls_recoverable kn mib s n offset base args Γ positions Γ' positions' :
  recoverable_context args ->
  recoverable_context Γ ->
  make_args_and_rec_calls kn mib s n offset base args Γ positions = Some (Γ', positions') ->
  recoverable_context Γ'.
Proof.
  unfold make_args_and_rec_calls.
  intros args_ok Γok made.
  eapply interleave_recoverable; [| |exact Γok|exact made].
  2: { rw forallb_map. exact args_ok. }
  intros ctx src d ty d_ok.
  destruct d as [binder [value|] decl_ty decl_sd]; [discriminate|].
  intro built. eapply make_rec_call_hyp_recoverable in built; [exact built|].
  now rw recoverable_spines_lift.
Qed.

Local Definition recoverable_constructor (ctor : constructor_body) : bool :=
  recoverable_context ctor.(cstr_args) && forallb recoverable_spines ctor.(cstr_indices).

Local Definition recoverable_inductive (ind : one_inductive_body) : bool :=
  recoverable_context ind.(ind_indices) && forallb recoverable_constructor ind.(ind_ctors).

Local Lemma subst_instance_context_recoverable u Γ :
  recoverable_context (subst_instance u Γ) = recoverable_context Γ.
Proof.
  unfold recoverable_context. cbn. rw forallb_map. apply forallb_ext.
  intros [binder [value|] ty s].
  - change ((recoverable_spines (subst_instance u value) &&
      recoverable_spines (subst_instance u ty)) =
      (recoverable_spines value && recoverable_spines ty)).
    now rw !recoverable_spines_subst_instance.
  - change (recoverable_spines (subst_instance u ty) = recoverable_spines ty).
    apply recoverable_spines_subst_instance.
Qed.

Local Lemma get_args_recoverable u ctor :
  recoverable_constructor ctor ->
  recoverable_context (get_args u ctor).1 /\
  forallb recoverable_spines (get_args u ctor).2.
Proof.
  unfold recoverable_constructor, get_args.
  move/andP => [args_ok indices_ok]. cbn [fst snd]. split.
  - now rw subst_instance_context_recoverable.
  - rw forallb_map. erewrite forallb_ext; [exact indices_ok|].
    intro t. apply recoverable_spines_subst_instance.
Qed.

Local Lemma make_ind_recoverable kn u component uniform nonuniform indices extra :
  recoverable_spines (make_ind kn u component uniform nonuniform indices extra).
Proof. cbn. now rw !forallb_app !context_arguments_recoverable. Qed.

Local Lemma make_type_pred_recoverable kn u i ind s uniform nonuniform extra :
  recoverable_context ind.(ind_indices) ->
  recoverable_context nonuniform ->
  recoverable_spines (make_type_pred kn u i ind s uniform nonuniform extra).1.
Proof.
  intros indices_ok nonuniform_ok. unfold make_type_pred.
  apply close_prods_recoverable; last reflexivity.
  change ((recoverable_spines (make_ind kn u i uniform nonuniform (get_indices u ind) extra) &&
    recoverable_context (lift_context extra #|nonuniform| (get_indices u ind) ++
      lift_context extra 0 nonuniform)) = true).
  rw make_ind_recoverable recoverable_context_app.

  unfold get_indices. now rw !lift_context_recoverable subst_instance_context_recoverable indices_ok nonuniform_ok.
Qed.

Local Lemma make_type_ctor_recoverable kn u mib s i j ctor uniform nonuniform previous
    outer data :
  recoverable_constructor ctor ->
  recoverable_context nonuniform ->
  make_type_ctor kn u mib s i j ctor uniform nonuniform previous outer = Some data ->
  recoverable_spines data.1.
Proof.
  intros ctor_ok nonuniform_ok. unfold make_type_ctor.
  destruct (get_args u ctor) as [args indices] eqn:args_eq.
  have [args_ok indices_ok] := get_args_recoverable u ctor ctor_ok.
  rw args_eq in args_ok, indices_ok.
  set extra := #|mib.(ind_bodies)| + previous.
  set nonuniform' := lift_context extra 0 nonuniform.
  set base := nonuniform' ++ outer.
  destruct (make_args_and_rec_calls _ _ _ _ _ _ _ _ _) as [[fields positions]|] eqn:fields_eq;
    [|discriminate].
  have fields_ok : recoverable_context fields.
  { eapply make_args_and_rec_calls_recoverable; [| |exact fields_eq]; [|reflexivity].
    now rw recoverable_context_rev lift_context_recoverable. }
  destruct (make_pred _ _ _ _ _) as [result|] eqn:result_eq; [|discriminate].
  intros [= <-]. apply close_prods_recoverable.
  - unfold nonuniform'. now rw recoverable_context_app fields_ok lift_context_recoverable nonuniform_ok.
  - eapply make_pred_recoverable; [| | |exact result_eq].
    + apply context_arguments_recoverable.
    + rw forallb_map. erewrite forallb_ext; [exact indices_ok|].
      intros t. now rw relocate_fields_recoverable recoverable_spines_lift.
    + cbn [recoverable_spines]. rw !forallb_app !context_arguments_recoverable.
      rw forallb_rev forallb_flat_map.
      apply forallb_Forall. apply Forall_forall.
      intros [[binder [value|] ty sd] pos] _; reflexivity.
Qed.

Local Lemma split_parameter_prefix_recoverable n Γ uniform nonuniform :
  split_parameter_prefix n Γ = (uniform, nonuniform) ->
  recoverable_context Γ ->
  recoverable_context uniform /\ recoverable_context nonuniform.
Proof.
  induction Γ as [|[binder value ty s] Γ ih] in n, uniform, nonuniform |- *.
  - destruct n; intros [= <- <-] _; split; reflexivity.
  - destruct n; [intros [= <- <-] ok; split; [reflexivity|exact ok]|].
    cbn [split_parameter_prefix decl_body].
    destruct (split_parameter_prefix (match value with Some _ => S n | None => n end) Γ)
      as [uniform' nonuniform'] eqn:prefix.
    intros generated. inversion generated; subst.
    move/andP => [decl_ok Γok].
    destruct (ih _ _ _ prefix Γok) as [uniform_ok nonuniform_ok].
    split; [|exact nonuniform_ok].
    apply/andP; split; assumption.
Qed.

Local Lemma get_params_sep_recoverable n mib u uniform nonuniform :
  recoverable_context mib.(ind_params) ->
  get_params_sep n mib u = (uniform, nonuniform) ->
  recoverable_context uniform /\ recoverable_context nonuniform.
Proof.
  unfold get_params_sep.
  destruct (split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))))
    as [uniform' nonuniform'] eqn:prefix.
  intro params_ok. intros [= <- <-]. rw !recoverable_context_rev.
  eapply split_parameter_prefix_recoverable; [exact prefix|].
  now rw recoverable_context_rev subst_instance_context_recoverable.
Qed.

Local Lemma make_return_context_recoverable kn u component ind uniform nonuniform extra :
  recoverable_context nonuniform ->
  recoverable_context ind.(ind_indices) ->
  recoverable_context (make_return_context kn u component ind uniform nonuniform extra).
Proof.
  intros params_ok indices_ok. unfold make_return_context.
  change ((recoverable_spines (make_ind kn u component uniform nonuniform (get_indices u ind) extra) &&
    recoverable_context (lift_context extra #|nonuniform| (get_indices u ind) ++
      lift_context extra 0 nonuniform)) = true).
  rw make_ind_recoverable recoverable_context_app.
  unfold get_indices. now rw !lift_context_recoverable subst_instance_context_recoverable params_ok indices_ok.
Qed.

Local Lemma make_return_type_recoverable kn u component ind target uniform nonuniform ninds nctors outer data :
  recoverable_context nonuniform ->
  recoverable_context ind.(ind_indices) ->
  make_return_type kn u component ind target uniform nonuniform ninds nctors outer = Some data ->
  recoverable_spines data.1.
Proof.
  intros params_ok indices_ok. unfold make_return_type.
  destruct (make_pred _ _ _ _ _) as [result|] eqn:generated; [|discriminate].
  intros [= <-]. apply close_prods_recoverable.
  - now apply make_return_context_recoverable.
  - eapply make_pred_recoverable; [ | | |exact generated].
    all: try apply context_arguments_recoverable; reflexivity.
Qed.

Local Lemma compute_args_fix_recoverable kn mib n Γ shared offset args calls :
  forallb recoverable_spines shared ->
  forallb (fun pair => test_decl recoverable_spines pair.2) args ->
  compute_args_fix kn mib n Γ shared offset args = Some calls ->
  forallb recoverable_spines calls.
Proof.
  intro shared_ok. induction args as [|[k [binder value ty s]] args ih] in calls |- *.
  - now intros _ [= <-].
  - cbn [compute_args_fix]. move/andP => [decl_ok args_ok].
    destruct (compute_args_fix _ _ _ _ _ _ _) as [tail_calls|] eqn:tail; [|discriminate].
    have tail_ok := ih _ args_ok eq_refl.
    destruct value; [intros [= <-]; exact tail_ok|].
    destruct (make_rec_call_proof _ _ _ _ _ _ _ _ _) as [[head_call|]|] eqn:head; [| |discriminate].
    + intros [= <-]. cbn [forallb recoverable_spines].
      eapply make_rec_call_proof_recoverable in head; [|exact shared_ok|].
      * cbn [option_default] in head. now rw head tail_ok.
      * now rw recoverable_spines_lift.
    + intros [= <-]. exact tail_ok.
Qed.

Local Lemma recoverable_branch_bodies_map_option {A} (build : A -> option (branch term))
    xs branches
    (evidence : All (fun input => forall output, build input = Some output ->
      recoverable_spines output.(bbody)) xs) :
  map_option_out (map build xs) = Some branches ->
  forallb (fun branch => recoverable_spines branch.(bbody)) branches.
Proof.
  induction evidence in branches |- *; cbn; [now intros [= <-]|].
  destruct (build x) as [branch|] eqn:head; [|discriminate].
  destruct (map_option_out (map build l)) as [tail|] eqn:tail_at; [|discriminate].
  intros [= <-]. cbn. now rw (p _ eq_refl) (IHevidence _ eq_refl).
Qed.

Local Lemma make_case_recoverable kn u mib s i ind uniform nonuniform nctors shared Γ data :
  forallb recoverable_constructor ind.(ind_ctors) ->
  make_case kn u mib s i ind uniform nonuniform nctors shared Γ = Some data ->
  recoverable_spines data.(generated_value).
Proof.
  unfold make_case. intro ctor_ok.
  destruct (make_pred _ _ _ _ _) as [pred_return|] eqn:pred_return_eq; [|discriminate].
  match goal with
  | |- context[map_option_out (mapi ?build ?constructors)] =>
    set make_branch := build;
    destruct (map_option_out (mapi make_branch constructors)) as [branches|] eqn:branch_eq;
    [|discriminate]
  end.
  destruct (make_pred Γ _ _ _ _) as [result|] eqn:result_eq; [|discriminate].
  intros [= <-]. cbn [generated_value recoverable_spines pparams pindices preturn].
  rw !forallb_app !context_arguments_recoverable.
  have pred_ok : recoverable_spines pred_return.(generated_value).
  { eapply make_pred_recoverable; [| | |exact pred_return_eq];
      try apply context_arguments_recoverable; reflexivity. }
  rw pred_ok /=.
  change (map_option_out (mapi (fun i ctor =>
    (fun entry : nat * constructor_body => make_branch entry.1 entry.2) (i, ctor))
    ind.(ind_ctors)) = Some branches) in branch_eq.
  rw -(map_mapi (fun i ctor => (i, ctor)) ind.(ind_ctors)
    (fun entry => make_branch entry.1 entry.2)) in branch_eq.
  eapply recoverable_branch_bodies_map_option; [|exact branch_eq].
  apply forall_nth_error_All.
  intros j [k ctor] entry.
  rw nth_error_mapi in entry.
  destruct (nth_error ind.(ind_ctors) j) as [selected|] eqn:selected_ctor; [|discriminate].
  cbn in entry. inversion entry; subst selected k.
  have selected_ok : recoverable_constructor ctor.
  { exact (nth_error_all selected_ctor (forallb_All _ _ ctor_ok)). }
  cbn [fst snd]. unfold make_branch.
  destruct (get_args u ctor) as [fields indices] eqn:fields_eq.
  have [fields_ok _] := get_args_recoverable u ctor selected_ok.
  rw fields_eq in fields_ok.
  destruct (compute_args_fix _ _ _ _ _ _ _) as [values|] eqn:values_eq; [|discriminate].
  have values_ok : forallb recoverable_spines values.
  { eapply compute_args_fix_recoverable; [apply context_arguments_recoverable| |exact values_eq].
    rw forallb_rev. apply All_forallb, forall_nth_error_All.
    intros index [position declaration] at_index.
    rw nth_error_mapi in at_index.
    set branch_fields := lift_context (S #|get_indices u ind|) 0
      (lift_context (#|mib.(ind_bodies)| + nctors) #|nonuniform| fields) in at_index.
    destruct (nth_error branch_fields index) as [d|] eqn:decl_at; [|discriminate].
    cbn [option_map] in at_index. inversion at_index; subst.
    have branch_fields_ok : recoverable_context branch_fields
      by unfold branch_fields; now rw !lift_context_recoverable.
    exact (nth_error_all decl_at (forallb_All _ _ branch_fields_ok)). }
  destruct (apply_rel _ _ _) as [body|] eqn:body_eq; [|discriminate].
  intros output [= <-]. cbn [bbody].
  eapply apply_rel_recoverable; [|exact body_eq].
  now rw forallb_app context_arguments_recoverable values_ok.
Qed.

Local Lemma forallb_generated_option_map {A B} (build : A -> option B) (ok : B -> bool)
    xs results
    (evidence : All (fun input => forall output, build input = Some output -> ok output) xs) :
  map_option_out (map build xs) = Some results -> forallb ok results.
Proof.
  induction evidence in results |- *; cbn; [now intros [= <-]|].
  destruct (build x) as [output|] eqn:head; [|discriminate].
  destruct (map_option_out (map build l)) as [tail|] eqn:tail_at; [|discriminate].
  intros [= <-]. cbn. now rw (p _ eq_refl) (IHevidence _ eq_refl).
Qed.

Local Lemma make_ctor_context_recoverable kn u mib s uniform nonuniform preds
    constructors k ctx methods :
  forallb (fun entry => recoverable_constructor entry.2) constructors ->
  recoverable_context nonuniform ->
  recoverable_context ctx ->
  make_ctor_context kn u mib s uniform nonuniform preds constructors k ctx = Some methods ->
  recoverable_context methods.
Proof.
  intros ctrs_ok params_ok. induction constructors as [|[[i j] ctor] constructors ih] in k, ctx, ctrs_ok |- *.
  - now intros ctx_ok [= <-].
  - move/andP: ctrs_ok => [ctor_ok ctrs_ok]. cbn [make_ctor_context].
    destruct (make_type_ctor _ _ _ _ _ _ _ _ _ _ _) as [[ty sd]|] eqn:made; [|discriminate].
    intros ctx_ok generated. eapply ih; [exact ctrs_ok| |exact generated].
    change ((recoverable_spines ty && recoverable_context ctx) = true).
    have ty_ok : recoverable_spines ty :=
      make_type_ctor_recoverable _ _ _ _ _ _ _ _ _ _ _ _ ctor_ok params_ok made.
    now rw ty_ok ctx_ok.
Qed.

Local Lemma constructors_recoverable mib :
  forallb recoverable_inductive mib.(ind_bodies) ->
  forallb (fun entry => recoverable_constructor entry.2) (constructors mib).
Proof.
  have flatten : forall (A : Type) (xs : list (list A)), concat xs = flat_map id xs
    by intros A xs; induction xs as [|ys xs ih]; cbn [concat flat_map id]; [reflexivity|now rw ih].
  unfold constructors. rw flatten forallb_flat_map.
  intro blocks_ok. apply All_forallb, forall_nth_error_All.
  intros i entries at_i. rw nth_error_mapi in at_i.
  destruct (nth_error mib.(ind_bodies) i) as [ind|] eqn:ind_at; [|discriminate].
  cbn in at_i. injection at_i as <-; try unfold id.
  have ind_ok := nth_error_all ind_at (forallb_All _ _ blocks_ok).
  move/andP: ind_ok => [_ ctors_ok].
  apply All_forallb, forall_nth_error_All. intros k [[comp j] ctor] at_k.
  rw nth_error_mapi in at_k.
  destruct (nth_error ind.(ind_ctors) k) as [decl|] eqn:ctor_at; [|discriminate].
  cbn in at_k. inversion at_k; subst.
  exact (nth_error_all ctor_at (forallb_All _ _ ctors_ok)).
Qed.

Local Lemma make_pred_context_recoverable kn u mib target uniform nonuniform :
  recoverable_context nonuniform ->
  forallb recoverable_inductive mib.(ind_bodies) ->
  recoverable_context (make_pred_context kn u mib target uniform nonuniform).
Proof.
  intros params_ok bodies_ok. unfold make_pred_context, recoverable_context.
  rw forallb_rev. apply All_forallb, forall_nth_error_All.
  intros i d at_i. rw nth_error_mapi in at_i.
  destruct (nth_error mib.(ind_bodies) i) as [ind|] eqn:ind_at; [|discriminate].
  cbn in at_i. injection at_i as <-; try unfold id.
  have ind_ok := nth_error_all ind_at (forallb_All _ _ bodies_ok).
  move/andP: ind_ok => [indices_ok _].
  now apply make_type_pred_recoverable.
Qed.

Lemma gen_elim_block_recoverable mib kn u target defs :
  recoverable_context mib.(ind_params) ->
  forallb recoverable_inductive mib.(ind_bodies) ->
  gen_elim_block mib kn u target = Some defs ->
  recoverable_spines (tFix defs 0).
Proof.
  intros params_ok bodies_ok. unfold gen_elim_block.
  destruct (get_params_sep _ _ u) as [uniform nonuniform] eqn:split.
  have [uniform_ok nonuniform_ok] := get_params_sep_recoverable _ _ _ _ _ params_ok split.
  set preds := make_pred_context kn u mib target uniform nonuniform.
  have preds_ok : recoverable_context preds by now apply make_pred_context_recoverable.
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|] eqn:methods; [|discriminate].
  have ctors_ok : recoverable_context ctors.
  { eapply make_ctor_context_recoverable; [| | |exact methods].
    - apply constructors_recoverable; exact bodies_ok.
    - exact nonuniform_ok.
    - reflexivity. }
  set outer := ctors ++ preds ++ uniform.
  have outer_ok : recoverable_context outer.
  { unfold outer. now rw !recoverable_context_app ctors_ok preds_ok uniform_ok. }
  set ninds := #|mib.(ind_bodies)|.
  match goal with
  | |- context[map_option_out (mapi ?build ?bodies)] =>
    set make_type := build;
    destruct (map_option_out (mapi make_type bodies)) as [result_types|] eqn:returned;
    [|discriminate]
  end.
  have results_ok : forallb (fun ty => recoverable_spines ty.1) result_types.
  { change (map_option_out (mapi (fun i body =>
      (fun entry : nat * one_inductive_body => make_type entry.1 entry.2) (i, body))
      mib.(ind_bodies)) = Some result_types) in returned.
    rw -(map_mapi (fun i body => (i, body)) mib.(ind_bodies)
      (fun entry => make_type entry.1 entry.2)) in returned.
    eapply forallb_generated_option_map; [|exact returned].
    apply forall_nth_error_All. intros i [j ind] at_i.
    rw nth_error_mapi in at_i.
    destruct (nth_error mib.(ind_bodies) i) as [body|] eqn:body_at; [|discriminate].
    cbn in at_i. inversion at_i; subst.
    have ind_ok := nth_error_all body_at (forallb_All _ _ bodies_ok).
    move/andP: ind_ok => [indices_ok _].
    intros data made. cbn [fst snd] in made. unfold make_type in made.
    eapply make_return_type_recoverable; [exact nonuniform_ok|exact indices_ok|exact made]. }
  set types := map (fun ty : term * sort => close_prods outer ty.2 ty.1) result_types.
  have types_ok : forallb (fun ty => recoverable_spines ty.1) types.
  { unfold types. apply All_forallb, All_map.
    eapply All_impl; [exact (forallb_All _ _ results_ok)|].
    intros ty result_ok. now apply close_prods_recoverable. }
  set shared := lift_context ninds 0 outer.
  set fix_ctx := List.rev (mapi _ types).
  have shared_ok : recoverable_context shared by now unfold shared; rw lift_context_recoverable.
  match goal with
  | |- context[map_option_out (mapi ?build ?bodies)] => set make_def := build
  end.
  intros generated. cbn [recoverable_spines].
  change (map_option_out (mapi (fun i body =>
    (fun entry : nat * one_inductive_body => make_def entry.1 entry.2) (i, body))
    mib.(ind_bodies)) = Some defs) in generated.
  rw -(map_mapi (fun i body => (i, body)) mib.(ind_bodies)
    (fun entry => make_def entry.1 entry.2)) in generated.
  eapply forallb_generated_option_map; [|exact generated].
  apply forall_nth_error_All. intros i [j ind] at_i.
  rw nth_error_mapi in at_i.
  destruct (nth_error mib.(ind_bodies) i) as [body|] eqn:body_at; [|discriminate].
  cbn in at_i. inversion at_i; subst j ind.
  have ind_ok := nth_error_all body_at (forallb_All _ _ bodies_ok).
  move/andP: ind_ok => [indices_ok ctor_inputs].
  intros definition. cbn [fst snd]. unfold make_def.
  destruct (nth_error types i) as [ty|] eqn:ty_at; [|discriminate].
  set ctx := lift_context ninds #|outer|
    (make_return_context kn u i body uniform nonuniform (ninds + #|ctors|)).
  destruct (make_case _ _ _ _ _ _ _ _ _ _ _) as [data|] eqn:case_eq; [|discriminate].
  intros [= <-]. apply/andP. split.
  - exact (nth_error_all ty_at (forallb_All _ _ types_ok)).
  - change (recoverable_spines (generated_value (close_lambdas shared (close_lambdas ctx data))) = true).
    apply close_lambdas_recoverable; [exact shared_ok|].
    apply close_lambdas_recoverable.
    + unfold ctx. rw lift_context_recoverable. now apply make_return_context_recoverable.
    + eapply make_case_recoverable; eassumption.
Qed.

Import config.
Import PCUICTyping PCUICGuardSpecification PCUICConversionBoundary PCUICGlobalEnv
  PCUICCumulativitySpec PCUICUnivSubst.
Import PCUICNormalInjectivity.

(** The declaration transport types constructor fields and conclusions in
    the completed environment at the instance selected by the eliminator.
    Recoverability is invariant under that universe substitution, so these
    typing derivations also justify copying the original declaration terms. *)

Section Declarations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Local Lemma recoverable_local (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) Γ :
  wf_local Σ Γ -> recoverable_context Γ.
Proof.
  intros local. induction local as [|Γ binder s ty local ih check|Γ binder s value ty local ih check].
  - reflexivity.
  - destruct check as [_ [r [sorted _]]].
    apply/andP; split; [|exact ih].
    exact (typed_recoverable_spines Σ wfΣ injectivity _ _ _ sorted).
  - destruct check as [val [r [sorted _]]].
    apply/andP; split; [|exact ih].
    apply/andP; split.
    + exact (typed_recoverable_spines Σ wfΣ injectivity _ _ _ val).
    + exact (typed_recoverable_spines Σ wfΣ injectivity _ _ _ sorted).
Qed.

Local Lemma declared_block_recoverable (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) kn mib u :
  declared_minductive Σ kn mib ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  mib.(ind_bodies) <> [] ->
  recoverable_context mib.(ind_params) /\ forallb recoverable_inductive mib.(ind_bodies).
Proof.
  intros declared instance nonempty.
  have body_ok : forall i ind, nth_error mib.(ind_bodies) i = Some ind ->
    recoverable_context mib.(ind_params) /\ recoverable_inductive ind.
  { intros i ind at_i.
    have hi : declared_inductive Σ {| inductive_mind := kn; inductive_ind := i |} mib ind
      by now split.
    have [hctx _] := conv_boundary_ind_telescope (wfΣ := wfΣ) (localenv_nil (typing := lift_typing typing Σ)) hi instance.
    rw app_context_nil_l /ind_telescope in hctx.
    have ctx_ok := recoverable_local Σ wfΣ injectivity _ hctx.
    rw subst_instance_context_recoverable /app_context recoverable_context_app in ctx_ok.
    move/andP: ctx_ok => [indices_ok params_ok]. split; [exact params_ok|].
    unfold recoverable_inductive. rw indices_ok /=. apply All_forallb, forall_nth_error_All.
    intros k ctor at_k.
    have hc : declared_constructor Σ ({| inductive_mind := kn; inductive_ind := i |}, k) mib ind ctor
      by now split.
    have fields := conv_boundary_cstr_telescope (wfΣ := wfΣ) (localenv_nil (typing := lift_typing typing Σ)) hc instance.
    rw app_context_nil_l /cstr_telescope /app_context in fields.
    have fields_ok := recoverable_local Σ wfΣ injectivity _ (fields pst gcc).
    rw recoverable_context_app !subst_instance_context_recoverable in fields_ok.
    move/andP: fields_ok => [fields_ok _].
    have concl := conv_boundary_cstr_conclusion (wfΣ := wfΣ) (localenv_nil (typing := lift_typing typing Σ)) hc instance.
    have concl_ok := typed_recoverable_spines Σ wfΣ injectivity _ _ _ (concl pst gcc).
    rw recoverable_spines_subst_instance /cstr_concl in concl_ok.
    cbn [recoverable_spines] in concl_ok.
    rw forallb_app in concl_ok.
    have indices_ok' : forallb recoverable_spines (cstr_indices ctor).
    { exact (proj2 (andP (concl_ok pst gcc))). }
    unfold recoverable_constructor. now rw fields_ok indices_ok'. }
  split.
  - destruct (ind_bodies mib) as [|ind inds] eqn:bodies_eq.
    + contradiction.
    + apply (proj1 (body_ok 0 ind eq_refl)).
  - apply All_forallb, forall_nth_error_All.
    intros i ind at_i. exact (proj2 (body_ok i ind at_i)).
Qed.
Lemma declared_eliminator_recoverable (Σ : global_env_ext) (wfΣ : wf Σ)
    (injectivity : Property1 Σ) kn mib u target defs :
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  gen_elim_block mib kn u target = Some defs ->
  recoverable_spines (tFix defs 0).
Proof.
  intros found instance generated.
  destruct (ind_bodies mib) as [|ind inds] eqn:body_eq.
  - unfold gen_elim_block in generated.
    destruct (get_params_sep _ _ u) as [uniform nonuniform].
    destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|]; [|discriminate].
    cbn in generated. rw body_eq in generated.
    now inversion generated.
  - have hblock : declared_minductive Σ kn mib.
    { now apply declared_minductive_from_gen. }
    have nonempty : ind_bodies mib <> [] by rw body_eq.
    have [params_ok bodies_ok] := declared_block_recoverable Σ wfΣ injectivity kn mib u
      hblock instance nonempty.
    exact (gen_elim_block_recoverable mib kn u target defs params_ok bodies_ok generated).
Qed.
End Declarations.

End GeneratedSpines.

Module GeneratedLayout.

Import ssreflect ssrbool.
Import utils MROption.
Import BasicAst Universes config.

Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton PCUICAlphaAdmissible
  PCUICTelescopeWf PCUICUnivSubstitutionConv PCUICWeakeningEnvTyp.
Import PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateStagedEnvironment TemplateRecursiveWellformed TemplateConversionFoundations.
Import PCUICSyntacticPositivityCorrect.

Import PCUICEliminatorsCorrect.

Import PCUICFixElimGuardCorrect PCUICFixElimGuardEliminators.
Import PCUICEnvironment OptionMonadNotation TemplateConversionContexts.
Local Open Scope type_scope.

Module P := PCUICFixElimGuard.
Module T := TemplateFixElimGuard.
Module PG := PCUICEliminators.
Module TG := TemplateEliminators.

(** The two guards inspect the same product binder, without reducing lets. *)
Lemma template_structural_domain_trans rarg ty :
  T.structural_domain rarg (trans ty) =
  option_map trans (P.structural_domain rarg ty).
Proof.
  induction ty in rarg |- *; cbn [trans T.structural_domain P.structural_domain];
    try reflexivity.
  - destruct rarg; cbn; auto.
  - exact (IHty3 rarg).
  - destruct (trans ty3); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct (map trans args); reflexivity.
  - match goal with p : prim_val |- _ => destruct p as [tag []]; reflexivity end.
Qed.

Lemma template_eliminator_sort_trans nuniform definition :
  T.eliminator_sort nuniform (template_erased_definition definition) =
  P.eliminator_sort nuniform definition.
Proof.
  unfold T.eliminator_sort, P.eliminator_sort.
  cbn [template_erased_definition TemplateBasicAst.dtype].
  pose proof (Coincide.Syntax.trans_decompose_prod_decls
    (dtype definition) (dsort definition)) as decomposition.
  destruct (PG.decompose_prod_decls (dtype definition) (dsort definition))
    as [[telescope result] target]. cbn in decomposition.
  rw decomposition. cbn.
  unfold trans_local. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev telescope) nuniform) as [motive|]; cbn; [|reflexivity].
  pose proof (Coincide.Syntax.trans_decompose_prod_decls
    (decl_type motive) (decl_sort motive)) as motive_decomposition.
  destruct (PG.decompose_prod_decls (decl_type motive) (decl_sort motive))
    as [[parameters body] body_sort]. cbn in motive_decomposition.
  rw motive_decomposition. cbn.
  destruct body; cbn [trans]; try reflexivity.
  - destruct (trans body3); reflexivity.
  - destruct (map trans args); reflexivity.
  - destruct (map trans args); reflexivity.
  - match goal with p : prim_val |- _ => destruct p as [tag []]; reflexivity end.
Qed.

#[local] Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.

Lemma template_uniform_prefix_length kn mib raw
    {cf : checker_flags} {gc : GuardChecker} Σ :
  on_inductive (lift_typing typing) Σ kn mib ->
  trans_minductive_body kn mib = Some raw ->
  #|(TG.split_parameter_prefix (TemplateUniformParameters.count_uniform_parameters kn raw)
      (List.rev raw.(Ast.Env.ind_params))).1| =
  #|(PG.split_parameter_prefix (PCUICUniformParameters.count_uniform_parameters kn mib)
      (List.rev mib.(ind_params))).1|.
Proof.
  intros formed translated.
  rw (Coincide.Declarations.count_uniform_parameters_trans _ _ _ _ formed translated).
  have trans_rev Γ : trans_local (List.rev Γ) = List.rev (trans_local Γ)
    by apply map_rev.
  rw (TemplateConversionCase.template_translated_parameters _ _ _ translated) -trans_rev.
  pose proof (Coincide.Syntax.trans_split_parameter_prefix
    (PCUICUniformParameters.count_uniform_parameters kn mib)
    (List.rev mib.(ind_params))) as same.
  destruct (PG.split_parameter_prefix _ _) as [uniform nonuniform].
  rw same. cbn.
  apply trans_local_length.
Qed.

(** Translating a completed block records an elimination permission for every
    component. This excludes the arities-only staged entries from the lookup. *)
Lemma translated_block_completed kn mib raw :
  trans_minductive_body kn mib = Some raw ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies).
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; intro found; try discriminate.
  apply forall_nth_error_All. intros index component selected.
  destruct (sequence_options_spec _ _ translated) as [_ contents].
  specialize (contents index).
  rw nth_error_map selected /= in contents.
  destruct (nth_error bodies index) as [raw_component|]; [|discriminate].
  unfold trans_one_ind_body in contents.
  destruct (ind_kelim component); try discriminate; congruence.
Qed.

Lemma template_header_at_pcuic
    {cf : checker_flags} {gc : GuardChecker} Σ
    ds definition defs ind u args target mib raw :
  P.structural_domain definition.(rarg) definition.(dtype) = Some (tInd ind u args) ->
  staged_completed_lookup ds ind.(inductive_mind) = Some (Ast.Env.InductiveDecl raw) ->
  on_inductive (lift_typing typing) Σ ind.(inductive_mind) mib ->
  trans_minductive_body ind.(inductive_mind) mib = Some raw ->
  P.eliminator_sort
    #|(PG.split_parameter_prefix
      (PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind) mib)
      (List.rev mib.(ind_params))).1| definition = Some target ->
  T.eliminator_header ds (map template_erased_definition (definition :: defs)) =
    Some (raw, ind, u, target).
Proof.
  intros head lookup formed translated motive.
  unfold T.eliminator_header.
  cbn [map template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dtype].
  rw template_structural_domain_trans head. cbn [option_map trans].
  rw direct_destInd_mkApps. cbn [direct_destInd].
  rw lookup (template_uniform_prefix_length _ _ _ _ formed translated).
  now rw (template_eliminator_sort_trans _ definition) motive.
Qed.

(** A staging entry whose first component has elimination permission must be
    a completed entry. Pending entries erase the permission on every body. *)
Lemma staged_inductive_with_elimination ds raw kn mib first permission :
  staged_declarations_translation ds raw ->
  lookup_global ds kn = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) 0 = Some first ->
  first.(ind_kelim) = Some permission ->
  exists raw_mib,
    staged_completed_lookup raw kn = Some (Ast.Env.InductiveDecl raw_mib) /\
    trans_minductive_body kn mib = Some raw_mib.
Proof.
  intros staged found component kelim.
  pose proof (related := staged_lookup_translation _ _ kn staged).
  rw found in related. unfold staged_completed_lookup.
  destruct (staged_lookup raw kn) as [decl|]; [|contradiction].
  inversion related; subst.
  - match goal with erased : trans_global_decl _ _ = _ |- _ =>
      cbn [trans_global_decl] in erased;
      destruct (trans_minductive_body kn mib) eqn:trans_mib in erased;
      cbn [option_map] in erased; [injection erased as <-|discriminate]
    end.
    eexists. split; [reflexivity|exact trans_mib].
  - cbn [arities_decl ind_bodies] in component.
    rewrite nth_error_map in component.
    destruct (nth_error _ 0) as [body|]; [|discriminate].
    injection component as <-. discriminate.
Qed.

Section Generation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma structural_domain_typed Γ ty Ty rarg domain :
  typing Σ Γ ty Ty ->
  P.structural_domain rarg ty = Some domain ->
  ∑ Δ A, typing Σ Δ domain A.
Proof.
  induction ty in Γ, Ty, rarg, domain |- *; cbn [P.structural_domain];
    intros typed found; try discriminate.
  - destruct (inversion_tProd typed) as [dom codom].
    destruct rarg; cbn in found.
    + injection found as <-. exists Γ, (tSort sA). exact (unlift_TypUniv dom).
    + exact (IHty2 _ _ _ _ codom found).
  - destruct (inversion_LetIn_body (wfΣ := wfΣ) typed) as [A body].
    exact (IHty3 _ _ _ _ body found).
Qed.

Lemma decoded_template_header_typed ds Γ definition defs raw ind u target
    (hInj : Property1 Σ) :
  staged_declarations_translation Σ.1.(declarations) ds ->
  on_def_type (lift_typing1 (typing Σ)) Γ definition ->
  T.eliminator_header ds (map template_erased_definition (definition :: defs)) =
    Some (raw, ind, u, target) ->
  ∥ ∑ mib args Δ A,
    (P.structural_domain definition.(rarg) definition.(dtype) = Some (tInd ind u args)) ×
    typing Σ Δ (tInd ind u args) A ×
    (lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) /\
     trans_minductive_body ind.(inductive_mind) mib = Some raw /\
     P.eliminator_sort
       #|(PG.split_parameter_prefix
         (PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind) mib)
         (List.rev mib.(ind_params))).1| definition = Some target) ∥.
Proof.
  intros staged typed header.
  unfold T.eliminator_header in header.
  cbn [map template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dtype] in header.
  rw template_structural_domain_trans in header.
  destruct (P.structural_domain definition.(rarg) definition.(dtype)) as [domain|] eqn:found;
    cbn [option_map] in header; [|discriminate].
  destruct (direct_destInd (trans domain)) as [[focus instance]|] eqn:exposed;
  cbn -[staged_completed_lookup T.eliminator_sort] in header; [|discriminate].
  destruct (staged_completed_lookup ds focus.(inductive_mind)) as [[cst|block]|] eqn:lookup;
    try discriminate.
  match type of header with context [T.eliminator_sort ?n ?d] =>
    change d with (template_erased_definition definition) in header;
    destruct (T.eliminator_sort n (template_erased_definition definition)) as [s|] eqn:sort_found
  end; cbn in header; [|discriminate].
  injection header as <- <- <- <-.
  destruct (staged_completed_lookup_translation _ _ _ _ staged lookup) as [[cst|mib] [declared translated]];
    cbn [trans_global_decl] in translated; try discriminate.
  destruct (trans_minductive_body focus.(inductive_mind) mib) as [raw_mib|] eqn:erased;
    cbn [option_map] in translated; try discriminate.
  injection translated as <-.
  destruct (structural_domain_typed _ _ _ _ _ (direct_def_typed typed) found) as [Δ [A domain_typed]].
  have named : destInd domain = Some (focus, instance).
  { eapply direct_typed_destInd; eassumption || typeclasses eauto. }
  destruct domain; cbn [destInd] in named; try discriminate named.
  inversion named; subst.
  apply sq. exists mib, args, Δ, A. split; [reflexivity|].
  split; [exact domain_typed|].
  split; [exact declared|]. split; [exact erased|].
  have formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) focus.(inductive_mind) mib.
  { eapply on_declared_minductive; [exact wfΣ|now apply declared_minductive_from_gen]. }
  rw (template_uniform_prefix_length _ _ _ _ formed erased) template_eliminator_sort_trans in sort_found.
  exact sort_found.
Qed.

(** Relate the generated reference blocks at the instance of the structural
    argument. The declaration is checked at its own abstract instance. *)
Lemma template_generation_at_structural_argument Γ ind u args Targ mib raw target :
  typing Σ Γ (tInd ind u args) Targ ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  trans_minductive_body ind.(inductive_mind) mib = Some raw ->
  exists canonical,
    PG.gen_elim_block mib ind.(inductive_mind) u target = Some canonical /\
    TG.gen_elim_term raw ind u target =
      Some (trans (tFix canonical ind.(inductive_ind))).
Proof.
  intros typed found translated.
  pose proof (inversion_tInd typed) as [block [component [_ [[declared selected] [instance arguments]]]]].
  pose proof (declared_minductive_to_gen (wfΣ := wfΣ) declared) as found_block.
  unfold declared_minductive_gen in found_block.
  rw found in found_block. injection found_block as <-.
  have declared_mib : declared_minductive Σ ind.(inductive_mind) mib :=
    declared_minductive_from_gen found.
  have formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib.
  { eapply on_declared_minductive; eassumption. }
  destruct (Generation.eliminator_body_generation_success_with_lets Σ mib ind u target
    wfΣ declared_mib formed (nth_error_Some_length selected)) as [canonical generated].
  have identity := subst_instance_id_mdecl Σ u mib instance.
  destruct (Coincide.eliminator_coincide_success Σ mib ind u target
    (tFix canonical ind.(inductive_ind)) formed
    (translated_block_completed _ _ _ translated) identity generated)
    as [raw' [erased template_generated]].
  rw translated in erased. injection erased as <-.
  unfold PG.gen_elim_term in generated. rw selected in generated.
  destruct (PG.gen_elim_block mib ind.(inductive_mind) u target) as [built|]; try discriminate.
  injection generated as <-.
  exists built. now split.
Qed.

Lemma expected_eliminator_layouts_agree ds Γ defs canonical :
  staged_declarations_translation Σ.1.(declarations) ds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  P.expected_eliminator_layout Σ.1 (map skeleton_def defs) = Some canonical ->
  exists generated,
    map skeleton_def generated = map skeleton_def canonical /\
    T.expected_eliminator_layout ds (map template_erased_definition defs) =
      Some (map template_erased_definition generated).
Proof.
  intros staged typed built.
  destruct typed as [|definition defs typed remaining]; [discriminate|].
  unfold P.expected_eliminator_layout in built.
  cbn [map skeleton_def map_def_su dtype rarg] in built.
  rw Regeneration.structural_domain_skeleton in built.
  destruct (P.structural_domain definition.(rarg) definition.(dtype))
    as [domain|] eqn:head; [|discriminate].
  cbn [option_map] in built.
  destruct domain; cbn [annotation_skeleton] in built; try discriminate.
  match type of built with context [lookup_env _ ?name] =>
    destruct (lookup_env Σ.1 name) as [[constant|mib]|] eqn:lookup
  end; try discriminate.
  cbn [guard_block_skeleton ind_bodies] in built. rw nth_error_map in built.
  destruct (nth_error mib.(ind_bodies) 0) as [first|] eqn:component; [|discriminate].
  cbn [option_map guard_inductive_skeleton ind_kelim] in built.
  destruct first.(ind_kelim) as [permission|] eqn:kelim; [|discriminate].
  cbn [guard_block_skeleton ind_params] in built.
  rw count_uniform_parameters_skeleton Regeneration.eliminator_sort_skeleton in built.
  have params : List.rev (recursive_skeleton_context mib.(ind_params)) =
    recursive_skeleton_context (List.rev mib.(ind_params)).
  { symmetry. apply Regeneration.recursive_skeleton_context_rev. }
  rw params in built.
  pose proof (Regeneration.split_parameter_prefix_skeleton
    (PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind) mib)
    (List.rev mib.(ind_params))) as split_skeleton.
  rw split_skeleton in built.
  destruct (PG.split_parameter_prefix (PCUICUniformParameters.count_uniform_parameters
    ind.(inductive_mind) mib) (List.rev mib.(ind_params))) as [uniform nonuniform] eqn:split_params.
  cbn [fst] in built.
  rewrite /recursive_skeleton_context /map_context_su length_map in built.
  destruct (P.eliminator_sort #|uniform| definition) as [target|] eqn:sort_found;
    [|discriminate].
  destruct (staged_inductive_with_elimination _ _ _ _ _ _ staged lookup component kelim)
    as [raw [raw_lookup erased]].
  destruct (structural_domain_typed _ _ _ _ _ (direct_def_typed typed) head)
    as [Δ [A domain_typed]].
  destruct (template_generation_at_structural_argument _ _ _ _ _ _ _ target
    domain_typed lookup erased) as [generated [pcuic_generated template_generated]].
  destruct (Regeneration.gen_elim_block_skeleton _ _ _ _ _ pcuic_generated)
    as [skeleton [skeleton_generated same]].
  rw skeleton_generated in built. injection built as <-.
  exists generated. split; [exact same|].
  have formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib.
  { eapply on_declared_minductive; [exact wfΣ|now apply declared_minductive_from_gen]. }
  have motive : P.eliminator_sort
    #|(PG.split_parameter_prefix (PCUICUniformParameters.count_uniform_parameters
      ind.(inductive_mind) mib) (List.rev mib.(ind_params))).1| definition = Some target.
  { now rw split_params. }
  have header := template_header_at_pcuic _ _ _ _ _ _ _ _ _ _
    head raw_lookup formed erased motive.
  unfold T.expected_eliminator_layout. now rw header template_generated.
Qed.

(** Starting from Template's header, recover both PCUIC references. The
    syntax check regenerates from the skeleton, whereas the model check uses
    annotations from the declaration. *)
Lemma pcuic_layouts_at_template_header ds Γ definition defs raw ind u target
    (hInj : Property1 Σ) :
  staged_declarations_translation Σ.1.(declarations) ds ->
  on_def_type (lift_typing1 (typing Σ)) Γ definition ->
  T.eliminator_header ds (map template_erased_definition (definition :: defs)) =
    Some (raw, ind, u, target) ->
  exists generated canonical mib,
    map skeleton_def generated = map skeleton_def canonical /\
    P.expected_eliminator_layout Σ.1 (map skeleton_def (definition :: defs)) =
      Some canonical /\
    P.expected_model_eliminator Σ.1 (definition :: defs) = Some generated /\
    P.check_block_result_sorts Σ.1 (definition :: defs) =
      forallb (P.check_result_sorts target) (definition :: defs) /\
    TG.gen_elim_term raw ind u target =
      Some (trans (tFix generated ind.(inductive_ind))) /\
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) /\
    PG.gen_elim_block mib ind.(inductive_mind) u target = Some generated /\
    consistent_instance_ext Σ mib.(ind_universes) u /\
    (exists args, P.structural_domain definition.(rarg) definition.(dtype) =
      Some (tInd ind u args)).
Proof.
  intros staged typed header.
  destruct (decoded_template_header_typed _ _ _ _ _ _ _ _ hInj staged typed header)
    as [[mib [args [Δ [A [head [domain_typed [lookup [erased sort_found]]]]]]]]].
  destruct (template_generation_at_structural_argument _ _ _ _ _ _ _ target
    domain_typed lookup erased) as [generated [pcuic_generated template_generated]].
  destruct (Regeneration.gen_elim_block_skeleton _ _ _ _ _ pcuic_generated)
    as [canonical [skeleton_generated same]].
  exists generated, canonical, mib. split; [exact same|].
  set (n := PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind) mib).
  have params : List.rev (recursive_skeleton_context mib.(ind_params)) =
    recursive_skeleton_context (List.rev mib.(ind_params)).
  { symmetry. apply Regeneration.recursive_skeleton_context_rev. }
  have uniform :
    #|(PG.split_parameter_prefix
      (PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind)
        (guard_block_skeleton mib))
      (List.rev (guard_block_skeleton mib).(ind_params))).1| =
    #|(PG.split_parameter_prefix n (List.rev mib.(ind_params))).1|.
  { cbn [guard_block_skeleton ind_params].
    rw count_uniform_parameters_skeleton params.
    pose proof (Regeneration.split_parameter_prefix_skeleton n (List.rev mib.(ind_params))) as split_skeleton.
    fold n. rw split_skeleton. destruct (PG.split_parameter_prefix n (List.rev mib.(ind_params))). cbn.
    unfold recursive_skeleton_context, map_context_su. apply length_map. }
  have completed := translated_block_completed _ _ _ erased.
  have metadata : mib.(ind_bodies) <> [] /\ consistent_instance_ext Σ mib.(ind_universes) u.
  { destruct (inversion_tInd domain_typed) as [block [body [_ [[declared selected] [consistent _]]]]].
    pose proof (declared_minductive_to_gen (wfΣ := wfΣ) declared) as found_block.
    unfold declared_minductive_gen in found_block. rw lookup in found_block.
    injection found_block as <-. split; [|exact consistent].
    intros empty. now rw empty nth_error_nil in selected. }
  destruct metadata as [nonempty consistent].
  destruct (nth_error mib.(ind_bodies) 0) as [first|] eqn:first_found.
  2: { destruct (ind_bodies mib); [contradiction|discriminate]. }
  have permission := nth_error_all first_found completed.
  destruct (ind_kelim first) as [allowed|] eqn:allowed_found; [|contradiction].
  have announced :
    P.structural_domain definition.(rarg) (annotation_skeleton definition.(dtype)) =
      Some (tInd ind u (map annotation_skeleton args)).
  { now rw Regeneration.structural_domain_skeleton head. }
  have motive :
    P.eliminator_sort
      #|(PG.split_parameter_prefix
        (PCUICUniformParameters.count_uniform_parameters ind.(inductive_mind)
          (guard_block_skeleton mib))
        (List.rev (guard_block_skeleton mib).(ind_params))).1| (skeleton_def definition) =
      Some target.
  { now rw uniform Regeneration.eliminator_sort_skeleton. }
  split.
  - unfold P.expected_eliminator_layout.
    cbn [map skeleton_def map_def_su dtype rarg]. rw announced lookup.
    cbn [guard_block_skeleton ind_bodies]. rw nth_error_map first_found.
    cbn [option_map guard_inductive_skeleton ind_kelim].
    now rw allowed_found motive skeleton_generated.
  - split.
    + unfold P.expected_model_eliminator.
      cbn [skeleton_def map_def_su dtype rarg]. now rw announced lookup motive pcuic_generated.
    + split; [|exact (conj template_generated (conj lookup (conj pcuic_generated (conj consistent (ex_intro _ args head)))))].
      unfold P.check_block_result_sorts.
      cbn [skeleton_def map_def_su dtype rarg]. now rw announced lookup motive.
Qed.
End Generation.

End GeneratedLayout.

Module SortRecovery.

Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICCases PCUICInduction
  PCUICLiftSubst PCUICSigmaCalculus PCUICTelescopeWf PCUICGuardSpecification
  PCUICAlphaAdmissible PCUICInstDef PCUICWeakeningTyp PCUICSubstCongr PCUICConversionChain
  PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICContextSubst
  PCUICAnnotatedTypingBoundary PCUICAnnotatedBeta PCUICCtxInst PCUICSubstitution PCUICSubslet
  PCUICAnnotationSkeleton PCUICNamelessDef PCUICWfUniverses PCUICWeakeningEnv.
Import PCUICAlphaCase PCUICNormalComplete PCUICNormalCertificate PCUICNormalInjectivity
  PCUICContextSelfInstantiation PCUICInstConv.
Import TemplateAnnotationCompleteness.
Import PCUICEliminators PCUICEliminatorsCorrect.
Import Lia.
Import PCUICFixElimGuard.
Import PCUICEnvironment.
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section ResultSorts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** In a typed terminal case the stored sort is exactly the sort assigned to
    the motive application by [type_Case]. *)
Lemma elim_guard_case_return_sorted Γ ci p scrutinee branches ty :
  typing Σ Γ (tCase ci p scrutinee branches) ty ->
  ∑ mib idecl, declared_inductive Σ ci.(ci_ind) mib idecl ×
    wf_predicate mib idecl p ×
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mib idecl p)
      p.(preturn) (tSort p.(psort)).
Proof.
  intros typed.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as [mib [idecl [indices [s [declared [returns [scrut [side [branches_typed result]]]]]]]]].
  destruct side. subst s. exists mib, idecl. split; [assumption|]. split; assumption.
Qed.


(** Reintroduce a let binder when opening the declared type. The type
    assigned to its body converts to the weakened type of the let. *)
Lemma elim_guard_let_body_sorted Γ na sA value A body body_type s :
  typing Σ Γ (tLetIn na sA value A body body_type) (tSort s) ->
  typing Σ (Γ ,, vdef na sA value A) body (tSort s).
Proof.
  intros typed.
  destruct (inversion_tLetIn typed)
    as [sB [declaration [sorted typed_body]]].
  pose (d := vdef na sA value A).
  pose proof (typing_wf_local typed_body) as local.
  assert (rebuilt : typing Σ Γ (tLetIn na sA value A body body_type)
      (subst0 [value] body_type)).
  { eapply type_LetIn; eassumption. }
  pose proof (weakening Σ Γ [d] _ _ wfΣ local rebuilt) as lifted_rebuilt.
  pose proof (weakening Σ Γ [d] _ _ wfΣ local typed) as lifted_typed.
  change (typing Σ (Γ ,, d) (lift0 1 (tLetIn na sA value A body body_type))
    (tSort s)) in lifted_typed.
  pose proof (typing_unique_path wfΣ _ _ _ _ lifted_rebuilt lifted_typed) as path.
  eapply typing_along_cumul_path; [exact path|].
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ)
    (Γ := Γ) (Δ := [d]) local) as unfold_definition.
  pose proof (typing_subst_congr (wfΣ := wfΣ) sorted _ _ _ _ _
    unfold_definition) as type_conversion.
  rewrite !subst_ids, unfold_local_definitions_inst in type_conversion.
  unfold d in type_conversion.
  cbn [unfolded_context_entries unfold_local_definitions vdef decl_body inst List.map length] in type_conversion.
  rewrite ?subst_ids in type_conversion.
  change (cumulSpec0 typing Σ (Γ ,, d) Conv (body_type.[[lift0 1 value] ⋅n ↑^1])
    body_type (tSort sB)) in type_conversion.
  assert (lifted :
      body_type.[[lift0 1 value] ⋅n ↑^1] = lift0 1 (subst0 [value] body_type)).
  { rewrite subst0_inst, !lift0_inst, inst_assoc.
    apply inst_ext. intros i. rewrite subst_consn_compose. cbn [map].
    now rewrite compose_ids_l. }
  rewrite lifted in type_conversion.
  eapply type_Cumul; [exact typed_body| |].
  - exact (cumul_typing wfΣ _ Conv _ _ _ type_conversion).1.
  - exact (cumul_Sym typing Σ _ Conv _ _ _ type_conversion).
Qed.

(** Open the declared product telescope. Each product pins the sort of its
    codomain, regardless of type conversions above that product. *)
Lemma elim_guard_product_result_sorted Γ ty declared_sort Δ result terminal_sort :
  decompose_prod_decls ty declared_sort = (Δ, result, terminal_sort) ->
  typing Σ Γ ty (tSort declared_sort) ->
  typing Σ (Δ ++ Γ) result (tSort terminal_sort).
Proof.
  induction ty using term_forall_list_ind in Γ, declared_sort, Δ, result, terminal_sort |- *;
    intros decomposed typed;
    cbn [decompose_prod_decls] in decomposed;
    try solve [injection decomposed as <- <- <-; exact typed].
  - destruct (decompose_prod_decls ty2 sB) as [[inner head] head_sort] eqn:split.
    injection decomposed as <- <- <-.
    rewrite <- app_assoc.
    exact (IHty2 _ _ _ _ _ split (inversion_Prod_codom typed)).
  - destruct (decompose_prod_decls ty3 declared_sort) as [[inner head] head_sort] eqn:split.
    injection decomposed as <- <- <-.
    rewrite <- app_assoc.
    exact (IHty3 _ _ _ _ _ split (elim_guard_let_body_sorted _ _ _ _ _ _ _ _ typed)).
Qed.

(** The two sort checks are on the terminal applications. Once the typing
    of the eliminator spine gives those applications the motive sort,
    uniqueness of sorts relates it to their cached sorts. *)
Lemma elim_guard_cached_result_flags Γ Γ' result preturn result_sort match_sort target_sort :
  typing Σ Γ result (tSort result_sort) ->
  typing Σ Γ result (tSort target_sort) ->
  typing Σ Γ' preturn (tSort match_sort) ->
  typing Σ Γ' preturn (tSort target_sort) ->
  Bool.eqb (Sort.is_propositional target_sort) (Sort.is_propositional result_sort) &&
  Bool.eqb (Sort.is_propositional target_sort) (Sort.is_propositional match_sort) = true.
Proof.
  intros result_cached result_target match_cached match_target.
  pose proof (sort_of_type_unique wfΣ hNorm hInj result_target result_cached) as result_equal.
  pose proof (sort_of_type_unique wfΣ hNorm hInj match_target match_cached) as match_equal.
  assert (flags : forall a b, compare_sort Σ Conv a b ->
    Bool.eqb (Sort.is_propositional a) (Sort.is_propositional b) = true).
  { intros [] []; cbn; intuition. }
  now rewrite (flags _ _ result_equal), (flags _ _ match_equal).
Qed.

(** Change the assigned type of a candidate application using the other
    type of its function. The cached annotations and the argument itself
    stay in place. *)
Local Lemma elim_guard_application_retype Γ na sA sB A B f arg U
    expected_name expected_domain_sort expected_result_sort expected_domain expected_result :
  typing Σ Γ (tApp na sA sB A B f arg) U ->
  typing Σ Γ f (tProd expected_name expected_domain_sort expected_result_sort
    expected_domain expected_result) ->
  typing Σ Γ (tApp na sA sB A B f arg) (subst0 [arg] expected_result) ×
    compare_sort Σ Conv sB expected_result_sort.
Proof.
  intros application expected_head.
  destruct (inversion_tApp application)
    as [domain [codomain [actual_head argument]]].
  pose proof (type_Prod Σ Γ na A B sA sB domain codomain) as actual_product.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) expected_head) as [s expected_product].
  pose proof (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ f _ _ actual_head expected_head) actual_product) as products.
  destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _
    actual_product expected_product products)
    as [_ [_ [_ [result_sorts [_ [_ codomains]]]]]].
  assert (assignment : subslet Σ Γ [arg] [vass na sA A]).
  { now eapply subslet_ass_tip. }
  pose proof (substitution_cumulSpec0_0 (wfΣ := wfΣ) assignment
    (typing_wf_local codomain) codomains) as converted.
  split; [|exact result_sorts].
  eapply type_Cumul.
  - exact (type_App Σ Γ f na A B sA sB arg domain codomain actual_head argument).
  - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
  - exact converted.
Qed.

(** The product sorts exposed by the supplied arguments. Local definitions
    are instantiated between arguments. The residual type is unrestricted. *)
Inductive application_result_flags : term -> nat -> list bool -> Type :=
| application_flags_done ty : application_result_flags ty 0 []
| application_flags_prod na sA sB A B size flags :
    application_result_flags B size flags ->
    application_result_flags (tProd na sA sB A B) (S size)
      (Sort.is_propositional sB :: flags)
| application_flags_let na s value A B cache size flags :
    application_result_flags B size flags ->
    application_result_flags (tLetIn na s value A B cache) (S size) flags.

Local Lemma application_result_flags_subst ty size flags values depth :
  application_result_flags ty size flags ->
  application_result_flags (subst values depth ty) size flags.
Proof.
  induction 1 in depth |- *; cbn; constructor; auto.
Qed.

(** Each application stores a codomain sort convertible to the corresponding
    one in the declared type of its head. The comparison uses the candidate's
    actual arguments at each step. *)
Lemma typed_application_result_flags Γ head spine ty expected size flags :
  application_result_flags expected size flags ->
  typing Σ Γ head expected ->
  #|spine| = #|flags| ->
  typing Σ Γ (mkApps head spine) ty ->
  map (fun annotation => Sort.is_propositional annotation.(aa_scod)) spine = flags.
Proof.
  revert expected head spine ty flags.
  induction size as [|size ih]; intros expected head spine ty flags layout head_typed count typed;
    inversion layout as [|na sA sB A B tail_size tail_flags rest
      |na sA value A B cache tail_size tail_flags rest]; subst expected flags;
    try subst tail_size; clear layout.
  - destruct spine; [reflexivity|cbn in count; discriminate].
  - destruct spine as [|[app_name app_domain_sort app_result_sort app_domain app_result arg] spine];
      [cbn in count; discriminate|].
    cbn [mkApps] in typed |- *.
    destruct (annotated_mkApps_head typed) as [r first_typed].
    destruct (elim_guard_application_retype _ _ _ _ _ _ _ _ _ _ _ _ _ _
      first_typed head_typed) as [next sorts].
    assert (same_flag : Sort.is_propositional app_result_sort = Sort.is_propositional sB).
    { destruct app_result_sort, sB; cbn in sorts |- *; tauto. }
    cbn [map aa_scod]. f_equal; [exact same_flag|].
    eapply (ih (subst0 [arg] B) _ spine ty); [|exact next| |exact typed].
    + eapply application_result_flags_subst; eassumption.
    + cbn in count; congruence.
  - destruct (annotated_typing_boundary (wfΣ := wfΣ) head_typed) as [r sorted].
    destruct (inversion_tLetIn sorted)
      as [r' [declaration [sorted_type sorted_body]]].
    pose proof (elim_guard_let_body_sorted _ _ _ _ _ _ _ _ sorted) as body_sorted.
    pose proof (substitution_let (wfΣ := wfΣ) body_sorted) as tail_sorted.
    eapply (ih (subst0 [value] B) head spine ty); [| |exact count|exact typed].
    + eapply application_result_flags_subst; eassumption.
    + eapply type_Cumul; [exact head_typed|exact tail_sorted|].
      eapply conv_retarget; [eapply cumul_zeta; eassumption|exact sorted].
Qed.

(** Generated applications of function-valued fields copy their product
    annotations from the field's declared type. *)
Lemma source_application_result_flags ty s head values args out :
  apply_source_type ty s head values args = Some out ->
  ∑ size spine, out.(generated_value) = mkApps head spine ×
    #|spine| = #|args| ×
    application_result_flags ty size
      (map (fun annotation => Sort.is_propositional annotation.(aa_scod)) spine).
Proof.
  induction ty using term_forall_list_ind in s, head, values, args |- *;
    cbn [apply_source_type];
    try solve [destruct args; [intros [= <-]; exists 0, []; cbn; repeat split; constructor|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    intro generated.
    destruct (IHty2 _ _ _ _ generated) as [size [spine [body [arity flags]]]].
    exists (S size),
      (mk_app_annot n sA sB (subst values 0 ty1) (subst values 1 ty2) arg :: spine).
    split; [exact body|]. split; [now cbn; f_equal|now constructor].
  - intro generated.
    destruct (IHty3 _ _ _ _ generated) as [size [spine [body [arity flags]]]].
    exists (S size), spine. split; [exact body|]. split; [exact arity|now constructor].
Qed.

(** Generated methods and recursive calls use the codomain sorts of their
    rebuilt product telescopes. *)
Lemma telescope_application_result_flags decls result s head values args out :
  apply_telescope decls result s head values args = Some out ->
  ∑ size spine, out.(generated_value) = mkApps head spine ×
    #|spine| = #|args| ×
    application_result_flags (it_mkProd_or_LetIn (List.rev decls) s result) size
      (map (fun annotation => Sort.is_propositional annotation.(aa_scod)) spine).
Proof.
  induction decls as [|[na [value|] A sa] decls ih] in head, values, args |- *.
  - destruct args; [|discriminate].
    intros [= <-]. exists 0, []. cbn. repeat split; constructor.
  - cbn [apply_telescope decl_body List.rev].
    intro generated.
    destruct (ih _ _ _ generated) as [size [spine [body [arity flags]]]].
    exists (S size), spine. split; [exact body|]. split; [exact arity|].
    rewrite it_mkProd_or_LetIn_app. cbn [it_mkProd_or_LetIn fold_left mkProd_or_LetIn
      decl_body decl_name decl_type decl_sort].
    now apply application_flags_let.
  - destruct args as [|arg args]; [discriminate|].
    cbn [apply_telescope decl_body decl_sort decl_type decl_name List.rev].
    intro generated.
    destruct (ih _ _ _ generated) as [size [spine [body [arity flags]]]].
    set (cod := close_prods (List.rev decls) s result) in *.
    exists (S size), (mk_app_annot na sa cod.2
      (subst values 0 A) (subst values 1 cod.1) arg :: spine).
    split; [exact body|]. split; [now cbn; f_equal|].
    rewrite it_mkProd_or_LetIn_app.
    cbn [it_mkProd_or_LetIn fold_left mkProd_or_LetIn
      decl_body decl_name decl_type decl_sort map aa_scod].
    now apply application_flags_prod.
Qed.

(** A motive type ends in a sort after its products and lets. Neither
    instantiation nor the cached type on a let changes that fact. *)
Inductive motive_type_telescope (target : sort) : term -> nat -> nat -> Type :=
| motive_telescope_sort : motive_type_telescope target (tSort target) 0 0
| motive_telescope_prod na sA sB A B size arity :
    motive_type_telescope target B size arity ->
    motive_type_telescope target (tProd na sA sB A B) (S size) (S arity)
| motive_telescope_let na s value A B cache size arity :
    motive_type_telescope target B size arity ->
    motive_type_telescope target (tLetIn na s value A B cache) (S size) arity.

Local Lemma subst_motive_telescope target ty size arity values depth :
  motive_type_telescope target ty size arity ->
  motive_type_telescope target (subst values depth ty) size arity.
Proof.
  induction 1 in depth |- *; cbn; constructor; auto.
Qed.

Lemma motive_telescope_generated Δ target r :
  motive_type_telescope target (it_mkProd_or_LetIn Δ r (tSort target))
    #|Δ| (context_assumptions Δ).
Proof.
  induction Δ as [|d Δ ih] using rev_ind; [constructor|].
  rewrite it_mkProd_or_LetIn_app, length_app, context_assumptions_app.
  destruct d as [na [value|] A s];
    cbn [it_mkProd_or_LetIn fold_left mkProd_or_LetIn decl_body decl_name decl_type
      decl_sort context_assumptions length];
    rewrite ?Nat.add_0_r, !Nat.add_1_r; constructor; exact ih.
Qed.

Lemma motive_telescope_decompose target ty declared_sort Δ terminal_sort :
  decompose_prod_decls ty declared_sort = (Δ, tSort target, terminal_sort) ->
  motive_type_telescope target ty #|Δ| (context_assumptions Δ).
Proof.
  induction ty in declared_sort, Δ, terminal_sort |- *;
    cbn [decompose_prod_decls]; intro decomposed;
    try discriminate.
  - injection decomposed as <- <- <-. constructor.
  - destruct (decompose_prod_decls ty2 sB) as [[inner head] head_sort] eqn:found.
    inversion decomposed; subst.
    rewrite length_app, context_assumptions_app.
    cbn [length context_assumptions decl_body].
    rewrite !Nat.add_1_r. constructor.
    now apply (IHty2 sB inner terminal_sort).
  - destruct (decompose_prod_decls ty3 declared_sort) as [[inner head] head_sort] eqn:found.
    inversion decomposed; subst.
    rewrite length_app, context_assumptions_app.
    cbn [length context_assumptions decl_body].
    rewrite Nat.add_1_r, Nat.add_0_r. constructor.
    now apply (IHty3 declared_sort inner terminal_sort).
Qed.

Lemma motive_telescope_lift target ty size arity amount depth :
  motive_type_telescope target ty size arity ->
  motive_type_telescope target (lift amount depth ty) size arity.
Proof.
  induction 1 in depth |- *; cbn; constructor; auto.
Qed.

Lemma motive_telescope_from_layout target ty other size arity :
  nl (annotation_skeleton ty) = nl (annotation_skeleton other) ->
  motive_type_telescope target ty size arity ->
  motive_type_telescope target other size arity.
Proof.
  intros same layout.
  induction layout in other, same |- *; destruct other; cbn in same;
    try discriminate; injection same; intros; subst; constructor; eauto.
Qed.

(** Walk the candidate's actual application, taking its arity from the
    generated shape. Typing determines the residual product after each
    argument and zeta removes telescope definitions. *)
Lemma elim_guard_motive_spine_sorted Γ expected head spine U size target arity :
  motive_type_telescope target expected size arity ->
  typing Σ Γ head expected ->
  #|spine| = arity ->
  typing Σ Γ (mkApps head spine) U ->
  typing Σ Γ (mkApps head spine) (tSort target).
Proof.
  revert expected head spine U arity.
  induction size as [|size ih]; intros expected head spine U arity telescope head_typed count typed;
    inversion telescope as [|na sA sB A B rest_size rest_arity nested
      |na sA value A B cache rest_size rest_arity nested]; subst expected; try subst rest_size; clear telescope.
  - destruct spine; [exact head_typed|cbn in count; congruence].
  - destruct spine as [|[app_name app_domain_sort app_result_sort app_domain app_result arg] spine];
      [cbn in count; congruence|].
    cbn [mkApps] in typed |- *.
    destruct (annotated_mkApps_head typed) as [r first_typed].
    eapply (ih (subst0 [arg] B) _ spine U); [| | |exact typed].
    + eapply subst_motive_telescope; eassumption.
    + exact (elim_guard_application_retype _ _ _ _ _ _ _ _ _ _ _ _ _ _
        first_typed head_typed).1.
    + cbn in count; congruence.
  - destruct (annotated_typing_boundary (wfΣ := wfΣ) head_typed) as [r sorted].
    destruct (inversion_tLetIn sorted)
      as [r' [declaration [sorted_type sorted_body]]].
    pose proof (elim_guard_let_body_sorted _ _ _ _ _ _ _ _ sorted) as body_sorted.
    pose proof (substitution_let (wfΣ := wfΣ) body_sorted) as tail_sorted.
    eapply (ih (subst0 [value] B) head spine U); [| | |exact typed].
    + eapply subst_motive_telescope; eassumption.
    + eapply type_Cumul; [exact head_typed|exact tail_sorted|].
      eapply conv_retarget; [eapply cumul_zeta; eassumption|exact sorted].
    + congruence.
Qed.

(** The generated layout fixes the head position and how many arguments the
    motive consumes. Those facts suffice to recover the sort of the actual
    application using only the actual declaration in its context. *)
Lemma elim_guard_motive_result_sorted Γ result ty target position spine decl motive_length :
  decompose_app result = (tRel position, spine) ->
  nth_error Γ position = Some decl ->
  motive_type_telescope target (lift0 (S position) decl.(decl_type)) motive_length #|spine| ->
  typing Σ Γ result ty ->
  typing Σ Γ result (tSort target).
Proof.
  intros application declaration motive typed.
  rewrite (decompose_app_inv application) in typed |- *.
  eapply elim_guard_motive_spine_sorted; [exact motive| |reflexivity|exact typed].
  exact (type_Rel Σ Γ _ _ (typing_wf_local typed) declaration).
Qed.
(** Open the body binders, leaving the terminal match and its cached
    predicate context intact. *)
Fixpoint open_eliminator_body (body : term) : context * term :=
  match body with
  | tLambda na sA _ A _ tail =>
      let '(Δ, terminal) := open_eliminator_body tail in
      (Δ ++ [vass na sA A], terminal)
  | tLetIn na s value A tail _ =>
      let '(Δ, terminal) := open_eliminator_body tail in
      (Δ ++ [vdef na s value A], terminal)
  | terminal => ([], terminal)
  end.

Lemma open_eliminator_body_close Δ ty s body opened terminal :
  open_eliminator_body body = (opened, terminal) ->
  open_eliminator_body (it_mkLambda_or_LetIn Δ ty s body) = (opened ++ Δ, terminal).
Proof.
  induction Δ as [|decl Δ ih] in ty, s, body, opened, terminal |- *; intro viewed.
  - cbn [it_mkLambda_or_LetIn List.fold_left fst]. now rewrite app_nil_r.
  - change (decl :: Δ) with ([decl] ++ Δ). rewrite it_mkLambda_or_LetIn_app.
    assert (wrapped : open_eliminator_body (it_mkLambda_or_LetIn [decl] ty s body) =
      (opened ++ [decl], terminal)).
    { destruct decl as [na [value|] A sA];
        cbn [it_mkLambda_or_LetIn List.fold_left fst snd mkLambda_or_LetIn
          decl_body open_eliminator_body]; now rewrite viewed. }
    rewrite (ih _ _ _ _ _ wrapped). now rewrite app_assoc.
Qed.

Definition eliminator_retained_declaration (decl : context_decl) : context_decl :=
  let keep := fun t => nl (annotation_skeleton t) in
  match decl.(decl_body) with
  | None => vass (anonymize decl.(decl_name)) Sort.type0 (keep decl.(decl_type))
  | Some value => vdef (anonymize decl.(decl_name)) Sort.type0
      (keep value) (keep decl.(decl_type))
  end.

Lemma open_eliminator_body_retained body :
  let '(Δ, terminal) := open_eliminator_body body in
  open_eliminator_body (nl (annotation_skeleton body)) =
    (map eliminator_retained_declaration Δ, nl (annotation_skeleton terminal)).
Proof.
  induction body; cbn [open_eliminator_body annotation_skeleton nl];
    try reflexivity.
  - destruct (open_eliminator_body body3) as [Δ terminal].
    now rewrite IHbody3, map_app.
  - destruct (open_eliminator_body body3) as [Δ terminal].
    now rewrite IHbody3, map_app.
Qed.

Lemma open_eliminator_type_retained ty ty_sort erased_sort :
  let '(Δ, terminal, _) := decompose_prod_decls ty ty_sort in
  (decompose_prod_decls (nl (annotation_skeleton ty)) erased_sort).1 =
    (map eliminator_retained_declaration Δ, nl (annotation_skeleton terminal)).
Proof.
  induction ty in ty_sort, erased_sort |- *;
    cbn [decompose_prod_decls annotation_skeleton nl]; try reflexivity.
  - specialize (IHty2 sB Sort.type0).
    destruct (decompose_prod_decls ty2 sB) as [[Δ terminal] sort].
    destruct (decompose_prod_decls (nl (annotation_skeleton ty2)) Sort.type0)
      as [[erased_ctx erased_terminal] erased_terminal_sort].
    cbn [fst] in IHty2. injection IHty2 as -> ->.
    now rewrite map_app.
  - specialize (IHty3 ty_sort erased_sort).
    destruct (decompose_prod_decls ty3 ty_sort) as [[Δ terminal] sort].
    destruct (decompose_prod_decls (nl (annotation_skeleton ty3)) erased_sort)
      as [[erased_ctx erased_terminal] erased_terminal_sort].
    cbn [fst] in IHty3. injection IHty3 as -> ->.
    now rewrite map_app.
Qed.

(** The actual telescope is linked to the generated telescope at the one
    declaration naming the motive. *)
Lemma motive_declaration_from_retained_context Γ Γ' position expected :
  map eliminator_retained_declaration Γ = map eliminator_retained_declaration Γ' ->
  nth_error Γ' position = Some expected ->
  ∑ found, nth_error Γ position = Some found ×
    nl (annotation_skeleton expected.(decl_type)) = nl (annotation_skeleton found.(decl_type)).
Proof.
  intros retained expected_at.
  pose proof (f_equal (fun ctx => nth_error ctx position) retained) as at_position.
  cbn beta in at_position.
  rewrite !nth_error_map, expected_at in at_position.
  destruct (nth_error Γ position) as [found|] eqn:lookup; [|discriminate].
  exists found. split; [reflexivity|].
  injection at_position as same.
  destruct found as [na [value|] A s], expected as [na' [value'|] A' s'];
    cbn [eliminator_retained_declaration] in same; inversion same; cbn [decl_type]; symmetry; assumption.
Qed.

Lemma open_eliminator_body_typed Γ body ty Δ terminal :
  open_eliminator_body body = (Δ, terminal) ->
  typing Σ Γ body ty ->
  ∑ terminal_type, typing Σ (Δ ++ Γ) terminal terminal_type.
Proof.
  induction body in Γ, ty, Δ, terminal |- *;
    intros open_body typed; cbn [open_eliminator_body] in open_body;
    try solve [injection open_body as <- <-; now exists ty].
  - destruct (open_eliminator_body body3) as [inner core] eqn:opened.
    injection open_body as <- <-.
    rewrite <- app_assoc.
    exact (IHbody3 _ _ _ _ eq_refl (inversion_tLambda typed).2.2).
  - destruct (open_eliminator_body body3) as [inner core] eqn:opened.
    injection open_body as <- <-.
    rewrite <- app_assoc.
    exact (IHbody3 _ _ _ _ eq_refl (inversion_tLetIn typed).π2.2.2).
Qed.

Local Lemma open_eliminator_match_sort body Δ ci p scrutinee branches :
  open_eliminator_body body = (Δ, tCase ci p scrutinee branches) ->
  match_result_sort body = Some p.(psort).
Proof.
  induction body in Δ |- *; cbn [open_eliminator_body match_result_sort];
    intros opened; try discriminate.
  - destruct (open_eliminator_body body3) as [inner core].
    inversion opened; subst. eapply IHbody3; reflexivity.
  - destruct (open_eliminator_body body3) as [inner core].
    inversion opened; subst. eapply IHbody3; reflexivity.
  - inversion opened; reflexivity.
Qed.

Lemma decomposed_eliminator_result_sort ty s Δ result rs :
  decompose_prod_decls ty s = (Δ, result, rs) ->
  isApp result = true ->
  eliminator_result_sort ty s = Some rs.
Proof.
  induction ty in s, Δ, result, rs |- *; cbn [decompose_prod_decls];
    intros decomposed application; try solve [injection decomposed as <- <- <-; discriminate application].
  - cbn [eliminator_result_sort].
    destruct (decompose_prod_decls ty2 sB) as [[inner head] head_sort] eqn:found.
    injection decomposed as <- <- <-. exact (IHty2 _ _ _ _ found application).
  - cbn [eliminator_result_sort].
    destruct (decompose_prod_decls ty3 s) as [[inner head] head_sort] eqn:found.
    injection decomposed as <- <- <-. exact (IHty3 _ _ _ _ found application).
  - now injection decomposed as <- <- <-.
Qed.

(** The syntactic parts of the result-sort argument. A generated motive
    has a declared product/let telescope ending in a sort, and the
    application consumes every assumption in that telescope. *)
Record eliminator_motive_application (Γ : context) (application : term) (target : sort) : Type :=
  { motive_application_index : nat;
    motive_application_spine : list app_annot;
    motive_application_declaration : context_decl;
    motive_application_length : nat;
    motive_application_head :
      decompose_app application = (tRel motive_application_index, motive_application_spine);
    motive_application_lookup :
      nth_error Γ motive_application_index = Some motive_application_declaration;
    motive_application_type :
      motive_type_telescope target (lift0 (S motive_application_index)
        motive_application_declaration.(decl_type))
        motive_application_length #|motive_application_spine| }.

(** A motive occurrence is determined by its relative head and the
    length of the application spine. The cached annotations do not enter
    either part of this calculation. *)
Fixpoint motive_application_shape (application : term) (arity : nat) : option (nat * nat) :=
  match application with
  | tRel index => Some (index, arity)
  | tApp _ _ _ _ _ fn _ => motive_application_shape fn (S arity)
  | _ => None
  end.

Lemma motive_application_shape_mkApps fn spine arity :
  motive_application_shape (mkApps fn spine) arity =
    motive_application_shape fn (#|spine| + arity).
Proof.
  induction spine as [|entry spine ih] in fn, arity |- *; [reflexivity|].
  cbn [mkApps]. rewrite ih. cbn [mkApp motive_application_shape length].
  first [reflexivity|now rewrite Nat.add_succ_r].
Qed.

Lemma motive_application_shape_retained left right arity :
  nl (annotation_skeleton left) = nl (annotation_skeleton right) ->
  motive_application_shape left arity = motive_application_shape right arity.
Proof.
  induction left in right, arity |- *; destruct right; cbn;
    try reflexivity; try discriminate.
  - now intros [= ->].
  - intros retained. apply IHleft3. now injection retained.
Qed.

Lemma decompose_motive_application application acc index arity :
  motive_application_shape application #|acc| = Some (index, arity) ->
  ∑ spine, decompose_app_rec application acc = (tRel index, spine) × #|spine| = arity.
Proof.
  induction application in acc, index, arity |- *; cbn [motive_application_shape decompose_app_rec];
    try discriminate.
  - intros [= <- <-]. now exists acc.
  - intros shape.
    exact (IHapplication3 (mk_app_annot _ _ _ _ _ _ :: acc) _ _ shape).
Qed.

Lemma elim_guard_motive_application_from_layout Γ application target position arity decl length :
  motive_application_shape application 0 = Some (position, arity) ->
  nth_error Γ position = Some decl ->
  motive_type_telescope target decl.(decl_type) length arity ->
  eliminator_motive_application Γ application target.
Proof.
  intros shape lookup motive.
  destruct (decompose_motive_application application [] position arity shape)
    as [spine [decomposed length_spine]].
  refine {| motive_application_head := decomposed; motive_application_lookup := lookup;
    motive_application_length := length |}.
  rewrite length_spine. now apply motive_telescope_lift.
Qed.

Local Lemma generated_application_shape Δ result s head values args out arity :
  apply_telescope Δ result s head values args = Some out ->
  motive_application_shape out.(generated_value) arity =
    motive_application_shape head (#|args| + arity)
  /\ #|args| = context_assumptions Δ.
Proof.
  induction Δ as [|[na [value|] A sA] Δ ih] in head, values, args |- *;
    cbn [apply_telescope].
  - destruct args; [|discriminate]. intros [= <-]. now split.
  - intros built. exact (ih _ _ _ built).
  - destruct args as [|argument args]; [discriminate|].
    intros built. destruct (ih _ _ _ built) as [shape count].
    split; [|now cbn [length context_assumptions]; rewrite count].
    rewrite shape. cbn [motive_application_shape length].
    first [reflexivity|now rewrite Nat.add_succ_r].
Qed.

Lemma generated_motive_application_shape Γ position args out decl Δ s target :
  nth_error Γ position = Some decl ->
  decompose_prod_decls (lift0 (S position) decl.(decl_type)) decl.(decl_sort) =
    (Δ, tSort target, s) ->
  apply_rel Γ position args = Some out ->
  motive_application_shape out.(generated_value) 0 = Some (position, context_assumptions Δ).
Proof.
  intros found motive built.
  unfold apply_rel in built.
  rewrite found in built. cbn in built. rewrite motive in built.
  destruct (generated_application_shape _ _ _ _ _ _ _ 0 built) as [shape count].
  rewrite shape, Nat.add_0_r, count, context_assumptions_rev.
  reflexivity.
Qed.

Local Lemma motive_telescope_decompose_inv target ty size arity s :
  motive_type_telescope target ty size arity ->
  ∑ Δ rs, decompose_prod_decls ty s = (Δ, tSort target, rs) ×
    context_assumptions Δ = arity.
Proof.
  intros layout. induction layout as [|na sA sB A B size arity nested ih
    |na sort value A B cache size arity nested ih] in s |- *;
    cbn [decompose_prod_decls].
  - exists [], s. now split.
  - destruct (ih sB) as [Δ [rs [found count]]]. rewrite found.
    exists (Δ ++ [vass na sA A]), rs. split; [reflexivity|].
    rewrite context_assumptions_app, count. cbn. now rewrite Nat.add_1_r.
  - destruct (ih s) as [Δ [rs [found count]]]. rewrite found.
    exists (Δ ++ [vdef na sort value A]), rs. split; [reflexivity|].
    rewrite context_assumptions_app, count. cbn. now rewrite Nat.add_0_r.
Qed.

Lemma elim_guard_generated_motive_transfer Γ Γ' term position out decl decl' args target size arity :
  nl (annotation_skeleton term) = nl (annotation_skeleton out.(generated_value)) ->
  nth_error Γ position = Some decl ->
  nth_error Γ' position = Some decl' ->
  nl (annotation_skeleton decl'.(decl_type)) = nl (annotation_skeleton decl.(decl_type)) ->
  motive_type_telescope target decl'.(decl_type) size arity ->
  apply_rel Γ' position args = Some out ->
  eliminator_motive_application Γ term target.
Proof.
  intros retained actual generated same_decl motive applied.
  pose proof (motive_telescope_lift _ _ _ _ (S position) 0 motive) as lifted.
  destruct (motive_telescope_decompose_inv _ _ _ _ decl'.(decl_sort) lifted)
    as [Δ [r [opened count]]].
  pose proof (generated_motive_application_shape _ _ _ _ _ _ _ _ generated opened applied) as shape.
  rewrite count in shape.
  eapply elim_guard_motive_application_from_layout; [|exact actual|].
  - rewrite (motive_application_shape_retained _ _ _ retained). exact shape.
  - exact (motive_telescope_from_layout _ _ _ _ _ same_decl motive).
Qed.

Local Lemma elim_guard_typed_motive_result Γ result ty target :
  eliminator_motive_application Γ result target ->
  typing Σ Γ result ty ->
  typing Σ Γ result (tSort target).
Proof.
  intros [position spine decl length application declaration motive] typed.
  eapply elim_guard_motive_result_sorted; eassumption.
Qed.

(** A typed case supplies the sort and elimination permission needed to
    type the corresponding generated case. *)
Lemma elim_guard_case_motive_permitted Γ ci p scrutinee branches ty target :
  typing Σ Γ (tCase ci p scrutinee branches) ty ->
  (forall mib idecl, declared_inductive Σ ci.(ci_ind) mib idecl ->
    wf_predicate mib idecl p ->
    eliminator_motive_application
      (Γ ,,, case_predicate_context ci.(ci_ind) mib idecl p) p.(preturn) target) ->
  ∑ mib idecl, declared_inductive Σ ci.(ci_ind) mib idecl ×
    (wf_sort Σ target /\ is_allowed_ind_elimination idecl.(ind_kelim) target = true).
Proof.
  intros typed motive.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as [mib [idecl [indices [s [declared [returns [scrut [side [branches_typed result]]]]]]]]].
  destruct side as [npars predicate instance local cache allowed relevance
    arguments finite no_eta cached_indices cached_sort].
  pose proof (elim_guard_typed_motive_result _ _ _ _
    (motive _ _ declared predicate) returns) as target_typed.
  pose proof (sort_of_type_unique wfΣ hNorm hInj target_typed returns) as same_sort.
  exists mib, idecl. split; [exact declared|]. split.
  - exact (typing_wf_sort wfΣ target_typed).
  - destruct idecl.(ind_kelim) as [permission|]; [|discriminate].
    destruct permission, target, s; cbn in *; try contradiction; exact allowed.
Qed.

(** With the motive positions and arities recovered from the generated
    layout, the two result-sort comparisons follow from the candidate's
    typing. The generated reference need not itself have a typing proof. *)
Lemma elim_guard_component_result_sorts Γ mfix def target Δ result rs
    body_prefix ci p scrutinee branches :
  decompose_prod_decls def.(dtype) def.(dsort) = (Δ, result, rs) ->
  isApp result = true ->
  open_eliminator_body def.(dbody) = (body_prefix, tCase ci p scrutinee branches) ->
  eliminator_motive_application (Δ ++ Γ) result target ->
  (forall mib idecl, declared_inductive Σ ci.(ci_ind) mib idecl ->
    wf_predicate mib idecl p ->
    eliminator_motive_application
      ((Γ ,,, fix_context mfix ,,, body_prefix) ,,, case_predicate_context ci.(ci_ind) mib idecl p)
      p.(preturn) target) ->
  on_def_type (lift_typing1 (typing Σ)) Γ def ->
  on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ def ->
  check_result_sorts target def = true.
Proof.
  intros type_shape result_is_app body_shape result_motive case_motive type_typed body_typed.
  pose proof (elim_guard_product_result_sorted _ _ _ _ _ _ type_shape
    (unlift_TypUniv type_typed)) as sorted_result.
  pose proof (elim_guard_typed_motive_result _ _ _ _ result_motive sorted_result) as target_result.
  destruct body_typed as [typed_body _].
  destruct (open_eliminator_body_typed _ _ _ _ _ body_shape typed_body) as [case_type typed_case].
  destruct (elim_guard_case_return_sorted _ _ _ _ _ _ typed_case)
    as [mib [idecl [declared [predicate_wf sorted_return]]]].
  pose proof (elim_guard_typed_motive_result _ _ _ _ (case_motive _ _ declared predicate_wf) sorted_return)
    as target_return.
  unfold check_result_sorts.
  rewrite (decomposed_eliminator_result_sort _ _ _ _ _ type_shape result_is_app).
  rewrite (open_eliminator_match_sort _ _ _ _ _ _ body_shape).
  eapply elim_guard_cached_result_flags; eassumption.
Qed.
(** Both motive applications of a component are determined by its checked
    layout. This packages just the syntactic evidence needed by the result
    sort proof. *)
Definition eliminator_component_motives Γ mfix target (def : BasicAst.def sort term) :=
  ∑ Δ result rs body_prefix ci p scrutinee branches,
    (decompose_prod_decls def.(dtype) def.(dsort) = (Δ, result, rs)) ×
    (isApp result = true) ×
    (open_eliminator_body def.(dbody) = (body_prefix, tCase ci p scrutinee branches)) ×
    eliminator_motive_application (Δ ++ Γ) result target ×
    (forall mib idecl, declared_inductive Σ ci.(ci_ind) mib idecl ->
      wf_predicate mib idecl p ->
      eliminator_motive_application
        ((Γ ,,, fix_context mfix ,,, body_prefix) ,,, case_predicate_context ci.(ci_ind) mib idecl p)
        p.(preturn) target).

Lemma elim_guard_block_result_sorts Γ mfix target :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (eliminator_component_motives Γ mfix target) mfix ->
  forallb (check_result_sorts target) mfix = true.
Proof.
  intros types bodies motives.
  apply forallb_forall. intros d member.
  destruct (In_nth_error _ _ member) as [i found].
  destruct (nth_error_all found motives)
    as [Δ [result [rs [body_prefix [ci [p [scrutinee [branches
      [type_shape [application [body_shape [result_motive case_motive]]]]]]]]]]]].
  eapply elim_guard_component_result_sorts; try eassumption;
    [exact (nth_error_all found types)|exact (nth_error_all found bodies)].
Qed.
End ResultSorts.

Module GeneratedResultSorts.
Import GenerationLayout BodyTyping.
Module Gen := PCUICEliminators.

Local Lemma generated_motive_declaration kn u mib target uniform nonuniform i component before after :
  nth_error mib.(ind_bodies) i = Some component ->
  ∑ decl size arity,
    nth_error (before ++ Gen.make_pred_context kn u mib target uniform nonuniform ++ after)
      (#|before| + (#|mib.(ind_bodies)| - S i)) = Some decl ×
    motive_type_telescope target decl.(decl_type) size arity.
Proof.
  intro selected.
  pose (type := Gen.make_type_pred kn u i component target uniform nonuniform i).
  exists (vass (mkBindAnn (nNamed "P") Relevant) type.2 type.1).
  unfold type, Gen.make_type_pred, Gen.close_prods. cbn [fst snd decl_type].
  eexists _, _. split.
  - rewrite nth_error_app_ge by lia.
    replace (#|before| + (#|mib.(ind_bodies)| - S i) - #|before|)
      with (#|mib.(ind_bodies)| - S i) by lia.
    now apply nth_error_app_left, make_pred_context_nth.
  - exact (motive_telescope_generated _ target _).
Qed.

Lemma actual_eliminator_declared_motive Γ kn u mib target uniform nonuniform ctors types defs i canonical def :
  body_return_types kn u mib target uniform nonuniform ctors = Some types ->
  body_definitions kn u mib target uniform nonuniform ctors types = Some defs ->
  nth_error defs i = Some canonical ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical.(dtype)) ->
  ∑ Δ result rs,
    decompose_prod_decls def.(dtype) def.(dsort) = (Δ, result, rs) ×
    isApp result = true ×
    eliminator_motive_application (Δ ++ Γ) result target.
Proof.
  intros returns definitions selected retained.
  destruct (body_definition_data _ _ _ _ _ _ _ _ _ _ _ definitions selected)
    as [component [return_type [body [component_at [type_at [made_case def_eq]]]]]].
  destruct (sequence_options_spec _ _ returns) as [_ return_entries].
  specialize (return_entries i).
  rewrite nth_error_mapi, component_at, type_at in return_entries.
  cbn [option_map] in return_entries. injection return_entries as made_return.
  set (outer := body_outer kn u mib target uniform nonuniform ctors) in *.
  set (inner := Gen.make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)) in *.
  destruct (Instantiation.make_return_type_lift_decompose _ _ _ _ _ _ _ _ _ _ _ 0 made_return)
    as [out [made_pred [return_eq _]]].
  pose proof (make_pred_isApp _ _ _ _ _ _ made_pred) as is_application.
  assert (canonical_type : Gen.decompose_prod_decls canonical.(dtype) canonical.(dsort) =
    (inner ++ outer, out.(Gen.generated_value), target)).
  { rewrite def_eq, return_eq. cbn [dtype dsort Gen.close_prods fst snd].
    rewrite <- it_mkProd_or_LetIn_app, <- it_sort_of_prod_app.
    exact (Instantiation.decompose_closed_spine _ _ _ is_application). }
  destruct (Gen.decompose_prod_decls def.(dtype) def.(dsort)) as [[Δ result] rs] eqn:actual.
  exists Δ, result, rs. split; [reflexivity|].
  pose proof (open_eliminator_type_retained canonical.(dtype) canonical.(dsort) Sort.type0) as reference.
  pose proof (open_eliminator_type_retained def.(dtype) def.(dsort) Sort.type0) as candidate.
  rewrite canonical_type in reference. rewrite actual, retained in candidate.
  rewrite reference in candidate. injection candidate as contexts result_layout.
  split.
  { assert (eq_app : isApp result = isApp out.(Gen.generated_value)).
    { destruct result, (Gen.generated_value out); try reflexivity; discriminate result_layout. }
    now rewrite eq_app. }
  destruct (generated_motive_declaration kn u mib target uniform nonuniform i component
    (inner ++ ctors) uniform component_at) as [decl [size [arity [declared generated_motive]]]].
  assert (declared' : nth_error (inner ++ outer)
     (#|nonuniform| + #|Gen.get_indices u component| + 1 + #|ctors| +
       (#|mib.(ind_bodies)| - S i)) = Some decl).
  { unfold outer, body_outer. rewrite <- !app_assoc in declared.
    rewrite length_app in declared.
    assert (inner_length : #|inner| = S (#|Gen.get_indices u component| + #|nonuniform|)).
    { unfold inner. apply make_return_context_length. }
    rewrite inner_length in declared.
    replace (#|nonuniform| + #|Gen.get_indices u component| + 1 + #|ctors| +
      (#|mib.(ind_bodies)| - S i))%nat with
      (S (#|Gen.get_indices u component| + #|nonuniform|) + #|ctors| +
        (#|mib.(ind_bodies)| - S i))%nat by lia.
    exact declared. }
  destruct (motive_declaration_from_retained_context Δ (inner ++ outer) _ _
    (eq_sym contexts) declared') as [actual_decl [actual_at actual_layout]].
  eapply elim_guard_generated_motive_transfer; [exact (eq_sym result_layout)| |exact declared'|exact actual_layout|exact generated_motive|exact made_pred].
  now apply nth_error_app_left.
Qed.
Lemma actual_eliminator_match_motive {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ mfix kn u mib target uniform nonuniform ctors types defs i canonical (def : BasicAst.def sort term) :
  body_definitions kn u mib target uniform nonuniform ctors types = Some defs ->
  nth_error defs i = Some canonical ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical.(dbody)) ->
  ∥ ∑ body_prefix ci p scrutinee branches,
      (open_eliminator_body def.(dbody) = (body_prefix, tCase ci p scrutinee branches)) ×
      (ci.(ci_ind) = mkInd kn i) ×
      (forall mib' idecl', declared_inductive Σ ci.(ci_ind) mib' idecl' ->
        wf_predicate mib' idecl' p ->
        eliminator_motive_application
          ((Γ ,,, fix_context mfix ,,, body_prefix) ,,, case_predicate_context ci.(ci_ind) mib' idecl' p)
          p.(preturn) target) ∥.
Proof.
  intros definitions selected retained.
  destruct (body_definition_data _ _ _ _ _ _ _ _ _ _ _ definitions selected)
    as [component [return_type [body [component_at [type_at [made_case def_eq]]]]]].
  set (outer := body_outer kn u mib target uniform nonuniform ctors) in *.
  set (shared := lift_context #|mib.(ind_bodies)| 0 outer) in *.
  set (local := body_component_context kn u mib target uniform nonuniform ctors i component) in *.
  set (functions := generated_fix_context target
    (map (fun ty => Gen.close_prods outer ty.2 ty.1) types)) in *.
  destruct (generated_case_cache_shape _ _ _ _ _ _ _ _ _ _ _ _ made_case)
    as [predicate [canonical_branches [case_eq [cache_eq _]]]].
  set (info := {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
    ci_relevance := relevance_of_sort target |}) in *.
  pose proof (generated_case_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    made_case case_eq) as data.
  destruct data as [pred_return [result [_ [made_pred [return_eq _]]]]].
  cbn zeta in made_pred.
  lazymatch type of made_pred with
  | Gen.make_pred (?predicate_scope ++ ?scope) ?position _ _ _ = _ =>
      set (pred_prefix := predicate_scope) in *;
      set (pred_position := position) in *
  end.
  assert (canonical_view : open_eliminator_body canonical.(dbody) =
    (local ++ shared, tCase info predicate (tRel 0) canonical_branches)).
  { assert (inner_view : open_eliminator_body (Gen.close_lambdas local body).(Gen.generated_value) =
      (local, tCase info predicate (tRel 0) canonical_branches)).
    { cbn [Gen.close_lambdas Gen.generated_value]. rewrite case_eq.
      exact (open_eliminator_body_close local _ _
        (tCase info predicate (tRel 0) canonical_branches) [] _ eq_refl). }
    rewrite def_eq. cbn [dbody Gen.close_lambdas Gen.generated_value].
    exact (open_eliminator_body_close shared _ _
      (Gen.close_lambdas local body).(Gen.generated_value) local _ inner_view). }
  destruct (open_eliminator_body def.(dbody)) as [body_prefix terminal] eqn:actual.
  pose proof (open_eliminator_body_retained canonical.(dbody)) as reference.
  pose proof (open_eliminator_body_retained def.(dbody)) as candidate.
  rewrite canonical_view in reference. rewrite actual, retained, reference in candidate.
  injection candidate as contexts terminal_layout.
  destruct terminal as [| | | | | | | | | | |ci p scrutinee branches| | | |];
    try discriminate terminal_layout.
  apply sq. exists body_prefix, ci, p, scrutinee, branches. split; [reflexivity|]. split.
  { exact (eq_sym (f_equal (fun t => match t with
      | tCase info _ _ _ => info.(ci_ind)
      | _ => mkInd kn i
      end) terminal_layout)). }
  intros mib' idecl' declared predicate_wf.
  assert (preturn_layout : nl (annotation_skeleton p.(preturn)) =
    nl (annotation_skeleton pred_return.(Gen.generated_value))).
  { rewrite <- return_eq.
    pose proof (f_equal (fun t => match t with tCase _ q _ _ => q.(preturn) | _ => t end)
      terminal_layout) as observed. exact (eq_sym observed). }
  assert (prefix_length : #|case_predicate_context ci.(ci_ind) mib' idecl' p| = #|pred_prefix|).
  { pose proof (f_equal (fun t => match t with tCase _ q _ _ => #|q.(pcontext)| | _ => 0 end)
      terminal_layout) as observed.
    cbn [nl annotation_skeleton nl_predicate erased_context pcontext] in observed.
    unfold erased_context in observed. rewrite !length_map in observed.
    rewrite (case_predicate_context_length predicate_wf), <- observed, cache_eq.
    unfold pred_prefix; cbn [length].
    rewrite ind_predicate_context_length, !lift_context_length.
    unfold Gen.get_indices. now rewrite subst_instance_length. }
  set (inner := Gen.make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)) in *.
  set (position := (#|inner| + #|ctors| + (#|mib.(ind_bodies)| - S i))%nat).
  destruct (generated_motive_declaration kn u mib target uniform nonuniform i component
    (inner ++ ctors) uniform component_at) as [decl [size [arity [declared_base motive]]]].
  rewrite length_app, <- !app_assoc in declared_base.
  assert (body_context_lift : local ++ shared =
      lift_context #|mib.(ind_bodies)| 0 (inner ++ outer)).
  { unfold local, shared, body_component_context. fold outer inner.
    change (lift_context #|mib.(ind_bodies)| #|outer| inner ++ lift_context #|mib.(ind_bodies)| 0 outer = lift_context #|mib.(ind_bodies)| 0 (outer ,,, inner)).
    now rewrite lift_context_app, Nat.add_0_r. }
  set (declaration_cutoff := (#|(inner ++ outer)| - S position)%nat).
  set (opened_decl := map_decl (lift #|mib.(ind_bodies)| declaration_cutoff) decl).
  assert (canonical_at : nth_error (local ++ shared) position = Some opened_decl).
  { rewrite body_context_lift, nth_error_lift_context.
    unfold outer, body_outer, position, opened_decl, declaration_cutoff.
    rewrite declared_base. reflexivity. }
  assert (opened_motive : motive_type_telescope target opened_decl.(decl_type) size arity).
  { unfold opened_decl. rewrite <- map_decl_type. now apply motive_telescope_lift. }
  destruct (motive_declaration_from_retained_context body_prefix (local ++ shared) _ _
    (eq_sym contexts) canonical_at) as [actual_decl [actual_at actual_layout]].
  assert (at_position : pred_position = (#|pred_prefix| + position)%nat).
  { unfold pred_position, pred_prefix, position, inner. cbn [length].
    rewrite make_return_context_length, !lift_context_length. lia. }
  assert (expected_at : nth_error (pred_prefix ++ local ++ shared ++ functions) pred_position = Some opened_decl).
  { rewrite at_position, nth_error_app_ge by lia.
    replace (#|pred_prefix| + position - #|pred_prefix|)%nat with position by lia.
    rewrite app_assoc. now apply nth_error_app_left. }
  assert (candidate_at : nth_error
      ((Γ ,,, fix_context mfix ,,, body_prefix) ,,, case_predicate_context ci.(ci_ind) mib' idecl' p)
      pred_position = Some actual_decl).
  { unfold app_context. rewrite at_position, <- prefix_length, nth_error_app_ge by lia.
    replace (#|case_predicate_context ci.(ci_ind) mib' idecl' p| + position -
      #|case_predicate_context ci.(ci_ind) mib' idecl' p|)%nat with position by lia.
    now apply nth_error_app_left. }
  eapply elim_guard_generated_motive_transfer; [exact preturn_layout|exact candidate_at
    |exact expected_at|exact actual_layout|exact opened_motive|exact made_pred].
Qed.

Lemma generated_eliminator_component_sorts {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
    Γ mfix kn mib u target defs i def :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nl (annotation_skeleton (tFix mfix 0)) = nl (annotation_skeleton (tFix defs 0)) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  nth_error mfix i = Some def ->
  check_result_sorts target def = true /\
  ∥ ∑ declared_block component,
    declared_inductive Σ (mkInd kn i) declared_block component ×
      (wf_sort Σ target /\ is_allowed_ind_elimination component.(ind_kelim) target = true) ∥.
Proof.
  unfold Gen.gen_elim_block.
  destruct (Gen.get_params_sep _ mib u) as [uniform nonuniform].
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|]; [|discriminate].
  fold (body_outer kn u mib target uniform nonuniform ctors).
  fold (body_return_types kn u mib target uniform nonuniform ctors).
  destruct (body_return_types kn u mib target uniform nonuniform ctors) as [types|] eqn:returns;
    [|discriminate].
  intros definitions retained typed_defs typed_bodies found.
  change (body_definitions kn u mib target uniform nonuniform ctors types = Some defs) in definitions.
  change (tFix (map (map_def_anon nl nl) (map skeleton_def mfix)) 0 =
          tFix (map (map_def_anon nl nl) (map skeleton_def defs)) 0) in retained.
  injection retained as retained.
  pose proof (f_equal (fun l => nth_error l i) retained) as matched.
  cbn beta in matched. rewrite !nth_error_map, found in matched.
  destruct (nth_error defs i) as [canonical|] eqn:canonical_at; [|discriminate].
  injection matched as name_eq type_eq body_eq rarg_eq.
  destruct (actual_eliminator_declared_motive Γ kn u mib target uniform nonuniform ctors types defs i canonical def
    returns definitions canonical_at type_eq) as [Δ [result [rs [type_shape [application type_motive]]]]].
  destruct (actual_eliminator_match_motive Σ Γ mfix kn u mib target uniform nonuniform ctors types defs i canonical def
    definitions canonical_at body_eq)
    as [[body_prefix [ci [p [scrutinee [branches [body_shape [owner body_motive]]]]]]]].
  pose proof (body_typed := nth_error_all found typed_bodies).
  split.
  - eapply elim_guard_component_result_sorts; try eassumption.
    exact (nth_error_all found typed_defs).
  - destruct body_typed as [typed_body _].
    destruct (open_eliminator_body_typed wfΣ _ _ _ _ _ body_shape typed_body)
      as [case_type typed_case].
    constructor. rewrite <- owner.
    exact (elim_guard_case_motive_permitted wfΣ hNorm hInj _ _ _ _ _ _ target
      typed_case body_motive).
Qed.

Lemma generated_eliminator_result_sorts {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
    Γ mfix kn mib u target defs :
  Gen.gen_elim_block mib kn u target = Some defs ->
  nl (annotation_skeleton (tFix mfix 0)) = nl (annotation_skeleton (tFix defs 0)) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  forallb (check_result_sorts target) mfix = true.
Proof.
  intros definitions retained typed_defs typed_bodies.
  apply forallb_forall. intros def member.
  destruct (In_nth_error _ _ member) as [i found].
  exact (proj1 (generated_eliminator_component_sorts Σ wfΣ hNorm hInj Γ mfix
    kn mib u target defs i def definitions retained typed_defs typed_bodies found)).
Qed.
Lemma generated_eliminator_target_permissions {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
    Γ mfix kn mib u target defs :
  mfix <> [] ->
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  Gen.gen_elim_block mib kn u target = Some defs ->
  nl (annotation_skeleton (tFix mfix 0)) = nl (annotation_skeleton (tFix defs 0)) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_sort Σ target /\
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) target)
    mib.(ind_bodies) = true.
Proof.
  intros nonempty declared generation retained typed_defs typed_bodies.
  pose proof (generated_eliminator_component_sorts Σ wfΣ hNorm hInj Γ mfix
    kn mib u target defs) as component_sorts.
  assert (count : #|mfix| = #|mib.(ind_bodies)|).
  { transitivity #|defs|.
    - change (tFix (map (map_def_anon nl nl) (map skeleton_def mfix)) 0 =
          tFix (map (map_def_anon nl nl) (map skeleton_def defs)) 0) in retained.
      injection retained as members.
      apply (f_equal (@length _)) in members.
      now rewrite !length_map in members.
    - unfold Gen.gen_elim_block in generation.
      destruct (Gen.get_params_sep _ mib u) as [uniform nonuniform].
      destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [ctors|]; [|discriminate].
      fold (body_outer kn u mib target uniform nonuniform ctors) in generation.
      fold (body_return_types kn u mib target uniform nonuniform ctors) in generation.
      destruct (body_return_types kn u mib target uniform nonuniform ctors) as [types|];
        [|discriminate].
      exact (definitions_length kn u mib target uniform nonuniform ctors types defs generation). }
  split.
  - destruct mfix as [|first tail]; [contradiction|].
    destruct (component_sorts 0 first generation retained typed_defs typed_bodies eq_refl)
      as [_ [[block [component [_ [sorted allowed]]]]]].
    exact sorted.
  - apply forallb_forall. intros component member.
    destruct (In_nth_error _ _ member) as [i component_at].
    assert (in_range : i < #|mfix|).
    { rewrite count. apply nth_error_Some. now rewrite component_at. }
    destruct (nth_error mfix i) as [def|] eqn:found;
      [|exfalso; apply nth_error_Some in in_range; contradiction].
    destruct (component_sorts i def generation retained typed_defs typed_bodies found)
      as [_ [[block [selected [[declared_block selected_at] [_ allowed]]]]]].
    pose proof (declared_minductive_to_gen (wfΣ := wfΣ) declared_block) as lookup.
    change (lookup_env Σ kn = Some (InductiveDecl block)) in lookup.
    rewrite declared in lookup. injection lookup as <-.
    cbn [inductive_ind] in selected_at.
    now rewrite component_at in selected_at; injection selected_at as <-.
Qed.
End GeneratedResultSorts.

End SortRecovery.

Module ReferenceTyping.

Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification PCUICWeakeningEnvTyp
  PCUICConversionBoundary PCUICTelescopeWf PCUICAstUtils PCUICLiftSubst PCUICClosed
  PCUICClosedTyp PCUICWeakeningTyp PCUICInduction.
Import PCUICNormalComparisonInduction.

Import RecursionHelpers.
Import PCUICSyntacticPositivityCorrect.
Import PCUICEliminators PCUICEliminatorsCorrect.
Import ssreflect ssrbool.

Import PCUICEnvironment PCUICEliminatorsCorrect.GenerationLayout
  PCUICEliminatorsCorrect.BodyTyping.
Module Gen := PCUICEliminators.

(** Smashing preceding lets substitutes into the structural domain but
    preserves the inductive at its head. *)
Local Lemma structural_domain_smashed_type ty rarg ind u args :
  PCUICFixElimGuard.structural_domain rarg ty = Some (tInd ind u args) ->
  ∑ decl args',
    (nth_error (List.rev (smash_context [] (decompose_prod_assum [] ty).1)) rarg =
      Some decl) ×
    (decl.(decl_type) = tInd ind u args').
Proof.
  induction ty using term_forall_list_ind in rarg, args |- *; cbn [PCUICFixElimGuard.structural_domain];
    try discriminate.
  - cbn [decompose_prod_assum].
    rw decompose_prod_assum_ctx.
    destruct (decompose_prod_assum [] ty2) as [Δ terminal] eqn:decomposed.
    destruct rarg as [|rarg]; intro domain.
    + injection domain as ->.
      exists (vass n sA (tInd ind u args)), args.
      cbn [fst]. rw smash_context_app_ass List.rev_app_distr. split; reflexivity.
    + specialize (IHty2 _ _ domain) as [decl [args' [selected head]]].
      exists decl, args'. split; [|exact head].
      cbn [fst]. rw smash_context_app_ass List.rev_app_distr.
      exact selected.
  - intro domain.
    specialize (IHty3 _ _ domain) as [decl [args' [selected head]]].
    cbn [decompose_prod_assum]. rw decompose_prod_assum_ctx.
    destruct (decompose_prod_assum [] ty3) as [Δ terminal] eqn:decomposed.
    change (∑ decl args',
      (nth_error (List.rev (smash_context [] (Δ ++ [vdef n sB ty1 ty2]))) rarg = Some decl) ×
      (decl.(decl_type) = tInd ind u args')).
    rw smash_context_app_def (smash_context_subst []).
    exists (subst_decl [ty1] rarg decl), (map (subst [ty1] rarg) args').
    split.
    + exact (comparison_rev_subst_context_lookup _ _ _ _ selected).
    + change (subst [ty1] rarg decl.(decl_type) = tInd ind u (map (subst [ty1] rarg) args')). now rw head.
Qed.

(** The well-formedness check requires the recursive block to be finite and
    rejects every component that has definitional record eta. *)
Lemma structural_domain_source_metadata (Σ : global_env_ext) d defs ind u args mib :
  PCUICFixElimGuard.structural_domain d.(rarg) d.(dtype) = Some (tInd ind u args) ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  wf_fixpoint Σ (d :: defs) ->
  (mib.(ind_finite) = Finite) ×
  All (fun component => eta_record component = false) mib.(ind_bodies).
Proof.
  intros domain found wellformed.
  destruct (structural_domain_smashed_type _ _ _ _ _ domain) as [selected [args' [at_arg type_at]]].
  assert (checked : check_one_fix d = Some ind.(inductive_mind)).
  { unfold check_one_fix. destruct d as [na ty body recursion_index s].
    cbn [rarg dtype] in at_arg.
    destruct (decompose_prod_assum [] ty); cbn [fst] in at_arg.
    rw at_arg type_at. now destruct ind. }
  unfold wf_fixpoint, wf_fixpoint_gen in wellformed.
  move/andP: wellformed => [_ wellformed].
  cbn [map map_option_out] in wellformed. rw checked in wellformed.
  destruct (map_option_out (map check_one_fix defs)) as [blocks|]; [|discriminate].
  move/andP: wellformed => [/andP [_ finite] no_eta].
  unfold check_recursivity_kind in finite. unfold check_no_projections in no_eta.
  rw found in finite, no_eta.
  apply andb_true_iff in finite as [kind completed].
  apply ReflectEq.eqb_eq in kind.
  split; [exact kind|now apply non_eta_components].
Qed.


(** The reference is generated under an empty ambient context. Adding a local
    context does not shift any of its recursive references. *)
Lemma closed_reference_typing_in_context {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) Γ Δ t T :
  wf Σ ->
  wf_local Σ Γ ->
  typing Σ Δ t T ->
  typing Σ (Γ ,,, Δ) t T.
Proof.
  intros wfΣ local typed.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := []) (Γ' := Δ) (Γ'' := Γ)
    ltac:(now rw app_context_nil_l) ltac:(now rw app_context_nil_l)) as weakened.
  rw app_context_nil_l
    (closed_ctx_lift _ _ _ (closed_wf_local wfΣ (typing_wf_local typed)))
    (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) typed))
    (lift_closed _ _ _ (type_closed (wfΣ := wfΣ) typed)) in weakened.
  exact weakened.
Qed.

Section ReferenceTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

(** Type the generated declarations and bodies before asking the guard to
    accept the reference block. *)
Lemma generated_reference_typing (Σ : global_env_ext) kn mib u target defs :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
  indices_without_lets mib = true ->
  recursive_instances_are_abstract kn mib ->
  mib.(ind_finite) = Finite ->
  All (fun component => eta_record component = false) mib.(ind_bodies) ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ target ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) target)
    mib.(ind_bodies) = true ->
  Gen.gen_elim_block mib kn u target = Some defs ->
  All (on_def_type (lift_typing1 (typing Σ)) []) defs ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) []) defs.
Proof.
  intros wfΣ lookup parameter_lets index_lets recursive_instances
    finite no_eta instance sorted permitted.
  have declared : declared_minductive Σ kn mib by now apply declared_minductive_from_gen.
  pose proof (on_declared_minductive wfΣ declared) as formed.
  unfold Gen.gen_elim_block.
  destruct (Gen.get_params_sep _ mib u) as [uniform nonuniform] eqn:split.
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [methods|] eqn:ctors;
    [|discriminate].
  fold (body_outer kn u mib target uniform nonuniform methods).
  fold (body_return_types kn u mib target uniform nonuniform methods).
  destruct (body_return_types kn u mib target uniform nonuniform methods)
    as [types|] eqn:returns; [|discriminate].

  intro definitions.
  change (body_definitions kn u mib target uniform nonuniform methods types = Some defs) in definitions.
  pose proof (FixpointWellformed.parameters_without_lets_weaken
    _ (PCUICUniformParameters.count_uniform_parameters kn mib) parameter_lets) as parameters.
  set (outer := body_outer kn u mib target uniform nonuniform methods).
  have local : wf_local Σ outer.
  { eapply TypeChecking.make_ctor_context_wf; try eassumption.
    eapply TypeChecking.make_pred_context_wf; eassumption. }
  have uniform_assumptions : is_assumption_context uniform = true.
  { have params : is_assumption_context (subst_instance u mib.(ind_params)) = true.
    { now rw assumption_context_instance -assumption_context_rev
        -FixpointWellformed.parameters_without_lets_assumptions. }
    rw (get_params_sep_partition _ _ _ _ _ split) assumption_context_app in params.
    now move/andP: params => [_ hu]. }
  have outer_assumptions : assumption_context outer.
  { apply assumption_context_of_boolean. unfold outer, body_outer.
    now rw !assumption_context_app (make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ ctors eq_refl)
      make_pred_context_assumptions uniform_assumptions. }
  exact (generated_definitions_typing Σ kn u mib target wfΣ declared formed parameter_lets
    index_lets finite recursive_instances instance sorted permitted no_eta
    uniform nonuniform methods types defs split ctors returns definitions
    (assumption_context_of_boolean _ uniform_assumptions) outer_assumptions local).
Qed.
(** Reuse the reference's derivations in the ambient context of the
    candidate block, with the recursive binders still at the same indices. *)
Lemma generated_reference_typing_in_context (Σ : global_env_ext) Γ defs :
  wf Σ ->
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) []) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) []) defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs.
Proof.
  intros wfΣ local types bodies.
  have under_closed Δ t T := closed_reference_typing_in_context
    (gcc := gcc) (pst := syntactic_positivity_stable) Σ Γ Δ t T wfΣ local.
  split.
  - eapply All_impl; [exact types|].
    intros d [nothing [s [sorted agreed]]].
    split; [exact nothing|]. exists s. split; [|exact agreed].
    exact (under_closed [] _ _ sorted).
  - eapply All_impl; [exact bodies|].
    intros d [typed [s [sorted agreed]]].
    rw app_context_nil_l in typed, sorted.
    split.
    + exact (under_closed (fix_context defs) _ _ typed).
    + exists s. split; [|exact agreed].
      exact (under_closed (fix_context defs) _ _ sorted).
Qed.
End ReferenceTyping.

End ReferenceTyping.

Module CopiedViews.

(** Comparing annotations read by the model in typed terms with the same
    Template syntax. Typing aligns the caches and establishes related binder
    contexts for the recursive comparisons. *)
Import ssreflect ssrbool.
Import DepElim.
Import utils.
Import BasicAst Universes config.
Import PCUICAst PCUICAlphaAdmissible PCUICInduction PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICGuardSpecification PCUICTyping
  PCUICCumulativitySpec PCUICReflect PCUICEquality PCUICAnnotationSkeleton PCUICNamelessDef
  PCUICCtxInst PCUICGlobalEnv PCUICCases PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICAstUtils.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICUnivSubstitutionConv PCUICNormalComparisonInduction PCUICAlphaCase
  PCUICComputationalNormalSound.
Import PCUICContextConversionTyp.
Import TemplateConversionSimulations PCUICConversionCongruence TemplateElaborationCompleteness
  TemplateFixpointCompleteness TemplateConversionPartial TemplateConversionSplitNeutrals
  TemplateSyntaxEquality.

Import PCUICToTemplate.
Import PCUICFixElimGuard TemplateFixElimGuard SortRecovery.
Import PCUICEnvironment TemplateConversionSpine TemplateConversionSyntactic.
Local Open Scope type_scope.
Local Set Default Goal Selector "!".

Module NamelessShortcut.
Import Ast TemplateBasicAst TemplateConversionShortcutStructure.
Lemma compare_mapped_fields {A B} (f : A -> B) R xs ys :
  All (fun x => forall y, f x = f y -> R x y = true) xs ->
  map f xs = map f ys -> forallb2 R xs ys = true.
Proof.
  intros IH. induction IH in ys |- *; destruct ys; cbn; try discriminate; [reflexivity|].
  injection 1 as head tail. now rw (p _ head) (IHIH _ tail).
Qed.

Lemma compare_erased_relevances xs ys :
  map erase_binder_name xs = map erase_binder_name ys ->
  forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) xs ys = true.
Proof.
  induction xs in ys |- *; destruct ys; cbn; try discriminate; [easy|].
  injection 1 as head tail.
  cbn in head. now rw head eqb_refl (IHxs _ tail).
Qed.

Lemma shortcut_nameless x y :
  erase_binder_names x = erase_binder_names y ->
  template_partial_shortcut x y = true.
Proof.
  induction x using term_forall_list_rect in y |- *; destruct y;
    cbn [erase_binder_names] in *; intro same; try discriminate;
    apply template_partial_structure_accepts;
    cbn [template_partial_structure]; rw ?lazy_forallb2_forallb2;
    try solve [injection same; intros; subst; now rw !eqb_refl];
    try solve [injection same; intros; subst; reflexivity].
  all: try solve [eapply compare_mapped_fields; eassumption].
  all: try injection same; intros.
  all: repeat match goal with e : erase_binder_name _ = erase_binder_name _ |- _ =>
    let rel := fresh in pose proof (f_equal binder_relevance e) as rel; cbn in rel; clear e end.
  all: try subst; rw ?eqb_refl.
  Ltac solve_shortcut :=
    repeat match goal with
    | ih : forall y, erase_binder_names ?x = erase_binder_names y ->
        template_partial_shortcut ?x y = true,
      h : erase_binder_names ?x = erase_binder_names ?y
      |- context [template_partial_shortcut ?x ?y] => progress rw (ih _ h)
    | ih : All (fun y => _) ?xs,
      h : map erase_binder_names ?xs = map erase_binder_names ?ys
      |- context [forallb2 template_partial_shortcut ?xs ?ys] =>
        progress rw (compare_mapped_fields erase_binder_names template_partial_shortcut _ _ ih h)
    end.
  all: solve_shortcut; try reflexivity.
  all: try solve [match goal with rel : binder_relevance ?x = binder_relevance ?y
    |- context [eqb (binder_relevance ?x) (binder_relevance ?y)] => now rw rel eqb_refl end].
  { destruct X as [param_ih [return_ih invert_ih]].
    destruct p0 as [u args context result inverts], type_info as [u' args' context' result' inverts'].
    cbn [puinst pparams pcontext preturn pinvert] in *.
    try subst.
    pose proof (params := compare_mapped_fields erase_binder_names template_partial_shortcut
      _ _ param_ih ltac:(eassumption)).
    pose proof (relevances := compare_erased_relevances _ _ ltac:(eassumption)).
    rw params relevances eqb_refl (return_ih _ ltac:(eassumption)) /=.
    assert (inverted : (match inverts, inverts' with
      | Some xs, Some ys => lazy_forallb2 template_partial_shortcut xs ys
      | None, None => true
      | _, _ => false end) = true).
    { destruct inverts as [xs|], inverts' as [ys|]; cbn in *;
        try congruence.
      rw lazy_forallb2_forallb2.
      eapply compare_mapped_fields; [exact invert_ih|].
      congruence. }
    rw inverted /=.
    eapply compare_mapped_fields; [|eassumption].
    eapply All_impl; [eassumption|].
    intros br body_ih br' erased.
    cbn [bcontext bbody] in *.
    injection erased as names bodies.
    rw lazy_forallb2_forallb2 (compare_erased_relevances _ _ names) (body_ih _ bodies).
    reflexivity. }

  all: eapply compare_mapped_fields; [|eassumption].
  all: eapply All_impl; [eassumption|].
  all: intros d [type_ih body_ih] d' erased.
  all: injection erased as rel types bodies recursive.
  all: rw (type_ih _ types) (body_ih _ bodies) rel recursive !eqb_refl.
  all: reflexivity.
Qed.
End NamelessShortcut.

Lemma erased_context_names Γ :
  map BasicAst.decl_name (erased_context Γ) = map BasicAst.decl_name Γ.
Proof. unfold erased_context. now rw map_map. Qed.

Lemma trans_annotation_skeleton t :
  trans (annotation_skeleton t) = trans t.
Proof.
  induction t using term_forall_list_ind;
    try match goal with p : predicate term |- _ => destruct p end;
    try match goal with p : prim_val |- _ => destruct p as [tag []] end;
    try match goal with a : array_model _ |- _ => destruct a end;
    cbn [annotation_skeleton trans trans_prim map_prim erased_context map_def_su
      P.pparams P.pindices P.pcontext P.puinst P.preturn P.bcontext P.bbody BasicAst.decl_name];
    rw ?erased_context_names; cbn in *;
    try match goal with H : _ * (_ * _) |- _ => destruct H as [? [? ?]] end;
    repeat match goal with H : ?x = ?y |- context[?x] => progress rw H end;
    autorewrite with map; try reflexivity;
    repeat (progress (f_equal; solve_all;
      cbn [P.bcontext P.bbody BasicAst.decl_name]; rw ?erased_context_names; autorewrite with map)).
Qed.

Lemma erase_binder_names_mkApps f args :
  TemplateFixElimGuard.erase_binder_names (Ast.mkApps f args) =
  Ast.mkApps (TemplateFixElimGuard.erase_binder_names f)
    (map TemplateFixElimGuard.erase_binder_names args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn [Ast.mkApps TemplateFixElimGuard.erase_binder_names];
    try reflexivity.
  now rw map_app.
Qed.

Lemma trans_nl t :
  trans (nl t) = TemplateFixElimGuard.erase_binder_names (trans t).
Proof.
  induction t using term_forall_list_ind;
    try match goal with p : predicate term |- _ => destruct p end;
    try match goal with p : prim_val |- _ => destruct p as [tag []] end;
    try match goal with a : array_model _ |- _ => destruct a end;
    cbn [nl trans trans_prim map_prim TemplateFixElimGuard.erase_binder_names
      nl_predicate nl_branch P.pparams P.pindices P.pcontext P.puinst P.preturn
      P.bcontext P.bbody BasicAst.decl_name];
    rw ?erase_binder_names_mkApps;
    cbn in *;
    try match goal with H : _ * (_ * _) |- _ => destruct H as [? [? ?]] end;
    repeat match goal with H : ?x = ?y |- context[?x] => progress rw H end;
    autorewrite with map; try reflexivity;
    repeat (progress (f_equal; solve_all;
      cbn [P.bcontext P.bbody BasicAst.decl_name]; autorewrite with map)).
Qed.

Section NamelessConversion.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma copied_terms_nameless_heterogeneous Γ x y :
  nl (annotation_skeleton x) = nl (annotation_skeleton y) ->
  template_heterogeneous_conversion Σ Γ x y.
Proof.
  intro same.
  pose proof (f_equal trans same) as erased.
  rw !trans_nl !trans_annotation_skeleton in erased.
  exact (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ (NamelessShortcut.shortcut_nameless _ _ erased)).
Qed.
End NamelessConversion.

Section CopiedNodes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Local Lemma convertible_sort_propositional s s' :
  compare_sort Σ Conv s s' -> Sort.is_propositional s = Sort.is_propositional s'.
Proof. now destruct s, s'. Qed.

(** Conversion of a product recovers the sorts of its domain and codomain.
    The model stores their product bound when the codomain is informative. *)
Lemma copied_product_model_view Γ na na' sa sa' sb sb' A A' B B' T T' :
  typing Σ Γ (tProd na sa sb A B) T ->
  typing Σ Γ (tProd na' sa' sb' A' B') T' ->
  template_heterogeneous_conversion Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  compare_model_views (equal_model_bound Σ) (model_sort_view A) (model_sort_view A') = true ->
  compare_model_views (equal_model_bound Σ) (model_sort_view B) (model_sort_view B') = true ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tProd na sa sb A B))
    (model_sort_view (tProd na' sa' sb' A' B')) = true.
Proof.
  intros left right converted domain_view codomain_view.
  pose proof (parts_left := inversion_tProd left).
  pose proof (parts_right := inversion_tProd right).
  have sorted_left := type_Prod Σ Γ _ _ _ _ _ parts_left.1 parts_left.2.
  have sorted_right := type_Prod Σ Γ _ _ _ _ _ parts_right.1 parts_right.2.
  destruct (converted _ _ sorted_left sorted_right) as [products].
  destruct (property1_product_injective hInj Γ na na' sa sa' sb sb' A A' B B' _ _ _
    sorted_left sorted_right products) as [_ [domain_sort [_ [codomain_sort _]]]].
  cbn [model_sort_view compare_model_views].
  rw domain_view codomain_view !andb_true_r (convertible_sort_propositional _ _ codomain_sort).
  apply equal_model_bound_spec.
  destruct (Sort.is_propositional sb'); [exact I|].
  exact (compare_sort_product' domain_sort codomain_sort).
Qed.

(** The type of the head determines the codomain flag at the application.
    The projected view already has the desired comparison on both subterms. *)
Lemma copied_application_model_view Γ na na' sa sa' sb sb' A A' B B' f f' a a' T T' :
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A' B' f' a') T' ->
  template_heterogeneous_conversion Σ Γ f f' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view f) (model_sort_view f') = true ->
  compare_model_views (equal_model_bound Σ) (model_sort_view a) (model_sort_view a') = true ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tApp na sa sb A B f a))
    (model_sort_view (tApp na' sa' sb' A' B' f' a')) = true.
Proof.
  intros left right converted head_view arg_view.
  destruct (inversion_tApp left) as [_ [_ [left_head _]]].
  destruct (inversion_tApp right) as [_ [_ [right_head _]]].
  destruct (converted _ _ left_head right_head) as [heads].
  pose proof (right_at_left := (cumul_typing wfΣ _ Conv _ _ _ heads).2).
  have matching : map (fun ann => Sort.is_propositional ann.(aa_scod))
      [mk_app_annot na' sa' sb' A' B' a'] = [Sort.is_propositional sb].
  { eapply (typed_application_result_flags wfΣ hInj).
    - apply application_flags_prod, application_flags_done.
    - exact right_at_left.
    - reflexivity.
    - exact right. }
  injection matching as flags.
  cbn [model_sort_view compare_model_views].
  rw flags head_view arg_view.
  now destruct (Sort.is_propositional sb).
Qed.
End CopiedNodes.

Section ModelChildren.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Definition model_comparison_at Γ a b :=
  forall A B, typing Σ Γ a A -> typing Σ Γ b B ->
  compare_model_views (equal_model_bound Σ) (model_sort_view a) (model_sort_view b) = true.

(** Each comparison in a recursive block already types both endpoints in
    the left context. Thus the model comparison of the bodies needs no
    additional recursive-context transport. *)
Lemma copied_fix_model_view_from_components Γ defs defs' index :
  cumul_mfixpoint (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    (compare_sort Σ Conv) Γ defs defs' ->
  All2 (fun d e =>
    model_comparison_at Γ d.(dtype) e.(dtype) ×
    model_comparison_at (Γ ,,, fix_context defs) d.(dbody) e.(dbody)) defs defs' ->
  compare_model_views (equal_model_bound Σ)
    (model_sort_view (tFix defs index)) (model_sort_view (tFix defs' index)) = true.
Proof.
  intros converted model_ih.
  cbn [model_sort_view compare_model_views]. rw Nat.eqb_refl /=.
  rw forallb2_map.
  apply All2_forallb2.
  eapply All2_impl; [exact (All2_prod _ _ _ _ converted model_ih)|].
  intros d e [[types [bodies _]] [compare_type compare_body]].
  cbn [dtype dbody]. apply/andP. split.
  - destruct (cumul_typing wfΣ _ Conv _ _ _ types) as [left right].
    exact (compare_type _ _ left right).
  - destruct (cumul_typing wfΣ _ Conv _ _ _ bodies) as [left right].
    exact (compare_body _ _ left right).
Qed.

(** The branch witness compares the two bodies under the left branch
    context. Branch context agreement is used only for the binder count. *)
Lemma copied_case_branch_model_views Γ p brs brs' types :
  cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' types ->
  All2 (fun br br' => forall Δ, model_comparison_at Δ br.(bbody) br'.(bbody)) brs brs' ->
  forallb2 (fun br br' =>
    Nat.eqb #|br.(bcontext)| #|br'.(bcontext)| &&
    compare_model_views (equal_model_bound Σ)
      (model_sort_view br.(bbody)) (model_sort_view br'.(bbody))) brs brs' = true.
Proof.
  intros converted model_ih.
  induction converted as [|br br' ty brs brs' types both converted IH]
    in model_ih |- *; depelim model_ih; [reflexivity|].
  destruct both as [names bodies].
  have lengths := All2_length names.
  cbn [forallb2]. rw lengths Nat.eqb_refl /=.
  destruct (cumul_typing wfΣ _ Conv _ _ _ bodies) as [left right].
  match goal with
  | compare_branch : forall Δ, model_comparison_at Δ _ _ |- _ =>
    rw (compare_branch _ _ _ left right)
  end.
  exact (IH model_ih).
Qed.
(** A converted telescope supplies typings of corresponding arguments in
    the ambient context, even when its declarations depend on earlier arguments. *)
Lemma copied_argument_typings Γ args args' Δ :
  cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A)
    Γ args args' Δ ->
  All2 (fun a b => ∑ A, typing Σ Γ a A × typing Σ Γ b A) args args'.
Proof.
  induction 1 as [|na s t i i' inst inst' Δ compared tail IH|na s b t inst inst' Δ tail IH].
  - constructor.
  - constructor; [|exact IH].
    exists t. exact (cumul_typing wfΣ _ Conv _ _ _ compared).
  - exact IH.
Qed.

Lemma copied_argument_model_views Γ args args' :
  All2 (fun a b => ∑ A, typing Σ Γ a A × typing Σ Γ b A) args args' ->
  All2 (model_comparison_at Γ) args args' ->
  forallb2 (compare_model_views (equal_model_bound Σ))
    (map model_sort_view args) (map model_sort_view args') = true.
Proof.
  intros typed model_ih. rw forallb2_map.
  apply All2_forallb2.
  eapply All2_impl; [exact (All2_prod _ _ _ _ typed model_ih)|].
  intros a b [[A [left right]] compare].
  exact (compare _ _ left right).
Qed.

Lemma copied_case_model_view Γ ci p p' c c' brs brs' types :
  puinst p = puinst p' ->
  Sort.is_propositional (psort p) = Sort.is_propositional (psort p') ->
  All2 (fun a b => ∑ A, typing Σ Γ a A × typing Σ Γ b A) p.(pparams) p'.(pparams) ->
  All2 (model_comparison_at Γ) p.(pparams) p'.(pparams) ->
  compare_model_views (equal_model_bound Σ) (model_sort_view c) (model_sort_view c') = true ->
  cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' types ->
  All2 (fun br br' => forall Δ, model_comparison_at Δ br.(bbody) br'.(bbody)) brs brs' ->
  compare_model_views (equal_model_bound Σ)
    (model_sort_view (tCase ci p c brs)) (model_sort_view (tCase ci p' c' brs')) = true.
Proof.
  intros instances sorts typed_parameters parameters scrutinee converted_branches branches.
  pose proof (params := copied_argument_model_views Γ _ _ typed_parameters parameters).
  pose proof (brs_view := copied_case_branch_model_views Γ p _ _ _ converted_branches branches).
  cbn [model_sort_view compare_model_views]. simpl.
  rw instances !eqb_refl sorts !eqb_refl params scrutinee /=.
  unfold map_branches. rw forallb2_map.
  change (forallb2 (fun br br' => Nat.eqb #|map (fun _ => vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort sProp)) br.(bcontext)|
                                                          #|map (fun _ => vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort sProp)) br'.(bcontext)| &&
                compare_model_views (equal_model_bound Σ)
                  (model_sort_view br.(bbody)) (model_sort_view br'.(bbody))) brs brs' = true).
  induction converted_branches as [|br br' ty brs brs' types converted tail IH].
  - reflexivity.
  - simpl in brs_view |- *. rw !length_map.
    move/andP: brs_view => [head tail_view].
    rw head /=. apply IH; [now depelim branches|exact tail_view].
Qed.
End ModelChildren.

Section CopiedTraversal.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Local Definition copied_comparison a b := forall Γ,
  template_heterogeneous_conversion Σ Γ a b /\
  model_comparison_at (Σ := Σ) Γ a b.

Local Lemma transported_copied_assumption Γ na na' sa sa' A A' t T :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  lift_typing typing Σ Γ (j_vass_s na' A' sa') ->
  template_heterogeneous_conversion Σ Γ A A' ->
  typing Σ (Γ ,, vass na' sa' A') t T ->
  ∥ typing Σ (Γ ,, vass na sa A) t T ∥.
Proof.
  intros annots decl decl' domains typed.
  destruct (domains _ _ (conv_boundary_vass_typ decl) (conv_boundary_vass_typ decl'))
    as [compared].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ compared).2 (conv_boundary_vass_typ decl')).
  exact (carry_binder (sq wfΣ) annots sorts (sq decl) (sq decl') (sq compared) (sq typed)).
Qed.

Lemma copied_product_comparison Γ na na' sa sa' sb sb' A A' B B' T T' :
  eq_binder_annot na na' ->
  typing Σ Γ (tProd na sa sb A B) T ->
  typing Σ Γ (tProd na' sa' sb' A' B') T' ->
  template_heterogeneous_conversion Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  copied_comparison A A' ->
  copied_comparison B B' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tProd na sa sb A B))
    (model_sort_view (tProd na' sa' sb' A' B')) = true.
Proof.
  intros annots left right whole domains codomains.
  destruct (inversion_tProd left) as [decl codom].
  destruct (inversion_tProd right) as [decl' codom'].
  destruct (domains Γ) as [domain_conv domain_view].
  destruct (transported_copied_assumption _ _ _ _ _ _ _ _ _ annots decl decl' domain_conv codom')
    as [right_codom].
  eapply (copied_product_model_view hInj); [exact left|exact right|exact whole| |].
  - exact (domain_view _ _ (conv_boundary_vass_typ decl) (conv_boundary_vass_typ decl')).
  - exact (proj2 (codomains (Γ ,, vass na sa A)) _ _ codom right_codom).
Qed.

Lemma copied_lambda_comparison Γ na na' sa sa' sb sb' A A' B B' b b' T T' :
  eq_binder_annot na na' ->
  typing Σ Γ (tLambda na sa sb A B b) T ->
  typing Σ Γ (tLambda na' sa' sb' A' B' b') T' ->
  copied_comparison A A' ->
  copied_comparison b b' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tLambda na sa sb A B b))
    (model_sort_view (tLambda na' sa' sb' A' B' b')) = true.
Proof.
  intros annots left right domains bodies.
  destruct (inversion_tLambda left) as [decl [codom body]].
  destruct (inversion_tLambda right) as [decl' [codom' body']].
  destruct (domains Γ) as [domain_conv domain_view].
  destruct (transported_copied_assumption _ _ _ _ _ _ _ _ _ annots decl decl'
    domain_conv codom') as [right_codom].
  destruct (transported_copied_assumption _ _ _ _ _ _ _ _ _ annots decl decl'
    domain_conv body') as [right_body].
  destruct (bodies (Γ ,, vass na sa A)) as [body_conv body_view].
  destruct (body_conv _ _ body right_body) as [compared_bodies].
  pose proof (sorts := chain_sort_indices wfΣ hNorm hInj
    (typing_unique wfΣ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ compared_bodies).2 right_body)
    codom right_codom).
  have flag : Sort.is_propositional sb = Sort.is_propositional sb' by now destruct sb, sb'.
  cbn [model_sort_view compare_model_views].
  rw flag !eqb_refl (domain_view _ _ (conv_boundary_vass_typ decl) (conv_boundary_vass_typ decl'))
    (body_view _ _ body right_body). reflexivity.
Qed.

Lemma copied_let_comparison Γ na na' s s' value value' A A' B B' b b' T T' :
  eq_binder_annot na na' ->
  typing Σ Γ (tLetIn na s value A b B) T ->
  typing Σ Γ (tLetIn na' s' value' A' b' B') T' ->
  copied_comparison A A' ->
  copied_comparison value value' ->
  copied_comparison b b' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tLetIn na s value A b B))
    (model_sort_view (tLetIn na' s' value' A' b' B')) = true.
Proof.
  intros annots left right domains values bodies.
  destruct (inversion_tLetIn left) as [sB [decl [codom body]]].
  destruct (inversion_tLetIn right) as [sB' [decl' [codom' body']]].
  destruct (domains Γ) as [domain_conv _].
  destruct (values Γ) as [value_conv value_view].
  pose proof (domain := judge_type_sorting decl).
  pose proof (domain' := judge_type_sorting decl').
  pose proof (typed_value := unlift_TermTyp decl).
  pose proof (typed_value' := unlift_TermTyp decl').
  destruct (domain_conv _ _ domain domain') as [compared_types].
  destruct (value_conv _ _ typed_value typed_value') as [compared_values].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ compared_types).2 domain').
  pose proof (right_body := alpha_vdef_typ (wfΣ := wfΣ) annots sorts decl decl'
    compared_types compared_values body').
  cbn [model_sort_view compare_model_views].
  rw (value_view _ _ typed_value typed_value')
    (proj2 (bodies (Γ ,, vdef na s value A)) _ _ body right_body). reflexivity.
Qed.

Lemma copied_list_views Γ xs ys :
  All2 (fun x y => model_comparison_at (Σ := Σ) Γ x y) xs ys ->
  All (fun x => ∑ T, typing Σ Γ x T) xs ->
  All (fun y => ∑ T, typing Σ Γ y T) ys ->
  forallb2 (compare_model_views (equal_model_bound Σ)) (map model_sort_view xs)
    (map model_sort_view ys) = true.
Proof.
  intros compared typed_x typed_y. rw forallb2_map.
  apply All2_forallb2.
  eapply All2_impl; [exact (All2_All_mix_right typed_y (All2_All_mix_left typed_x compared))|].
  intros x y [[[T xT] compare] [U yU]]. exact (compare _ _ xT yU).
Qed.

Lemma copied_inductive_comparison Γ ind u args args' T T' :
  typing Σ Γ (tInd ind u args) T -> typing Σ Γ (tInd ind u args') T' ->
  All2 (fun x y => model_comparison_at (Σ := Σ) Γ x y) args args' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tInd ind u args))
    (model_sort_view (tInd ind u args')) = true.
Proof.
  intros left right arguments.
  destruct (inversion_tInd left) as [md [id [_ [_ [_ walk]]]]].
  destruct (inversion_tInd right) as [md' [id' [_ [_ [_ walk']]]]].
  cbn [model_sort_view compare_model_views].
  rw !eqb_refl /=.
  exact (copied_list_views _ _ _ arguments (template_context_arguments_typed walk)
    (template_context_arguments_typed walk')).
Qed.

Lemma copied_constructor_comparison Γ ind n u args args' T T' :
  typing Σ Γ (tConstruct ind n u args) T -> typing Σ Γ (tConstruct ind n u args') T' ->
  All2 (fun x y => model_comparison_at (Σ := Σ) Γ x y) args args' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tConstruct ind n u args))
    (model_sort_view (tConstruct ind n u args')) = true.
Proof.
  intros left right arguments.
  destruct (inversion_tConstruct left) as [md [id [cd [_ [_ [_ walk]]]]]].
  destruct (inversion_tConstruct right) as [md' [id' [cd' [_ [_ [_ walk']]]]]].
  cbn [model_sort_view compare_model_views]. rw !eqb_refl /=.
  exact (copied_list_views _ _ _ arguments (template_context_arguments_typed walk)
    (template_context_arguments_typed walk')).
Qed.

Lemma copied_projection_comparison Γ p u u' pars pars' s s' c c' T T' :
  typing Σ Γ (tProj p u pars s c) T -> typing Σ Γ (tProj p u' pars' s' c') T' ->
  copied_comparison c c' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tProj p u pars s c))
    (model_sort_view (tProj p u' pars' s' c')) = true.
Proof.
  intros left right scrutinee.
  destruct (annotated_projection_inversion left)
    as [md [id [cd [pd [declared [cu [hc [count [walk [sorted [compat retarget]]]]]]]]]]].
  destruct (annotated_projection_inversion right)
    as [md' [id' [cd' [pd' [declared' [cu' [hc' [count' [walk' [sorted' [compat' retarget']]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (scrutinee Γ) as [scrutinees view].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  destruct (reconstructed_type_conversion wfΣ converted_scrutinees hc') as [q compared_types].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (sorts : compare_sort Σ Conv s s').
  { eapply compare_sort_trans; [symmetry; exact compat|].
    eapply compare_sort_trans; [|exact compat'].
    apply (compare_sort_substu _ Conv). exact instances. }
  have flags : Sort.is_propositional s = Sort.is_propositional s' by now destruct s, s'.
  cbn [model_sort_view compare_model_views].
  now rw flags !eqb_refl (view _ _ hc hc').
Qed.

Lemma copied_case_comparison Γ ci p p' c c' brs brs' T T' :
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ Γ (tCase ci p' c' brs') T' ->
  p.(puinst) = p'.(puinst) ->
  copied_comparison c c' -> copied_comparison p.(preturn) p'.(preturn) ->
  All2 (fun a b => model_comparison_at (Σ := Σ) Γ a b) p.(pparams) p'.(pparams) ->
  All2 (fun b b' : branch term => copied_comparison b.(bbody) b'.(bbody)) brs brs' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tCase ci p c brs))
    (model_sort_view (tCase ci p' c' brs')) = true.
Proof.
  intros left right instances scrutinees returns params branches.
  destruct (inversion_tCase left) as [md [id [indices [ps [declared rest]]]]].
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  destruct (scrutinees Γ) as [scrutinees_convert scrutinees_view].
  destruct (scrutinees_convert _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ
    (cumul_typing wfΣ _ Conv _ _ _ converted_scrutinees).2 hc' head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [converted_instances arguments]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  destruct (case_predicate_ctx_conv (sq wfΣ) converted_instances declared
    (sq left) (sq right) (sq typed_arguments)) as [contexts].
  pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
    contexts (typing_wf_local hret) hret').
  destruct ((proj1 (returns _)) _ _ hret right_return) as [converted_returns].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
  have flags : Sort.is_propositional p.(psort) = Sort.is_propositional p'.(psort)
    by now destruct p.(psort), p'.(psort).
  assert (branch_conversion : All2 (fun b b' : branch term => forall Δ,
    template_heterogeneous_conversion Σ Δ b.(bbody) b'.(bbody)) brs brs').
  { eapply All2_impl; [exact branches|]. intros b b' compare Δ. exact (proj1 (compare Δ)). }
  destruct (template_case_branches_heterogeneous wfΣ left right converted_instances
    typed_arguments declared branch_conversion) as [[types compared_branches]].
  pose proof (all_typed := copied_argument_typings wfΣ _ _ _ _ arguments).
  destruct (All2_app_inv _ _ _ _ _ _ _ (All2_length params) all_typed) as [typed_params _].
  eapply (copied_case_model_view wfΣ); try eassumption.
  - exact (scrutinees_view _ _ hc hc').
  - eapply All2_impl; [exact branches|]. intros b b' compare Δ. exact (proj2 (compare Δ)).
Qed.

Lemma copied_fixpoint_comparison Γ defs defs' i T T' :
  typing Σ Γ (tFix defs i) T -> typing Σ Γ (tFix defs' i) T' ->
  All2 (fun d e : BasicAst.def sort term =>
    d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
    copied_comparison d.(dtype) e.(dtype) /\ copied_comparison d.(dbody) e.(dbody)) defs defs' ->
  compare_model_views (equal_model_bound Σ) (model_sort_view (tFix defs i))
    (model_sort_view (tFix defs' i)) = true.
Proof.
  intros left right components.
  destruct (fix_block_context_wf (sq wfΣ) (sq left)) as [ctx].
  destruct (fix_block_data (sq wfΣ) (sq left)) as [[left_types left_bodies]].
  destruct (fix_block_data (sq wfΣ) (sq right)) as [[right_types right_bodies]].
  assert (conversions : All2 (template_recursive_components (Σ := Σ) Γ) defs defs').
  { eapply All2_impl; [exact components|].
    intros d e [rarg [annots [types bodies]]].
    split; [exact rarg|]. split; [exact annots|]. split.
    - exact (proj1 (types Γ)).
    - intro Δ. exact (proj1 (bodies Δ)). }
  destruct (template_recursive_block_heterogeneous wfΣ hInj hNorm ctx
    left_types right_types left_bodies right_bodies conversions) as [converted].
  apply (copied_fix_model_view_from_components wfΣ _ _ _ _ converted).
  eapply All2_impl; [exact components|].
  intros d e [_ [_ [types bodies]]]. split.
  - exact (proj2 (types Γ)).
  - exact (proj2 (bodies (Γ ,,, fix_context defs))).
Qed.

Local Lemma copied_comparison_from_model a b :
  nl (annotation_skeleton a) = nl (annotation_skeleton b) ->
  (forall Γ, model_comparison_at (Σ := Σ) Γ a b) ->
  copied_comparison a b.
Proof.
  intros same model Γ. split; [|exact (model Γ)].
  exact (copied_terms_nameless_heterogeneous wfΣ hInj hNorm _ _ _ same).
Qed.

Local Lemma copied_list_agreement {X Y} (f : X -> Y) (R : X -> X -> Type) xs ys :
  All (fun x => forall y, f x = f y -> R x y) xs ->
  map f xs = map f ys -> All2 R xs ys.
Proof.
  intro each.
  induction each as [|x xs compare each ih] in ys |- *; destruct ys as [|y ys];
    cbn; intro same; try discriminate; constructor.
  - injection same as head tail. now apply compare.
  - injection same as head tail. now apply ih.
Qed.

Lemma copied_annotations_model_comparison t :
  forall u, nl (annotation_skeleton t) = nl (annotation_skeleton u) ->
  forall Γ, model_comparison_at (Σ := Σ) Γ t u.
Proof.
  induction t using term_forall_list_ind;
    intros other same Γ T U left right;
    destruct other;
    cbn [annotation_skeleton nl] in same; try discriminate same;
    try solve [reflexivity];
    try solve [injection same; intros; subst; apply (ReflectEq.introP (eqb_term_spec _ _)); reflexivity].
  - pose proof (same_whole := same).
    injection same as names domains codomains.
    eapply copied_product_comparison; [exact names|exact left|exact right| | |].
    + exact (copied_terms_nameless_heterogeneous wfΣ hInj hNorm Γ (tProd n sA sB t1 t2) (tProd na sA0 sB0 other1 other2) same_whole).
    + exact (copied_comparison_from_model _ _ domains (IHt1 _ domains)).
    + exact (copied_comparison_from_model _ _ codomains (IHt2 _ codomains)).
  - injection same as names domains bodies.
    eapply copied_lambda_comparison; [exact names|exact left|exact right| |].
    + exact (copied_comparison_from_model _ _ domains (IHt1 _ domains)).
    + exact (copied_comparison_from_model _ _ bodies (IHt3 _ bodies)).
  - injection same as names values domains bodies.
    eapply copied_let_comparison; [exact names|exact left|exact right| | |].
    + exact (copied_comparison_from_model _ _ domains (IHt2 _ domains)).
    + exact (copied_comparison_from_model _ _ values (IHt1 _ values)).
    + exact (copied_comparison_from_model _ _ bodies (IHt3 _ bodies)).
  - injection same as heads args.
    eapply (copied_application_model_view wfΣ hInj); [exact left|exact right| | |].
    + exact (copied_terms_nameless_heterogeneous wfΣ hInj hNorm _ _ _ heads).
    + exact (IHt3 _ heads _ _ _ (inversion_tApp left).2.2.1 (inversion_tApp right).2.2.1).
    + exact (IHt4 _ args _ _ _ (inversion_tApp left).2.2.2 (inversion_tApp right).2.2.2).
  - injection same as <- <- arguments.
    apply (copied_inductive_comparison _ _ _ _ _ _ _ left right).
    rw !map_map in arguments.
    eapply copied_list_agreement; [|exact arguments].
    eapply All_impl; [eassumption|]. intros x ih y eq. exact (ih _ eq Γ).
  - injection same as <- <- <- arguments.
    apply (copied_constructor_comparison _ _ _ _ _ _ _ _ left right).
    rw !map_map in arguments.
    eapply copied_list_agreement; [|exact arguments].
    eapply All_impl; [eassumption|]. intros x ih y eq. exact (ih _ eq Γ).
  - injection same as <- params indices inst contexts returns scrutinees branches.
    rw !map_map in params branches.
    destruct X as [param_ih [index_ih [ctx_ih return_ih]]].
    eapply copied_case_comparison; [exact left|exact right|exact inst| | | |].
    + exact (copied_comparison_from_model _ _ scrutinees (IHt _ scrutinees)).
    + exact (copied_comparison_from_model _ _ returns (return_ih _ returns)).
    + eapply copied_list_agreement; [|exact params].
      eapply All_impl; [exact param_ih|]. intros x ih y eq. exact (ih _ eq Γ).
    + eapply copied_list_agreement; [|exact branches].
      eapply All_impl; [exact X0|]. intros b [_ ih] b' eq.
      pose proof (same_body := f_equal bbody eq).
      cbn [nl_branch bbody] in same_body.
      exact (copied_comparison_from_model _ _ same_body (ih _ same_body)).
  - injection same as <- scrutinee.
    eapply copied_projection_comparison; [exact left|exact right|].
    exact (copied_comparison_from_model _ _ scrutinee (IHt _ scrutinee)).
  - injection same as definitions <-.
    rw !map_map in definitions.
    apply (copied_fixpoint_comparison _ _ _ _ _ _ left right).
    eapply copied_list_agreement; [|exact definitions].
    eapply All_impl; [exact X|]. intros d [type_ih body_ih] d' eq.
    cbn [map_def_anon map_def_su] in eq.
    injection eq as names types bodies recursive.
    split; [exact recursive|]. split; [exact names|]. split.
    + exact (copied_comparison_from_model _ _ types (type_ih _ types)).
    + exact (copied_comparison_from_model _ _ bodies (body_ih _ bodies)).
Qed.
End CopiedTraversal.

End CopiedViews.

Module ModelViews.

Import utils.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotationSkeleton PCUICNamelessDef.
Import BasicAst Universes.
Import PCUICFixElimGuard.
Import ssreflect ssrbool.

(** The outer type telescope only needs the propositional status of a
    product. The full model view has already compared its bound. *)
Lemma compare_eliminator_type_projection (Σ : global_env_ext) actual reference :
  nl (annotation_skeleton actual) = nl (annotation_skeleton reference) ->
  compare_model_views (equal_model_bound Σ) (model_sort_view actual)
    (model_sort_view reference) = true ->
  compare_model_views (equal_model_bound Σ) (eliminator_type_model_view actual)
    (eliminator_type_model_view reference) = true.
Proof.
  induction actual in reference |- *; destruct reference; intros retained compared;
    try discriminate retained;
    try solve [exact compared].
  - move/andP: compared => [/andP [bound domain] tail].
    apply/andP. split; [apply/andP; split; [|exact domain]|].
    + apply equal_model_bound_spec in bound.
      apply equal_model_bound_spec.
      destruct sA, sB, sA0, sB0; cbn in bound |- *; try reflexivity; contradiction.
    + eapply IHactual2; [now injection retained|exact tail].
  - move/andP: compared => [value tail].
    apply/andP. split; [exact value|].
    eapply IHactual3; [now injection retained|exact tail].
Qed.


(** A comparison of the whole body supplies the two lists compared by the
    guard's body projection. *)
Lemma compare_eliminator_body_projection equal_bound actual reference :
  nl (annotation_skeleton actual) = nl (annotation_skeleton reference) ->
  compare_model_views equal_bound (model_sort_view actual) (model_sort_view reference) = true ->
  let '(lets, branches) := eliminator_body_model_view actual in
  let '(lets', branches') := eliminator_body_model_view reference in
  forallb2 (compare_model_views equal_bound) lets lets' = true /\
  forallb2 (compare_model_views equal_bound) branches branches' = true.
Proof.
  induction actual in reference |- *; destruct reference; intros retained compared;
    try discriminate retained;
    cbn [eliminator_body_model_view] in *; try (split; reflexivity).
  - apply andb_true_iff in compared as [_ compared].
    eapply IHactual3; [now injection retained|exact compared].
  - apply andb_true_iff in compared as [value body].
    change (compare_model_views equal_bound (model_sort_view actual1)
      (model_sort_view reference1) = true) in value.
    specialize (IHactual3 reference3 ltac:(now injection retained) body).
    destruct (eliminator_body_model_view actual3), (eliminator_body_model_view reference3).
    destruct IHactual3 as [lets branches]. split; [|exact branches].
    cbn [forallb2]. now rewrite value lets.
  - apply andb_true_iff in compared as [_ compared].
    split; [reflexivity|].
    unfold map_branches in compared. rewrite forallb2_map in compared.
    rewrite forallb2_map.
    apply All2_forallb2.
    apply forallb2_All2 in compared.
    eapply All2_impl; [exact compared|].
    intros branch branch' comparison.
    now apply andb_true_iff in comparison as [_ comparison].
Qed.

End ModelViews.

Import utils.
Import config.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotationSkeleton PCUICInduction PCUICNamelessDef PCUICAstUtils PCUICReflect
  PCUICAnnotatedCumulTyping.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction
  PCUICNormalSound.
Import PCUICToTemplate.

Import TemplateStagedEnvironment TemplateRecursiveWellformed TemplateGuardSpecification
  TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
  TemplateConversionFoundations TemplateSyntaxEquality TemplateConversionSimulations.
Import RecursionHelpers.
Import PCUICSyntacticPositivityCorrect.

Import PCUICFixElimGuard TemplateFixElimGuard SyntaxReadback CopiedViews.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment.

Lemma erase_definitions_of_equal_skeletons defs defs' :
  map skeleton_def defs = map skeleton_def defs' ->
  map template_erased_definition defs = map template_erased_definition defs'.
Proof.
  intro same.
  pose proof (f_equal (fun defs => trans (tFix defs 0)) same) as erased.
  change (trans (annotation_skeleton (tFix defs 0)) =
    trans (annotation_skeleton (tFix defs' 0))) in erased.
  rw !trans_annotation_skeleton in erased.
  now injection erased.
Qed.

(** A Template reference that erases the PCUIC reference accepts the same
    closed shape. *)
Lemma template_layout_complete ds Γ defs canonical
    (closed : closedn 0 (tFix (map skeleton_def defs) 0))
    (shape : nl (tFix (map skeleton_def defs) 0) =
      nl (annotation_skeleton (tFix canonical 0)))
    (generated : TemplateFixElimGuard.expected_eliminator_layout ds
      (map template_erased_definition defs) = Some (map template_erased_definition canonical)) :
  TemplateFixElimGuard.check_fix ds Γ (map template_erased_definition defs) = true.
Proof.
  change (closedn 0 (annotation_skeleton (tFix defs 0)) = true) in closed.
  change (nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix canonical 0))) in shape.
  rw closed_skeleton_trans in closed.
  pose proof (f_equal trans shape) as erased_shape.
  rw !trans_nl !trans_annotation_skeleton in erased_shape.
  change (TemplateFixElimGuard.erase_binder_names
    (Ast.tFix (map template_erased_definition defs) 0) =
    TemplateFixElimGuard.erase_binder_names
      (Ast.tFix (map template_erased_definition canonical) 0)) in erased_shape.
  change (Ast.closedn 0 (Ast.tFix (map template_erased_definition defs) 0) = true)
    in closed.
  unfold TemplateFixElimGuard.check_fix, TemplateFixElimGuard.check_eliminator_layout.
  rw closed generated.
  exact (ReflectEq.introP (eqb_template_term_spec _ _) erased_shape).
Qed.

Lemma template_layout_sound Σ ds Γ defs reference canonical
    (expected : PCUICFixElimGuard.expected_eliminator_layout
      Σ (map skeleton_def defs) = Some canonical)
    (same_reference : map skeleton_def reference = map skeleton_def canonical)
    (generated : TemplateFixElimGuard.expected_eliminator_layout ds
      (map template_erased_definition defs) = Some (map template_erased_definition reference))
    (actual_spines : recoverable_spines (tFix defs 0))
    (expected_spines : recoverable_spines (tFix reference 0)) :
  TemplateFixElimGuard.check_fix ds Γ (map template_erased_definition defs) = true ->
  PCUICFixElimGuard.check_eliminator_shape Σ defs = true.
Proof.
  unfold TemplateFixElimGuard.check_fix, TemplateFixElimGuard.check_eliminator_layout.
  rw generated. move/andP => [closed compared].
  pose proof (ReflectEq.elimP (eqb_template_term_spec _ _) compared) as same.
  change (TemplateFixElimGuard.erase_binder_names (trans (tFix defs 0)) =
    TemplateFixElimGuard.erase_binder_names (trans (tFix reference 0))) in same.
  rw -!trans_nl in same.
  pose proof (f_equal recover_skeleton same) as restored.
  assert (actual_nl : recoverable_spines (nl (tFix defs 0))) by now rw recoverable_spines_nl.
  assert (expected_nl : recoverable_spines (nl (tFix reference 0))) by now rw recoverable_spines_nl.
  rw (recover_skeleton_trans _ actual_nl) (recover_skeleton_trans _ expected_nl)
    !annotation_skeleton_nl in restored.
  unfold PCUICFixElimGuard.check_eliminator_shape, PCUICFixElimGuard.check_eliminator_layout.
  rw expected. apply/andP. split.
  - change (closedn 0 (annotation_skeleton (tFix defs 0)) = true).
    now rw closed_skeleton_trans.
  - change (nl (tFix (map skeleton_def defs) 0) = nl (tFix (map skeleton_def reference) 0))
      in restored.
    rw same_reference in restored.
    exact (ReflectEq.introP (PCUICReflect.eqb_term_spec _ _) restored).
Qed.

Lemma checked_pcuic_skeleton Σ defs canonical
    (expected : PCUICFixElimGuard.expected_eliminator_layout
      Σ (map skeleton_def defs) = Some canonical) :
  PCUICFixElimGuard.check_eliminator_shape Σ defs = true ->
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix canonical 0)).
Proof.
  move/andP => [_ compared].
  unfold PCUICFixElimGuard.check_eliminator_layout in compared.
  rw expected in compared.
  exact (ReflectEq.elimP (PCUICReflect.eqb_term_spec _ _) compared).
Qed.

Lemma compare_model_block_from_components Σ defs reference :
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix reference 0)) ->
  (forall i d d',
    nth_error defs i = Some d ->
    nth_error reference i = Some d' ->
    nl (annotation_skeleton d.(dtype)) = nl (annotation_skeleton d'.(dtype)) ->
    nl (annotation_skeleton d.(dbody)) = nl (annotation_skeleton d'.(dbody)) ->
    check_component_model_view (equal_model_bound Σ) d d' = true) ->
  forallb2 (check_component_model_view (equal_model_bound Σ)) defs reference = true.
Proof.
  intros same component.
  cbn [annotation_skeleton nl] in same. injection same as same_defs.
  apply All2_forallb2. apply All2_from_nth_error.
  - pose proof (f_equal (@length (BasicAst.def sort term)) same_defs) as lengths.
    now rw !length_map in lengths.
  - intros i d d' _ selected selected'.
    pose proof (f_equal (fun ds => nth_error ds i) same_defs) as same_at.
    rw !nth_error_map selected selected' in same_at.
    injection same_at as _ types bodies _.
    exact (component i d d' selected selected' types bodies).
Qed.

Section Correspondence.
Import PCUICEliminatorsCorrect.GenerationLayout.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (injectivity : Property1 Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ).

(** The nameless block shape pairs declarations and bodies for the existing
    conversion lemma, which places both bodies in the candidate's recursive
    context. *)
Lemma matched_eliminator_recursive_conversion Γ defs reference :
  (forall Δ t u, nl (annotation_skeleton t) = nl (annotation_skeleton u) ->
    template_heterogeneous_conversion Σ Δ t u) ->
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) reference ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context reference) Γ) reference ->
  nl (annotation_skeleton (tFix defs 0)) = nl (annotation_skeleton (tFix reference 0)) ->
  ∥ cumul_mfixpoint (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    (compare_sort Σ Conv) Γ defs reference ∥.
Proof.
  intros converted local types reference_types bodies reference_bodies retained.
  eapply template_recursive_block_heterogeneous;
    try (exact wfΣ || exact injectivity || exact normalization || eassumption).
  - exact (wf_local_fix_context local bodies).
  - cbn [annotation_skeleton nl] in retained. injection retained as members.
    apply All2_from_nth_error.
    + pose proof (f_equal (@length (BasicAst.def sort term)) members) as lengths.
      now rw !length_map in lengths.
    + intros i d d' _ selected selected'.
      pose proof (f_equal (fun ds => nth_error ds i) members) as same_at.
      rw !nth_error_map selected selected' in same_at.
      injection same_at as relevance same_type same_body recarg.
      unfold template_recursive_components.
      split; [exact recarg|]. split; [exact relevance|]. split.
      * exact (converted Γ _ _ same_type).
      * intros Δ. exact (converted Δ _ _ same_body).
Qed.

(** Identify the inductive declaration and reference block used by each
    PCUIC check. This uses the candidate's declared type for the structural
    argument. *)
Lemma template_acceptance_recovers_layout Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  exists mib ind u target generated canonical,
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) /\
    PCUICEliminators.gen_elim_block mib ind.(inductive_mind) u target = Some generated /\
    consistent_instance_ext Σ mib.(ind_universes) u /\
    map skeleton_def generated = map skeleton_def canonical /\
    PCUICFixElimGuard.expected_eliminator_layout Σ.1 (map skeleton_def mfix) = Some canonical /\
    PCUICFixElimGuard.expected_model_eliminator Σ.1 mfix = Some generated /\
    PCUICFixElimGuard.check_block_result_sorts Σ.1 mfix =
      forallb (PCUICFixElimGuard.check_result_sorts target) mfix /\
    TemplateFixElimGuard.expected_eliminator_layout ds
      (map template_erased_definition mfix) = Some (map template_erased_definition generated) /\
    (exists d defs args, mfix = d :: defs /\
      PCUICFixElimGuard.structural_domain d.(rarg) d.(dtype) = Some (tInd ind u args)).
Proof.
  intros [|definition defs typed _] accepted; [discriminate|].
  move/andP: accepted => [_ layout].
  unfold TemplateFixElimGuard.check_eliminator_layout,
    TemplateFixElimGuard.expected_eliminator_layout in layout.
  destruct (TemplateFixElimGuard.eliminator_header ds
    (map template_erased_definition (definition :: defs))) as [[[[raw ind] u] target]|]
    eqn:header; [|discriminate].
  destruct (GeneratedLayout.pcuic_layouts_at_template_header
    Σ wfΣ ds Γ definition defs raw ind u target injectivity translated typed header)
    as [generated [canonical [mib
      [same [shape [model [sorts [gen_template [declared [gen_pcuic [instance structural]]]]]]]]]]].
  exists mib, ind, u, target, generated, canonical.
  repeat split; try assumption.
  - unfold TemplateFixElimGuard.expected_eliminator_layout.
    now rw header gen_template.
  - destruct structural as [args domain]. now exists definition, defs, args.
Qed.

Lemma template_acceptance_shape_from_generated_spines Γ mfix :
  (forall mib ind u target generated,
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
    PCUICEliminators.gen_elim_block mib ind.(inductive_mind) u target = Some generated ->
    recoverable_spines (tFix generated 0)) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_eliminator_shape Σ.1 mfix = true.
Proof.
  intros generated_spines types bodies accepted.
  destruct (template_acceptance_recovers_layout Γ mfix types accepted)
    as [mib [ind [u [target [generated [canonical
      [declared [gen [instance [same [expected [model [sorts [raw _]]]]]]]]]]]]]].
  eapply template_layout_sound; [exact expected|exact same|exact raw| | |exact accepted].
  - exact (typed_definitions_recoverable_spines Σ wfΣ injectivity Γ mfix types bodies).
  - exact (generated_spines _ _ _ _ _ declared instance gen).
Qed.

Lemma template_acceptance_result_sorts Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_eliminator_shape Σ.1 mfix = true ->
  PCUICFixElimGuard.check_block_result_sorts Σ.1 mfix = true.
Proof.
  intros types bodies accepted shape.
  destruct (template_acceptance_recovers_layout Γ mfix types accepted)
    as [mib [ind [u [target [generated [canonical
      [declared [gen [instance [same [expected [model [sorts [raw _]]]]]]]]]]]]]].
  rw sorts.
  eapply (SortRecovery.GeneratedResultSorts.generated_eliminator_result_sorts
    Σ wfΣ normalization injectivity Γ mfix ind.(inductive_mind) mib u target generated);
    [exact gen| |exact types|exact bodies].
  change (nl (tFix (map skeleton_def mfix) 0) = nl (tFix (map skeleton_def generated) 0)).
  rw same. exact (checked_pcuic_skeleton _ _ _ expected shape).
Qed.

Lemma template_acceptance_shape Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_eliminator_shape Σ.1 mfix = true.
Proof.
  eapply template_acceptance_shape_from_generated_spines.
  intros mib ind u target generated declared instance generation.
  exact (GeneratedSpines.declared_eliminator_recoverable
    Σ wfΣ injectivity ind.(inductive_mind) mib u target generated
    declared instance generation).
Qed.

(** Both bodies are typed in the candidate's recursive context by the block
    comparison. Compare their model views and retain the projections read by
    the guard. *)
Lemma matched_eliminator_component_model_views Γ mfix actual expected :
  cumulSpec0 typing Σ Γ Conv actual.(dtype) expected.(dtype) (tSort actual.(dsort)) ->
  cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv actual.(dbody) expected.(dbody)
    (lift0 #|fix_context mfix| actual.(dtype)) ->
  nl (annotation_skeleton actual.(dtype)) = nl (annotation_skeleton expected.(dtype)) ->
  nl (annotation_skeleton actual.(dbody)) = nl (annotation_skeleton expected.(dbody)) ->
  check_component_model_view (equal_model_bound Σ) actual expected = true.
Proof.
  intros type_conversion body_conversion same_type same_body.
  destruct (cumul_typing wfΣ _ Conv _ _ _ type_conversion) as [actual_type expected_type].
  pose proof (copied_annotations_model_comparison wfΣ injectivity normalization
    _ _ same_type _ _ _ actual_type expected_type) as full_type_view.
  pose proof (ModelViews.compare_eliminator_type_projection
    Σ _ _ same_type full_type_view) as declared_type_view.
  destruct (cumul_typing wfΣ _ Conv _ _ _ body_conversion) as [actual_body expected_body].
  pose proof (copied_annotations_model_comparison wfΣ injectivity normalization
    _ _ same_body _ _ _ actual_body expected_body) as full_body_view.
  pose proof (ModelViews.compare_eliminator_body_projection
    (equal_model_bound Σ) _ _ same_body full_body_view) as projections.
  unfold check_component_model_view.
  destruct (eliminator_body_model_view actual.(dbody)),
    (eliminator_body_model_view expected.(dbody)).
  destruct projections as [lets branches]. now rw declared_type_view lets branches.
Qed.

(** Use the current generator's typing restrictions on the declaration
    selected by the candidate fixpoint. Keep the recursive-instance premise
    explicit until it is part of [wf_fixpoint]. *)
Definition eliminator_source_typing_conditions mfix :=
  forall kn mib u target reference,
    lookup_env Σ kn = Some (InductiveDecl mib) ->
    PCUICEliminators.gen_elim_block mib kn u target = Some reference ->
    PCUICFixElimGuard.expected_model_eliminator Σ.1 mfix = Some reference ->
    (parameters_without_lets 0 (List.rev mib.(ind_params)) = true) ×
    (indices_without_lets mib = true) ×
    recursive_instances_are_abstract kn mib.

Lemma template_acceptance_model_views Γ mfix :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_fixpoint Σ mfix ->
  eliminator_source_typing_conditions mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_eliminator_shape Σ.1 mfix = true ->
  PCUICFixElimGuard.check_model_layout Σ mfix = true.
Proof.
  intros local types bodies wellformed source_conditions accepted shape.
  destruct (template_acceptance_recovers_layout Γ mfix types accepted)
    as [mib [ind [u [target [reference [canonical
      [declared [gen [instance [same [expected [model [result_checks [raw structural]]]]]]]]]]]]]].
  destruct (source_conditions _ _ _ _ _ declared gen model)
    as [parameter_lets [index_lets recursive_instances]].
  destruct structural as [first [rest [args [block_shape domain]]]].
  subst mfix.
  destruct (ReferenceTyping.structural_domain_source_metadata
    Σ first rest ind u args mib domain declared wellformed) as [finite no_eta].
  assert (retained : nl (annotation_skeleton (tFix (first :: rest) 0)) =
      nl (annotation_skeleton (tFix reference 0))).
  { change (nl (tFix (map skeleton_def (first :: rest)) 0) =
      nl (tFix (map skeleton_def reference) 0)).
    rw same. exact (checked_pcuic_skeleton _ _ _ expected shape). }
  destruct (SortRecovery.GeneratedResultSorts.generated_eliminator_target_permissions
    Σ wfΣ normalization injectivity Γ (first :: rest) ind.(inductive_mind) mib u target
    reference ltac:(discriminate) declared gen retained types bodies) as [sorted permitted].
  destruct (ReferenceTyping.generated_reference_typing
    Σ ind.(inductive_mind) mib u target reference wfΣ declared parameter_lets index_lets
    recursive_instances finite no_eta instance sorted permitted gen)
    as [closed_reference_types closed_reference_bodies].
  destruct (ReferenceTyping.generated_reference_typing_in_context
    Σ Γ reference wfΣ local closed_reference_types closed_reference_bodies)
    as [reference_types reference_bodies].
  destruct (matched_eliminator_recursive_conversion Γ (first :: rest) reference
    (copied_terms_nameless_heterogeneous wfΣ injectivity normalization)
    local types reference_types bodies reference_bodies retained) as [converted_blocks].
  unfold PCUICFixElimGuard.check_model_layout. rw model.
  apply compare_model_block_from_components.
  - exact retained.
  - intros i actual expected_def actual_at expected_at same_type same_body.
    destruct (All2_nth_error i actual expected_def converted_blocks actual_at expected_at)
      as [type_conversion [body_conversion _]].
    exact (matched_eliminator_component_model_views Γ (first :: rest) actual expected_def
      type_conversion body_conversion same_type same_body).
Qed.

(** The ambient guard supplies the typing metatheory. Both verdicts below
    are those of ElimGuard. The typing premises are the premises for the
    individual definitions, before applying [type_Fix]. *)
Theorem template_elim_guard_sound Γ mfix :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_fixpoint Σ mfix ->
  eliminator_source_typing_conditions mfix ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_fix Σ Γ mfix = true.
Proof using All.
  intros local types bodies wellformed source_conditions accepted.
  pose proof (template_acceptance_shape Γ mfix types bodies accepted) as shape.
  pose proof (template_acceptance_result_sorts Γ mfix types bodies accepted shape) as sorts.
  pose proof (template_acceptance_model_views Γ mfix local types bodies wellformed
    source_conditions accepted shape) as model.
  now unfold PCUICFixElimGuard.check_fix; rw shape sorts model.
Qed.

Theorem template_elim_guard_complete Γ mfix :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_fixpoint Σ mfix ->
  PCUICFixElimGuard.check_fix Σ Γ mfix = true ->
  TemplateFixElimGuard.check_fix ds (trans_local Γ)
    (map template_erased_definition mfix) = true.
Proof using All.
  intros _ types _ _ accepted.
  move/andP: accepted => [/andP [shape _] _].
  move/andP: shape => [closed layout].
  unfold PCUICFixElimGuard.check_eliminator_layout in layout.
  destruct (PCUICFixElimGuard.expected_eliminator_layout Σ.1
    (map skeleton_def mfix)) as [canonical|] eqn:generated; [|discriminate].
  pose proof (ReflectEq.elimP (PCUICReflect.eqb_term_spec _ _) layout) as shape.
  destruct (GeneratedLayout.expected_eliminator_layouts_agree Σ wfΣ ds Γ mfix canonical
    translated types generated) as [reference [same template_generated]].
  rw (erase_definitions_of_equal_skeletons _ _ same) in template_generated.
  eapply template_layout_complete; eassumption.
Qed.

Corollary template_elim_guard_sound_with_wellformedness Γ mfix :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  eliminator_source_typing_conditions mfix ->
  template_recursive_guard (tgc := TemplateFixElimGuard.elim_guard_checker)
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false (trans_local Γ)
    (map template_erased_definition mfix) = true ->
  PCUICFixElimGuard.check_fix Σ Γ mfix = true /\ wf_fixpoint Σ mfix.
Proof.
  intros local types bodies source_conditions accepted.
  move/andP: accepted => [shape raw_wellformed].
  pose proof (wellformed := direct_wf_fixpoint_sound wfΣ injectivity
    translated types raw_wellformed).
  split; [|exact wellformed].
  eapply template_elim_guard_sound; eassumption.
Qed.

Corollary template_elim_guard_complete_with_wellformedness Γ mfix :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  PCUICFixElimGuard.check_fix Σ Γ mfix = true ->
  wf_fixpoint Σ mfix ->
  template_recursive_guard (tgc := TemplateFixElimGuard.elim_guard_checker)
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false (trans_local Γ)
    (map template_erased_definition mfix) = true.
Proof.
  intros local types bodies guarded wellformed. apply/andP. split.
  - eapply template_elim_guard_complete; eassumption.
  - exact (direct_wf_fixpoint_complete wfΣ translated types wellformed).
Qed.

End Correspondence.
