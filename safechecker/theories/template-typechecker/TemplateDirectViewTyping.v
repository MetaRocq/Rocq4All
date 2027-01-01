(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Primitive Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICTelescopeWf PCUICWfUniverses PCUICCtxInst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness TemplateRecovery TemplateConversionFoundations
  TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectCheckApplication
  TemplateDirectConversionModel.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section TypedView.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ0 : global_env_ext} {declarations}
  {signatures : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ0 declarations signatures)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (hInj : DeepTypeCtorInjStatement Σ0)
  (hHeads : DeclarativeNeutralInjectivity Σ0)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ0).
Local Abbreviation view := (@direct_cast_view declarations signatures valid_instance).
Local Definition view_exact t := view (trans t) = trans t.
Local Definition view_judgment (j : judgment) : Prop :=
  view_exact (j_typ j) /\ option_default view_exact (j_term j) True.
Local Lemma view_map ts :
  All (fun t => Box (view_exact t)) ts -> map view (map trans ts) = map trans ts.
Proof. induction 1 as [|t ts [h] hs ih]; cbn; [reflexivity|now rw h ih]. Qed.
Local Lemma view_defs Γ types defs :
  All (PCUICTyping.on_def_type (fun _ j => Σ0 = Σ0 -> Box (view_judgment j)) Γ) defs ->
  All (PCUICTyping.on_def_body (fun _ j => Σ0 = Σ0 -> Box (view_judgment j)) types Γ) defs ->
  map (TemplateBasicAst.map_def view view) (map template_erased_definition defs) =
    map template_erased_definition defs.
Proof.
  intro types_exact. induction types_exact as [|d defs type_exact types_exact ih];
    intro bodies_exact; [reflexivity|].
  inversion bodies_exact as [|? ? body_exact tail_exact]; subst.
  pose proof (proj1 (unbox (type_exact eq_refl))) as typ.
  pose proof (proj2 (unbox (body_exact eq_refl))) as body.
  cbn [PCUICTyping.on_def_type PCUICTyping.on_def_body j_typ j_term option_default] in typ, body.
  cbn. rw (ih tail_exact). f_equal.
  destruct d as [na ty tm arg s].
  unfold template_erased_definition, view_exact in *. cbn [dtype dbody dname rarg] in typ, body.
  unfold TemplateBasicAst.map_def. cbn. now rw typ body.
Qed.

Local Lemma ctx_inst_view {Γ args Δ} :
  ctx_inst (Prop_conj typing
    (fun Σ _ t _ => Σ = Σ0 -> Box (view_exact t)) Σ0) Γ args Δ ->
  All (fun t => Box (view_exact t)) args.
Proof.
  intro args_typed. apply ctx_inst_All in args_typed.
  eapply All_impl; [exact args_typed|].
  intros t (T & [typed ih]). exact (ih eq_refl).
Qed.

Lemma direct_cast_view_of_typed Γ t T :
  wf Σ0 -> Σ0 ⨾ Γ ⊢ t : T ->
  view (trans t) = trans t.
Proof.
  intros wfΣ typed.
  enough (general : env_prop
    (fun Σ _ t _ => Σ = Σ0 -> Box (view_exact t))
    (fun Σ _ j => Σ = Σ0 -> Box (view_judgment j))
    (fun _ _ => unit)).
  { destruct (general _ wfΣ _ _ _ typed) as [_ [_ result]]. exact (unbox (result eq_refl)). }
  apply typing_ind_env; intros; try exact tt;
    try match goal with eq : _ = Σ0 |- _ => subst end;
    try (apply box; reflexivity).
  all: try solve [apply box; assumption].
  1: { destruct X as [subject [s [[_ type_ih] _]]].
    apply box. split; [exact (unbox (type_ih eq_refl))|].
    destruct (j_term j) as [subject_term|]; cbn in subject |- *; [|exact I].
    destruct subject as [_ subject_ih]. exact (unbox (subject_ih eq_refl)). }
  all: repeat match goal with
    | H : Σ0 = Σ0 -> Box (view_exact ?t) |- _ =>
      let proof := fresh "exact_" in pose proof (unbox (H eq_refl)) as proof; clear H
    | H : Σ0 = Σ0 -> Box (view_judgment ?j) |- _ =>
      let typ := fresh "exact_type" in let subject := fresh "exact_subject" in
      destruct (unbox (H eq_refl)) as [typ subject];
      cbn [j_typ j_term option_default] in typ, subject; clear H
    | H : PCUICTyping.lift_typing_conj _ _ _ _ |- _ =>
      destruct H as [? [? [[? ?] ?]]]
    end.
  all: try solve [apply box; assumption].
  all: try solve [apply box; unfold view_exact in *; cbn;
    repeat match goal with H : view (trans _) = _ |- _ =>
      progress rw H end; reflexivity].
  - apply box. unfold view_exact in *.
    have ordinary : ordinary_template_head (application_head (trans t0)).
    { eapply (typed_function_ordinary_head wfΣ hInj hHeads hNorm); eassumption. }
    cbn [trans]. rw (direct_view_application _ _ _ _ (erased_application_shape t0) ordinary).
    repeat match goal with H : view (trans _) = _ |- _ => progress rw H end. reflexivity.
  - apply box. unfold view_exact.
    pose proof (view_map _ (ctx_inst_view X0)) as eq.
    assert (typedargs : PCUICTyping.ctx_inst (typing Σ0) Γ0 args (List.rev (ind_telescope mdecl idecl u))).
    { eapply ctx_inst_impl; [exact X0|]. intros x A pair. exact pair.1. }
    assert (saturated : direct_saturated declarations (Ast.tInd ind u) #|map trans args| = true).
    { eapply direct_inductive_saturated; eassumption. }
    destruct args; cbn [trans map Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
      cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
    f_equal. exact eq.
  - apply box. unfold view_exact.
    pose proof (view_map _ (ctx_inst_view X0)) as eq.
    assert (typedargs : PCUICTyping.ctx_inst (typing Σ0) Γ0 args (List.rev (cstr_telescope ind mdecl cdecl u))).
    { eapply ctx_inst_impl; [exact X0|]. intros x A pair. exact pair.1. }
    assert (saturated : direct_saturated declarations (Ast.tConstruct ind i u) #|map trans args| = true).
    { eapply direct_constructor_saturated; eassumption. }
    destruct args; cbn [trans map Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
      cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
    f_equal. exact eq.
  - apply box.
    destruct (All_app (ctx_inst_view X3)) as [params indices].
    assert (branches : All (fun b => Box (view_exact (bbody b))) brs).
    { eapply All2i_All_right; [exact X6|].
      intros i ctor branch [_ [_ [[_ ih] _]]]. exact (ih eq_refl). }
    assert (branch_eq : map (Ast.map_branch view) (map template_erased_branch brs) = map template_erased_branch brs).
    { clear H7 X6. induction branches as [|b rest [ih] branches rest_eq]; cbn; [reflexivity|].
      unfold view_exact in ih. unfold Ast.map_branch, template_erased_branch. cbn.
      rw ih rest_eq. reflexivity. }
    unfold view_exact in *. cbn [trans direct_cast_view]. unfold Ast.map_predicate. cbn.
    rw exact_0 exact_1 (view_map _ params) (view_map _ indices) branch_eq. reflexivity.
  - apply box. unfold view_exact. cbn [trans direct_cast_view]. f_equal.
    exact (view_defs _ _ _ X0 X2).
  - apply box. unfold view_exact. cbn [trans direct_cast_view]. f_equal.
    exact (view_defs _ _ _ X0 X2).
  - apply box. destruct X0 as [i|f|st|arr wf_arr typ def vals]; try reflexivity.
    assert (elems : All (fun t => Box (view_exact t)) (array_value arr)).
    { eapply All_impl; [exact vals|]. intros x ih. exact (ih eq_refl). }
    pose proof (unbox (typ eq_refl)) as typ_eq.
    pose proof (unbox (def eq_refl)) as def_eq.
    unfold view_exact in *; cbn [trans trans_prim direct_cast_view].
    destruct arr. cbn in *. now rw typ_eq def_eq (view_map _ elems).
Qed.
Lemma direct_cast_view_definitions_of_typed Γ defs :
  wf Σ0 ->
  All (PCUICCumulativitySpec.on_def_type (lift_typing1 (typing Σ0)) Γ) defs ->
  All (PCUICCumulativitySpec.on_def_body (lift_typing1 (typing Σ0)) (fix_context defs) Γ) defs ->
  map (TemplateBasicAst.map_def view view) (map template_erased_definition defs) =
    map template_erased_definition defs.
Proof.
  intros wfΣ types bodies.
  apply (view_defs Γ (fix_context defs)).
  - eapply All_impl; [exact types|].
    intros d [_ [s [sorted _]]] _. apply box.
    split; [eapply direct_cast_view_of_typed; eassumption|exact I].
  - eapply All_impl; [exact bodies|].
    intros d [checked [s [sorted _]]] _. apply box.
    split.
    + eapply direct_cast_view_of_typed; eassumption.
    + eapply direct_cast_view_of_typed; [exact wfΣ|exact checked].
Qed.

Lemma direct_recursive_guard_spec_canonical guard :
  wf Σ0 -> direct_recursive_guard_spec (Σ := Σ0) view guard ->
  direct_recursive_guard_spec (Σ := Σ0) (fun t => t) guard.
Proof.
  intros wfΣ sound co Γ raw defs local types bodies erased accepted.
  assert (raw_erased : raw = map template_erased_definition defs).
  { rw -erased. clear erased accepted. induction raw as [|d rest ih]; [reflexivity|].
    cbn. f_equal; [destruct d; reflexivity|exact ih]. }
  eapply sound; try eassumption.
  rw raw_erased. eapply direct_cast_view_definitions_of_typed; eassumption.
Qed.
Lemma direct_recursive_guard_complete_canonical guard :
  wf Σ0 -> direct_recursive_guard_complete (Σ := Σ0) view guard ->
  direct_recursive_guard_complete (Σ := Σ0) (fun t => t) guard.
Proof.
  intros wfΣ complete co Γ defs local types bodies _ guarded.
  eapply complete; try eassumption.
  eapply direct_cast_view_definitions_of_typed; eassumption.
Qed.
End TypedView.
