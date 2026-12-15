(** Constructor fields are checked on Template syntax in the provisional
    environment. The result contains checked Template fields and inferred
    argument sorts, never an annotated PCUIC constructor. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICCtxInst PCUICTelescopeWf PCUICAlphaAdmissible PCUICInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalValueInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckArguments
  TemplateDirectCheckCasts TemplateDirectCheckRecursive TemplateDirectCheckAcceptance TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck
  TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk
  PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Check only the head reached through a field's products and lets.
    At that point applications expose the Template inductive head. *)
Fixpoint template_recursive_head_instance kn u (ty : Ast.term) : bool :=
  match ty with
  | Ast.tProd _ _ body | Ast.tLetIn _ _ _ body =>
    template_recursive_head_instance kn u body
  | _ =>
    match (AstUtils.decompose_app ty).1 with
    | Ast.tInd ind instance =>
      if eqb kn ind.(inductive_mind) then eqb instance u else true
    | _ => true
    end
  end.

Definition template_constructor_recursive_instances kn u (args : Ast.Env.context) :=
  forallb (fun d => match d.(TemplateBasicAst.decl_body) with
    | Some _ => true
    | None => template_recursive_head_instance kn u d.(TemplateBasicAst.decl_type)
    end) args.

Section RecursiveInstances.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (injectivity : Property1 Σ).

Local Lemma erased_recursive_application_head t args :
  (AstUtils.decompose_app (Ast.mkApps t args)).1 = (AstUtils.decompose_app t).1.
Proof. destruct args; [reflexivity|]. destruct t; reflexivity. Qed.

Local Lemma recursive_instance_application kn u t arg :
  template_recursive_head_instance kn u (Ast.mkApps t [arg]) =
  match (AstUtils.decompose_app t).1 with
  | Ast.tInd ind instance => if eqb kn ind.(inductive_mind) then eqb instance u else true
  | _ => true
  end.
Proof. destruct t; reflexivity.
Qed.

Local Lemma typed_recursive_application_head Γ t na sA sB A B :
  typing Σ Γ t (tProd na sA sB A B) ->
  match (AstUtils.decompose_app (trans t)).1 with Ast.tInd _ _ => False | _ => True end.
Proof.
  induction t using term_forall_list_ind in Γ, na, sA, sB, A, B |- *;
    cbn [trans]; rw ?erased_recursive_application_head; try exact (fun _ => I).
  - intro typed. apply IHt3 with (1 := (inversion_tApp typed).2.2.1).
  - intro typed.
    destruct (inversion_tInd typed) as [mib [component [local [declared [instance arguments]]]]].
    eapply (positive_type_not_product wfΣ injectivity).
    + apply dpt_sort.
    + eapply type_Ind; eassumption.
    + exact typed.
  - destruct p as [tag []]; exact (fun _ => I).
Qed.

Local Lemma template_recursive_head_instance_trans kn u Γ t T :
  typing Σ Γ t T ->
  template_recursive_head_instance kn u (trans t) = true <-> recursive_head_instance kn u t.
Proof.
  induction t using term_forall_list_ind in Γ, T |- *; intro typed;
    cbn [trans template_recursive_head_instance recursive_head_instance];
    try solve [split; auto].
  - exact (IHt2 _ _ (inversion_Prod_codom typed)).
  - destruct (inversion_LetIn_body (wfΣ := wfΣ) typed) as [A body].
    exact (IHt3 _ _ body).
  - pose proof (typed_recursive_application_head _ _ _ _ _ _ _
      (inversion_tApp typed).2.2.1) as head.
    rw recursive_instance_application.
    destruct (AstUtils.decompose_app (trans t3)).1; try contradiction; tauto.
  - destruct args; cbn [map Ast.mkApps template_recursive_head_instance AstUtils.decompose_app].
    all: cbn; destruct (eqb kn (inductive_mind i)) eqn:own; cbn.
    all: try solve [split; [intros _ impossible; discriminate|auto]].
    all: split.
    all: try solve [intros same _; now apply eqb_eq].
    all: intro same; rw (same eq_refl) eqb_refl; reflexivity.
  - destruct args; split; auto.
  - destruct p as [tag []]; split; auto.
Qed.

Lemma template_constructor_recursive_instances_trans kn u params args :
  wf_local Σ (params ,,, args) ->
  (template_constructor_recursive_instances kn u (trans_local args) = true ->
   constructor_recursive_instances kn u args) *
  (constructor_recursive_instances kn u args ->
   template_constructor_recursive_instances kn u (trans_local args) = true).
Proof.
  intro local.
  split.
  - induction args as [|[na [value|] A s] args ih] in local |- *; intro checked; [constructor| |].
    all: destruct (All_local_env_tip local) as [tail head]; constructor.
    + discriminate.
    + exact (ih tail checked).
    + intros _. apply (proj1 (template_recursive_head_instance_trans kn u _ _ _ head.2.π2.1)).
      exact (proj1 (andb_prop _ _ checked)).
    + exact (ih tail (proj2 (andb_prop _ _ checked))).
  - intro checked. induction checked as [|[na [value|] A s] args field tail ih] in local |- *; [reflexivity| |].
    all: destruct (All_local_env_tip local) as [remaining head]; cbn.
    + exact (ih remaining).
    + apply andb_true_intro. split; [|exact (ih remaining)].
      apply (proj2 (template_recursive_head_instance_trans kn u _ _ _ head.2.π2.1)).
      exact (field eq_refl).
Qed.
End RecursiveInstances.

Record direct_constructor_data := {
  direct_constructor_checked : Ast.Env.constructor_body;
  direct_constructor_sorts : list sort
}.

Fixpoint direct_lift_context n k (ctx : Ast.Env.context) : Ast.Env.context :=
  match ctx with
  | [] => []
  | d :: rest => TemplateBasicAst.map_decl (Ast.lift n (#|rest| + k)) d ::
      direct_lift_context n k rest
  end.

Lemma direct_lift_context_trans n k Γ :
  direct_lift_context n k (trans_local Γ) = trans_local (lift_context n k Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw lift_context_snoc.
  change (TemplateBasicAst.map_decl (Ast.lift n (#|trans_local Γ| + k)) (trans_decl d) ::
    direct_lift_context n k (trans_local Γ) =
    trans_decl (lift_decl n (#|Γ| + k) d) :: trans_local (lift_context n k Γ)).
  rw trans_local_length ih. f_equal.
  destruct d as [na [b|] A s];
    unfold trans_decl, lift_decl, map_decl, TemplateBasicAst.map_decl; cbn; now rw !trans_lift.
Qed.

Definition direct_named_constructor_erasure (cd : constructor_body) : Ast.Env.constructor_body :=
  {| Ast.Env.cstr_name := cd.(cstr_name); Ast.Env.cstr_args := trans_local cd.(cstr_args);
     Ast.Env.cstr_indices := map trans cd.(cstr_indices); Ast.Env.cstr_type := trans cd.(cstr_type);
     Ast.Env.cstr_arity := cd.(cstr_arity) |}.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Definition direct_constructor_inputs Γ indices : list direct_argument :=
  map (fun t => (view t, fun _ : unit => infer t Γ)) indices.

(** Here recursive block references have already been replaced by names.
    Arguments and indices are checked before the complete stored type. *)
Definition direct_named_constructor kn i u params indices (raw : Ast.Env.constructor_body) :
    partial (option direct_constructor_data) :=
  direct_bind (direct_context declarations universes valid_sort valid_instance guard
    params raw.(Ast.Env.cstr_args)) (fun sorts =>
    let args := context_view raw.(Ast.Env.cstr_args) in
    if eqb (template_assumptions args) raw.(Ast.Env.cstr_arity) &&
       template_constructor_recursive_instances kn u args then
      direct_bind (direct_arguments declarations universes (args ++ params)
        (List.rev (direct_lift_context #|args| 0 indices)) []
        (direct_constructor_inputs (args ++ params) raw.(Ast.Env.cstr_indices))) (fun _ =>
      direct_bind (direct_sort declarations universes [] (infer raw.(Ast.Env.cstr_type) [])) (fun _ =>
        let conclusion := template_constructor_type kn i u params args (map view raw.(Ast.Env.cstr_indices)) in
        if eqb (view raw.(Ast.Env.cstr_type)) conclusion then
          p_ret (Some {| direct_constructor_checked :=
            {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name);
               Ast.Env.cstr_args := args;
               Ast.Env.cstr_indices := map view raw.(Ast.Env.cstr_indices);
               Ast.Env.cstr_type := conclusion;
               Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |};
            direct_constructor_sorts := sorts |})
        else p_ret None))
    else p_ret None).
End Algorithm.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).

Local Lemma constructor_inference_correct t Γ (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (view t) (infer t (trans_local Γ)).
Proof.
  exact (template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound t Γ wfΓ).
Qed.

Lemma direct_constructor_context_adaptation raw :
  context_adaptation template_adaptation raw (context_view raw).
Proof.
  pose proof (adapt := direct_cast_view_adaptation wfΣ translated valid_instance instances).
  induction raw as [|[na [b|] A] rest ih];
    cbn [direct_context_view map]; constructor; try exact ih.
  all: unfold decl_adaptation, option_adaptation;
    cbn [TemplateBasicAst.map_decl TemplateBasicAst.decl_name
      TemplateBasicAst.decl_body TemplateBasicAst.decl_type option_map];
    repeat split; try exact tt; apply adapt.
Qed.

Lemma direct_constructor_indices_adaptation raw :
  All2 template_adaptation raw (map view raw).
Proof.
  induction raw as [|t ts ih]; cbn; constructor; [|exact ih].
  exact (direct_cast_view_adaptation wfΣ translated valid_instance instances t).
Qed.

Definition direct_named_constructor_spec kn i u params indices s raw result : Prop :=
  match result with
  | None => True
  | Some data => ∥ ∑ args xs,
      wf_local Σ (params ,,, args) *
      ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)) *
      (context_assumptions args = raw.(Ast.Env.cstr_arity)) *
      (trans_local args = data.(direct_constructor_checked).(Ast.Env.cstr_args)) *
      (map trans xs = data.(direct_constructor_checked).(Ast.Env.cstr_indices)) *
      (trans (cstr_canonical u kn i params args xs s) = data.(direct_constructor_checked).(Ast.Env.cstr_type)) *
      (map decl_sort args = data.(direct_constructor_sorts)) *
      (constructor_adaptation template_adaptation raw data.(direct_constructor_checked) *
       constructor_recursive_instances kn u args) ∥
  end.

Theorem direct_named_constructor_correct kn i u params indices s raw
    (wfparams : wf_local Σ params) (wfindices : wf_local Σ (params ,,, indices)) :
  exists result, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦ result /\
    direct_named_constructor_spec kn i u params indices s raw result.
Proof.
  destruct (direct_context_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound params wfparams raw.(Ast.Env.cstr_args))
    as [[ss|] [contexts context_sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct context_sound as [[args [[wfargs erasedargs] args_sorts]]].
  unfold direct_named_constructor.
  destruct (eqb (template_assumptions (context_view raw.(Ast.Env.cstr_args))) raw.(Ast.Env.cstr_arity)) eqn:arity.
  2: { exists None. split; [eapply direct_bind_some; [exact contexts|rw ?arity; apply hasdef_ret]|exact I]. }
  destruct (template_constructor_recursive_instances kn u (context_view raw.(Ast.Env.cstr_args))) eqn:instances_ok.
  2: { exists None. split; [eapply direct_bind_some; [exact contexts|rw ?arity ?instances_ok; apply hasdef_ret]|exact I]. }
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := wfΣ) wfindices wfargs). }
  assert (inputs_correct : All (fun input => direct_inference_correct (Σ := Σ) (params ,,, args)
    input.1 (input.2 tt)) (direct_constructor_inputs declarations universes valid_sort valid_instance guard
      (trans_local (params ,,, args)) raw.(Ast.Env.cstr_indices))).
  { apply All_map. induction raw.(Ast.Env.cstr_indices) as [|t ts ih]; constructor;
      [exact (constructor_inference_correct t _ wfargs)|exact ih]. }
  destruct (direct_arguments_correct wfΣ hInj hNorm hComparison translated conversion
    (params ,,, args) (List.rev (lift_context #|args| 0 indices)) [] _ wfcheck inputs_correct)
    as [[[]|] [arguments arguments_sound]].
  all: let returned := match type of arguments with _ ↦ ?result => result end in
    assert (arguments_raw : direct_arguments declarations universes
      (context_view raw.(Ast.Env.cstr_args) ++ trans_local params)
      (List.rev (direct_lift_context #|context_view raw.(Ast.Env.cstr_args)| 0 (trans_local indices))) []
      (direct_constructor_inputs declarations universes valid_sort valid_instance guard
        (context_view raw.(Ast.Env.cstr_args) ++ trans_local params) raw.(Ast.Env.cstr_indices)) ↦ returned).
  all: try (rw -erasedargs trans_local_length direct_lift_context_trans -map_rev -map_app; exact arguments).
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity ?instances_ok. now apply direct_bind_none. }
  assert (wfempty : wf_local Σ []) by constructor.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion [] _ _
    (constructor_inference_correct raw.(Ast.Env.cstr_type) [] wfempty))
    as [[sort|] [type_sorted type_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity ?instances_ok.
    eapply direct_bind_some; [exact arguments_raw|]. now apply direct_bind_none. }
  destruct (eqb (view raw.(Ast.Env.cstr_type))
    (template_constructor_type kn i u (trans_local params) (context_view raw.(Ast.Env.cstr_args))
      (map view raw.(Ast.Env.cstr_indices)))) eqn:shape.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity ?instances_ok.
    eapply direct_bind_some; [exact arguments_raw|]. eapply direct_bind_some; [exact type_sorted|]. rw ?shape. apply hasdef_ret. }
  eexists. split.
  - eapply direct_bind_some; [exact contexts|]. rw ?arity ?instances_ok.
    eapply direct_bind_some; [exact arguments_raw|]. eapply direct_bind_some; [exact type_sorted|]. rw ?shape. apply hasdef_ret.
  - destruct arguments_sound as [[xs [inst erasedxs]]].
    rw subst_telescope_empty in inst.
    cbn [direct_named_constructor_spec]. apply sq. exists args, xs.
    assert (xs_erased : map trans xs = map view raw.(Ast.Env.cstr_indices)).
    { exact (eq_trans erasedxs (map_map _ _ _)). }
    split.
    2: { split.
      2: { apply (fst (template_constructor_recursive_instances_trans wfΣ hInj kn u params args wfargs)).
           now rw erasedargs. }
      unfold constructor_adaptation; cbn. repeat split; try reflexivity.
      - apply direct_constructor_context_adaptation.
      - apply direct_constructor_indices_adaptation.
      - apply eqb_eq in shape. rw -shape.
        exact (direct_cast_view_adaptation wfΣ translated valid_instance instances _). }
    repeat split; try assumption.
    + apply eqb_eq in arity. rw -erasedargs in arity.
      exact (eq_trans (eq_sym (direct_context_assumptions_trans args)) arity).
    + cbn. rw -erasedargs -xs_erased. symmetry. apply template_constructor_type_trans.
Qed.
Theorem direct_named_constructor_formation kn i u params indices md id raw data
    (declared : declared_inductive Σ (mkInd kn i) md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : id.(ind_indices)@[u] = indices)
    (sound : direct_named_constructor_spec kn i u params indices id.(ind_sort)@[u] raw (Some data)) :
  ∥ ∑ cd,
    (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) id.(ind_sort)@[u]) *
    (context_assumptions cd.(cstr_args) = cd.(cstr_arity)) *
    wf_local Σ (params ,,, cd.(cstr_args)) *
    ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
    typing Σ [] cd.(cstr_type)
      (tSort (it_sort_of_prod params (it_sort_of_prod cd.(cstr_args) id.(ind_sort)@[u]))) *
    (direct_named_constructor_erasure cd = data.(direct_constructor_checked)) *
    (map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts)) *
    (constructor_adaptation template_adaptation raw data.(direct_constructor_checked) *
     constructor_recursive_instances kn u cd.(cstr_args)) ∥.
Proof.
  destruct sound as [[args [xs [[[[[[[wfargs inst] arity] erasedargs] erasedxs] erasedtype] sorted] adapted]]]].
  destruct adapted as [adapted recursive_instances].
  pose proof (conclusion := constructor_conclusion_from_indices wfΣ
    declared consistent parameters arity_indices wfargs inst).
  pose proof (typed := cstr_canonical_typing wfΣ wfargs conclusion).
  apply sq. exists (cstr_decl kn i u params id.(ind_sort)@[u] raw args xs).
  cbn [cstr_decl]. split; [|exact (adapted, recursive_instances)].
  repeat split; try assumption; try reflexivity.
  change ({| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
    Ast.Env.cstr_indices := map trans xs;
    Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs id.(ind_sort)@[u]);
    Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |} = direct_constructor_checked data).
  destruct adapted as [name [context [values [ty count]]]].
  rw erasedargs erasedxs erasedtype name count.
  now destruct (direct_constructor_checked data).
Qed.

End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance constructor_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance constructor_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Lemma direct_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args)
    (recursive_instances : constructor_recursive_instances kn u args) :
  exists ss, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  destruct (direct_context_complete settings params args wfargs) as [args_view [ss contexts]].
  assert (ready : All (direct_ready settings (params ,,, args)) xs).
  { clear -gcc settings inst.
    induction inst as [|na sort A a ts Δ ha tail ih|na sort b A ts Δ tail ih].
    - constructor.
    - constructor; [exact (template_direct_infer_terms_complete settings ha)|exact ih].
    - exact ih. }
  pose proof (indices_view := direct_ready_views settings ready).
  pose proof (type_view := direct_cast_view_typed_erasure settings typed).
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := settings.(direct_complete_environment)) wfindices wfargs). }
  pose proof (arguments := direct_arguments_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ [] _ _ wfcheck ltac:(now rw subst_telescope_empty)
    (direct_ready_arguments settings ready)).
  destruct (direct_sort_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typed (template_direct_infer_terms_complete settings typed).2)
    as [sort [sorted rest]].
  exists ss. unfold direct_named_constructor.
  eapply direct_bind_some; [now rw rawargs|].
  rw rawargs args_view rawarity.
  change (template_assumptions (trans_local args)) with (direct_context_assumptions (trans_local args)).
  rw direct_context_assumptions_trans eqb_refl
    (snd (template_constructor_recursive_instances_trans
       (direct_complete_environment settings) (direct_complete_injectivity settings)
       kn u params args wfargs) recursive_instances).

  eapply direct_bind_some.
  - rw trans_local_length direct_lift_context_trans -map_rev -map_app rawindices.
    exact arguments.
  - eapply direct_bind_some; [now rw rawtype|].
    rw rawtype type_view rawindices indices_view (template_constructor_type_trans _ _ _ _ _ _ s) eqb_refl.
    replace {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
      Ast.Env.cstr_indices := map trans xs; Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs s);
      Ast.Env.cstr_arity := context_assumptions args |} with raw.
    + apply hasdef_ret.
    + rw -rawargs -rawindices -rawtype -rawarity. now destruct raw.
Qed.
End Completeness.
