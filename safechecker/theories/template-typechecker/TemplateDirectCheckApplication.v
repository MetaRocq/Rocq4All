From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateAnnotationSearch TemplateDirectCheck TemplateDirectConversionModel TemplateConversionTwoContexts TemplateConversionAgreements TemplateBidirectional TemplateStaged.
From Partial Require Util Partial.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.

(** * TemplateDirectCheckArguments *)
(** * Checking arguments against a declared telescope

    Structural recursion is on the original telescope. A substitution holds
    already checked arguments and local definitions, so no search bound or
    reconstructed annotated term is needed. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateAnnotationSearch TemplateDirectCheck TemplateDirectConversionModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition direct_argument := (Ast.term * (Ast.term -> partial (option unit))).
Fixpoint direct_arguments declarations universes
    `{backend : template_split_driver declarations universes} (Γ : Ast.Env.context) (Δ : Ast.Env.context)
    (subs : list Ast.term) (inputs : list direct_argument) : partial (option unit) :=
  match Δ with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | d :: rest =>
    match d.(TemplateBasicAst.decl_body) with
    | Some b => direct_arguments declarations universes Γ rest (TemplateSyntaxSharing.shared_subst0 subs b :: subs) inputs
    | None => match inputs with
      | [] => p_ret None
      | (a, check) :: args =>
        direct_bind (check (TemplateSyntaxSharing.shared_subst0 subs d.(TemplateBasicAst.decl_type))) (fun _ =>
            direct_arguments declarations universes Γ rest (a :: subs) args)
      end
    end
  end.

(** Raw arguments follow the assumptions of the telescope. A local
    definition substitutes its value without consuming an argument. *)
Inductive direct_argument_trace (checked : Ast.term -> term -> term -> Type) :
    list Ast.term -> list term -> context -> Type :=
| direct_trace_nil : direct_argument_trace checked [] [] []
| direct_trace_ass na s A r rs a args Δ :
    checked r a A ->
    direct_argument_trace checked rs args (subst_telescope [a] 0 Δ) ->
    direct_argument_trace checked (r :: rs) (a :: args) (vass na s A :: Δ)
| direct_trace_def na s A b rs args Δ :
    direct_argument_trace checked rs args (subst_telescope [b] 0 Δ) ->
    direct_argument_trace checked rs args (vdef na s b A :: Δ).

Scheme All for direct_argument_trace.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_arguments_with_trace_correct Γ Δ subs raw inputs
    (checked : Ast.term -> term -> term -> Type)
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (correct : All2 (fun r i => direct_check_with_trace_contract (Σ := Σ) Γ (checked r) i.1 i.2)
      raw inputs) :
  exists result, direct_arguments declarations universes (trans_local Γ)
    (trans_local Δ) (map trans subs) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ args, (ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) *
        (map trans args = map fst inputs)) *
        direct_argument_trace checked raw args (subst_telescope subs 0 Δ) ∥
    end.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, raw, inputs, wfΔ, correct |- *.
  - destruct inputs; eexists; split; try apply hasdef_ret; [|exact I].
    depelim correct. apply sq. exists []. split; [split; [constructor|reflexivity]|constructor].
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    destruct (ih (subst0 subs b :: subs) raw inputs wfRest correct) as [result [computed sound]].
    exists result. split.
    + cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst. exact computed.
    + destruct result; [|exact I]. destruct sound as [[args [[typed erased] trace]]].
      apply sq. exists args. split; [split; [|exact erased]|];
        rw subst_telescope_cons; constructor; now rw -subst_app_telescope.
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    destruct correct as [| r [a infer] rs inputs arg_correct correct].
    + exists None. split; [apply hasdef_ret|exact I].
    + pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
      destruct (arg_correct _ _ sorted) as [[done|] [computed sound]].
      * destruct sound as [[arg [[typed erased] trace]]].
        pose proof (wfRest := telescope_argument_context wfΣ wfΔ typed).
        change (wf_local Σ (Γ ,,, List.rev
          (subst_telescope [arg] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
        rw -subst_app_telescope in wfRest.
        destruct (ih (arg :: subs) rs inputs wfRest correct) as [result [executed spec]].
        exists result. split.
        -- cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst.
           eapply direct_bind_some; [exact computed|]. cbn [map] in executed.
           now rw erased in executed.
        -- destruct result; [|exact I]. destruct spec as [[args [[typedArgs erasedArgs] args_trace]]].
           apply sq. exists (arg :: args). split; [split|].
           ++ rw subst_telescope_cons. constructor; [exact typed|]. now rw -subst_app_telescope.
           ++ cbn [map]. now rw erased erasedArgs.
           ++ rw subst_telescope_cons. constructor; [exact trace|]. now rw -subst_app_telescope.
      * exists None. split; [|exact I].
        cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst.
        now apply direct_bind_none.
Qed.
Local Lemma direct_trivial_argument_traces Γ inputs :
  All (fun i => direct_check_contract (Σ := Σ) Γ i.1 i.2) inputs ->
  All2 (fun _ i => direct_check_with_trace_contract (Σ := Σ) Γ (fun _ _ => unit) i.1 i.2)
    (map fst inputs) inputs.
Proof. induction 1; cbn; constructor; [now apply direct_check_trivial_trace|assumption]. Qed.

Lemma direct_arguments_correct Γ Δ subs inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (correct : All (fun i => direct_check_contract (Σ := Σ) Γ i.1 i.2) inputs) :
  exists result, direct_arguments declarations universes (trans_local Γ)
    (trans_local Δ) (map trans subs) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ args, ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) *
        (map trans args = map fst inputs) ∥
    end.
Proof.
  destruct (direct_arguments_with_trace_correct Γ Δ subs _ inputs _ wfΔ
    (direct_trivial_argument_traces Γ inputs correct)) as [[done|] [computed sound]];
    eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[args [evidence _]]]. apply sq. now exists args.
Qed.
End Correctness.

(** * TemplateDirectCheckSpines *)
Set Default Goal Selector "1".
(** * Saturated global applications

    Check arguments directly against the declaration telescope. Fully applied
    inductives and constructors remain nodes in the checked view, preserving
    the syntactic shape required by the recursive-block rules. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICConversionBoundary.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateDirectCheck TemplateDirectConversionModel TemplateConversionTwoContexts TemplateStaged.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_signature_telescope inst md id :=
  List.rev (direct_signature_context inst md id).
Lemma direct_signature_telescope_trans inst md id :
  direct_signature_telescope inst (trans_mutual_signature md) (trans_inductive_signature id) =
    trans_local (List.rev (ind_telescope md id inst)).
Proof.
  unfold direct_signature_telescope. rw direct_signature_context_trans.
  unfold trans_local. now rw map_rev.
Qed.

Definition direct_saturated declarations
    `{signatures : direct_signature_backend declarations} head count : bool :=
  match head with
  | Ast.tInd ind inst =>
    match @direct_signature_lookup declarations signatures ind with
    | Some (md,id) => Nat.eqb count #|template_context_arguments
        (List.rev (direct_signature_telescope inst md id)) 0|
    | None => false
    end
  | Ast.tConstruct ind k inst =>
    match template_constructor declarations ind k with
    | Some (md,cd) => Nat.eqb count #|template_context_arguments
        (List.rev (template_constructor_telescope ind inst md cd)) 0|
    | None => false
    end
  | _ => false
  end.

Definition direct_global_application declarations universes
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} valid_instance Γ head
    (inputs : list direct_argument) : partial (option Ast.term) :=
  match head with
  | Ast.tInd ind inst =>
    match @direct_signature_lookup declarations signatures ind with
    | Some (md,id) =>
      if valid_instance md.(signature_universes) inst then
        direct_bind (direct_arguments declarations universes Γ
          (direct_signature_telescope inst md id) [] inputs) (fun _ =>
            p_ret (Some (Ast.tSort (subst_instance_sort inst id.(signature_sort)))))
      else p_ret None
    | None => p_ret None
    end
  | Ast.tConstruct ind k inst =>
    match template_constructor declarations ind k with
    | Some (md,cd) =>
      if valid_instance md.(Ast.Env.ind_universes) inst then
        let Δ := template_constructor_telescope ind inst md cd in
        direct_bind (direct_arguments declarations universes Γ Δ [] inputs) (fun _ =>
          p_ret (Some (direct_constructor_result ind inst md cd (List.rev Δ) (map fst inputs))))
      else p_ret None
    | None => p_ret None
    end
  | _ => p_ret None
  end.

(** Already saturated nullary nodes must not acquire telescope let-bindings. *)
Definition direct_global_checked_view declarations
    `{signatures : direct_signature_backend declarations} valid_instance raw :=
  if direct_saturated declarations raw 0 then raw
  else direct_global_view declarations valid_instance raw.
Definition direct_global_infer declarations universes
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} valid_instance Γ raw :=
  if direct_saturated declarations raw 0 then
    direct_global_application declarations universes valid_instance Γ raw []
  else p_ret (option_map snd (direct_global_head declarations valid_instance raw)).

Lemma direct_context_arguments_empty Δ k :
  #|template_context_arguments Δ k| = 0 ->
  All (fun d => d.(TemplateBasicAst.decl_body) <> None) Δ.
Proof.
  induction Δ as [|d Δ ih] in k |- *; cbn [template_context_arguments]; [constructor|].
  destruct d.(TemplateBasicAst.decl_body) eqn:body.
  - intro empty. constructor; [congruence|now apply (ih (S k))].
  - rw length_app. cbn [length]. lia.
Qed.

Lemma direct_arguments_definitions declarations universes
    `{backend : template_split_driver declarations universes} Γ Δ subs
    (definitions : All (fun d => d.(TemplateBasicAst.decl_body) <> None) Δ) :
  direct_arguments declarations universes Γ Δ subs [] ↦ Some tt.
Proof.
  induction definitions as [|d Δ body definitions ih] in subs |- *; [apply hasdef_ret|].
  cbn [direct_arguments]. destruct d.(TemplateBasicAst.decl_body); [apply ih|contradiction].
Qed.

Lemma direct_global_infer_accepts declarations universes
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} valid_instance Γ raw result
    (accepted : direct_global_head declarations valid_instance raw = Some result) :
  exists A, direct_global_infer declarations universes valid_instance Γ raw ↦ Some A.
Proof.
  unfold direct_global_infer. destruct (direct_saturated declarations raw 0) eqn:saturated.
  2: { destruct result as [view A]. exists A. rw accepted. apply hasdef_ret. }
  destruct raw; cbn [direct_global_head direct_saturated] in accepted, saturated;
    try discriminate.
  all: repeat match type of accepted with
    | context [match ?lookup with Some _ => _ | None => _ end] =>
      destruct lookup as [found|] eqn:lookup_result; [destruct found|discriminate]
    end.
  all: destruct (valid_instance _ _) eqn:valid; [|discriminate].
  all: apply Nat.eqb_eq in saturated; symmetry in saturated;
    pose proof (definitions := All_rev_inv _ _ (direct_context_arguments_empty _ _ saturated));
    eexists; cbn [direct_global_application]; rw lookup_result valid;
    eapply direct_bind_some; [now apply direct_arguments_definitions|apply hasdef_ret].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).
Local Abbreviation universes := (template_universes Σ).

Inductive direct_global_application_trace
    (checked : Ast.term -> term -> term -> Type) :
    Ast.term -> list Ast.term -> term -> term -> Type :=
| direct_global_trace_ind ind u md id raw args :
    declared_inductive Σ ind md id ->
    direct_argument_trace checked raw args (List.rev (ind_telescope md id u)) ->
    direct_global_application_trace checked (Ast.tInd ind u) raw
      (tInd ind u args) (tSort (subst_instance_sort u id.(ind_sort)))
| direct_global_trace_cstr ind k u md id cd raw args :
    declared_constructor Σ (ind, k) md id cd ->
    direct_argument_trace checked raw args (List.rev (cstr_telescope ind md cd u)) ->
    direct_global_application_trace checked (Ast.tConstruct ind k u) raw
      (tConstruct ind k u args) (cstr_node_type ind md cd u args).

Scheme All for direct_global_application_trace.

Theorem direct_global_application_with_trace_correct Γ head raw inputs
    (checked : Ast.term -> term -> term -> Type)
    (wfΓ : wf_local Σ Γ)
    (correct : All2 (fun r i => direct_check_with_trace_contract (Σ := Σ) Γ (checked r) i.1 i.2)
      raw inputs) :
  exists result, direct_global_application declarations universes valid_instance
    (trans_local Γ) head inputs ↦ result /\
    match result with
    | None => True
    | Some A => ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) *
        (trans t = Ast.mkApps head (map fst inputs)) * (trans T = A)) *
        direct_global_application_trace checked head raw t T ∥
    end.
Proof.
  destruct head; cbn [direct_global_application];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - destruct (@direct_signature_lookup declarations signatures ind) as [[rmd rid]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (valid_instance rmd.(signature_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    apply valid_instance_spec in valid.
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_arguments_with_trace_correct wfΣ _ _ [] raw inputs checked wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [[typed erased] trace]]]. rw subst_telescope_empty in typed, trace.
      exists (Some (Ast.tSort (subst_instance_sort u id.(ind_sort)))). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw direct_signature_telescope_trans. exact computed.
      * apply sq. exists (tInd ind u args), (tSort (subst_instance_sort u id.(ind_sort))).
        split; [split; [split|]|].
        -- eapply type_Ind; first [eassumption|eauto].
        -- cbn [trans]. now rw erased.
        -- reflexivity.
        -- now econstructor.
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw direct_signature_telescope_trans. exact computed.
  - destruct (template_constructor declarations ind idx) as [[rmd rcd]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md [id [cd [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid.
    apply valid_instance_spec in valid. subst rcd.
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared valid).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (cstr_telescope ind md cd u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_arguments_with_trace_correct wfΣ _ _ [] raw inputs checked wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [[typed erased] trace]]]. rw subst_telescope_empty in typed, trace.
      eexists (Some _). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
      * apply sq. exists (tConstruct ind idx u args), (cstr_node_type ind md cd u args).
        split; [split; [split|]|].
        -- eapply type_Construct; first [eassumption|eauto].
        -- cbn [trans]. now rw erased.
        -- rw (template_constructor_telescope_trans ind md cd rmd u block valid).
           rw direct_telescope_trans -erased.
           symmetry. exact (direct_constructor_result_trans ind u md rmd cd args block valid).
        -- now econstructor.
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
Qed.

Theorem direct_global_application_correct Γ head inputs
    (wfΓ : wf_local Σ Γ)
    (correct : All (fun i => direct_check_contract (Σ := Σ) Γ i.1 i.2) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.mkApps head (map fst inputs))
    (direct_global_application declarations universes valid_instance (trans_local Γ) head inputs).
Proof.
  destruct (direct_global_application_with_trace_correct Γ head _ inputs _ wfΓ
    (direct_trivial_argument_traces Γ inputs correct)) as [[A|] [computed sound]];
    eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [evidence _]]]]. apply sq. now exists t, T.
Qed.

Lemma direct_global_checked_view_adaptation raw :
  template_adaptation raw (direct_global_checked_view declarations valid_instance raw).
Proof.
  unfold direct_global_checked_view. destruct (direct_saturated declarations raw 0).
  - apply adapt_refl.
  - exact (direct_global_view_adaptation wfΣ translated valid_instance valid_instance_spec raw).
Qed.

Lemma direct_global_infer_with_trace_correct Γ raw (wfΓ : wf_local Σ Γ) :
  direct_inference_with_trace_correct (Σ := Σ) Γ (direct_global_checked_view declarations valid_instance raw)
    (fun t T => direct_global_eta_trace (Σ := Σ) raw t T +
      direct_global_application_trace (fun _ _ _ => unit) raw [] t T)
    (direct_global_infer declarations universes valid_instance (trans_local Γ) raw).
Proof.
  unfold direct_global_checked_view, direct_global_infer.
  destruct (direct_saturated declarations raw 0) eqn:saturated.
  - destruct (direct_global_application_with_trace_correct Γ raw [] [] (fun _ _ _ => unit) wfΓ All2_nil)
      as [[A|] [computed sound]];
      eexists; split; [exact computed| |exact computed|exact I].
    destruct sound as [[t [T [evidence trace]]]]. apply sq. exists t, T.
    split; [exact evidence|now right].
  - destruct (direct_global_head_with_trace_correct wfΣ translated valid_instance valid_instance_spec Γ raw wfΓ)
      as [[A|] [computed sound]];
      eexists; split; [exact computed| |exact computed|exact I].
    destruct sound as [[t [T [evidence trace]]]]. apply sq. exists t, T.
    split; [exact evidence|now left].
Qed.

Lemma direct_global_infer_correct Γ raw (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (direct_global_checked_view declarations valid_instance raw)
    (direct_global_infer declarations universes valid_instance (trans_local Γ) raw).
Proof.
  destruct (direct_global_infer_with_trace_correct Γ raw wfΓ) as [[A|] [computed sound]];
    eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [evidence _]]]]. apply sq. now exists t, T.
Qed.
End Correctness.
