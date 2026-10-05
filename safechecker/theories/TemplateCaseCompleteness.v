(* Distributed under the terms of the MIT license. *)
(** * Completeness of case annotation recovery components *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Names come from Template; bodies, types and sorts come from the declaration.
    A valid reference cache is recovered exactly by this operation. *)
Lemma restore_context_names (Δ : context) : map2 set_binder_name (map decl_name Δ) Δ = Δ.
Proof. induction Δ as [|[na body A s] Δ ih]; cbn; [reflexivity|now rw ih]. Qed.

Lemma recover_context_cache {Δ declaration raw_names}
    (names : raw_names = map decl_name Δ) (cache : eq_context_upto_names Δ declaration) :
  map2 set_binder_name raw_names declaration = Δ.
Proof.
  rw names -(eq_context_upto_names_map2_set_binder_name_eq (map decl_name Δ) Δ declaration cache).
  apply restore_context_names.
Qed.

Section Parameters.
Context {cf : checker_flags} {Σ : global_env_ext}
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

(** Parameter inference retains subjects and readback. The comparison may be
    non-reflexive, for example after cast removal or eta expansion. *)
Lemma recover_terms_complete {Γ raws args} (hwΓ : wf_local Σ Γ)
    (ready : All2 (argument_inference_agreement infer Γ) raws args) :
  {result & (recover_terms infer Γ hwΓ raws = Some result) *
    All2 (fun a a' => {A & cumulSpec0 typing Σ Γ Conv a a' A}) args result.π1}.
Proof.
  induction ready as [|raw arg raws args head tail ih].
  - eexists. split; [reflexivity|constructor].
  - destruct (head hwΓ) as [[a [A [ha readback]]] [found [T compared]]].
    destruct ih as [[out readout] [success comparisons]].
    cbn [recover_terms]. rw found success.
    eexists. split; [reflexivity|]. constructor; [now exists T|exact comparisons].
Qed.
End Parameters.

Section KnownArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

(** An argument's original inferred type may differ from the target domain.
    Complete conversion checking transports the retained certificate. *)
Lemma check_argument_certificates_complete Γ (hwΓ : wf_local Σ Γ) Δ args
    (typed : ctx_inst (typing Σ) Γ args Δ) fuel (enough : #|Δ| <= fuel)
    (hwΔ : wf_local Σ (Γ ,,, List.rev Δ))
    (certificates : All (metadata_result (Σ := Σ) Γ) args) :
  {result & check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget
    head_fuel fuel Γ hwΓ Δ hwΔ args certificates = Some result}.
Proof.
  induction typed as [|na sd A a args Δ ha tail ih|na sd b A args Δ tail ih]
    in fuel, enough, hwΔ, certificates |- *.
  - destruct fuel; eexists; reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. depelim certificates.
    cbn [check_argument_certificates split_argument_certificates vass vdef].
    pose (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    match goal with inferred : metadata_result _ _ |- _ =>
      destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
        head_fuel hA inferred ha) as [argument success]
    end.
    rw success. destruct (ih fuel ltac:(cbn in enough; rw subst_telescope_length; lia)
      (telescope_argument_context wfΣ hwΔ argument) certificates) as [result accepted].
    rw accepted. eexists. reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [check_argument_certificates vass vdef].
    destruct (ih fuel ltac:(cbn in enough; rw subst_telescope_length; lia)
      (telescope_definition_context wfΣ hwΔ) certificates) as [result accepted].
    rw accepted. eexists. reflexivity.
Qed.
End KnownArguments.

Section Scrutinee.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (normalize : normalization_function (Σ := Σ)).

(** Conversion fixes the inductive head of a reconstructed scrutinee. Its
    instance and dependent arguments need only agree by conversion. *)
Lemma reconstructed_inductive_head fuel {Γ raw c ind u args}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : cumulSpec0 typing Σ Γ Conv c inferred.π1 (tInd ind u args)) :
  let head := certified_type_head wfΣ normalize fuel inferred.π2.π2.1 in
  ∑ u' args' md id,
    (head.π1 = tInd ind u' args') × declared_inductive Σ ind md id ×
    consistent_instance_ext Σ md.(ind_universes) u ×
    consistent_instance_ext Σ md.(ind_universes) u' ×
    cmp_universe_instance (compare_universe Σ Conv) u u' ×
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ args args' (List.rev (ind_telescope md id u)).
Proof.
  pose proof (assigned := (cumul_typing wfΣ Γ Conv _ _ _ subjects).2).
  pose proof (normal := certified_type_head_whnf wfΣ normalize fuel inferred.π2.π2.1).
  destruct (certified_type_head wfΣ normalize fuel inferred.π2.π2.1) as [X red].
  cbn in normal |- *.
  exact (deep_ind_agreement_left (inferred_type_head_agreement wfΣ hInj
    inferred.π2.π2.1 assigned red normal (PCUICDeepNormal.dn_whnf_ind Σ Γ ind u args))).
Qed.
End Scrutinee.

Record case_branch_input := {
  input_constructor : constructor_body;
  input_raw_branch : Ast.branch Ast.term;
  input_reference_branch : branch term
}.

Section Branches.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw))
  (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t)).

Definition context_recovery_available Γ Δ : Type :=
  forall hwΓ, {hwΔ & validate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    validate Γ hwΓ Δ = Some hwΔ}.

Definition branch_inference_ready Γ ci md id p ptm i (input : case_branch_input) : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci md id p br ptm i cd in
  (raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) *
  context_recovery_available Γ cbty.1 *
  (forall hwΔ, {inferred & (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some inferred) *
    cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) inferred.π1 cbty.2}).

Definition branch_reconstruction_agreement Γ ci md id p ptm i input (out : branch term) : Type :=
  let cd := input.(input_constructor) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci md id p br ptm i cd in
  (out.(bcontext) = br.(bcontext)) *
  cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) out.(bbody) cbty.2.

(** Branch recovery uses the declared telescope with the reference names.
    Only the body is reconstructed, and its conversion is read at the
    dependent branch type supplied by the existing PCUIC case rule. *)
Lemma recover_branches_complete Γ ci md id p ptm inputs i
    (ready : Alli (branch_inference_ready Γ ci md id p ptm) i inputs)
    (hwΓ : wf_local Σ Γ) :
  {result & (recover_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer validate Γ hwΓ ci md p (map input_constructor inputs) (map input_raw_branch inputs) = Some result) *
    All2i (branch_reconstruction_agreement Γ ci md id p ptm) i inputs result.π1}.
Proof.
  induction inputs as [|[cd raw br] inputs ih] in i, ready |- *.
  - eexists. split; [reflexivity|constructor].
  - depelim ready. match goal with h : branch_inference_ready _ _ _ _ _ _ _ _ |- _ =>
      destruct h as [[[names cache] contexts] bodies]
    end.
    pose proof (restored := recover_context_cache names cache).
    cbn [recover_branches List.map input_constructor input_raw_branch].
    revert restored. cbn [input_reference_branch input_raw_branch input_constructor] in *.
    intro restored.
    destruct (Classes.eq_dec raw.(Ast.bcontext)
      (map decl_name (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci md cd))))
      as [checked|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    cbn [branch_inference_ready] in bodies.
    rw case_branch_type_fst in bodies.
    match goal with |- context [validate_context _ _ _ _ _ _ _ _ _ _ ?Δ] =>
      assert (same_context : Δ = case_branch_context ci md p (map decl_name br.(bcontext)) cd)
        by now rw restored
    end.
    pose proof (available' := contexts hwΓ).
    rw case_branch_type_fst in available'.
    rw -same_context in available'.
    destruct available' as [hwΔ accepted]. rw accepted.
    rw -same_context in bodies.
    destruct (bodies hwΔ) as [[body [A [ht readback]]] [found compared]]. rw found.
    destruct (ih (S i) ready) as [[brs readbrs] [success comparisons]]. rw success.
    eexists. split; [reflexivity|]. constructor; [|exact comparisons].
    split; [exact restored|].
    cbn [branch_reconstruction_agreement input_constructor input_reference_branch].
    rw case_branch_type_fst. cbn in compared. now rw same_context in compared.
Qed.

Definition typed_branch_inference_ready Γ (ci : case_info) md id p ptm i input : Type :=
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i input.(input_constructor) in
  ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md input.(input_constructor))) *
  (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) *
    validation_available validate (Γ ,,, cbty.1) cbty.2) *
  (forall hwΔ, {inferred & (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some inferred) *
    cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) inferred.π1 cbty.2}).

(** Expected branch types are checked before the body is inferred. The
    returned certificate types the recovered body at that expected type. *)
Lemma recover_typed_branches_complete Γ ci md id p ptm inputs i
    (ready : Alli (typed_branch_inference_ready Γ ci md id p ptm) i inputs)
    (context_certificates : All (constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p)
      (map input_constructor inputs))
    (hwΓ : wf_local Σ Γ) :
  {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer validate Γ hwΓ ci md id p ptm i (map input_constructor inputs)
      (map input_raw_branch inputs) context_certificates = Some result) *
    All2i (branch_reconstruction_agreement Γ ci.(ci_ind) md id p ptm) i inputs result.π1}.
Proof.
  induction inputs as [|[cd raw br] inputs ih] in i, ready, context_certificates |- *.
  - eexists. split; [reflexivity|constructor].
  - depelim ready. match goal with h : typed_branch_inference_ready _ _ _ _ _ _ _ _ |- _ =>
      destruct h as [[[names cache] [hT type_ready]] bodies]
    end.
    pose proof (restored := recover_context_cache names cache).
    cbn [recover_typed_branches List.map input_constructor input_raw_branch].
    destruct (split_case_certificates cd (map input_constructor inputs) context_certificates)
      as [context_rule rest_rules].
    revert restored. cbn [input_reference_branch input_raw_branch input_constructor] in *.
    intro restored.
    destruct (Classes.eq_dec raw.(Ast.bcontext)
      (map decl_name (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd))))
      as [checked|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    destruct (context_names_dec
      (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd))
      (cstr_branch_context ci.(ci_ind) md cd)) as [cached|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    revert checked cached. rw restored. intros checked cached.
    pose (hwΔ := context_rule {| bcontext := br.(bcontext); bbody := tRel 0 |} cached).
    destruct (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel validate
      hwΔ hT (type_ready hwΔ)) as [sorted sorting].
    change (sort_metadata_at wfΣ hInj normalize head_fuel validate
      (Γ ,,, (case_branch_type ci.(ci_ind) md id p
        {| bcontext := br.(bcontext); bbody := tRel 0 |} ptm i cd).1)
      hwΔ (case_branch_type ci.(ci_ind) md id p
        {| bcontext := br.(bcontext); bbody := tRel 0 |} ptm i cd).2 p.(psort) = Some sorted) in sorting.
    unfold hwΔ in sorting. rw sorting.
    destruct (bodies hwΔ) as [[body [A [ht readback]]] [found compared]].
    change (infer (Γ ,,, (case_branch_type ci.(ci_ind) md id p
      {| bcontext := br.(bcontext); bbody := tRel 0 |} ptm i cd).1) hwΔ raw.(Ast.bbody) =
      Some (existT _ body (existT _ A (ht, readback)))) in found.
    unfold hwΔ in found. rw found.
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel sorted (existT _ A ht) (cumul_typing wfΣ _ Conv _ _ _ compared).2)
      as [hb checkedbody]. rw checkedbody.
    destruct (ih (S i) ready rest_rules) as [[brs [readbrs typedbrs]] [success comparisons]]. rw success.
    eexists. split; [reflexivity|]. constructor; [|exact comparisons].
    split; [reflexivity|exact compared].
Qed.
End Branches.

Lemma eventually_alli {X} (P : nat -> X -> nat -> Type) i xs :
  Alli (fun i x => eventually (P i x)) i xs ->
  eventually (fun fuel => Alli (fun i x => P i x fuel) i xs).
Proof.
  induction 1 as [i|i x xs head tail ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair (P i x)
      (fun fuel => Alli (fun i x => P i x fuel) (S i) xs) head ih)
      as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [first rest].
    now constructor.
Qed.

Section EventualBranches.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (infer : nat -> forall Γ, wf_local Σ Γ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hApp := settings.(validation_application).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation conversion_budget := settings.(validation_conversion_budget).
Local Abbreviation head_fuel := settings.(validation_head_fuel).

Definition eventual_branch_input Γ (ci : case_info) md id p ptm i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) *
  eventually (fun fuel => forall hwΔ,
    {result & (infer fuel (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some result) *
      cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) result.π1 cbty.2}).

Lemma eventual_branch_input_ready Γ ci md id p ptm i input
    (source : eventual_branch_input Γ ci md id p ptm i input) :
  eventually (fun fuel => typed_branch_inference_ready (infer fuel) (configured_validation settings fuel)
    Γ ci md id p ptm i input).
Proof.
  destruct source as [[[names cache] hT] bodies].
  destruct (validate_annotations_complete settings hT) as [type_bound types].
  destruct bodies as [body_bound bodies].
  exists (Nat.max type_bound body_bound). intros fuel enough.
  split.
  - split; [exact (names, cache)|]. split; [exact hT|]. apply types. lia.
  - apply bodies. lia.
Qed.

(** For a fixed predicate, declaration typing and recursive body completeness
    provide all validation bounds; no validation-success hypothesis is needed. *)
Theorem recover_typed_branches_eventual Γ ci md id p ptm inputs i
    (source : Alli (eventual_branch_input Γ ci md id p ptm) i inputs) :
  eventually (fun fuel => forall context_certificates hwΓ,
    {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (infer fuel) (configured_validation settings fuel) Γ hwΓ ci md id p ptm i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p ptm)
        i inputs result.π1}).
Proof.
  assert (ready : Alli (fun i input => eventually (fun fuel =>
    typed_branch_inference_ready (infer fuel) (configured_validation settings fuel)
      Γ ci md id p ptm i input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input complete.
    exact (eventual_branch_input_ready _ _ _ _ _ _ _ _ complete). }
  destruct (eventually_alli _ _ _ ready) as [bound complete].
  exists bound. intros fuel enough context_certificates hwΓ.
  exact (recover_typed_branches_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (infer fuel) (configured_validation settings fuel) Γ ci md id p ptm inputs i
    (complete fuel enough) context_certificates hwΓ).
Qed.
End EventualBranches.

Section BranchConversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The recovery comparison is precisely the body comparison required by
    PCUIC case congruence, read in the instantiated cached branch context. *)
Lemma recovered_branch_comparisons Γ ci md id p ptm inputs i outputs
    (caches : Alli (fun _ input => eq_context_upto_names
      input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci md input.(input_constructor))) i inputs)
    (compared : All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci md id p ptm)
      i inputs outputs) :
  ∑ types, cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
    Γ p (map input_reference_branch inputs) outputs types.
Proof.
  induction compared as [i|i input out inputs outputs [same bodies] rest ih].
  - exists []. constructor.
  - depelim caches. cbn beta in *. destruct (ih caches) as [types tail].
    exists ((case_branch_type ci md id p input.(input_reference_branch) ptm i
      input.(input_constructor)).2 :: types).
    constructor; [|exact tail]. split.
    + rw same. reflexivity.
    + rw case_branch_type_fst in bodies.
      rw (case_branch_context_eq a) in bodies.
      exact bodies.
Qed.
End BranchConversion.

Section CaseBranchConversion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** With the predicate and scrutinee fixed, recovering convertible branch
    bodies preserves conversion of the entire case expression. *)
Theorem recovered_case_branches_conversion Γ ci p c inputs outputs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (left : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) (map input_reference_branch inputs))
    (right : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) outputs)
    (caches : Alli (fun _ input => eq_context_upto_names input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci.(ci_ind) md input.(input_constructor))) 0 inputs)
    (compared : All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) 0 inputs outputs) :
  cumulSpec0 typing Σ Γ Conv
    (tCase ci p c (map input_reference_branch inputs)) (tCase ci p c outputs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
Proof.
  destruct (recovered_branch_comparisons _ _ _ _ _ _ _ _ _ caches compared)
    as [types comparisons].
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared hret side hc).
  eapply cumul_Case with (typs := types) (mdecl := md) (idecl := id)
    (ps := p.(psort)) (ps' := p.(psort)) (indices := p.(pindices)) (indices' := p.(pindices));
    try eassumption.
  - apply compare_sort_refl.
  - exact (ComputationalSoundness.case_predicate_comparison_refl side hret).
  - now apply cumul_Refl.
  - exact (type_Case Σ Γ ci p c outputs p.(pindices) p.(psort) md id
      declared hret hc side right sorted).
Qed.
End CaseBranchConversion.

Section PredicateTransport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reconstructed_predicate_context_conversion {Γ ci md id p p' ps ps'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (left : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (right : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      p'.(pindices) (case_predicate_context ci.(ci_ind) md id p'))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  destruct left as [np pred cu hw cache elim rel typed fin eta indices sort].
  destruct right as [np' pred' cu' hw' cache' elim' rel' typed' fin' eta' indices' sort'].
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.

(** Branch-context transport needs only the constructor declaration and the
    checked parameter walks. Its well-formedness certificates are derived,
    rather than supplied by metadata validation. *)
Lemma reconstructed_branch_context_conversion {Γ ind k md id cd p p' br br'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams)
      (List.rev (subst_instance p'.(puinst) md.(ind_params))))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ind md cd)) :
  conv_ctx Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd)
    (Γ ,,, case_branch_context ind md p' (forget_types br'.(bcontext)) cd).
Proof.
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters').
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ (proj1 declared)
    instance instance' instances count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (hw := recovered_constructor_context_wf wfΣ (p := p) hwΓ declared instance parameters cache).
  pose proof (hw' := recovered_constructor_context_wf wfΣ (p := p') hwΓ declared instance' parameters' cache').
  rw (case_branch_context_eq cache) (case_branch_context_eq cache') in hw, hw' |- *.
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance' instances
    count count' sub sub' compared cache cache' hw hw').
Qed.

(** The result type is transported too: dependent motives may change their
    parameters, indices, scrutinee, return term and stored universe sort. *)
Theorem reconstructed_case_conversion (hInj : Property1 Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) Γ ci p p' c c' brs brs' md id ps ps' types
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hret' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort ps'))
    (side' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      p'.(pindices) (case_predicate_context ci.(ci_ind) md id p'))
    (branches' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs')
    (hc' : typing Σ Γ c' (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort ps))
    (scrutinees : cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (bodies : cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ p brs brs' types) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs')
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
Proof.
  pose proof (contexts := reconstructed_predicate_context_conversion declared side side' instances arguments).
  pose proof (hw := typing_wf_local hret).
  pose proof (hw' := typing_wf_local hret').
  pose proof (right_return_left := context_cumulativity_typing (wfΣ := wfΣ)
    (conv_ctx_cumul_ctx contexts) hw hret').
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm returns right_return_left).
  destruct (case_predicate_conv_subslet wfΣ (typing_wf_local hc) declared side side' hc hc'
    instances arguments scrutinees) as [sind [sind' [sub [sub' compared]]]].
  exact (case_comparison_step (wfΣ := wfΣ)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    declared hret side branches hc hret' side' branches' hc' sorts
    (case_cumul_predicate side side' arguments instances returns) scrutinees bodies
    sub sub' compared hret'
    (conv_ctx_cumul_ctx (conv_ctx_sym hw hw' contexts)) (conv_ctx_cumul_ctx contexts)
    returns ltac:(now symmetry)).
Qed.
End PredicateTransport.
