(* Distributed under the terms of the MIT license. *)
(** Certifying a Nested input is one-way. The raw decision need not
    survive substitution. The annotated guard used by typing does. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSize PCUICTyping PCUICCumulativitySpec
  PCUICContextInsertion PCUICFixObligation PCUICGuardSpecification PCUICPositivityDefault PCUICInstDef PCUICInstTyp.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateStaged
  TemplateConversionFoundations TemplateDirectCheckEliminations
  TemplateCheckCompleteness TemplateRecovery TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard
  PCUICNestedStructural PCUICNestedMatchesCorrect PCUICListMethodCorrect
  PCUICStructuralCallbacks TemplateDirectListGuard PCUICFixShapeNameless PCUICFixShapeSkeletonCheck
  PCUICGuardCorrectProofs PCUICFixShape
  TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardReadback TemplateRecursiveWellformed.
From MetaRocq.SetModel Require Import CertifiedCallbacks ReplayCases CandidateTyping.
From MetaRocq.SetModel Require Import ReplayWitness.
From MetaRocq.Template Require TemplateSyntaxSharing.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateRecursiveTyping
  TemplateConversion TemplateDirectConversionModel TemplateConversionEnvironmentModel
  TemplateConversionTwoContexts TemplateBidirectional.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

Module NestedCertificate.
Module C := CertifiedCallbacks.
Module Base := C.Base.

Definition nonrecursive (mf : mfixpoint) :=
  forall d, In d mf -> avoids_binders #|mf| 0 d.(dbody) = true.

Lemma nonrecursive_guard mf : nonrecursive mf -> Base.independent mf = true.
Proof.
  intro free. unfold Base.independent, Base.free. rewrite length_map, forallb_map.
  apply forallb_forall. intros d member.
  change (noccur_plain_idx 0 #|mf|
    (PCUICNamelessDef.nl (PCUICAnnotationSkeleton.annotation_skeleton d.(dbody))) = true).
  rewrite <- (lift_remove_binders _ _ _ (free d member)), skel_lift, nl_lift.
  exact (Base.lifted_free _ 0 #|mf| 0).
Qed.

(** The obligation checker can discharge part of the list. An unresolved
    obligation remains a typing premise. No callback registration is needed
    on independent blocks or the structural, list, match and method routes. *)
Definition remaining {cf : checker_flags} (Σ : global_env_ext) Γ mf :=
  ReplayCases.remaining Σ Γ mf (Base.obligations Σ.1 mf).

Definition check {cf : checker_flags} (Σ : global_env_ext) Γ mf :=
  wf_fixpoint Σ.1 mf && Base.accepts Σ.1 mf &&
  match remaining Σ Γ mf with [] => true | _ => false end.

Section Block.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := C.checker evidence.

Definition requirements (Σ : global_env_ext) Γ mf : Prop :=
  wf_fixpoint Σ mf /\
  if Base.accepts Σ.1 mf then
    ∥ All (on_obligation (typing Σ) Γ) (remaining Σ Γ mf) ∥
  else C.registered evidence Σ.1 mf.

Lemma checked (Σ : global_env_ext) Γ mf :
  check Σ Γ mf = true -> requirements Σ Γ mf.
Proof.
  unfold check, requirements. intros [[shape ok]%andb_true_iff rest]%andb_true_iff.
  split; [exact shape|]. rewrite ok.
  destruct (remaining Σ Γ mf); [constructor; constructor|discriminate].
Qed.

Definition certificate (Σ : global_env_ext) Γ mf : Prop :=
  requirements Σ Γ mf /\
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ∥ /\
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ∥ /\
  ∥ All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
      (domain_obligations Σ mf) ∥.

Lemma guarded (Σ : global_env_ext) Γ mf :
  requirements Σ Γ mf -> fix_guard Σ Γ mf.
Proof.
  intros [_ route]. change (C.accepts evidence Σ.1 mf).
  destruct (Base.accepts Σ.1 mf) eqn:test; [now left|now right].
Qed.

(** The erased test alone cannot hide a recursive reference in a type
    annotation. Every certified member must survive binder removal. *)
Theorem independent_annotations (Σ : global_env_ext) Γ mf :
  wf_local Σ Γ -> Base.independent mf = true ->
  certificate Σ Γ mf -> nonrecursive mf.
Proof.
  intros local free [[_ route] [_ [[defs] _]]].
  unfold Base.accepts in route. rewrite free in route.
  destruct route as [pending].
  pose proof (ReplayCases.complete Σ Γ mf _ local defs pending) as steps.
  unfold Base.obligations in steps. rewrite free in steps.
  intros d member. apply Base.entry_free.
  exact (Base.valid_steps Σ Γ mf steps d member).
Qed.

(** One certificate checks all members at their declared types. *)
Lemma members (Σ : global_env_ext) Γ mf :
  wf_local Σ Γ -> certificate Σ Γ mf ->
  ∥ forall n d, nth_error mf n = Some d -> Σ ⨾ Γ ⊢ tFix mf n : d.(dtype) ∥.
Proof.
  intros local [req [[sigs] [[defs] [doms]]]].
  pose proof (guarded Σ Γ mf req) as ok. destruct req as [shape route].
  assert (obs : ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ∥).
  { change (∥ All (on_obligation (typing Σ) Γ) (C.obligations Σ.1 mf) ∥).
    unfold C.obligations. destruct (Base.accepts Σ.1 mf).
    - destruct route as [pending]. constructor.
      exact (ReplayCases.complete Σ Γ mf _ local defs pending).
    - constructor; constructor. }
  destruct obs as [steps]. constructor. intros n d sel.
  exact (type_Fix Σ Γ mf n d local ok sel (All_def_type_c_of sigs)
    (All_def_body_c_of defs) shape steps doms).
Qed.

Lemma necessary (Σ : global_env_ext) Γ mf n A :
  Σ ⨾ Γ ⊢ tFix mf n : A -> certificate Σ Γ mf.
Proof.
  intro h. depind h; [|eauto..].
  split.
  - split; [assumption|].
    match goal with
    | gd : fix_guard _ _ _, steps : All _ (guard_obligations _ _) |- _ =>
      change (C.accepts evidence Σ.1 mfix) in gd; rename gd into accepted;
      change (All (on_obligation (typing Σ) Γ) (C.obligations Σ.1 mfix)) in steps;
      unfold C.obligations in steps;
      destruct (Base.accepts Σ.1 mfix) eqn:test
    end.
    + constructor. now apply ReplayCases.remaining_of_all.
    + destruct accepted as [old|new]; [congruence|assumption].
  - split; [constructor; now apply All_def_type_of_c|].
    split; [constructor; now apply All_def_body_of_c|constructor; assumption].
Qed.


(** Validate a single annotated block without requiring pre-typed
    candidates. The executable only uses the built-in routes. The
    resulting certificate transports under the full stable policy. *)
Definition validate (Σ : global_env_ext) Γ mf :=
  CandidateTyping.certificate Σ (fun _ => Base.accepts Σ.1) (size (tFix mf 0)) Γ mf.

Lemma validate_members (Σ : global_env_ext)
    (domains : forall Γ mf, wf_local Σ Γ -> Base.accepts Σ.1 mf = true ->
      All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
      All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
      All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
        (domain_obligations Σ mf)) Γ mf :
  wf_local Σ Γ -> validate Σ Γ mf = true ->
  forall i d, nth_error mf i = Some d -> Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  exact (CandidateTyping.certificate_sound Σ (fun _ => Base.accepts Σ.1)
    (fun _ _ h => or_introl h) domains (size (tFix mf 0)) Γ mf).
Qed.

Lemma validated_certificate (Σ : global_env_ext)
    (domains : forall Γ mf, wf_local Σ Γ -> Base.accepts Σ.1 mf = true ->
      All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
      All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
      All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
        (domain_obligations Σ mf)) Γ mf :
  wf_local Σ Γ -> mf <> [] -> validate Σ Γ mf = true -> certificate Σ Γ mf.
Proof.
  intros local ne ok. destruct mf as [|d rest]; [contradiction|].
  exact (necessary Σ Γ _ 0 _ (validate_members Σ domains Γ _ local ok 0 d eq_refl)).
Qed.

(** The typed representative can differ from the initial annotations,
    but its entire erasure, including all bodies, must be identical. *)
Definition covers (Σ : global_env_ext) Γ raw :=
  exists out, map template_erased_definition out = raw /\ certificate Σ Γ out.

Lemma representative_iff (Σ : global_env_ext) Γ initial :
  wf_local Σ Γ -> initial <> [] ->
  (direct_recursive_representative (Σ := Σ) Γ false initial <->
   covers Σ Γ (map template_erased_definition initial)).
Proof.
  intros local nonempty. split.
  - intros [[out [same ready]]]. exists out. split; [exact same|].
    destruct out as [|d rest].
    + destruct initial; [contradiction|discriminate].
    + exact (necessary Σ Γ _ 0 _ (ready 0 d eq_refl)).
  - intros [out [same cert]]. destruct (members Σ Γ out local cert) as [ready].
    constructor. exists out. now split.
Qed.

Definition run (Σ : global_env_ext) ds :=
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds.

Theorem witness_at (Σ : global_env_ext) ds Γ raw :
  covers Σ Γ raw -> direct_recursive_witness_at (Σ := Σ) (run Σ ds) Γ false raw.
Proof.
  intros [out [same cert]] initial erased local _ _ _.
  destruct (members Σ Γ out local cert) as [ready].
  constructor. exists out. split; [now rewrite same, erased|exact ready].
Qed.

(** A check on the erased input alone gives a necessary condition on
    *every* representative. On a typed block it is sufficient for the
    guard when any extra callback route has a registration. *)
Definition scan (Σ : global_env_ext) ds Γ :=
  @template_guard C.template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ).

Section Readback.
Import TemplateGuardReadback.
Local Existing Instance lean_template_guard.
Local Instance laws : GuardCheckerCorrect := C.correct evidence cf.
Context {pc : PositivityCriterion} {pst : PositivityStable}
    (kernel : direct_kernel_assumptions).

(** A typed substitution transports the certificate for the entire block.
    No assumption about rescanning the substituted syntax is needed.
    Typing the first member already checks all bodies and obligations. *)
Theorem certificate_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ σ mf :
  wf_local Σ Γ -> wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  mf <> [] -> certificate Σ Γ mf -> certificate Σ Δ (inst_mfix mf σ).
Proof.
  intros src dst sub ne cert.
  destruct (members Σ Γ mf src cert) as [typed].
  destruct mf as [|d rest]; [contradiction|].
  pose proof (type_inst dst sub (typed 0 d eq_refl)) as instance_typed.
  exact (necessary Σ Δ _ 0 _ instance_typed).
Qed.

Corollary witness_inst (Σ : global_env_ext) {wfΣ : wf Σ} ds Γ Δ σ mf :
  wf_local Σ Γ -> wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  mf <> [] -> certificate Σ Γ mf ->
  direct_recursive_witness_at (Σ := Σ) (run Σ ds) Δ false
    (map template_erased_definition (inst_mfix mf σ)).
Proof.
  intros src dst sub ne cert. apply witness_at.
  exists (inst_mfix mf σ). split; [reflexivity|].
  exact (certificate_inst Σ Γ Δ σ mf src dst sub ne cert).
Qed.


Corollary validated_inst (Σ : global_env_ext) {wfΣ : wf Σ}
    (domains : forall Γ mf, wf_local Σ Γ -> Base.accepts Σ.1 mf = true ->
      All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
      All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
      All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
        (domain_obligations Σ mf)) ds Γ Δ σ mf :
  wf_local Σ Γ -> wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  mf <> [] -> validate Σ Γ mf = true ->
  direct_recursive_witness_at (Σ := Σ) (run Σ ds) Δ false
    (map template_erased_definition (inst_mfix mf σ)).
Proof.
  intros src dst sub ne ok.
  exact (witness_inst Σ ds Γ Δ σ mf src dst sub ne (validated_certificate Σ domains Γ mf src ne ok)).
Qed.

(** The same domain that fails for Structural is sufficient here.
    Members may have different arities and use the outer context. *)
Definition independent_domain : block_restriction :=
  fun _ _ _ _ _ out => nonrecursive out.

Theorem independent_sound : guard_sound_on independent_domain.
Proof.
  intros Σ ds co Γ source out well inj norm cmp tr local
    [[[free trace] sigs] defs] same shape accepted.
  destruct co; [discriminate|].
  change (C.accepts evidence Σ.1 out). left.
  unfold Base.accepts. now rewrite (nonrecursive_guard out free).
Qed.

(** Direct shape checking and the residual obligations suffice once the
    bidirectional derivation has produced independent annotated bodies. *)
Theorem independent_witness (Σ : global_env_ext) ds Γ source out
    (well : wf Σ) inj norm cmp
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (recovered : checked_reannotation independent_domain Σ ds false Γ source out well inj norm cmp)
    (same : template_guard_view Σ ds source = map template_erased_definition out)
    (pending : ∥ All (on_obligation (typing Σ) Γ) (remaining Σ Γ out) ∥)
    (doms : ∥ All (fun ob => Σ ⨾ Γ ,,, fix_context out ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
       (domain_obligations Σ out) ∥) :
  direct_recursive_witness_at (Σ := Σ) (run Σ ds) Γ false (template_guard_view Σ ds source).
Proof.
  intros initial erased local _ _ accepted.
  destruct recovered as [[[free trace] sigs] defs].
  apply andb_true_iff in accepted as [_ formed].
  rewrite same in formed.
  assert (cert : certificate Σ Γ out).
  { split; [|split; [constructor; assumption|split; [constructor; assumption|exact doms]]]. split.
    - exact (direct_wf_fixpoint_sound well inj norm tr sigs defs formed).
    - unfold Base.accepts. now rewrite (nonrecursive_guard out free). }
  destruct (members Σ Γ out local cert) as [ready].
  constructor. exists out. split; [now rewrite erased|exact ready].
Qed.

Lemma scan_required (Σ : global_env_ext) ds Γ raw :
  wf Σ -> staged_declarations_translation Σ.1.(declarations) ds ->
  covers Σ Γ raw -> scan Σ ds Γ raw = true.
Proof.
  intros well tr [out [same [req [[sigs] [[defs] _]]]]].
  destruct (kernel_injectivity kernel Σ well) as [inj].
  destruct (kernel_normalization kernel Σ well) as [norm].
  destruct (kernel_comparison kernel Σ well) as [cmp].
  pose proof (guarded Σ Γ out req) as ok.
  rewrite <- same.
  exact (proj1 (proj1 (C.template_iff evidence kernel Σ ds Γ out
    well tr inj norm cmp sigs defs) ok)).
Qed.

(** For closed inputs in the empty context the executable already ran
    the extra scan, provided that rule preprocessing left them intact.
    Open inputs may instead use the independent or method rules. *)
Definition supported (Σ : global_env_ext) ds Γ raw :=
  (Γ = [] /\ LeanGuard.block raw = raw /\ Ast.closedn 0 (Ast.tFix raw 0) = true) \/
  @template_guard Base.template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) raw = true.

Lemma scan_of_run (Σ : global_env_ext) ds Γ raw :
  supported Σ ds Γ raw ->
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) raw = true ->
  scan Σ ds Γ raw = true.
Proof.
  unfold scan. cbn [template_guard C.template].
  intros [[-> [same closed]]|old] accepted; [|now rewrite old].
  cbn [template_guard lean_template_guard list_template_guard] in accepted.
  rewrite same in accepted.
  change (match list_guard_route 0 ds false raw with
          | Rejected => false | _ => true end = true) in accepted.
  unfold list_guard_route in accepted.
  destruct (template_fix_relevance_uniform raw) eqn:uniform; [|discriminate].
  destruct (template_structural_fix_guard ds raw) eqn:first.
  - apply orb_true_iff. left.
    cbn [template_guard Base.template MethodStructural.template OpenStructural.template NestedStructural.template].
    now rewrite first, orb_true_r.
  - apply orb_true_iff. right.
    unfold StructuralCallbacks.extra. rewrite closed, uniform.
    destruct (DirectList.guard 0 ds raw); [reflexivity|discriminate].
Qed.

Definition domain : block_restriction :=
  fun Σ ds co Γ _ out =>
    if co then True else
    supported Σ ds Γ (map template_erased_definition out) /\
    (Base.accepts Σ.1 out = false -> C.registered evidence Σ.1 out).

Theorem sound_on : guard_sound_on domain.
Proof.
  intros Σ ds co Γ source out well inj norm cmp tr local
    [[[allowed trace] sigs] defs] same shape accepted.
  destruct co; [discriminate|].
  rewrite same in accepted.
  apply (proj2 (C.template_iff evidence kernel Σ ds Γ out
    well tr inj norm cmp sigs defs)).
  exact (conj (scan_of_run _ _ _ _ (proj1 allowed) accepted) (proj2 allowed)).
Qed.

(** Apply the executable decision to a single recovered block. Shape is
    recovered from the direct test. Registered callbacks have no residual
    typing obligations. The other routes only require the unresolved ones. *)
Theorem reannotated_witness (Σ : global_env_ext) ds Γ source out
    (well : wf Σ) inj norm cmp
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (local : wf_local Σ Γ)
    (recovered : checked_reannotation domain Σ ds false Γ source out well inj norm cmp)
    (same : template_guard_view Σ ds source = map template_erased_definition out)
    (pending : Base.accepts Σ.1 out = true ->
       ∥ All (on_obligation (typing Σ) Γ) (remaining Σ Γ out) ∥)
    (doms : ∥ All (fun ob => Σ ⨾ Γ ,,, fix_context out ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
       (domain_obligations Σ out) ∥) :
  direct_recursive_witness_at (Σ := Σ) (run Σ ds) Γ false (template_guard_view Σ ds source).
Proof.
  intros initial erased _ _ _ accepted.
  pose proof (sound_on Σ ds false Γ source out well inj norm cmp tr local recovered same) as ok.
  destruct recovered as [[[_ _] sigs] defs].
  apply andb_true_iff in accepted as [yes formed].
  rewrite same in formed.
  pose proof (direct_wf_fixpoint_sound well inj norm tr sigs defs formed) as shape.
  specialize (ok shape yes).
  assert (cert : certificate Σ Γ out).
  { split; [|split; [constructor; assumption|split; [constructor; assumption|exact doms]]]. split; [exact shape|].
    change (C.accepts evidence Σ.1 out) in ok.
    destruct (Base.accepts Σ.1 out) eqn:test.
    - exact (pending eq_refl).
    - destruct ok as [old|new]; [congruence|assumption]. }
  destruct (members Σ Γ out local cert) as [ready].
  constructor. exists out. split; [now rewrite erased|exact ready].
Qed.

End Readback.

Section Inference.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Existing Instance laws.
Context {pc : PositivityCriterion} {pst : PositivityStable}
    {Σ : global_env_ext} (well : wf Σ)
    (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ) {declarations}
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend).

(** Only successful guard inputs require witnesses. Neither the source
    block nor the guard passed to direct inference is modified. *)
Theorem inference ds Γ inputs n
    (recover : run Σ ds false (trans_local Γ) (direct_recursive_definitions inputs) = true ->
       covers Σ Γ (direct_recursive_definitions inputs))
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (run Σ ds) (trans_local Γ) false inputs n).
Proof.
  refine (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (run Σ ds) Γ false inputs n _ local types bodies).
  intros initial same ctx sigs defs yes.
  exact (witness_at Σ ds Γ _ (recover yes) initial same ctx sigs defs yes).
Qed.
End Inference.
End Block.
End NestedCertificate.
