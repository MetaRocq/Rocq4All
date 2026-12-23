(* Distributed under the terms of the MIT license. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGuard PCUICWeakeningEnv PCUICPositivityDefault PCUICComparisonPositivity
  PCUICUniformPositivity PCUICCumulativitySpec PCUICInstDef PCUICSigmaCalculus
  PCUICRecursionSyntax PCUICGuardObligations PCUICEquality.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectCheckEliminations
  TemplateDirectInductiveCorrectness TemplateNestedKernel TemplateNestedUniformPositivity
  TemplateGuardSpecification TemplateRecursiveWellformed TemplateExportPipeline
  TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShapeInst
  TemplateLeanGuard TemplateStructuralGuard TemplateDirectListGuard
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** A second certificate for dependent recursors. The direct checker has
    already typed the signatures and bodies. Use those annotations and
    prove descent on their exact erasure, including projected fields and
    local callbacks. No candidate for a partially reconstructed prefix is
    needed. *)
Module ScopedDescent.
Module S := DirectListSoundness.

Definition test (depth : nat) ds raw :=
  Ast.closedn depth (Ast.tFix raw 0) && template_fix_relevance_uniform raw &&
  DirectList.guard depth ds raw.

Record certificate depth ds raw : Prop := {
  scoped : Ast.closedn depth (Ast.tFix raw 0) = true;
  uniform : template_fix_relevance_uniform raw = true;
  scanned : DirectList.guard depth ds raw = true;
  paths : forall result, S.certified result depth ds raw;
  decreasing : forall result child major,
    S.block_call result raw child major -> S.smaller result child major;
  terminates : well_founded (S.block_call ThunkSoundness.force raw)
}.

Theorem certify depth ds raw : test depth ds raw = true -> certificate depth ds raw.
Proof.
  unfold test. intro h. apply andb_prop in h as [u checked].
  apply andb_prop in u as [scope rel]. constructor; try assumption.
  - intro result. exact (S.guard_sound _ _ _ _ checked).
  - intro result. exact (S.guard_decreases _ _ _ _ checked).
  - exact (ThunkSoundness.guard_force_wf _ _ _ checked).
Qed.

Lemma test_spec depth ds raw : test depth ds raw = true <-> certificate depth ds raw.
Proof.
  split; [apply certify|]. intros [scope rel scan _ _ _].
  unfold test. now rewrite scope, rel, scan.
Qed.

(** Keep the checked source of each instance. Substituting an ambient
    method can change the outcome of a fresh syntactic scan. A transport
    records the operation on the certified block instead of assuming
    that the scan is invariant. *)
Inductive transport : global_env -> mfixpoint -> global_env -> mfixpoint -> Prop :=
| extend Σ Σ' mf : lookup_agree Σ Σ' -> transport Σ mf Σ' mf
| finish (Σ : global_env_ext) kn md mf : declared_minductive Σ kn md ->
    transport (arities_env Σ kn md).1 mf Σ.1 mf
| raise_types Σ mf mf' : raised_mfix mf mf' -> transport Σ mf Σ mf'
| names Σ mf mf' i : upto_names (tFix mf i) (tFix mf' i) -> transport Σ mf Σ mf'
| instance_of Σ mf u : transport Σ mf Σ (subst_instance_mfix mf u)
| substitute Σ mf σ : transport Σ mf Σ (inst_mfix mf σ).

Inductive family (Σ : global_env) (mf : mfixpoint) : global_env -> mfixpoint -> Prop :=
| source : family Σ mf Σ mf
| derived Σ' mf' Σ'' mf'' : family Σ mf Σ' mf' -> transport Σ' mf' Σ'' mf'' ->
    family Σ mf Σ'' mf''.

Definition accepted Σ mf :=
  exists prefix original ds depth,
    ∥ staged_declarations_translation prefix.(declarations) ds ∥ /\
    certificate depth ds (map template_erased_definition original) /\
    family prefix original Σ mf.

Lemma keep Σ m Σ' m' : transport Σ m Σ' m' -> accepted Σ m -> accepted Σ' m'.
Proof.
  intros change (p & b & ds & n & tr & cert & h).
  exists p,b,ds,n. split; [exact tr|]. split; [exact cert|].
  exact (derived _ _ _ _ _ _ h change).
Qed.

(** All descent premises are in the guard certificate itself. The
    original signatures, bodies and fixpoint shape remain premises of
    [type_Fix]. *)
Definition policy : GuardChecker :=
  {| PCUICGuard.guard := fun b Σ _ mf =>
       match b with Fix => accepted Σ.1 mf | CoFix => False end;
     guard_obligations := fun _ _ => [] |}.

Theorem correct cf : @GuardCheckerCorrect cf policy.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h. exact (keep _ _ _ _ (raise_types _ _ _ h)).
    + intros Σ Γ mf mf' i same. exact (keep _ _ _ _ (names _ _ _ _ same)).
    + intros Σ Σ' Γ mf agree. exact (keep _ _ _ _ (extend _ _ _ agree)).
    + intros Σ kn md Γ mf d. exact (keep _ _ _ _ (finish Σ kn md mf d)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _. exact (keep _ _ _ _ (instance_of _ _ u)).
    + intros flags pc Σ well Γ Δ mf σ _. exact (keep _ _ _ _ (substitute _ _ σ)).
    + intros flags pc P Σ well Γ Δ mf f _. rewrite rename_mfix_inst.
      exact (keep _ _ _ _ (substitute _ _ (ren f))).
  - constructor; intros; contradiction.
  - constructor; try unfold GuardObligationsLookup; intros; reflexivity.
Qed.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl r ds co ctx raw =>
       if co then false else
         @template_guard lean_template_guard u decl r ds false ctx raw &&
         test #|ctx| ds raw |}.

Local Existing Instance policy.
Local Existing Instance correct.
Local Existing Instance template.

Section Check.
Context {cf : checker_flags}.

Lemma resources {pc : PositivityCriterion} {pst : PositivityStable}
    (kernel : direct_kernel_assumptions) :
    direct_inductive_resources (@template_recursive_guard template).
Proof.
  destruct kernel as [injection normalization comparison].
  constructor; [exact injection|exact normalization|exact comparison|].
  intros Σ ds well tr. destruct (injection Σ well) as [inj].
  destruct (normalization Σ well) as [norm].
  apply direct_recursive_keep_annotations.
  intros co Γ mf local types bodies checked. destruct co; [discriminate|].
  apply andb_prop in checked as [guarded shape].
  apply andb_prop in guarded as [_ scan]. split.
  - exists Σ.1,mf,ds,#|trans_local Γ|. split; [now constructor|]. split.
    + exact (certify _ _ _ scan).
    + constructor.
  - split; [exact (direct_wf_fixpoint_sound well inj norm tr types bodies shape)|].
    constructor. constructor.
Qed.

Definition run := @run_template_nested_kernel_environment template use_sprop.

Theorem sound (kernel : direct_kernel_assumptions) raw checked :
    run raw ↦ Some checked -> kernel_checked checked.
Proof.
  intro ok.
  destruct (nested_kernel_environment_sound
    (pc := uniform_comparison_positivity_criterion (convSpec0 typing))
    (pst := uniform_comparison_positivity_stable)
    _ (resources (uniform_kernel_assumptions kernel)) template_uniform_positivity_check
    template_uniform_positivity_sound raw checked ok) as [[Σ [[wfΣ [tr]] _]]].
  apply sq. exists cf,Σ. split; [apply wf_uniform_production; exact wfΣ|exact tr].
Qed.
End Check.
End ScopedDescent.
