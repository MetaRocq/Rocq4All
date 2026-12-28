(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Wellfounded.Inclusion Wellfounded.Transitive_Closure.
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
  TemplateLeanGuard TemplateStructuralGuard TemplateNestedStructuralGuard TemplateDirectListGuard
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalCertificate PCUICNormalComparisonInduction PCUICNormalInjectivity
  PCUICNormalValueInjectivity PCUICComputationalNormalCertification PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeights
  TemplateConversionDeltaHeightSoundness TemplateConversionSimulations.
From MetaRocq.SetModel Require Import StreamGuard.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** A second certificate for dependent recursors. The direct checker has
    already typed the signatures and bodies. Use those annotations and
    prove descent on a typed view, including projected fields and
    local callbacks. No candidate for a partially reconstructed prefix is
    needed. *)
Module ScopedDescent.
Module S := DirectListSoundness.

(** The major can be supplied later, e.g. [let twice := rec P' z' s'
    in match p with ... => twice q ... end]. Expand one such partial
    application at the case boundary. The type and fixed arguments may
    not contain the recursive block. Substitution lifts the application
    beneath each branch telescope and joins its argument spines. *)
Definition partial_call (arities : list nat) k value ty :=
  match value with
  | Ast.tApp (Ast.tRel i) args =>
      match nth_error arities (i - k) with
      | Some major => Nat.leb k i && Nat.leb #|args| major &&
          Ast.closedn k ty && forallb (Ast.closedn k) args
      | None => false
      end
  | _ => false
  end.

Fixpoint expose arities k (t : Ast.term) : Ast.term :=
  match t with
  | Ast.tLambda na ty body => Ast.tLambda na ty (expose arities (S k) body)
  | Ast.tLetIn _ value ty body =>
      if partial_call arities k value ty && negb (Ast.noccur_between 0 1 body)
      then TemplateDeltaHeights.prepare_zeta t else t
  | _ => t
  end.

Definition view (raw : TemplateBasicAst.mfixpoint Ast.term) :=
  (* Recursive references count from the last member of the block. *)
  let arities := rev (map (@TemplateBasicAst.rarg Ast.term) raw) in
  map (TemplateBasicAst.map_def (@id Ast.term) (expose arities 0)) raw.

(** Even when the original annotations contain invisible universe lifts,
    each inspected body is the erasure of a convertible body at the same
    type. Only the guard uses this view. *)
Section Exposure.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (well : wf Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ).

Lemma expose_sound arities k Γ t A (typed : Σ ⨾ Γ ⊢ t : A) :
    rewrites (Σ:=Σ) Γ A t (expose arities k (trans t)).
Proof.
  induction t in k, Γ, A, typed |- *;
    try solve [apply rewrites_refl; exact typed].
  - destruct (inversion_tUp typed) as [inside [target_sort ordered]].
    destruct (IHt k _ _ inside) as [next [erased [_ converted]]].
    pose proof (conv_Up typing Σ Γ t next s s' s s'
      (typing_wf_sort well inside) target_sort (typing_wf_sort well inside) target_sort
      (eq_sort_refl s) (eq_sort_refl s') ordered ordered converted) as lifted.
    pose proof (conversion_retype well lifted typed) as whole.
    exists (tUp s s' next). split; [exact erased|].
    split; [exact (snd (conv_typing well _ _ _ _ whole))|exact whole].
  - destruct (inversion_tLambda (wfΣ:=well) typed) as [judge [_ body]].
    destruct (IHt3 (S k) _ _ body) as [next [erased [_ converted]]].
    pose proof (TemplateConversionJoin.join_lambda_side well
      (na0:=na) eq_refl typed (conv_Refl typing Σ Γ _ _ (conv_boundary_vass_typ judge))
      converted) as whole.
    eexists. split; [|split; [exact (snd (conv_typing well _ _ _ _ whole))|exact whole]].
    cbn [trans expose]. now rewrite erased.
  - cbn [trans expose]. destruct (_ && _).
    + exact (prepare_zeta_sound well norm inj heads _ _ _ typed).
    + now apply rewrites_refl.
  - cbn [trans]. unfold rewrites. eexists. split; [|split; [exact typed|now apply conv_Refl]].
    cbn [trans]. now destruct (trans t3).
  - destruct args; now apply rewrites_refl.
  - destruct args; now apply rewrites_refl.
  - destruct prim as [tag payload]. destruct tag; destruct payload; now apply rewrites_refl.
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & inside & _).
    destruct (IHt2 k _ _ inside) as [next [erased [_ converted]]].
    pose proof (ComputationalSoundness.upA_step_comparison_sound well typed
      (fun U hU => conversion_retype well converted hU)) as whole.
    match type of typed with typing _ _ (tUpA ?T ?l _) _ => exists (tUpA T l next) end.
    split; [exact erased|].
    split; [exact (snd (conv_typing well _ _ _ _ whole))|exact whole].
Qed.
End Exposure.

(** Link each inspected branch back to the original annotated member.
    The local context and universe declaration are those of this check. *)
Definition converted (prefix : global_env) depth (original : mfixpoint) :=
  exists (cf : checker_flags) (gc : GuardChecker) (Γ : context) φ,
    depth = #|trans_local Γ| /\
    ∥ All2 (fun d exposed =>
        @rewrites cf gc (prefix,φ) (Γ ,,, fix_context original)
          (lift0 #|fix_context original| d.(dtype)) d.(dbody)
          exposed.(TemplateBasicAst.dbody))
      original (view (map template_erased_definition original)) ∥.

Section Bodies.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (well : wf Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ).

Lemma view_sound Γ mf :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  converted Σ.1 #|trans_local Γ| mf.
Proof.
  intro bodies. exists cf,gc,Γ,Σ.2. split; [reflexivity|]. apply sq.
  unfold view. rewrite map_map.
  generalize (rev (map (@TemplateBasicAst.rarg Ast.term)
    (map template_erased_definition mf))) as arities.
  intro arities. remember (fix_context mf) as Δ. clear HeqΔ.
  induction bodies as [|d rest hd tl ih]; [constructor|].
  constructor; [|exact ih]. destruct Σ.
  exact (expose_sound well norm inj heads arities 0 _ _ _ hd.1).
Qed.
End Bodies.

(** A curried function can match its major after introducing more
    arguments. The de Bruijn index of the major increases at each
    such binder. Bodies independent of the block need no match. In
    both cases we still scan every body with the original major mark. *)
Fixpoint later_case (before after : nat) (t : Ast.term) :=
  match t with
  | Ast.tLambda _ _ b =>
    match before with
    | S n => later_case n after b
    | 0 => later_case 0 (S after) b
    end
  | Ast.tCase _ _ (Ast.tRel i) _ => Nat.eqb before 0 && Nat.eqb i after
  | _ => false
  end.

Definition independent (raw : B.mfixpoint Ast.term) :=
  forallb (fun d => Ast.noccur_between 0 #|raw| d.(B.dbody)) raw.

Definition scan depth ds (raw : B.mfixpoint Ast.term) :=
  let args := List.rev (map (@B.rarg Ast.term) raw) in
  negb (Nat.eqb #|raw| 0) &&
  forallb (fun d =>
    guarded_definition ds d && Ast.closedn depth d.(B.dtype) &&
    (DirectList.on_major ds d.(B.rarg) d.(B.dbody) ||
     later_case (S d.(B.rarg)) 0 d.(B.dbody) ||
     Ast.noccur_between 0 #|raw| d.(B.dbody)) &&
    DirectList.check_body depth ds args true d) raw.

Definition safe_paths result depth ds (raw : B.mfixpoint Ast.term) :=
  forall d, In d raw -> forall fixed major, #|fixed| = d.(B.rarg) ->
    S.safe result depth ds (List.rev (map (@B.rarg Ast.term) raw)) major []
      (fixed ++ [major]) d.(B.dbody).

Lemma scan_sound result depth ds raw :
  scan depth ds raw = true -> safe_paths result depth ds raw.
Proof.
  unfold scan. intro ok. apply andb_prop in ok as [_ all].
  intros d mem fixed major len.
  apply forallb_forall with (x:=d) in all; [|exact mem].
  apply andb_prop in all as [_ h]. unfold DirectList.check_body in h.
  eapply S.scan_sound; [constructor| |exact h].
  unfold major_arguments. rewrite <- len. apply Forall2_app.
  - clear len. induction fixed; cbn; [constructor|constructor; [exact I|exact IHfixed]].
  - constructor; [|constructor]. split.
    + intros i _. now left.
    + intros i I. contradiction.
Qed.

Definition test (depth : nat) ds raw :=
  Ast.closedn depth (Ast.tFix raw 0) && template_fix_relevance_uniform raw &&
  scan depth ds raw.

Record certificate depth ds raw : Prop := {
  scoped : Ast.closedn depth (Ast.tFix raw 0) = true;
  uniform : template_fix_relevance_uniform raw = true;
  scanned : scan depth ds raw = true;
  paths : forall result, safe_paths result depth ds raw;
  decreasing : forall result child major,
    S.block_call result raw child major -> S.smaller result child major;
  terminates : well_founded (S.block_call ThunkSoundness.force raw)
}.

Theorem certify depth ds raw : test depth ds raw = true -> certificate depth ds raw.
Proof.
  unfold test. intro h. apply andb_prop in h as [u checked].
  apply andb_prop in u as [scope rel].
  assert (decrease : forall result child major,
    S.block_call result raw child major -> S.smaller result child major).
  { intros result child major (d & fixed & mem & len & call).
    eapply S.invokes_smaller; [exact (scan_sound result _ _ _ checked d mem fixed major len)|exact call]. }
  constructor; try assumption.
  - intro result. now apply scan_sound.
  - intro major. eapply (Acc_incl Ast.term _ (S.smaller ThunkSoundness.force)).
    + exact (decrease _).
    + apply Acc_clos_trans. apply ThunkSoundness.field_force_wf.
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
Section Transport.
Variable kind : FixCoFix.
Inductive transport : global_env -> mfixpoint -> global_env -> mfixpoint -> Prop :=
| extend Σ Σ' mf : lookup_agree Σ Σ' -> transport Σ mf Σ' mf
| finish (Σ : global_env_ext) kn md mf : declared_minductive Σ kn md ->
    transport (arities_env Σ kn md).1 mf Σ.1 mf
| raise_types Σ mf mf' : raised_mfix mf mf' -> transport Σ mf Σ mf'
| names Σ mf mf' i : upto_names (tFixCoFix kind mf i) (tFixCoFix kind mf' i) -> transport Σ mf Σ mf'
| instance_of Σ mf u : transport Σ mf Σ (subst_instance_mfix mf u)
| substitute Σ mf σ : transport Σ mf Σ (inst_mfix mf σ).

Inductive family (Σ : global_env) (mf : mfixpoint) : global_env -> mfixpoint -> Prop :=
| source : family Σ mf Σ mf
| derived Σ' mf' Σ'' mf'' : family Σ mf Σ' mf' -> transport Σ' mf' Σ'' mf'' ->
    family Σ mf Σ'' mf''.

Definition evidence prefix ds original :=
  let raw := map template_erased_definition original in
  match kind with
  | Fix => exists depth, Ast.closedn depth (Ast.tFix raw 0) = true /\
           converted prefix depth original /\ certificate depth ds (view raw)
  | CoFix => StreamGuard.certificate ds raw
  end.

Definition accepted Σ mf :=
  exists prefix original ds,
    ∥ staged_declarations_translation prefix.(declarations) ds ∥ /\
    evidence prefix ds original /\ family prefix original Σ mf.

Lemma keep Σ m Σ' m' : transport Σ m Σ' m' -> accepted Σ m -> accepted Σ' m'.
Proof.
  intros change (p & b & ds & tr & cert & h).
  exists p,b,ds. split; [exact tr|]. split; [exact cert|].
  exact (derived _ _ _ _ _ _ h change).
Qed.
End Transport.

(** The guard carries the certificate for the corresponding kind.
    Signatures, bodies and shape are checked separately by the kernel. *)
Definition policy : GuardChecker :=
  {| PCUICGuard.guard := fun b Σ _ mf => accepted b Σ.1 mf;
     guard_obligations := fun _ _ => [];
     guard_depth := fun _ _ => 0 |}.

Lemma correct_kind cf kind :
    @GuardFixCofixCorrect cf policy kind (@PCUICGuard.guard policy kind).
Proof.
  constructor.
  - intros Σ Γ mf mf' h. exact (keep kind _ _ _ _ (raise_types kind _ _ _ h)).
  - intros Σ Γ mf mf' i same. exact (keep kind _ _ _ _ (names kind _ _ _ _ same)).
  - intros Σ Σ' Γ mf agree. exact (keep kind _ _ _ _ (extend kind _ _ _ agree)).
  - intros Σ kn md Γ mf d. exact (keep kind _ _ _ _ (finish kind Σ kn md mf d)).
  - intros flags Σ Γ Γ' mf _ ok. exact ok.
  - intros flags Σ Γ mf u decl _. exact (keep kind _ _ _ _ (instance_of kind _ _ u)).
  - intros flags pc Σ well Γ Δ mf σ _. exact (keep kind _ _ _ _ (substitute kind _ _ σ)).
  - intros flags pc P Σ well Γ Δ mf f _. rewrite rename_mfix_inst.
      exact (keep kind _ _ _ _ (substitute kind _ _ (ren f))).
Qed.

Theorem correct cf : @GuardCheckerCorrect cf policy.
Proof.
  constructor; [apply correct_kind|apply correct_kind|].
  constructor; try unfold GuardObligationsLookup;
    first [solve [intros; reflexivity]
          | solve [cbn; PCUICGuardObligations.constant_depth_laws]].
Qed.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl r ds co ctx raw =>
       if co then StreamGuard.check ds raw else
         let inspected := view raw in
         Ast.closedn #|ctx| (Ast.tFix raw 0) &&
         (@template_guard lean_template_guard u decl r ds false ctx inspected ||
          independent inspected) &&
         test #|ctx| ds inspected |}.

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
  apply (direct_recursive_keep_annotations well inj norm).
  intros co Γ mf local types bodies checked. destruct co.
  { apply andb_prop in checked as [guarded shape]. split.
    - exists Σ.1,mf,ds. split; [now constructor|]. split; [|constructor].
      apply StreamGuard.certify. exact guarded.
    - exact (direct_wf_cofixpoint_sound well inj norm tr types shape). }
  apply andb_prop in checked as [guarded shape].
  apply andb_prop in guarded as [both scan].
  apply andb_prop in both as [scope _]. split.
  - exists Σ.1,mf,ds. split; [now constructor|]. split; [|constructor].
    exists #|trans_local Γ|.
    split; [exact scope|]. split.
    + destruct (comparison Σ well) as [cmp].
      exact (view_sound well norm inj (comparison_neutral_injectivity cmp) Γ mf bodies).
    + exact (certify _ _ _ scan).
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
