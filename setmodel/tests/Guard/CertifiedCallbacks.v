(* Distributed under the terms of the MIT license. *)
(** Per-block certification for the closed callback scan. The erased
    decision alone fails the PCUIC substitution law (see
    [MethodSubstitution.erased_callback_inst_fails]). Run the previous
    rules directly on PCUIC and keep their typing obligations intact. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICEquality PCUICBodyWeakeningEnv PCUICInstDef PCUICSigmaCalculus
  PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICFixShapeInst PCUICGuardCorrectProofs PCUICListMethodCorrect
  PCUICLeanGuard PCUICStructuralCallbacks.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateStaged TemplateDirectInductiveCorrectness TemplateCheckCompleteness TemplateRecovery TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuardTyping TemplateStructuralGuard.
Import TemplateConversionContexts.
From MetaRocq.SetModel Require Import SetTheory ModelSets ModelMutualGuard
  GuardInst PositivityInst.
Set Default Goal Selector "!".

Module CertifiedCallbacks.
Module Base := MethodStructural.
Import FixShape.

(** A registration covers a family of presentations of a block. Index
    the family by the concrete syntactic changes used in typing. It
    does not depend on a typing derivation or an instance of the guard. *)
Inductive change : global_env -> mfixpoint -> global_env -> mfixpoint -> Prop :=
| extend Σ Σ' mf : guard_lookup_agree Σ Σ' -> change Σ mf Σ' mf
| complete (Σ : global_env_ext) kn md mf : declared_minductive Σ.1 kn md ->
    change (arities_env Σ kn md).1 mf Σ.1 mf
| swap Σ kn md md' mf :
    change (arities_env Σ kn md).1 mf (arities_env Σ kn md').1 mf
| raise_types Σ mf mf' : raised_mfix mf mf' -> change Σ mf Σ mf'
| names Σ mf mf' i : upto_names (tFix mf i) (tFix mf' i) -> change Σ mf Σ mf'
| instance_of Σ mf u : change Σ mf Σ (subst_instance_mfix mf u)
| substitute Σ mf σ : change Σ mf Σ (inst_mfix mf σ).

Inductive variant (Σ : global_env) (mf : mfixpoint) : global_env -> mfixpoint -> Prop :=
| original : variant Σ mf Σ mf
| later Σ' mf' Σ'' mf'' : change Σ mf Σ' mf' -> variant Σ' mf' Σ'' mf'' ->
    variant Σ mf Σ'' mf''.

Section Registration.
Variable evidence : global_env -> mfixpoint -> Prop.

(** A callback must stay separate from a rule generating different
    obligations. Each presentation must pass the actual closed scan. *)
Definition registered Σ mf :=
  forall Σ' mf', variant Σ mf Σ' mf' ->
    Base.accepts Σ' mf' = false /\
    StructuralCallbacks.extra (GuardStage.stage Σ'.(declarations)) (map template_erased_definition mf') = true /\
    evidence Σ' mf'.

Definition accepts Σ mf := Base.accepts Σ mf = true \/ registered Σ mf.
Definition obligations Σ mf := if Base.accepts Σ mf then Base.obligations Σ mf else [].
Definition checker : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => accepts Σ.1 mf | CoFix => False end;
     guard_obligations := fun Σ => obligations Σ.1 |}.

Lemma push Σ mf Σ' mf' (step : change Σ mf Σ' mf') :
  registered Σ mf -> registered Σ' mf'.
Proof. intros h Θ ds v. exact (h Θ ds (later _ _ _ _ _ _ step v)). Qed.

Lemma advance Σ mf Σ' mf' (step : change Σ mf Σ' mf')
    (keep : Base.accepts Σ mf = true -> Base.accepts Σ' mf' = true) :
  accepts Σ mf -> accepts Σ' mf'.
Proof. intros [old|new]; [left; now apply keep|right; exact (push _ _ _ _ step new)]. Qed.

Lemma transport Σ mf Σ' mf' (step : change Σ mf Σ' mf')
    (keep : Base.accepts Σ mf = true ->
       Base.accepts Σ' mf' = true /\ Base.obligations Σ' mf' = Base.obligations Σ mf) :
  accepts Σ mf -> accepts Σ' mf' /\ obligations Σ' mf' = obligations Σ mf.
Proof.
  unfold obligations. intros [ok|reg].
  - destruct (keep ok) as [yes eq]. rw ok yes. split; [now left|exact eq].
  - have h := push _ _ _ _ step reg.
    rw (proj1 (reg _ _ (original _ _))) (proj1 (h _ _ (original _ _))).
    split; [now right|reflexivity].
Qed.

Lemma transfer Σ Σ' mf (agree : guard_lookup_agree Σ Σ') :
  accepts Σ mf -> accepts Σ' mf /\ obligations Σ' mf = obligations Σ mf.
Proof.
  exact (transport _ _ _ _ (extend _ _ _ agree)
    (Base.transfer _ _ _ (answers_alike_inductive _ _ (proj1 agree)))).
Qed.

Lemma instantiation {cf : checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext)
    (well : @wf pc cf checker Σ) mf σ :
  accepts Σ.1 mf -> accepts Σ.1 (inst_mfix mf σ) /\
  forall Γ, All (on_obligation (@typing cf checker Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ.1 mf).
Proof.
  unfold obligations. intros [ok|reg].
  - destruct (Base.nested_inst (gc:=checker) Σ well mf σ ok) as [yes eq].
    rw ok yes. split; [now left|exact eq].
  - have h := push _ _ _ _ (substitute _ _ σ) reg.
    rw (proj1 (reg _ _ (original _ _))) (proj1 (h _ _ (original _ _))).
    split; [now right|reflexivity].
Qed.

Lemma universe_instantiation (Σ : global_env_ext) mf u :
  accepts Σ.1 mf -> accepts Σ.1 (subst_instance_mfix mf u) /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf checker Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold obligations. intros [ok|reg].
  - destruct (Base.nested_su (gc:=checker) Σ mf u ok) as [yes eq].
    rw ok yes. split; [now left|exact eq].
  - have h := push _ _ _ _ (instance_of _ _ u) reg.
    rw (proj1 (reg _ _ (original _ _))) (proj1 (h _ _ (original _ _))).
    split; [now right|reflexivity].
Qed.

Lemma raising Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf -> accepts Σ mf' /\ obligations Σ mf' = obligations Σ mf.
Proof.
  refine (transport _ _ _ _ (raise_types _ _ _ h) _).
  destruct (Base.raised Σ _ _ h) as [eq ob]. now rw eq ob.
Qed.

Lemma completion Σ kn md mf (d : declared_minductive Σ.1 kn md) :
  accepts (arities_env Σ kn md).1 mf ->
  accepts Σ.1 mf /\ obligations Σ.1 mf = obligations (arities_env Σ kn md).1 mf.
Proof.
  exact (transport _ _ _ _ (complete _ _ _ _ d)
    (Base.transfer _ _ _ (answers_alike_arities Σ kn md))).
Qed.

Theorem correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. exact (proj1 (raising _ _ _ h ok)).
    + intros Σ Γ mf mf' i same ok.
      refine (advance _ _ _ _ (names _ _ _ _ same) _ ok).
      exact (@guard_eq_term cf Base.checker (Base.method_structural_correct cf)
               Fix Σ Γ mf mf' i same).
    + intros Σ Σ' Γ mf agree ok. exact (proj1 (transfer _ _ _ (guard_lookup_agree_of _ _ agree) ok)).
    + intros Σ kn md Γ mf d ok. exact (proj1 (completion Σ kn md mf d ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (universe_instantiation Σ mf u ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (instantiation Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (instantiation Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf same ok _. exact (proj2 (transfer _ _ _ same ok)).
    + intros Σ kn md Γ mf d ok. exact (proj2 (completion Σ kn md mf d ok)).
    + intros Σ kn md md' Γ mf ok. exact (proj2 (transport _ _ _ _ (swap Σ kn md md' mf)
        (Base.transfer _ _ _ (answers_alike_arities_swap Σ kn md md')) ok)).
    + intros Σ Γ mf u decl ok ty. exact (proj2 (universe_instantiation Σ mf u ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (instantiation Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (instantiation Σ well mf (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok h. exact (proj2 (raising _ _ _ h ok)).
Qed.

Theorem body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf same _ ok. destruct b; [|exact ok].
  exact (proj1 (transfer _ _ _ (conj (ba_inductive _ _ same) (ba_definition _ _ same)) ok)).
Qed.
(** The previous routes require no registration. When only the callback
    test succeeds, the additional premise is exactly the block's
    registration. In particular, acceptance always implies a successful
    Template decision on the erasure. *)
Section Correspondence.
Local Existing Instance checker.
Local Existing Instance correct.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
    (kernel : direct_kernel_assumptions).

Theorem template_iff (Σ : global_env_ext) ds Γ mf
    (well : wf Σ)
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (inj : DeepTypeCtorInjStatement Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) mf)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf) :
  fix_guard Σ Γ mf <->
  @template_guard StructuralCallbacks.template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (map template_erased_definition mf) = true /\
  (Base.accepts Σ.1 mf = false -> registered Σ.1 mf).
Proof.
  pose proof ( template_guard_definitions_of_typed inj (comparison_neutral_injectivity cmp)
    norm Γ mf well (All_def_type_c_of types) (All_def_body_c_of bodies)) as defs.
  have fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
      guard_block_fields_exact md.
  { intros kn md found. exact (guard_block_fields_of_wf kernel Σ kn md well found). }
  cbn [StructuralCallbacks.template template_guard].
  rw orb_true_iff (Base.template_iff Σ ds (trans_local Γ) mf tr defs fields).
  unfold StructuralCallbacks.extra. rw (LeanStage.descent _ _ (GuardStage.stage_agrees _ _ tr)).
  split.
  - intros [old|reg].
    + split; [now left|congruence].
    + split; [right; exact (proj1 (proj2 (reg _ _ (original _ _))))|auto].
  - intros [_ more]. destruct (Base.accepts Σ.1 mf) eqn:ok.
    + now left.
    + right. exact (more eq_refl).
Qed.
End Correspondence.

End Registration.
End CertifiedCallbacks.

Module CallbackModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module U := ModelMutualGuard.ModelMutualGuard Z C.
Import U Ls Ls.L Nested CertifiedCallbacks.

(** No reference to the proposed checker, its typing relation or a
    solution of the fixpoint occurs in the evidence. Only environments
    used by the direct interpretation require semantic branch proofs. *)
Definition branches (Σ : global_env) mf :=
  forall (cf : checker_flags), @env_model cf Σ ->
    params_below Σ -> nested_blocks_mono Σ -> on_global_univs Σ.(universes) ->
    NoDup (map fst Σ.(declarations)) ->
    forall φ Γ, data_branches (Σ,φ) Γ mf \/ proof_branches (Σ,φ) Γ mf.

Definition certified := CertifiedCallbacks.checker branches.
Definition certified_correct := correct branches.
Definition certified_stable := body_stable branches.

Theorem certified_solutions {cf : checker_flags} : guard_solutions_at certified.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  destruct (Base.accepts Σ mf) eqn:prior.
  - refine (Methods.method_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp _).
    change (obligations Σ mf = Base.obligations Σ mf).
    unfold obligations. now rw prior.
  - constructor. intros v γ hv hγ.
    destruct hp as (ctx & acc & types & bodies & wff & obs).
    change (accepts branches Σ mf) in acc. destruct acc as [old|reg]; [congruence|].
    destruct (reg _ _ (original _ _)) as (_ & scanned & rules).
    pose (R := @typing cf certified (Σ,φ)).
    have body := ordinary_fix_bodies (Σ,φ) _ R Γ mf bodies v γ hv hγ.
    destruct (rules cf hm hpb hbm hu nd φ Γ) as
        [(m & inner & rel & strip & steps)|(m & pr & steps)].
    + destruct (steps v γ hv (box hγ)) as (rep & calls & minor & [local eq]).
      exact (callback_solution (local_env Σ) v γ mf m inner rep calls minor _ scanned rel strip
        (ordinary_fix_headok (Σ,φ) _ R Γ mf types v γ hv hγ) body local eq).
    + destruct (steps v γ hv (box hγ)) as (rep & calls & [local]).
      exact (fix_sol_nested_prop (local_env Σ) v γ mf m body pr
        (callback_coverage _ _ mf rep calls erased_answer _ scanned local)).
Qed.

Definition certified_model {cf : checker_flags} :=
  @direct_model_for cf certified (fun _ _ _ h => h) certified_solutions.
Definition certified_consistency {cf : checker_flags} :=
  @direct_consistency_for cf certified (fun _ _ _ h => h) certified_solutions.
Definition certified_empty {cf : checker_flags} :=
  @direct_empty_for cf certified (fun _ _ _ h => h) certified_solutions.
End CallbackModel.
