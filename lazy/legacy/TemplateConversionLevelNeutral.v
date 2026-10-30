(* Distributed under the terms of the MIT license. *)
(** * Acceptance soundness of the neutral comparison step, for any level

    [TemplateConversionAgreements.TemplateConversionNeutralPositive.template_neutral_accepts_step] and its
    dependencies (Positive, GlobalPositive, CasePositive, RecursivePositive,
    Readiness, Variables), with the block's operations at the smaller budget
    abstracted: the neutral comparison at budget [S n] is
    [template_compare_neutral_level declarations universes n head infer
    sort_of worker neutral] ([TemplateConversionLevel.v]), and the
    hypotheses on the operations at budget [n] are the clauses of
    [TemplateConversionLevelSpec].

    Two facts the old proofs computed from the old block at budget [n] are
    hypotheses here, both satisfied by every level of both blocks:
    [level_neutral_shape] (the neutral comparison of two ready terms accepts
    only terms with the same syntactic tag, and decides bare global heads by
    their metadata) and [level_bare_heads] (the type reader reads a bare
    inductive or constructor from its declaration, or fails).  They hold for
    [template_compare_neutral_level] and [template_infer_step] at every
    level ([template_neutral_level_shape], [template_infer_step_bare_heads]),
    and for the engine-driven block at every budget
    ([engine_compare_neutral_shape], [engine_infer_bare_heads]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateMetadataCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateMetadataCompletenessFuel TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionFoundations
  TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete
  TemplateConversionAgreements.
From MetaRocq.LazyLegacy Require TemplateConversionSimulationsFuel TemplateConversionFoundationsFuel
  TemplateConversionAgreementsFuel.
Import TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness TemplateElaborationCompleteness
  PCUICConversionCongruence PCUICSafeConversionComplete
  TemplateConversionAgreements.TemplateConversionCaseTelescope
  TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  TemplateConversionAgreements.TemplateConversionArgumentTypes
  TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionSimulations.
From MetaRocq.LazyLegacy Require TemplateConversionAgreementsFuel TemplateConversionSimulationsFuel.
Import TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionGlobalPositive
  TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  TemplateConversionAgreements.TemplateConversionRecursivePositive
  TemplateConversionAgreementsFuel.TemplateConversionRecursivePositive
  TemplateConversionAgreements.TemplateConversionCasePositive
  TemplateConversionAgreementsFuel.TemplateConversionCasePositive.
From MetaRocq.LazyLegacy Require Import TemplateConversionLevel TemplateConversionLevelSpec
  TemplateConversionEngine.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

(** ** The two extra level clauses *)
Definition level_neutral_shape {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool) : Prop :=
 (forall Γ t u, template_head_ready t -> template_head_ready u ->
   neutral Γ t u = Some true -> template_syntactic_tag t = template_syntactic_tag u) /\
 (forall Γ h g, template_global_head h = true -> template_global_head g = true ->
   neutral Γ h g = Some true -> template_global_head_agree Σ h g) /\
 (forall Γ h g answer, template_global_head_agree Σ h g ->
   neutral Γ h g = Some answer -> answer = true).

Definition level_bare_heads (declarations : Ast.Env.global_declarations)
 (infer : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t, match t with
 | Ast.tInd _ _ | Ast.tConstruct _ _ _ =>
   infer Γ t = None \/
   infer Γ t = template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) Γ t
 | _ => True
 end.

Lemma template_infer_step_bare_heads declarations head sort_of infer :
 level_bare_heads declarations (template_infer_step declarations head sort_of infer).
Proof. intros Γ t. destruct t; try exact I; right; reflexivity. Qed.

(** ** Computation of the neutral step *)
Section NeutralSteps.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Variables (head infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (worker : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Local Abbreviation next := (template_compare_neutral_level declarations universes n head infer sort_of worker neutral).

Lemma template_neutral_level_application Γ f xs g ys :
 next Γ (Ast.tApp f xs) (Ast.tApp g ys) =
 if TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tApp f xs) (Ast.tApp g ys)
 then Some true else
 template_and (neutral Γ f g) (fun _ =>
   match infer Γ f with
   | Some A => template_compare_argument_spine head (template_compare_with n worker) Γ A xs ys
   | None => None end).
Proof. reflexivity. Qed.

Lemma template_neutral_level_case Γ ci p c brs ci' p' c' brs' :
 next Γ (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') =
 if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') then Some true else
 template_compare_case_step declarations universes (template_compare_with n worker)
   (template_compare_typed n infer sort_of (template_compare_with n worker))
   Γ ci p c brs ci' p' c' brs'.
Proof. reflexivity. Qed.

Lemma template_neutral_level_rels Γ i j :
 next Γ (Ast.tRel i) (Ast.tRel j) = Some (Nat.eqb i j).
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tRel i) (Ast.tRel j)
   then Some true else Some (Nat.eqb i j)) = Some (Nat.eqb i j)).
 rw template_syntax_equal_rels. now destruct (Nat.eqb i j).
Qed.

Lemma template_neutral_level_tag Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : next Γ t u = Some true) :
 template_syntactic_tag t = template_syntactic_tag u.
Proof.
 unfold template_compare_neutral_level in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
 - exact (template_syntactic_stopped_tag _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct t, u; try reflexivity; discriminate computed.
Qed.
End NeutralSteps.

Section NeutralShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma template_neutral_level_global_heads declarations n head infer sort_of worker neutral Γ h g
 (left : template_global_head h = true) (right : template_global_head g = true)
 (computed : template_compare_neutral_level declarations (template_universes Σ) n
   head infer sort_of worker neutral Γ h g = Some true) :
 template_global_head_agree Σ h g.
Proof.
 unfold template_compare_neutral_level in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) h g) eqn:shortcut.
 - pose proof (same := template_global_syntax_equal _ _ _ left right shortcut).
   subst g. now apply template_global_head_agree_refl.
 - destruct h; try discriminate left; destruct g; try discriminate right;
     try discriminate computed.
   + destruct (eqb ind ind0) eqn:family; [|discriminate].
     apply ReflectEq.eqb_eq in family. split; [exact family|].
     exact (template_constraint_instance_accepts _ _ computed).
   + destruct (eqb ind ind0 && Nat.eqb idx idx0) eqn:metadata; [|discriminate].
     apply andb_true_iff in metadata as [family index].
     apply ReflectEq.eqb_eq in family. apply Nat.eqb_eq in index.
     split; [exact family|]. split; [exact index|].
     exact (template_constraint_instance_accepts _ _ computed).
Qed.

Lemma template_neutral_level_global_agree declarations n head infer sort_of worker neutral Γ h g answer
 (agreement : template_global_head_agree Σ h g)
 (computed : template_compare_neutral_level declarations (template_universes Σ) n
   head infer sort_of worker neutral Γ h g = Some answer) :
 answer = true.
Proof.
 destruct h; destruct g; try contradiction agreement;
   destruct agreement as [family instances]; subst ind0.
 all: try (destruct instances as [index instances]; subst idx0).
 all: unfold template_compare_neutral_level in computed.
 all: destruct (TemplateSyntacticComparison.template_syntax_equal _ _ _); [now injection computed|].
 all: rw ReflectEq.eqb_refl ?Nat.eqb_refl /= in computed.
 all: change ((template_universes Σ).(template_instance_compare) u u0 = Some answer) in computed.
 all: rw template_constraint_instance_eqb in computed.
 all: assert (accepted : normal_form_eqb Σ (normal_instance u) (normal_instance u0) = true)
   by (now apply normal_instance_eqb_spec).
 all: rw accepted in computed; now injection computed.
Qed.

Lemma template_neutral_level_shape declarations n head infer sort_of worker neutral :
 level_neutral_shape Σ (template_compare_neutral_level declarations (template_universes Σ) n
   head infer sort_of worker neutral).
Proof.
 split; [|split].
 - intros. eapply template_neutral_level_tag; eassumption.
 - intros. eapply template_neutral_level_global_heads; eassumption.
 - intros. eapply template_neutral_level_global_agree; eassumption.
Qed.

Lemma template_neutral_zero_shape :
 level_neutral_shape Σ (fun _ t u => if TemplateSyntacticComparison.template_syntax_equal 0 t u then Some true else None).
Proof.
 split; [|split].
 - intros Γ t u left right computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal 0 t u) eqn:shortcut; [|discriminate].
   exact (template_syntactic_stopped_tag _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - intros Γ h g left right computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal 0 h g) eqn:shortcut; [|discriminate].
   pose proof (same := template_global_syntax_equal _ _ _ left right shortcut).
   subst g. now apply template_global_head_agree_refl.
 - intros Γ h g answer agreement computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal 0 h g); [now injection computed|discriminate].
Qed.

(** The engine-driven block satisfies both clauses at every budget. *)
Lemma engine_compare_neutral_shape reduce declarations fuel :
 level_neutral_shape Σ (engine_compare_neutral reduce declarations (template_universes Σ) fuel).
Proof.
 destruct fuel as [|n].
 - exact template_neutral_zero_shape.
 - exact (template_neutral_level_shape declarations n _ _ _ _ _).
Qed.
End NeutralShape.

Lemma engine_infer_bare_heads reduce declarations universes fuel :
 level_bare_heads declarations (engine_infer reduce declarations universes fuel).
Proof.
 intros Γ t. destruct fuel as [|n].
 - destruct t; try exact I; left; reflexivity.
 - destruct t; try exact I; right; reflexivity.
Qed.

(** ** Acceptance at one level *)
Section LevelNeutralAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) (n : nat).
Variables (head infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (worker : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation compare := (template_compare_with n worker).
Local Abbreviation next := (template_compare_neutral_level declarations universes n head infer sort_of worker neutral).
Hypothesis regular : level_compare_regular compare.
Hypothesis heads : level_heads Σ head.
Hypothesis readers : level_readers Σ infer.
Hypothesis sorts : level_sorts Σ sort_of.
Hypothesis terms : level_terms Σ compare.
Hypothesis types : level_types Σ compare.
Hypothesis neutrals : level_neutrals Σ neutral.
Hypothesis shape : level_neutral_shape Σ neutral.
Hypothesis bare : level_bare_heads declarations infer.
Hypothesis shortcuts : level_shortcuts Σ (S n).

Lemma level_neutral_global Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : neutral Γ t u = Some true) :
 template_global_head t = template_global_head u.
Proof.
 pose proof (tags := proj1 shape _ _ _ left right computed).
 destruct t,u; cbn [template_syntactic_tag template_global_head] in *; try discriminate; reflexivity.
Qed.

Lemma template_neutral_level_application_origin Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : next Γ t u = Some true) :
 template_ordinary_application t = template_ordinary_application u.
Proof.
 unfold template_compare_neutral_level in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
 - exact (template_syntactic_stopped_application_origin _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct t,u; try reflexivity; try discriminate computed.
   match type of computed with
   | context [neutral Γ ?f ?g] =>
     destruct (neutral Γ f g) as [accepted|] eqn:checked
   end; [|discriminate].
   destruct accepted; [|discriminate].
   cbn [template_head_ready] in left, right.
   unfold template_ordinary_application.
   now rw (level_neutral_global _ _ _ (proj1 (proj2 (proj2 left))) (proj1 (proj2 (proj2 right))) checked).
Qed.

(** Positive.v *)
Theorem template_neutral_level_spines_accepts {Γ f g args other T U}
 (left : typing Σ Γ (mkApps f args) T) (right : typing Σ Γ (mkApps g other) U)
 (left_head : isApp f = false) (right_head : isApp g = false)
 (left_nonempty : args <> []) (right_nonempty : other <> [])
 (left_ready : template_head_ready (trans (mkApps f args)))
 (right_ready : template_head_ready (trans (mkApps g other)))
 (computed : next (trans_local Γ) (trans (mkApps f args)) (trans (mkApps g other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g other) T ∥.
Proof.
 pose proof (left_prefix := template_application_spine_no_prefix wfΣ hInj left_nonempty left).
 pose proof (right_prefix := template_application_spine_no_prefix wfΣ hInj right_nonempty right).
 pose proof (left_erased := template_trans_application_spine f args left_head left_prefix left_nonempty).
 pose proof (right_erased := template_trans_application_spine g other right_head right_prefix right_nonempty).
 rw left_erased right_erased template_neutral_level_application in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
     (Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args))
     (Ast.tApp (trans g) (map (fun a => trans a.(aa_arg)) other))) eqn:shortcut.
 - apply (shortcuts _ _ _ _ _ left right). now rw left_erased right_erased.
 - destruct (neutral (trans_local Γ) (trans f) (trans g))
     as [accepted|] eqn:compared_heads; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (infer (trans_local Γ) (trans f)) as [rawC|] eqn:read_head; [|discriminate].
   destruct (template_mkApps_components_typed left) as [[F f_typed] _].
   destruct (template_mkApps_components_typed right) as [[G g_typed] _].
   rw left_erased in left_ready. rw right_erased in right_ready.
   destruct (neutrals _ _ _ _ _ f_typed g_typed (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) compared_heads)
     as [agreed].
   destruct (readers _ _ _ _ f_typed read_head) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   exact (template_compare_argument_spine_accepts wfΣ hInj head compare heads
     (fun Γ A s r t u sorted same lt ut c => terms Γ A s t u sorted lt ut
       (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) c)) args
     Γ f g other T U C left right inferredC (conv_retarget (wfΣ := wfΣ) agreed inferredC) computed).
Qed.

Theorem template_neutral_level_source_applications_accepts {Γ t u T U}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_app : isApp t = true) (right_app : isApp u = true)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : next (trans_local Γ) (trans t) (trans u) = Some true) : ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 destruct (decompose_app u) as [g other] eqn:decomposed'.
 pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
 pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
 pose proof (left_rebuilt := decompose_app_inv decomposed).
 pose proof (right_rebuilt := decompose_app_inv decomposed').
 assert (left_nonempty : args <> []).
 { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
 assert (right_nonempty : other <> []).
 { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
 rw left_rebuilt right_rebuilt in computed, left_ready, right_ready |- *.
 rw left_rebuilt in left. rw right_rebuilt in right.
 exact (template_neutral_level_spines_accepts left right left_head right_head left_nonempty right_nonempty
   left_ready right_ready computed).
Qed.

Theorem template_neutral_level_projections_accepts {Γ p q u v pars other s r c d T U}
 (left : typing Σ Γ (tProj p u pars s c) T) (right : typing Σ Γ (tProj q v other r d) U)
 (left_ready : template_head_ready (trans (tProj p u pars s c)))
 (right_ready : template_head_ready (trans (tProj q v other r d)))
 (computed : next (trans_local Γ) (trans (tProj p u pars s c)) (trans (tProj q v other r d)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) (tProj q v other r d) T ∥.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj q (trans d)) then Some true else
   if eqb p q then neutral (trans_local Γ) (trans c) (trans d)
   else Some false) = Some true) in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (eqb p q) eqn:projections; [|discriminate].
   apply ReflectEq.eqb_eq in projections. subst q.
   destruct (inversion_tProj left) as [md [id [cd [pd [declared [cu [typed_c rest]]]]]]].
   destruct (inversion_tProj right) as [md' [id' [cd' [pd' [declared' [cv [typed_d rest']]]]]]].
   destruct (neutrals _ _ _ _ _ typed_c typed_d left_ready right_ready computed) as [scrutinees].
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (fun A B atA atB => sq (conv_retarget (wfΣ := wfΣ) scrutinees atA)) _ _ left right).
Qed.

(** GlobalPositive.v *)
Lemma template_neutral_level_global_spine_trace Γ h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (shortcut : TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.mkApps h xs) (Ast.mkApps g ys) = false)
 (computed : next Γ (Ast.mkApps h xs) (Ast.mkApps g ys) = Some true) :
 template_global_head_agree Σ h g /\
 match xs,ys with
 | [],[] => True
 | _::_,_::_ => exists C, infer Γ h = Some C /\
     template_compare_argument_spine head compare Γ C xs ys = Some true
 | _,_ => False
 end.
Proof.
 destruct xs as [|x xs], ys as [|y ys].
 - split; [exact (template_neutral_level_global_heads _ _ _ _ _ _ _ _ _ _ left right computed)|exact I].
 - pose proof (tags := template_neutral_level_tag _ _ _ _ _ _ _ _ _ _ _
     (template_global_spine_ready h [] left) (template_global_spine_ready g (y::ys) right) computed).
   destruct h; try discriminate left; destruct g; try discriminate right; discriminate tags.
 - pose proof (tags := template_neutral_level_tag _ _ _ _ _ _ _ _ _ _ _
     (template_global_spine_ready h (x::xs) left) (template_global_spine_ready g [] right) computed).
   destruct h; try discriminate left; destruct g; try discriminate right; discriminate tags.
 - rw (template_global_mkApps h x xs left) (template_global_mkApps g y ys right)
     template_neutral_level_application in computed.
   rw (template_global_mkApps h x xs left) (template_global_mkApps g y ys right) in shortcut.
   rw shortcut in computed.
   destruct (neutral Γ h g) as [accepted|] eqn:checked; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (infer Γ h) as [C|] eqn:read; [|discriminate].
   split; [exact (proj1 (proj2 shape) _ _ _ left right checked)|].
   exists C. split; [reflexivity|exact computed].
Qed.

Let terms_at_relevance Γ A s r t u (sorted : typing Σ Γ A (tSort s))
 (same : Sort.is_sprop r = Sort.is_sprop s) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ :=
 terms Γ A s t u sorted left right (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) computed).

Theorem template_level_inductive_arguments_accepts {Γ ind u v args other A B md id}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind v other) B)
 (declared : declared_inductive Σ ind md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_argument_spine head compare (trans_local Γ)
   (trans (subst_instance u id.(ind_type))) (map trans args) (map trans other) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd ind u args) (tInd ind v other) A ∥.
Proof.
 destruct (inversion_tInd left) as [md0 [id0 [context [declared0 [cu left_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
 destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 assert (right_at_left : ctx_inst (typing Σ) Γ other (List.rev (ind_telescope md id u))).
 { unfold ind_telescope in right_args |- *.
   exact (ctx_inst_instances (conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
     (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
 pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id u)
   (subst_instance u id.(ind_sort)) telescope_wf sort_wf).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).
 rw (template_inductive_arity wfΣ declared) in computed.
 destruct (template_compare_declared_arguments_accepts wfΣ hInj head compare heads terms_at_relevance
   args Γ _ other walk_left walk_right computed) as [pairs].
 sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
 eapply cumul_Ind; try eassumption.
 exact (ComputationalSoundness.cumul_ctx_inst_of_All2 left_args pairs).
Qed.

Theorem template_level_constructor_arguments_accepts {Γ ind k u v args other A B md id cd}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind k v other) B)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_argument_spine head compare (trans_local Γ)
   (trans (subst_instance u cd.(cstr_type))) (map trans args) (map trans other) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k v other) A ∥.
Proof.
 destruct (inversion_tConstruct left) as [md0 [id0 [cd0 [context [declared0 [cu left_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> [-> <-]].
 destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 pose proof (right_at_left := ComputationalSoundness.constructor_telescope_at_compared_instance wfΣ
   declared right cu back).
 pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared cu).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).
 rw (template_constructor_arity wfΣ declared) in computed.
 destruct (template_compare_declared_arguments_accepts wfΣ hInj head compare heads terms_at_relevance
   args Γ _ other walk_left walk_right computed) as [pairs].
 sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
 eapply cumul_Construct; try eassumption.
 exact (ComputationalSoundness.cumul_ctx_inst_of_All2 left_args pairs).
Qed.

Lemma level_bare_inductive Γ ind u md id raw
 (declared : declared_inductive Σ ind md id)
 (read : infer (trans_local Γ) (Ast.tInd ind u) = Some raw) :
 raw = trans (subst_instance u id.(ind_type)).
Proof.
 destruct (bare (trans_local Γ) (Ast.tInd ind u)) as [none|same]; [rw none in read; discriminate|].
 rw same in read.
 assert (computed : template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tInd ind u) = Some (trans (subst_instance u id.(ind_type))))
   by exact (template_infer_bare_inductive wfΣ translated universes 0 Γ ind u md id declared
     (template_infer_step_ind_found (declarations := declarations) (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (trans_local Γ) ind u ltac:(intros none; rw none in read; discriminate))).
 rw computed in read. now injection read.
Qed.

Lemma level_bare_constructor Γ ind k u md id cd raw
 (declared : declared_constructor Σ (ind,k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) u)
 (read : infer (trans_local Γ) (Ast.tConstruct ind k u) = Some raw) :
 raw = trans (subst_instance u cd.(cstr_type)).
Proof.
 destruct (bare (trans_local Γ) (Ast.tConstruct ind k u)) as [none|same]; [rw none in read; discriminate|].
 rw same in read.
 assert (computed : template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tConstruct ind k u) = Some (trans (subst_instance u cd.(cstr_type))))
   by exact (template_infer_constructor_type wfΣ translated universes 0 Γ ind k u md id cd declared consistent).
 rw computed in read. now injection read.
Qed.

Theorem template_neutral_level_inductives_accepts {Γ ind ind' u v args other A B}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind' v other) B)
 (computed : next (trans_local Γ) (trans (tInd ind u args)) (trans (tInd ind' v other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd ind u args) (tInd ind' v other) A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (tInd ind u args)) (trans (tInd ind' v other))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (template_neutral_level_global_spine_trace (trans_local Γ)
     (Ast.tInd ind u) (Ast.tInd ind' v) (map trans args) (map trans other)
     eq_refl eq_refl shortcut computed) as [[family instances] trace].
   subst ind'.
   destruct (inversion_tInd left) as [md [id [context [declared [cu arguments]]]]].
   destruct args as [|a args], other as [|b other]; try contradiction trace.
   + exact (template_level_inductive_arguments_accepts left right declared instances eq_refl).
   + destruct trace as [C [read checked]].
     rw (level_bare_inductive Γ ind u md id C declared read) in checked.
     exact (template_level_inductive_arguments_accepts left right declared instances checked).
Qed.

Theorem template_neutral_level_constructors_accepts {Γ ind ind' k l u v args other A B}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind' l v other) B)
 (computed : next (trans_local Γ) (trans (tConstruct ind k u args)) (trans (tConstruct ind' l v other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind' l v other) A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind' l v other))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (template_neutral_level_global_spine_trace (trans_local Γ)
     (Ast.tConstruct ind k u) (Ast.tConstruct ind' l v) (map trans args) (map trans other)
     eq_refl eq_refl shortcut computed) as [[family [index instances]] trace].
   subst ind' l.
   destruct (inversion_tConstruct left) as [md [id [cd [context [declared [cu arguments]]]]]].
   destruct args as [|a args], other as [|b other]; try contradiction trace.
   + exact (template_level_constructor_arguments_accepts left right declared instances eq_refl).
   + destruct trace as [C [read checked]].
     rw (level_bare_constructor Γ ind k u md id cd C declared cu read) in checked.
     exact (template_level_constructor_arguments_accepts left right declared instances checked).
Qed.

Theorem template_neutral_level_constants_accepts {Γ c d u v A B}
 (left : typing Σ Γ (tConst c u) A) (right : typing Σ Γ (tConst d v) B)
 (computed : next (trans_local Γ) (trans (tConst c u)) (trans (tConst d v)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst d v) A ∥.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst c u) (Ast.tConst d v) then Some true else
   if eqb c d then (template_universes Σ).(template_instance_compare) u v
   else Some false) = Some true) in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst c u) (Ast.tConst d v)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (eqb c d) eqn:family; [|discriminate].
   apply ReflectEq.eqb_eq in family. subst d.
   pose proof (instances := template_constraint_instance_accepts _ _ computed).
   destruct (inversion_tConst left) as [decl [context [declared cu]]].
   destruct (const_node_data (sq wfΣ) declared (sq right)) as [[context' cv]].
   apply sq. eapply conv_retarget; [|exact left].
   eapply cumul_Const; eassumption.
Qed.

(** CasePositive.v *)
Theorem template_level_case_branches_at_accepts {Γ ci md id p p' c c' brs brs' T U rawmd rawid}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci p' c' brs') U)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (sort_agreement : compare_sort Σ Conv p.(psort) p'.(psort))
 (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
   p.(preturn) p'.(preturn) (tSort p.(psort)))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some true) :
 ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   Γ p brs brs' typs ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 destruct (case_branches_judgements (sq branches')) as [judges'].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs',
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) k ctors bs' ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some true ->
   ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
     Γ p bs bs' typs ∥).
 { intros k ctors bs bs' jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs' |- *; intros jr checked.
   - depelim jr. apply sq. exists []. constructor.
   - depelim jr. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     destruct accepted; [|discriminate].
     rw (proj1 regular _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     rw -left_context in compared.
     destruct (branch_body_moved_dep (sq wfΣ) (sq hInj) (sq (lazy_heads _)) instances sort_agreement (sq hd) (sq left) (sq right)
       (sq arguments) (sq returns) (sq jleft) (sq b) (sq b.2.2.1)) as [moved].
     destruct (terms _ _ _ _ _ jleft.2.2.2 jleft.2.2.1 moved compared) as [converted].
     destruct (branch_comparison_alpha (sq converted) (sq jleft.1) (sq b.1)) as [entry].
     destruct (ih _ jr checked) as [[typs rest]].
     apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 :: typs).
     constructor; assumption. }
 exact (walk _ _ _ _ judges judges' computed).
Qed.

Theorem template_neutral_level_cases_accepts {Γ ci ci' p p' c c' brs brs' T U}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (computed : next (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
 change (next (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some true) in computed.
 rw template_neutral_level_case in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - unfold template_compare_case_step in computed.
   destruct (eqb ci ci') eqn:info; [|discriminate].
   apply ReflectEq.eqb_eq in info. subst ci'.
   destruct (inversion_tCase (wfΣ := wfΣ) left) as [md [id [indices [ps [declared rest]]]]].
   destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
     as [[rawmd [rawid [[block body] lookup]]]|pending];
     [|rw (StagedAgree.pending_inductive_none pending) in computed; discriminate computed].
   rw lookup in computed.
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   destruct (universes.(template_instance_compare) p.(puinst) p'.(puinst)) as [inst|] eqn:instances; [|discriminate].
   destruct inst; [|discriminate].
   assert (same_instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
   { rw template_constraint_instance_eqb in instances. injection instances as same.
     now apply normal_instance_eqb_spec. }
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof side' as side1. destruct side1 as [_ _ cu' _ _ _ _ ind_inst' _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   destruct walked; [|discriminate].
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (node_right : typing Σ Γ (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p'.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   pose proof (right_arguments := ind_right_arguments (sq wfΣ) eq_refl declared same_instances
     (sq node_left) (sq node_right)).
   destruct (template_compare_telescope_sound wfΣ compare
     (fun Γ A s r t u sorted same l r' c => terms Γ A s t u sorted l r'
       (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ (sq telescope_wf) (sq ind_inst) right_arguments walk_test) as [typed_arguments].
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinees; [|discriminate].
   destruct scrutinee; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinees.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinees.
   assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))).
   { eapply cumul_Ind; [exact wfΓ|exact declared|exact cu|exact cu'|exact same_instances|].
     exact (cumul_ctx_inst_impl typed_arguments (fun _ _ _ c => c.1)). }
   assert (right_scrutinee : typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
   { eapply type_Cumul; [exact hc'|exact node_left|]. now apply cumul_Sym. }
   destruct (terms _ _ _ _ _ node_left hc right_scrutinee scrutinees) as [converted_scrutinees].
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returned|] eqn:returns; [|discriminate].
   destruct returned; [|discriminate].
   rw (proj2 regular _ p.(psort)) in returns.
   destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared
     (sq left) (sq right) (sq typed_arguments)) as [contexts].
   pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local hret) hret').
   destruct (types _ _ _ _ _ hret right_return returns) as [converted_returns].
   pose proof (sort_agreement := sort_of_type_unique wfΣ hNorm hInj
     (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
   pose proof (converted_branches := template_level_case_branches_at_accepts
     left right same_instances sort_agreement typed_arguments converted_returns declared block body computed).
   exact (case_frame_conversion (sq wfΣ) same_instances sort_agreement declared (sq left) (sq right)
     (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.

(** RecursivePositive.v *)
Theorem template_level_recursive_block_accepts {Γ ds es}
 (context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
 (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
 (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
 (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
 (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
 (computed : template_compare_recursive_block compare (trans_local Γ)
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥.
Proof.
 assert (context_trans : trans_local (Γ ,,, fix_context ds) =
     template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
 { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
   change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
 unfold template_compare_recursive_block in computed.
 destruct (template_compare_block_positive_trace _ _ _ _ computed) as [type_trace bodies].
 refine ((proj1 (template_compare_block_correct wfΣ hInj hNorm _ _ context
   left_types right_types left_bodies right_bodies _ _ computed)) eq_refl).
 - intros k d e selected selected' b checked.
   pose proof (accepted := All2_nth_error k d e type_trace selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], right_types as [rt].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   rw (proj2 regular _ d.(dsort)) in accepted.
   assert (sort_sort : typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))))
     by (eapply type_Sort; [exact (typing_wf_local ld)|exact (typing_wf_sort wfΣ ld)]).
   exact (types _ _ _ _ _ ld rd accepted).
 - intros k d e selected selected' moved b checked.
   pose proof (accepted := All2_nth_error k d e bodies selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], left_bodies as [lb], moved as [rd].
   pose proof (declared := All_nth_error _ _ _ _ _ lt selected).
   destruct (def_type_typing (sq declared)) as [sorted].
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sorted)) as [lifted].
   cbn [template_erased_definition TemplateBasicAst.dtype TemplateBasicAst.dname] in accepted.
   rw length_map -fix_context_length -trans_lift -context_trans in accepted.
   rw -(proj1 regular _ _ d.(dsort) _ _ _
     (eq_sym (template_binder_relevance_sort declared))) in accepted.
   exact (terms _ _ _ _ _ lifted ld rd accepted).
Qed.
Theorem template_neutral_level_recursive_accepts {Γ ds es k l T U} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (computed : next (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (template_recursive_source is_cofix ds k)
   (template_recursive_source is_cofix es l) T ∥.
Proof.
 assert (step : next (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) =
   if TemplateSyntacticComparison.template_syntax_equal (S n)
     (trans (template_recursive_source is_cofix ds k))
     (trans (template_recursive_source is_cofix es l)) then Some true else
   if Nat.eqb k l then template_compare_recursive_block compare (trans_local Γ)
     (map template_erased_definition ds) (map template_erased_definition es) else Some false).
 { destruct is_cofix; reflexivity. }
 rw step in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (Nat.eqb k l) eqn:indices; [|discriminate].
   apply Nat.eqb_eq in indices. subst l.
   assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
       exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
   assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
       exact (fix_block_data (sq wfΣ) (sq left))]. }
   assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
       exact (fix_block_data (sq wfΣ) (sq right))]. }
   assert (context_trans : trans_local (Γ ,,, fix_context ds) =
       template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
   { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
     change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
   destruct (template_level_recursive_block_accepts left_context
     (map_squash fst left_data) (map_squash fst right_data)
     (map_squash snd left_data) (map_squash snd right_data) computed) as [block].
   apply sq. destruct is_cofix.
   + destruct (inversion_tCoFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies wf_block]]]]]].
     destruct (inversion_tCoFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_CoFix; eassumption.
   + destruct (inversion_tFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies [wf_block obligations]]]]]]].
     destruct (inversion_tFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' [wf_block' obligations']]]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_Fix; eassumption.
Qed.

(** NeutralPositive.v *)
Theorem template_neutral_level_accepts {Γ t u A B}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : next (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - pose proof (origins := template_neutral_level_application_origin _ _ _ left_ready right_ready computed).
   rw (template_source_application_origin wfΣ hInj left)
     (template_source_application_origin wfΣ hInj right) in origins.
   destruct (isApp t) eqn:left_app.
   + assert (right_app : isApp u = true) by congruence.
     exact (template_neutral_level_source_applications_accepts left right left_app right_app left_ready right_ready computed).
   + assert (right_app : isApp u = false) by congruence.
     pose proof (supported_left := template_source_supported left).
     pose proof (supported_right := template_source_supported right).
     pose proof (tags := template_neutral_level_tag _ _ _ _ _ _ _ _ _ _ _ left_ready right_ready computed).
     destruct t; try discriminate left_app; try contradiction.
     all: destruct u; try discriminate right_app; try contradiction.
     all: try solve [eapply template_neutral_level_projections_accepts; eassumption].
     all: try solve [eapply template_neutral_level_inductives_accepts; eassumption].
     all: try solve [eapply template_neutral_level_constructors_accepts; eassumption].
     all: try solve [eapply template_neutral_level_constants_accepts; eassumption].
     all: try solve [eapply (template_neutral_level_recursive_accepts false); eassumption].
     all: try solve [eapply (template_neutral_level_recursive_accepts true); eassumption].
     all: try solve [eapply template_neutral_level_cases_accepts; eassumption].
     all: try discriminate left_ready; try discriminate right_ready.
     all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
     all: try solve [rw template_neutral_level_rels in computed; injection computed as same;
       apply Nat.eqb_eq in same; subst; sq; now apply cumul_Refl].
     all: try solve [
       lazymatch type of left with typing _ _ ?x _ =>
       lazymatch type of right with typing _ _ ?y _ =>
         destruct (template_neutral_level_global_spine_trace (trans_local Γ)
           (template_origin_head x) (template_origin_head y)
           (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
           eq_refl eq_refl shortcut computed) as [impossible _]; contradiction impossible
       end end].
     all: repeat match type of tags with
       | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
       end.
     all: try discriminate tags.
     all: try (unfold template_compare_neutral_level in computed; rw shortcut in computed; discriminate).
     all: repeat match goal with p : prim_val |- _ => destruct p as [? []] end.
     all: cbn [trans trans_prim template_syntactic_tag] in tags; try discriminate tags.
     all: unfold template_compare_neutral_level in computed; rw shortcut in computed; discriminate.
Qed.
End LevelNeutralAcceptance.

(** ** The level fact for the neutral comparison (obligation [neutral_level]
    of [TemplateConversionEngineVerdict], with the two extra clauses). *)
Theorem template_neutral_level_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 n head infer sort_of worker neutral :
 level_compare_regular (template_compare_with n worker) -> level_head_ready head ->
 level_heads Σ head -> level_readers Σ infer -> level_sorts Σ sort_of ->
 level_terms Σ (template_compare_with n worker) -> level_types Σ (template_compare_with n worker) ->
 level_neutrals Σ neutral -> level_neutral_shape Σ neutral -> level_bare_heads declarations infer ->
 level_shortcuts Σ (S n) ->
 level_neutrals Σ (template_compare_neutral_level declarations (template_universes Σ) n head infer sort_of worker neutral).
Proof.
 intros regular ready heads readers sorts terms types neutrals shape bare shortcuts Γ t u A B left right lr rr computed.
 eapply template_neutral_level_accepts; eassumption.
Qed.
