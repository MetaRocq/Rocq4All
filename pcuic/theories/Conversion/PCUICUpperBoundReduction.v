(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICUpperBoundEquality PCUICUpperBoundTyping PCUICUpperBoundContext
  PCUICUpperBoundConversion.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

(** Contextual beta reduction for every field of the supported fragment,
    including dependent type annotations. Stored bounds stay unchanged. *)
Inductive upper_step : term -> term -> Prop :=
| ur_beta na sa sb A B nb ra rb C D t u :
    upper_step (tApp na sa sb A B (tLambda nb ra rb C D t) u) (subst10 u t)
| ur_prod_domain na sa sb A A' B : upper_step A A' ->
    upper_step (tProd na sa sb A B) (tProd na sa sb A' B)
| ur_prod_codomain na sa sb A B B' : upper_step B B' ->
    upper_step (tProd na sa sb A B) (tProd na sa sb A B')
| ur_lambda_domain na sa sb A A' B t : upper_step A A' ->
    upper_step (tLambda na sa sb A B t) (tLambda na sa sb A' B t)
| ur_lambda_codomain na sa sb A B B' t : upper_step B B' ->
    upper_step (tLambda na sa sb A B t) (tLambda na sa sb A B' t)
| ur_lambda_body na sa sb A B t t' : upper_step t t' ->
    upper_step (tLambda na sa sb A B t) (tLambda na sa sb A B t')
| ur_app_domain na sa sb A A' B f u : upper_step A A' ->
    upper_step (tApp na sa sb A B f u) (tApp na sa sb A' B f u)
| ur_app_codomain na sa sb A B B' f u : upper_step B B' ->
    upper_step (tApp na sa sb A B f u) (tApp na sa sb A B' f u)
| ur_app_function na sa sb A B f f' u : upper_step f f' ->
    upper_step (tApp na sa sb A B f u) (tApp na sa sb A B f' u)
| ur_app_argument na sa sb A B f u u' : upper_step u u' ->
    upper_step (tApp na sa sb A B f u) (tApp na sa sb A B f u').

Lemma upper_step_conversion {Σ t u} : upper_step t u -> upper_conversion Σ t u.
Proof.
  intro step. induction step.
  - apply uc_beta.
  - apply uc_prod; auto using uc_refl.
  - apply uc_prod; auto using uc_refl.
  - apply uc_lambda; auto using uc_refl.
  - apply uc_lambda; auto using uc_refl.
  - apply uc_lambda; auto using uc_refl.
  - apply uc_app; auto using uc_refl.
  - apply uc_app; auto using uc_refl.
  - apply uc_app; auto using uc_refl.
  - apply uc_app; auto using uc_refl.
Qed.

Section Preservation.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The assigned type is preserved literally. In a dependent application the
    new natural result type is converted back to the old, well-sorted one. *)
Theorem upper_typing_step {Γ t T} : upper_typing Σ Γ t T ->
  forall u, upper_step t u -> upper_wf_context Σ Γ -> upper_typing Σ Γ u T.
Proof.
  intro typed. induction typed as
    [Γ i A look | Γ s sorted
    | Γ na sa sb A B rel dom IHdom cod IHcod
    | Γ na sa sb A B t rel dom IHdom cod IHcod body IHbody
    | Γ na sa sb A B f a rel dom IHdom cod IHcod fn IHfn arg IHarg
    | Γ t s s' typed IHtyped order sorted
    | Γ t A B s typed IHtyped target IHtarget equal
    | Γ t A B s typed IHtyped target IHtarget ordered]; intros v step valid.
  - inversion step.
  - inversion step.
  - inversion step; subst.
    + assert (newdom : upper_typing Σ Γ A' (tSort sa)) by (eapply IHdom; eassumption).
      eapply ut_prod; [exact rel|exact newdom|].
      eapply upper_typing_change_domain; [exact dom|apply upper_step_conversion; eassumption|exact cod].
    + eapply ut_prod; [exact rel|exact dom|].
      eapply IHcod; [eassumption|constructor; assumption].
  - inversion step; subst.
    + assert (newdom : upper_typing Σ Γ A' (tSort sa)) by (eapply IHdom; eassumption).
      eapply ut_convert.
      * eapply ut_lambda; [exact rel|exact newdom| |].
        { eapply upper_typing_change_domain; [exact dom|apply upper_step_conversion; eassumption|exact cod]. }
        eapply upper_typing_change_domain; [exact dom|apply upper_step_conversion; eassumption|exact body].
      * eapply ut_prod; eassumption.
      * apply uc_prod; [reflexivity|apply uc_sym, upper_step_conversion; eassumption|apply uc_refl].
    + assert (newcod : upper_typing Σ (Γ ,, vass na sa A) B' (tSort sb)).
      { eapply IHcod; [eassumption|constructor; assumption]. }
      eapply ut_convert.
      * eapply ut_lambda; [exact rel|exact dom|exact newcod|].
        eapply ut_convert; [exact body|exact newcod|apply upper_step_conversion; eassumption].
      * eapply ut_prod; eassumption.
      * apply uc_prod; [reflexivity|apply uc_refl|apply uc_sym, upper_step_conversion; eassumption].
    + eapply ut_lambda; [exact rel|exact dom|exact cod|].
      eapply IHbody; [eassumption|constructor; assumption].
  - inversion step; subst.
    + eapply upper_typing_beta. eapply ut_app; eassumption.
    + assert (newdom : upper_typing Σ Γ A' (tSort sa)) by (eapply IHdom; eassumption).
      assert (newcod : upper_typing Σ (Γ ,, vass na sa A') B (tSort sb)).
      { eapply upper_typing_change_domain; [exact dom|apply upper_step_conversion; eassumption|exact cod]. }
      eapply ut_app; [exact rel|exact newdom|exact newcod| |].
      * eapply ut_convert; [exact fn|eapply ut_prod; eassumption|].
        apply uc_prod; [reflexivity|apply upper_step_conversion; eassumption|apply uc_refl].
      * eapply ut_convert; [exact arg|exact newdom|apply upper_step_conversion; eassumption].
    + assert (newcod : upper_typing Σ (Γ ,, vass na sa A) B' (tSort sb)).
      { eapply IHcod; [eassumption|constructor; assumption]. }
      eapply ut_convert.
      * eapply ut_app; [exact rel|exact dom|exact newcod| |exact arg].
        eapply ut_convert; [exact fn|eapply ut_prod; eassumption|].
        apply uc_prod; [reflexivity|apply uc_refl|apply upper_step_conversion; eassumption].
      * exact (upper_sorting_substitution1 cod arg).
      * unfold subst10. sigma. apply upper_conversion_substitution, uc_sym, upper_step_conversion. eassumption.
    + eapply ut_app; [exact rel|exact dom|exact cod| |exact arg].
      eapply IHfn; eassumption.
    + assert (newarg : upper_typing Σ Γ u' A) by (eapply IHarg; eassumption).
      eapply ut_convert.
      * eapply ut_app; [exact rel|exact dom|exact cod|exact fn|exact newarg].
      * exact (upper_sorting_substitution1 cod arg).
      * eapply upper_typing_substitution_congruence1; [exact cod|].
        apply uc_sym, upper_step_conversion. eassumption.
  - eapply ut_promote; [eapply IHtyped; eassumption|exact order|exact sorted].
  - eapply ut_convert; [eapply IHtyped; eassumption|exact target|exact equal].
  - eapply ut_subsume; [eapply IHtyped; eassumption|exact target|exact ordered].
Qed.
End Preservation.

Lemma upper_step_substitution {t u} : upper_step t u ->
  forall σ, upper_step t.[σ] u.[σ].
Proof.
  intro step. induction step; intro σ; cbn [inst]; try rw !up_Up.
  - rw upper_inst_beta. apply ur_beta.
  - apply ur_prod_domain, IHstep.
  - apply ur_prod_codomain, IHstep.
  - apply ur_lambda_domain, IHstep.
  - apply ur_lambda_codomain, IHstep.
  - apply ur_lambda_body, IHstep.
  - apply ur_app_domain, IHstep.
  - apply ur_app_codomain, IHstep.
  - apply ur_app_function, IHstep.
  - apply ur_app_argument, IHstep.
Qed.

Inductive upper_steps : term -> term -> Prop :=
| urs_refl t : upper_steps t t
| urs_cons t u v : upper_step t u -> upper_steps u v -> upper_steps t v.

Lemma upper_steps_trans {t u v} : upper_steps t u -> upper_steps u v -> upper_steps t v.
Proof. intros steps rest. induction steps; eauto using urs_cons. Qed.

Lemma upper_steps_conversion {Σ t u} : upper_steps t u -> upper_conversion Σ t u.
Proof. intro steps. induction steps; eauto using uc_refl, uc_trans, upper_step_conversion. Qed.

Lemma upper_steps_substitution {t u} : upper_steps t u ->
  forall σ, upper_steps t.[σ] u.[σ].
Proof. intro steps. induction steps; intro σ; eauto using urs_refl, urs_cons, upper_step_substitution. Qed.

(** A declaration's type may reduce at any depth in the assumption context. *)
Inductive upper_context_step : context -> context -> Prop :=
| urc_domain Γ na s A A' : upper_step A A' ->
    upper_context_step (Γ ,, vass na s A) (Γ ,, vass na s A')
| urc_prefix Γ Δ na s A : upper_context_step Γ Δ ->
    upper_context_step (Γ ,, vass na s A) (Δ ,, vass na s A).

Section ContextualPreservation.
Context {cf : checker_flags} {Σ : global_env_ext}.

Theorem upper_typing_steps {Γ t A} : upper_typing Σ Γ t A ->
  forall u, upper_steps t u -> upper_wf_context Σ Γ -> upper_typing Σ Γ u A.
Proof.
  intros typed u steps. revert typed. induction steps; intros typed valid; [exact typed|].
  apply IHsteps; [eapply upper_typing_step; eassumption|exact valid].
Qed.

Theorem upper_typing_reduce_type {Γ t A B} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> upper_steps A B -> upper_typing Σ Γ t B.
Proof.
  intros typed valid steps. destruct (upper_typing_validity typed valid) as [s sorted].
  eapply ut_convert; [exact typed|eapply upper_typing_steps; eassumption|].
  apply upper_steps_conversion. exact steps.
Qed.

Theorem upper_typed_reduction {Γ t A u B} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> upper_steps t u -> upper_steps A B ->
  upper_typed_conversion (Σ := Σ) Γ t A u B.
Proof.
  intros typed valid terms types. constructor.
  - exact typed.
  - eapply upper_typing_reduce_type; [eapply upper_typing_steps; eassumption|exact valid|exact types].
  - apply upper_steps_conversion. exact terms.
  - apply upper_steps_conversion. exact types.
Qed.

Theorem upper_context_step_conversion {Γ Δ} : upper_context_step Γ Δ ->
  upper_wf_context Σ Γ -> upper_context_conversion (Σ := Σ) Γ Δ.
Proof.
  intro step. induction step; intro valid; inversion valid; subst.
  - econstructor; try eassumption; try reflexivity.
    + apply upper_context_conversion_refl. assumption.
    + eapply upper_typing_step; eassumption.
    + apply upper_step_conversion. assumption.
  - pose proof (IHstep ltac:(assumption)) as equal.
    econstructor; try eassumption; try reflexivity.
    + eapply upper_typing_context_conversion; eassumption.
    + apply uc_refl.
Qed.

Corollary upper_context_step_valid {Γ Δ} : upper_context_step Γ Δ ->
  upper_wf_context Σ Γ -> upper_wf_context Σ Δ.
Proof.
  intros step valid. exact (proj2 (upper_context_conversion_valid (upper_context_step_conversion step valid))).
Qed.

Theorem upper_typing_reduce_context {Γ Δ t A} : upper_context_step Γ Δ ->
  upper_wf_context Σ Γ -> upper_typing Σ Γ t A -> upper_typing Σ Δ t A.
Proof.
  intros step valid. apply upper_typing_context_conversion, upper_context_step_conversion; assumption.
Qed.

Corollary upper_typing_reduce_all {Γ Δ t u A B} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> upper_context_step Γ Δ -> upper_steps t u -> upper_steps A B ->
  upper_typing Σ Δ u B.
Proof.
  intros typed valid contexts terms types.
  eapply upper_typing_reduce_type.
  - eapply upper_typing_steps; [eapply upper_typing_reduce_context; eassumption|exact terms|].
    eapply upper_context_step_valid; eassumption.
  - eapply upper_context_step_valid; eassumption.
  - exact types.
Qed.
End ContextualPreservation.
