(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PElim Require PElimEnvironmentTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityLinks.
From MetaRocq.SafeChecker Require TemplateConversionLazyDeltaCorrectness.
From MetaRocq.Recursion.Specification Require Import TemplatePositivityCoincideSpecification.
From Partial Require Import Util Partial PFix.

(** Accept exactly one inductive component with no constructors. *)
Definition singleton_constructor_free {body ctor : Type}
    (constructors : body -> list ctor) (bodies : list body) : bool :=
  match bodies with
  | [component] =>
    match constructors component with [] => true | _ :: _ => false end
  | _ => false
  end.

Definition empty_positivity_checker (_ : global_env_ext) (_ : kername)
    (mib : mutual_inductive_body) : bool :=
  singleton_constructor_free ind_ctors mib.(ind_bodies).

Definition empty_positivity_criterion : PositivityCriterion :=
  positivity_criterion_of_bool empty_positivity_checker.

Definition pelim_empty_positivity_checker
    (_ : PElimAst.PElimEnvironment.global_env_ext) (_ : kername)
    (mib : PElimAst.PElimEnvironment.mutual_inductive_body) : bool :=
  singleton_constructor_free PElimAst.PElimEnvironment.ind_ctors
    mib.(PElimAst.PElimEnvironment.ind_bodies).

Definition pelim_empty_positivity_criterion :
    PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion :=
  PElimEnvironmentTyping.PElimGlobalMaps.positivity_criterion_of_bool
    pelim_empty_positivity_checker.

Definition template_empty_positivity_checker : nested_positivity_check :=
  fun _ _ _ mib => p_ret
    (singleton_constructor_free Ast.Env.ind_ctors mib.(Ast.Env.ind_bodies)).

#[export] Instance empty_positivity_stable :
    @PositivityStable empty_positivity_criterion.
Proof. constructor. intros Σ Σ' φ kn mib _ positive. exact positive. Qed.

#[export] Instance pelim_empty_positivity_stable :
    @PElimEnvironmentTyping.PElimGlobalMaps.PositivityStable pelim_empty_positivity_criterion.
Proof. constructor. intros Σ Σ' φ kn mib _ positive. exact positive. Qed.

(** Declaration translation preserves the number of components and constructors. *)
Lemma translated_singleton_constructor_free kn mib template_mib :
  trans_minductive_body kn mib = Some template_mib ->
  singleton_constructor_free Ast.Env.ind_ctors template_mib.(Ast.Env.ind_bodies) =
  singleton_constructor_free ind_ctors mib.(ind_bodies).
Proof.
  unfold trans_minductive_body.
  remember (map_option_out _) as translated_bodies eqn:translated.
  destruct translated_bodies as [bodies|]; [|discriminate].
  intros [= <-]. cbn.
  symmetry in translated.
  pose proof (map_option_out_length _ _ translated) as sizes.
  rewrite length_map in sizes.
  destruct (ind_bodies mib) as [|body [|next rest]] eqn:components;
    destruct bodies as [|template_body [|template_next template_rest]];
    cbn in sizes; try discriminate; try reflexivity.
  cbn in translated.
  unfold trans_one_ind_body in translated.
  destruct (ind_kelim body); cbn in translated; [|discriminate].
  injection translated as <-.
  unfold singleton_constructor_free. cbn. now destruct (ind_ctors body).
Qed.

Lemma empty_positivity_coincides :
    template_positivity_coincides empty_positivity_criterion template_empty_positivity_checker.
Proof.
  intros Σ declarations kn mib template_mib _ translated.
  unfold template_empty_positivity_checker.
  rewrite (translated_singleton_constructor_free _ _ _ translated).
  change ((p_ret (empty_positivity_checker Σ kn mib) ↦ true) <->
    ∥ Box (empty_positivity_checker Σ kn mib = true) ∥).
  split.
  - intro accepted. apply sq, box.
    exact (TemplateConversionLazyDeltaCorrectness.TemplateLazyDeltaCorrectness.hasdef_ret_inv _ _ accepted).
  - intros [[accepted]]. rewrite accepted. apply hasdef_ret.
Qed.
