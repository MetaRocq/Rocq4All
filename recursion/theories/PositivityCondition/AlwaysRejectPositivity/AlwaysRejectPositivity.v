(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import ssreflect.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCompleteness.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Import TemplatePositivityCoincideSpecification.

Import PCUICEnvironment.

(** Reject every candidate constructor, independently of its syntax. *)
Definition always_reject_positivity_checker : pcuic_positivity_checker :=
  fun _ _ _ _ _ => false.

Definition always_reject_positivity_criterion : PositivityCriterion :=
  constructor_positivity_criterion_of_bool always_reject_positivity_checker.

(** The block passes precisely when there are no constructors. *)
Definition template_always_reject_positivity_checker : template_positivity_checker :=
  fun _ _ mib => forallb (fun body => forallb (fun _ => false) body.(Ast.Env.ind_ctors))
    mib.(Ast.Env.ind_bodies).

(** The block check is independent of the environment. *)
#[export] Instance always_reject_positivity_stable :
    @PositivityStable always_reject_positivity_criterion.
Proof.
  constructor.
  intros Σ Σ' φ kn mib agreement accepted. exact accepted.
Qed.

Lemma always_reject_positivity_coincides {cf : checker_flags} {gc : GuardChecker} :
    template_positivity_coincides
      always_reject_positivity_criterion template_always_reject_positivity_checker.
Proof.
  intros Σ template_Σ kn mib raw.
  cbn zeta. intros _ translated _ _ _.
  pose proof (direct_translated_bodies kn mib raw translated) as related.
  assert (checks : forall i,
    forallb (fun body => forallb (fun _ => false) body.(Ast.Env.ind_ctors)) raw.(Ast.Env.ind_bodies) =
    alli (check_inductive_body (fun _ _ => false)) i mib.(ind_bodies)).
  { clear -related. intro i. induction related as [|p t ps ts head tail ih] in i |- *; cbn; auto.
    unfold trans_one_ind_body in head. destruct p.(ind_kelim); [|discriminate].
    injection head as <-. unfold check_inductive_body. cbn.
    now rw forallb_map (ih (S i)). }
  unfold template_always_reject_positivity_checker.
  rewrite (checks 0).
  exact (check_mutual_inductive_body_spec (fun _ _ => false) mib).
Qed.
