(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodDcons.v — urp-u7op: the op fact [H_dcons] of [ValueTreeDomain]'s interface
    (the constructor-head analogue of [H_dproj_spec]'s first conjunct), for the lazy instance.
    Gate [lazy/gates/WP-urp-u7op.md].

    The proof is [ValueTreeGoodOps.H_dproj_ok]'s first conjunct with the head [HConstruct i k u]:
    the tree's view is the fuelled view at a refuelled program ([ValueTreeGoodOps.view_head]),
    whose declaration lookup is the template environment's ([VGDecl.vdecl_of_eq], the fuelled
    [L.decl_of_eq]).  Premise: [refuel Q] only. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec VGInstance VGReduct.
From MetaRocq.Lazy Require ValueTreeVerdict ValueTreeDomain ValueTreeGood ValueTreeGoodOps ValueTreeOps VGView VGDecl.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Import ListNotations.

Section Dcons.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation wit := (rwit (Σ := Σ) (declarations := declarations) Q).

Theorem H_dcons_ok : ValueTreeDomain.H_dcons_spec Q wit.
Proof.
  intros Γ w r hK Hw Ht i k u Eh md id Ed. pose proof (rwit_ctx Hw) as Hc.
  rewrite (ValueTreeGoodOps.wit_decls Q Γ w r Hw).
  pose proof (ValueTreeGoodOps.view_head Q Hrf w hK Ht ltac:(rewrite Eh; discriminate)) as Ev. rewrite Eh in Ev.
  unfold vdecl_ind_g in Ed. change (ot_decl_of otree P w) with (pdecl_of P w) in Ed. rewrite ValueTreeOps.pdecl_of_eq in Ed.
  destruct (VGDecl.vdecl_of_eq Q Γ w _ _ (inductive_mind i) Hc Ev eq_refl) as [r0 Er]. rewrite Er in Ed.
  unfold TemplateConversion.template_inductive.
  destruct (TemplateConversion.template_lookup declarations (inductive_mind i)) as [[cb|md']|]; cbn in Ed |- *; try discriminate.
  destruct (nth_error (Ast.Env.ind_bodies md') (inductive_ind i)) as [id'|] eqn:En; cbn in Ed; [|discriminate].
  injection Ed as E1 E2. subst md' id'. reflexivity.
Qed.

(** The [gwit] reading ([wit := ValueTreeGood.gwit Q]): the premise is only used as [rwit]. *)
Theorem H_dcons_ok_g : ValueTreeDomain.H_dcons_spec Q (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Proof. exact (ValueTreeDomain.H_dcons_sub Q _ wit (ValueTreeGood.gwit_rwit Q) H_dcons_ok). Qed.

End Dcons.
