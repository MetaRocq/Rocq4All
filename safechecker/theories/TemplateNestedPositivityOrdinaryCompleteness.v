(* Distributed under the terms of the MIT license. *)
(** The nested worker preserves acceptance of ordinary positive constructors. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
 PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityReductionSimulation TemplateDirectPositivity TemplateDirectPositivityCompleteness
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateBlockReadback
 TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
 PCUICPositivityTypedReduction PCUICPositivityStaged PCUICPositivityReduce PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Lemma nested_raw_closed_mkApps depth f args :
 Ast.closedn depth (Ast.mkApps f args)=Ast.closedn depth f && forallb (Ast.closedn depth) args.
Proof.
 destruct args as [|a args]; [cbn; now rw Bool.andb_true_r|].
 destruct f; cbn; try reflexivity. rw forallb_app. now rw Bool.andb_assoc.
Qed.

Lemma nested_trans_closed t : forall depth, closedn depth t -> Ast.closedn depth (trans t).
Proof.
 induction t using term_forall_list_ind; intros depth closed;
 cbn[trans closedn Ast.closedn] in *;
 try rw nested_raw_closed_mkApps;
 cbn[Ast.closedn] in *;
 unfold test_def,TemplateBasicAst.test_def in *;
 autorewrite with map in *;
 repeat (rtoProp; cbn in *; solve_all); try easy.
 - unfold test_predicate_k in H. unfold Ast.test_predicate; cbn.
   autorewrite with map. repeat(rtoProp; cbn in *; solve_all); auto.
 - unfold test_branch_k in *. repeat(rtoProp; cbn in *; solve_all); auto.
 - destruct p as [tag value]. destruct value; cbn in *;
   autorewrite with map in *; repeat(rtoProp; cbn in *; solve_all); auto.
Qed.

Lemma nested_absent_trans kn Γ t (absent:no_block_occ kn Γ t) :
 nested_template_absent kn #|Γ| (trans t)=true.
Proof.
 unfold no_block_occ in absent. apply andb_and in absent as [closed free].
 unfold nested_template_absent. rw no_ind_occ_trans free Bool.andb_true_r.
 now apply nested_trans_closed.
Qed.

Lemma nested_inductive_reduct_none declarations t ind u args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args)) :
 direct_positivity_reduct declarations t=None.
Proof.
 destruct t; cbn[AstUtils.decompose_app] in shape; try discriminate.
 all: inversion shape; subst; reflexivity.
Qed.

Section Completeness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations)
 (kn:kername) (md:mutual_inductive_body).

Lemma nested_free_arguments Γ args (free:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term)) args) :
 forallb(nested_template_absent kn #|Γ|)(map trans args)=true.
Proof.
 induction free as [|a args [free] rest ih]; [reflexivity|].
 cbn. rw (nested_absent_trans _ _ _ free) ih. reflexivity.
Qed.

End Completeness.
