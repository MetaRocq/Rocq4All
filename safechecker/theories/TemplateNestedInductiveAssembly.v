From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Nested positivity feeds the existing constructor sort/projection checks and
    declaration assembly. Accepted execution is sound independently of a global
    termination argument for nested inspection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStagedEnvironment
 TemplateNestedInductiveCheck TemplateDirectInductiveCheck TemplateDirectInductiveAssembly TemplateDirectBlockConstructors
 TemplateDirectBlockPositivity TemplateDirectConstructorCheck TemplateDirectInductiveSorts
 TemplateDirectProjectionFields TemplateNestedPositivity TemplateNestedPositivityEvidence
 TemplateNestedPositivityExhaustiveEvidence TemplateNestedPositivityRawSoundness TemplateIndCheck PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelCore TemplateNestedInductiveCheck TemplateNestedPositivityLinks TemplateNestedPositivityEvidence.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.


Section Assembly.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc:GuardCheckerCorrect} (Σ:global_env_ext) kn md (wfAr:wf(arities_env Σ kn md)).

Theorem nested_finish_constructor_checks_sound i body raw datas checked
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas)
 (execution:direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
   (trans_inductive_signature body) raw datas true ↦ Some checked) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed=Some checked) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
     raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
 rename execution into finish.
 unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in finish.
 cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params
   TemplateDirectInductiveCheck.u trans_mutual_signature trans_inductive_signature signature_bodies signature_params
   signature_universes signature_finite signature_npars signature_sort signature_indices] in finish.
 rw ?length_map ?trans_local_length in finish. fold(abstract_ind_instance md) in finish.
 cbn [andb] in finish.
 fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ) in finish.
 destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
   (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 cbn [andb] in finish.
 destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
   (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
   md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
 2:{ destruct finish as [domain impossible]; discriminate(impossible domain). }
 destruct finish as [domain finished]. specialize(finished domain). cbn in finished.
 injection finished as same. subst checked.
 destruct (direct_nested_constructor_evidence_list Σ kn md i body _ datas wfAr
   (ind_relevance_compat bodyValid) evidence) as [cds [[constructors encoded] readback]].
 destruct (direct_finished_body_correct Σ kn md i body raw datas cds
   bodyValid encoded constructors readback sorts projections) as [[completed [[[[same formed'] erased] read] _]]].
 apply sq. exists completed. repeat split; assumption.
Qed.
End Assembly.
