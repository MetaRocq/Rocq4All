(* Distributed under the terms of the MIT license. *)
(** Check the actual recursive-bound map with the frozen reference checker.
    Accepted proof typing supplies no numerical inequality by reflection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatWorkerBound.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionFoundations
 TemplateConversionSplitInferred TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_recursive_bound_type ind bound order subtract zero :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
   (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
    (Ast.tProd arithmetic_proof_binder (arithmetic_raw_call bound zero (Ast.tRel 1))
     (Ast.tProd arithmetic_proof_binder (arithmetic_raw_call order (Ast.tRel 2) (Ast.tRel 3))
      (Ast.tProd arithmetic_proof_binder
       (arithmetic_raw_call bound (Ast.tRel 4)
        (Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 2]))
       (arithmetic_raw_call bound
        (arithmetic_raw_call subtract (Ast.tRel 5) (Ast.tRel 4)) (Ast.tRel 3))))))).
Definition arithmetic_recursive_bound_check declarations universes valid_sort valid_instance
 ind bound order subtract zero raw_mapper :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_mapper [])
  (arithmetic_raw_recursive_bound_type ind bound order subtract zero).

Lemma arithmetic_recursive_bound_type_erasure key bound order subtract zero :
 trans (arithmetic_worker_bound_signature key bound order subtract zero) =
 arithmetic_raw_recursive_bound_type (mkInd key 0)
  (trans bound) (trans order) (trans subtract) (trans zero).
Proof.
 unfold arithmetic_worker_bound_signature,arithmetic_worker_bound_context,
  arithmetic_worker_recursive_order,arithmetic_worker_recursive_bound,
  arithmetic_worker_bound_result,arithmetic_raw_recursive_bound_type,
  arithmetic_predicate_call,arithmetic_call,arithmetic_apply,
  arithmetic_raw_call,arithmetic_raw_nat,literal_nat_next.
 cbn [PCUICEnvironment.it_mkProd_or_LetIn PCUICEnvironment.mkProd_or_LetIn List.fold_left
  trans literal_nat_type arithmetic_unary_type PCUICEnvironment.vass vass
  decl_body decl_type decl_name decl_sort fst snd].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bound order subtract zero : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (order_typed : typing Σ [] order (arithmetic_predicate_binary_type key))
 (subtract_typed : typing Σ [] subtract (arithmetic_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key))
 (valid_sort : sort -> bool)
 valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 (sprop_valid : wf_sort Σ sSProp).

Lemma arithmetic_recursive_bound_check_correct raw_mapper :
 exists result,
 arithmetic_recursive_bound_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans bound) (trans order) (trans subtract) (trans zero) raw_mapper ↦ result /\
 match result with
 | Some _ => ∥ ∑ mapper, typing Σ [] mapper
     (arithmetic_worker_bound_signature key bound order subtract zero) * (trans mapper = raw_mapper) ∥
 | None => True
 end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 pose proof (arithmetic_worker_bound_signature_sorted wfΣ view found sprop_valid
  bound order subtract zero bound_typed order_typed subtract_typed zero_typed) as sorted.
 unfold arithmetic_recursive_bound_check.
 rewrite <- arithmetic_recursive_bound_type_erasure.
 eapply direct_check_correct with (Γ := [])
  (A := arithmetic_worker_bound_signature key bound order subtract zero) (s := sSProp);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison|exact sorted|].
 exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances [] raw_mapper localenv_nil).
Qed.
End Correctness.

(** Complete annotated applications erase to the actual six supplied arguments;
    none of the proof arguments is evaluated. *)
Lemma arithmetic_recursive_bound_application_erasure key bound order subtract zero
 mapper x y fuel hy hle hf :
 PCUICToTemplate.trans
  (arithmetic_worker_bound_apply (key := key) bound order subtract zero mapper [x;y;fuel;hy;hle;hf]) =
 Ast.mkApps (PCUICToTemplate.trans mapper)
  [PCUICToTemplate.trans x;PCUICToTemplate.trans y;PCUICToTemplate.trans fuel;
   PCUICToTemplate.trans hy;PCUICToTemplate.trans hle;PCUICToTemplate.trans hf].
Proof.
 unfold arithmetic_worker_bound_apply, arithmetic_worker_bound_context,
  PCUICEnvironment.app_spine.
 cbn [PCUICEnvironment.app_spine_tel List.rev List.app PCUICEnvironment.vass vass
  decl_body decl_type decl_name decl_sort mkApps PCUICAst.mkApp PCUICTerm.mk_app_annot
  PCUICToTemplate.trans aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
