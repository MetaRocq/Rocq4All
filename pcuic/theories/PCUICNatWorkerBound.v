(* Distributed under the terms of the MIT license. *)
(** Types of the actual opaque recursive-bound maps in bounded Nat workers.
    This only checks proposition codes and application typing. It asserts no
    numerical fact from the existence of a Source proof. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatPredicates PCUICNatContinuations PCUICNatChoice PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICWeakeningTyp PCUICLiftSubst
 PCUICTelescopeType PCUICNatWorkerSignature PCUICAnnotatedSpine PCUICContextSubst
 PCUICCtxInst PCUICSubslet PCUICSubstCongr PCUICClosedTyp PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv.

Definition arithmetic_worker_recursive_order key order :=
 arithmetic_predicate_call key order (tRel 2) (tRel 3).
Definition arithmetic_worker_recursive_bound key bound :=
 arithmetic_predicate_call key bound (tRel 4) (literal_nat_next key (tRel 2)).
Definition arithmetic_worker_bound_context key bound order zero : context :=
 [vass arithmetic_proof_binder sSProp (arithmetic_worker_recursive_bound key bound);
  vass arithmetic_proof_binder sSProp (arithmetic_worker_recursive_order key order);
  vass arithmetic_proof_binder sSProp
    (arithmetic_predicate_call key bound zero (tRel 1));
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_worker_bound_result key bound subtract :=
 arithmetic_predicate_call key bound
  (arithmetic_call key subtract (tRel 5) (tRel 4)) (tRel 3).
Definition arithmetic_worker_bound_signature key bound order subtract zero :=
 it_mkProd_or_LetIn (arithmetic_worker_bound_context key bound order zero)
  sSProp (arithmetic_worker_bound_result key bound subtract).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp)
 (bound order subtract zero : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (order_typed : typing Σ [] order (arithmetic_predicate_binary_type key))
 (subtract_typed : typing Σ [] subtract (arithmetic_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key)).

Lemma arithmetic_worker_bound_context_wf :
 wf_local Σ (arithmetic_worker_bound_context key bound order zero).
Proof.
 pose proof (arithmetic_context view found [] localenv_nil) as x_context.
 pose proof (arithmetic_context view found _ x_context) as y_context.
 pose proof (arithmetic_context view found _ y_context) as fuel_context.
 pose proof (arithmetic_worker_nat_variable _ 1 fuel_context eq_refl) as y.
 assert (positive : typing Σ (skipn 3 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_predicate_call key bound zero (tRel 1)) (tSort sSProp)).
 { eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact fuel_context| | |exact y].
   - exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed fuel_context).
   - exact (weaken_ctx (wfΣ := wfΣ) _ fuel_context zero_typed). }
 pose proof (arithmetic_proof_context _ _ positive) as hy_context.
 pose proof (arithmetic_worker_nat_variable _ 2 hy_context eq_refl) as y'.
 pose proof (arithmetic_worker_nat_variable _ 3 hy_context eq_refl) as x'.
 assert (ordered : typing Σ (skipn 2 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_worker_recursive_order key order) (tSort sSProp)).
 { unfold arithmetic_worker_recursive_order.
   eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact hy_context| |exact y'|exact x'].
   exact (arithmetic_predicate_closed_function wfΣ _ _ order_typed hy_context). }
 pose proof (arithmetic_proof_context _ _ ordered) as hle_context.
 pose proof (arithmetic_worker_nat_variable _ 4 hle_context eq_refl) as x''.
 pose proof (arithmetic_worker_nat_variable _ 2 hle_context eq_refl) as fuel.
 pose proof (literal_rule_next_typing wfΣ _ key md view (tRel 2) hle_context found fuel) as successor.
 assert (bounded : typing Σ (skipn 1 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_worker_recursive_bound key bound) (tSort sSProp)).
 { unfold arithmetic_worker_recursive_bound.
   eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact hle_context| |exact x''|exact successor].
   exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed hle_context). }
 exact (arithmetic_proof_context _ _ bounded).
Qed.

Lemma arithmetic_worker_bound_result_sorted :
 typing Σ (arithmetic_worker_bound_context key bound order zero)
  (arithmetic_worker_bound_result key bound subtract) (tSort sSProp).
Proof.
 pose proof arithmetic_worker_bound_context_wf as local.
 pose proof (arithmetic_worker_nat_variable _ 5 local eq_refl) as x.
 pose proof (arithmetic_worker_nat_variable _ 4 local eq_refl) as y.
 pose proof (arithmetic_worker_nat_variable _ 3 local eq_refl) as fuel.
 pose proof (arithmetic_closed_function wfΣ _ _ subtract_typed local) as difference_function.
 pose proof (arithmetic_call_typing view found _ _ _ _ difference_function x y) as difference.
 unfold arithmetic_worker_bound_result.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact local| |exact difference|exact fuel].
 exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local).
Qed.

Lemma arithmetic_worker_bound_signature_sorted :
 typing Σ [] (arithmetic_worker_bound_signature key bound order subtract zero) (tSort sSProp).
Proof.
 pose proof arithmetic_worker_bound_context_wf as local.
 pose proof (type_it_mkProd_or_LetIn wfΣ
  (arithmetic_worker_bound_context key bound order zero) []
  (arithmetic_worker_bound_result key bound subtract) sSProp local
  arithmetic_worker_bound_result_sorted) as sorted.
 change (typing Σ [] (arithmetic_worker_bound_signature key bound order subtract zero)
  (tSort (it_sort_of_prod (arithmetic_worker_bound_context key bound order zero) sSProp))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_worker_bound_context key bound order zero) sSProp = sSProp).
 { unfold arithmetic_worker_bound_context;rewrite !it_sort_of_prod_cons.
   reflexivity. }
 now rewrite sorts in sorted.
Qed.
(** A typed map can be applied to independently checked arguments. The
    resulting proposition is obtained by genuine dependent substitution. *)
Definition arithmetic_worker_bound_apply mapper arguments :=
 mkApps mapper (app_spine (arithmetic_worker_bound_context key bound order zero)
  sSProp (arithmetic_worker_bound_result key bound subtract) arguments).

Lemma arithmetic_worker_bound_application Γ mapper arguments :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 subslet Σ Γ (List.rev arguments) (arithmetic_worker_bound_context key bound order zero) ->
 ∑ sigma, make_context_subst (List.rev (arithmetic_worker_bound_context key bound order zero))
   arguments [] = Some sigma ×
 typing Σ Γ (arithmetic_worker_bound_apply mapper arguments)
  (subst0 sigma (arithmetic_worker_bound_result key bound subtract)).
Proof.
 intros local typed supplied.
 pose proof arithmetic_worker_bound_context_wf as source.
 pose proof (wf_local_weaken (wfΣ := wfΣ) local source) as extended.
 assert (walk : ctx_inst (typing Σ) Γ arguments
  (List.rev (arithmetic_worker_bound_context key bound order zero))).
 { eapply (ctx_inst_of_smash (wfΣ := wfΣ));[exact extended| |exact supplied].
   pose proof (subslet_length supplied) as count.
   rewrite List.length_rev in count.
   change (List.length arguments = 6) in count.
   change (List.length arguments = 6). exact count. }
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as function.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local arithmetic_worker_bound_signature_sorted) as sorted.
 pose proof (type_app_spine_tel (wfΣ := wfΣ) Γ
  (List.rev (arithmetic_worker_bound_context key bound order zero)) sSProp
  (arithmetic_worker_bound_result key bound subtract) [] arguments mapper (tSort sSProp)) as application.
 rewrite subst_telescope_empty List.rev_involutive subst_empty in application.
 exact (application walk function sorted).
Qed.
Lemma arithmetic_worker_bound_point Γ mapper x y fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 subslet Σ Γ [hf;hle;hy;fuel;y;x] (arithmetic_worker_bound_context key bound order zero) ->
 typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (arithmetic_call key subtract x y) fuel).
Proof.
 intros local typed supplied.
 destruct (arithmetic_worker_bound_application Γ mapper [x;y;fuel;hy;hle;hf]
  local typed supplied) as [sigma [calculated applied]].
 change (Some [hf;hle;hy;fuel;y;x] = Some sigma) in calculated.
 injection calculated as <-.
 assert (bound_same : subst0 [hf;hle;hy;fuel;y;x] bound = bound).
 { rewrite subst0_inst. apply inst_closed0. exact (subject_closed bound_typed). }
 assert (subtract_same : subst0 [hf;hle;hy;fuel;y;x] subtract = subtract).
 { rewrite subst0_inst. apply inst_closed0. exact (subject_closed subtract_typed). }
 cbn [arithmetic_worker_bound_result arithmetic_predicate_call arithmetic_call
  arithmetic_apply arithmetic_unary_type arithmetic_predicate_unary_type
  literal_nat_type subst0 subst List.map] in applied.
 rw bound_same subtract_same in applied.
 change (typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (arithmetic_call key subtract
   (lift0 0 x) (lift0 0 y)) (lift0 0 fuel))) in applied.
 rw !lift0_p in applied.
 exact applied.
Qed.
End Typing.
