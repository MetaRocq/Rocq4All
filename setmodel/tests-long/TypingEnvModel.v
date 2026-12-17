From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedDec GuardShape PositivityShape ModelAxioms.
From MetaRocq.SafeChecker Require PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShapeC ModelSatClos.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec NestedDirectConsistency.
Require TypingAcceptanceDefs.

(** Run 289: the set model of the quoted PCUIC typing environment
    (the elaborated typing block over its declarations). *)
Module TypingEnvModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedDirectConsistency.NestedDirectConsistencyCore Z C.

Definition tyenv : global_declarations :=
  (TypingAcceptanceDefs.kn, InductiveDecl TypingAcceptanceDefs.md) :: TypingAcceptanceDefs.rest.
Definition tyunivs : ContextSet.t := PCUICNativeTypingData.typing_environment.(universes).

Lemma tyenv_chk : (let '(co, no, _) := env_chk (snd tyunivs) tyenv in co && no) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Time Qed.

Lemma tyenv_okb : cont_okbA (valtC (snd tyunivs)) (Some (snd tyunivs)) tyenv /\ nested_env_okcb (snd tyunivs) tyenv.
Proof.
  have h := tyenv_chk. rewrite env_chk_spec in h. apply andb_prop in h as [hc hn]. split; [exact hc|exact hn].
Qed.

Theorem typing_env_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) :
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs tyunivs ->
  on_global_decls (lift_typing typing) tyunivs Retroknowledge.empty tyenv ->
  axioms_ok P tyenv ->
  env_model (mk_global_env tyunivs tyenv Retroknowledge.empty).
Proof.
  intros hval hu hd hax. destruct tyenv_okb as [hc hn].
  exact (env_model_wf_nestedc P tyunivs Retroknowledge.empty tyenv eq_refl hval hu hd hc hn hax).
Qed.

(** Run 291: consistency of the quoted typing environment through the direct
    route ([direct_consistency_gen], [direct_empty_inductive]), from the same
    evaluation [tyenv_chk]. *)
Definition tyΣ : global_env := mk_global_env tyunivs tyenv Retroknowledge.empty.

Lemma tyenv_direct_okb : direct_okb tyΣ = true.
Proof.
  (* no [simpl]: it would unfold [tyenv] and evaluate the check *)
  destruct tyenv_okb as [hc hn].
  change ((cont_okbA (valtC (snd tyunivs)) (Some (snd tyunivs)) tyenv && nested_env_okcb (snd tyunivs) tyenv) = true).
  exact (andb_true_intro (conj hc hn)).
Qed.

Theorem typing_env_consistency {cf : checker_flags} (φ : universes_decl) na s t :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (tyΣ, φ) ->
  axiom_free tyΣ -> Sort.is_propositional s = true ->
  @typing cf structural_guard_checker (tyΣ, φ) [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof. intros hwf haf. exact (direct_consistency_gen (tyΣ, φ) na s t eq_refl hwf haf tyenv_direct_okb). Qed.

Theorem typing_env_empty_inductive {cf : checker_flags} (φ : universes_decl) ind u args t mdecl idecl :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (tyΣ, φ) ->
  axiom_free tyΣ -> declared_inductive tyΣ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker (tyΣ, φ) [] t (tInd ind u args) -> False.
Proof. intros hwf haf. exact (direct_empty_inductive (tyΣ, φ) ind u args t mdecl idecl eq_refl hwf haf tyenv_direct_okb). Qed.

End TypingEnvModel.

