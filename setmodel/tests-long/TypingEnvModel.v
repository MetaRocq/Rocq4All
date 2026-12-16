From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedDec GuardShape PositivityShape ModelAxioms.
From MetaRocq.SafeChecker Require PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShapeC ModelSatClos.
Require TypingAcceptanceDefs.

(** Run 289: the set model of the quoted PCUIC typing environment
    (the elaborated typing block over its declarations). *)
Module TypingEnvModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShapeC.ModelNestedShapeC Z C.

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

End TypingEnvModel.

