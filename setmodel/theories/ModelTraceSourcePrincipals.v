(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTracePrincipal.

(** The principal invariant for ALL source heads, including global lookup,
    cases, projections and recursive blocks. This bridge is conditional on
    semantic equality of the actual conversion edges: it is NOT the missing
    full soundness theorem or an extra semantic assumption on the checker. *)
Module ModelTraceSourcePrincipals (Import Z : IZFU).
Include ModelTracePrincipal.ModelTracePrincipal Z.
Import L.
Set Default Goal Selector "!".

Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context (Σ : global_env_ext) (g : genv).

Fixpoint chain_semantics {Γ A B} (path : Chain Σ Γ A B) : SProp :=
  match path with
  | chain_nil _ => TrueS
  | chain_cons A B _ step tail => equal Σ g Γ A B ∧ chain_semantics tail
  | chain_raise _ _ _ _ _ _ _ tail => chain_semantics tail
  | chain_lower _ _ _ _ _ _ _ tail => chain_semantics tail
  end.

Lemma chain_semantics_equal Γ A B (path : Chain Σ Γ A B) :
  chain_semantics path -> equal Σ g Γ A B.
Proof.
  induction path as [A|A B C step path IH|A s s' C h w l path IH|A s s' C h w l path IH]; cbn.
  - intros _ v γ hv hγ. reflexivity.
  - intros [first rest] v γ hv hγ.
    exact (trans (first v γ hv hγ) (IH rest v γ hv hγ)).
  - intros rest v γ hv hγ. exact (IH rest v γ hv hγ).
  - intros rest v γ hv hγ. exact (IH rest v γ hv hγ).
Qed.

Definition source_principal Γ t T : SProp := forall A,
  head_type Σ Γ t A -> equal Σ g Γ T A.

Lemma principal_from_head_chain (wfΣ : wf Σ) Γ t T A
    (head : head_type Σ Γ t A) (path : Chain Σ Γ A T) :
  chain_semantics path -> source_principal Γ t T.
Proof.
  intros edges B other.
  pose proof (head_type_unique wfΣ head other) as same. subst B.
  exact (equal_symmetric Σ g Γ A T (chain_semantics_equal Γ A T path edges)).
Qed.

Lemma chain_semantics_from_conversions
    (edges : forall Γ t u T, Σ ⨾ Γ ⊢ t ≡ u : T -> equal Σ g Γ t u)
    Γ A B (path : Chain Σ Γ A B) : chain_semantics path.
Proof.
  induction path as [A|A B C step path IH|A s s' C h w l path IH|A s s' C h w l path IH]; cbn.
  - exact ttS.
  - split; [destruct step as [level proof]; exact (edges _ _ _ _ proof) | exact IH].
  - exact IH.
  - exact IH.
Qed.

Lemma typing_principal_from_conversions (wfΣ : wf Σ)
    (edges : forall Γ t u T, Σ ⨾ Γ ⊢ t ≡ u : T -> equal Σ g Γ t u)
    Γ t T : Σ ⨾ Γ ⊢ t : T -> source_principal Γ t T.
Proof.
  intros typed. destruct (typing_head_chain typed) as [A [head path]].
  exact (principal_from_head_chain wfΣ Γ t T A head path
    (chain_semantics_from_conversions edges Γ A T path)).
Qed.

Lemma source_principal_lambda Γ na sA sB A B body T :
  source_principal Γ (tLambda na sA sB A B body) T ->
  principal Σ g Γ (tLambda na sA sB A B body) T.
Proof.
  intros headed name dom cod domain family content same.
  injection same as <- <- <- <- <- <-.
  exact (headed _ (head_Lambda Σ Γ na sA sB A B body)).
Qed.

End Source.
End ModelTraceSourcePrincipals.
