(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceSpines.

(** Principal-type information repairs the weak membership-only induction
    invariant. We recover no domain from the value of a single function.
    Instead the WHOLE assigned product interpretation equals the principal
    product, and a second, node-domain lambda supplies the needed witness. *)
Module ModelTracePrincipal (Import Z : IZFU).
Include ModelTraceSpines.ModelTraceSpines Z.
Import L.
Set Default Goal Selector "!".

Lemma trace_pi_keys n A B F a b :
  F ∈ trace_pi n A B -> ⟨ a ; b ⟩ ∈ F -> a ∈ A.
Proof.
  intros member pair. apply in_repl in member. destruct member as [f [hf same]].
  apply (transpS (fun X => ⟨ a ; b ⟩ ∈ X) same) in pair.
  apply pair_in_trace_lam in pair. exact (fstS pair).
Qed.

(** No excluded middle and no equality of the two domains is required.
    If the body's value is empty, extensionality proves beta directly.
    Every nonempty value witnesses a key of the principal product. *)
Lemma trace_beta_product_inclusion n m A B D C f a :
  trace_pi n A B ⊂ trace_pi m D C ->
  (∀ x ∈ A, B x ∈ 𝕍 n) ->
  (∀ x ∈ A, f x ∈ B x) -> a ∈ A ->
  trace_app (trace_lam D f) a ≡ f a.
Proof.
  intros products fibers values argument.
  assert (node_lambda : trace_lam A f ∈ trace_pi n A B).
  { exact (trace_lam_in_pi n A B f fibers values). }
  pose proof (products _ node_lambda) as principal_member.
  apply ZFext; intros b hb.
  - apply in_trace_app, pair_in_trace_lam in hb. exact (sndS hb).
  - apply in_trace_app, pair_in_trace_lam. split; [ | exact hb].
    apply (trace_pi_keys m D C (trace_lam A f) a b principal_member).
    apply pair_in_trace_lam. split; assumption.
Qed.

Lemma interp_beta_principal_product g v γ na sA sB A B na' sA' sB' A' B' body arg :
  interp g v γ (tProd na sA sB A B) ≡ interp g v γ (tProd na' sA' sB' A' B') ->
  (∀ x ∈ interp g v γ A, interp g v (scons x γ) B ∈ interp_sort v sB) ->
  (∀ x ∈ interp g v γ A, interp g v (scons x γ) body ∈ interp g v (scons x γ) B) ->
  interp g v γ arg ∈ interp g v γ A ->
  interp g v γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    ≡ interp g v γ (body {0 := arg}).
Proof.
  intros products fibers values argument. cbn [interp] in products |- *.
  refine (trans _ (sym (interp_subst0 g v arg body γ))).
  apply (trace_beta_product_inclusion
    (lvl v (Sort.sort_of_product sA sB)) (lvl v (Sort.sort_of_product sA' sB'))
    (interp g v γ A) (fun a => interp g v (scons a γ) B)
    (interp g v γ A') (fun a => interp g v (scons a γ) B')
    (fun a => interp g v (scons a γ) body) (interp g v γ arg)).
  - intros F hF. exact (transpS (fun X => F ∈ X) products hF).
  - intros a ha. exact (product_fiber_universe v sA sB _ (fibers a ha)).
  - exact values.
  - exact argument.
Qed.

Section Invariant.
Context (Σ : global_env_ext) (g : genv).
Definition principal Γ t T : SProp := forall na sA sB A B body,
  t = tLambda na sA sB A B body -> equal Σ g Γ T (tProd na sA sB A B).
Definition typed Γ t T : SProp := holds Σ g Γ t T ∧ principal Γ t T.

Lemma principal_atom Γ t T : isLambda t = false -> principal Γ t T.
Proof. intros atom na sA sB A B body same. subst t. discriminate atom. Qed.

Lemma typed_atom Γ t T : isLambda t = false -> holds Σ g Γ t T -> typed Γ t T.
Proof. intros atom member. split; [exact member | exact (principal_atom Γ t T atom)]. Qed.

Lemma typed_lambda Γ na sA sB A B body :
  typed (Γ ,, vass na sA A) B (tSort sB) ->
  typed (Γ ,, vass na sA A) body B ->
  typed Γ (tLambda na sA sB A B body) (tProd na sA sB A B).
Proof.
  intros [fibers _] [values _]. split.
  - exact (holds_lambda Σ g Γ na sA sB A B body fibers values).
  - intros name dom cod domain family content same.
    injection same as <- <- <- <- <- <-. intros v γ hv hγ. reflexivity.
Qed.

(** The conversion premise is EXACTLY the existing mutual induction's
    equality conclusion, not a new coherence or injectivity hypothesis. *)
Lemma typed_conversion Γ t A B :
  typed Γ t A -> equal Σ g Γ A B -> typed Γ t B.
Proof.
  intros [value own] codes. split.
  - exact (holds_conversion Σ g Γ t A B value codes).
  - intros na sA sB domain family body same v γ hv hγ.
    exact (trans (sym (codes v γ hv hγ)) (own na sA sB domain family body same v γ hv hγ)).
Qed.

Lemma typed_raise Γ t A s s' : typed Γ t A -> typed Γ t (tUp s s' A).
Proof.
  intro value. apply (typed_conversion Γ t A (tUp s s' A) value).
  intros v γ hv hγ. reflexivity.
Qed.

Lemma typed_lower Γ t A s s' : typed Γ t (tUp s s' A) -> typed Γ t A.
Proof.
  intro value. apply (typed_conversion Γ t (tUp s s' A) A value).
  intros v γ hv hγ. reflexivity.
Qed.

(** General annotated beta: the premises are the semantic induction
    hypotheses of [conv_beta], strengthened by [principal] on typing.
    There is NO extra own-domain, normalization, or injectivity premise. *)
Lemma equal_beta_general Γ na sA sB A B na' sA' sB' A' B' body arg :
  typed Γ (tLambda na' sA' sB' A' B' body) (tProd na sA sB A B) ->
  typed Γ arg A ->
  typed (Γ ,, vass na sA A) B (tSort sB) ->
  typed (Γ ,, vass na sA A) body B ->
  equal Σ g Γ
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg) (body {0 := arg}).
Proof.
  intros [_ own] [argument _] [fibers _] [values _] v γ hv hγ.
  apply interp_beta_principal_product.
  - exact (own na' sA' sB' A' B' body eq_refl v γ hv hγ).
  - intros a ha. apply (fibers v (scons a γ) hv). cbn.
    split; [exact hγ | ]. split; [exact ha | exact ttS].
  - intros a ha. apply (values v (scons a γ) hv). cbn.
    split; [exact hγ | ]. split; [exact ha | exact ttS].
  - exact (argument v γ hv hγ).
Qed.

End Invariant.
End ModelTracePrincipal.
