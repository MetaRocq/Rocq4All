(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import NestedListGuard.

(** * Semantics of the guard for recursion through [list] (run 294)

    Layer N1: the abstraction lemmas for the calls [f a] that
    [NestedListGuard.calls_only] admits.  The interpretation of such a
    term only depends on the environment through the value of the call
    ([calls_only_interp]), and replacing the calls by the slot of [f]
    holding the value of the call ([NestedListGuard.repl]) does not change
    the interpretation ([repl_interp]). *)

Module NestedListSemCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedGuardDirect.NestedGuardDirectCore Z C.

Lemma is_call_rel f a u w : NestedListGuard.is_call f a u w = true -> u = tRel f /\ w = tRel a.
Proof.
  destruct u, w; cbn; try discriminate. intros h. move/andP: h => [h1 h2]. apply eqb_eq in h1, h2. subst. now split.
Qed.

Lemma calls_only_interp_box g v f a t : Box (forall γ0 γ1,
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ0 i ≡ γ1 i) ->
  app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a) ->
  interp g v γ0 t ≡ interp g v γ1 t).
Proof.
  induction t; constructor; intros γ0 γ1 hc he happ; try reflexivity;
    try (apply (interp_noccur g v _ (fun k => k == f)); [intros k hk; apply eqb_eq in hk; subst k; exact hc|exact he]).
  cbn in hc |- *. destruct (NestedListGuard.is_call f a t3 t4) eqn:hcall.
  - destruct (is_call_rel _ _ _ _ hcall) as [-> ->]. cbn.
    destruct Sort.is_propositional; [reflexivity|exact happ].
  - destruct IHt3 as [IH3], IHt4 as [IH4]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [h3 h4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IH3 γ0 γ1 h3 he happ) (IH4 γ0 γ1 h4 he happ)).
Qed.

Lemma calls_only_interp g v f a t γ0 γ1 :
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ0 i ≡ γ1 i) ->
  app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a) ->
  interp g v γ0 t ≡ interp g v γ1 t.
Proof. destruct (calls_only_interp_box g v f a t) as [h]. apply h. Qed.

Lemma repl_interp_box g v f a t : Box (forall γ γ',
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ' i ≡ γ i) ->
  γ' f ≡ app (γ f) (γ a) ->
  interp g v γ' (NestedListGuard.repl f a t) ≡ interp g v γ t).
Proof.
  induction t; constructor; intros γ γ' hc he hf; try reflexivity;
    try (apply (interp_noccur g v _ (fun k => k == f)); [intros k hk; apply eqb_eq in hk; subst k; exact hc|exact he]).
  cbn in hc |- *. destruct (NestedListGuard.is_call f a t3 t4) eqn:hcall.
  - destruct (is_call_rel _ _ _ _ hcall) as [-> ->]. cbn.
    apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hp _].
    rw (negbTE hp). exact hf.
  - destruct IHt3 as [IH3], IHt4 as [IH4]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [h3 h4]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IH3 γ γ' h3 he hf) (IH4 γ γ' h4 he hf)).
Qed.

Lemma repl_interp g v f a t γ γ' :
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ' i ≡ γ i) ->
  γ' f ≡ app (γ f) (γ a) ->
  interp g v γ' (NestedListGuard.repl f a t) ≡ interp g v γ t.
Proof. destruct (repl_interp_box g v f a t) as [h]. apply h. Qed.

End NestedListSemCore.
