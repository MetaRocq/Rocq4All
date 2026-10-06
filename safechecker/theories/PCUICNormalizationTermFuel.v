(* Distributed under the terms of the MIT license. *)
(** * Fuel for deep term normalization *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationFuel PCUICNormalizationHeadFuel PCUICNormalizationTypeFuel.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TermFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Function eta expansion uses the domain and codomain certificates already
    stored in the normalized type. The body call needs its own recursive bound;
    no typing or normalization assumption is required for this step. *)
Lemma function_term_fuel Γ t f T na sa sb A B S nA nB
    (sorted : wf_sort Σ S) (relevance : isSortRel sa na.(binder_relevance))
    (equal : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards
    (task_term (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      B nB sb codomain) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t T (nfProd na.(binder_relevance) sa sb nA nB) S
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ S typeRed
        (dn_type_prod Σ Γ na sa sb A B S nA nB sorted relevance equal domain codomain))).
Proof.
  intros red normal [headFuel [head headSuccess]] [bodyFuel [body bodySuccess]].
  pose (fuel := (headFuel + bodyFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel fuel ltac:(unfold fuel; lia)
    _ _ bodySuccess) as bodyLater.
  assert (endpoint : head.(head_term) = f).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct S as [| |u]; [discriminate| |].
  all: change (normalize_term wfΣ guards (run_normalization wfΣ guards fuel)
    Γ t T (nfProd na.(binder_relevance) sa sb nA nB) _
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ _ typeRed
        (dn_type_prod Σ Γ na sa sb A B _ nA nB sorted relevance equal domain codomain)) <> None).
  all: cbn [normalize_term normalize_nonproof_term type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction computed cache]; cbn [head_term] in endpoint |- *;
    subst v.
  all: cbn [normalize_term_head normalize_term_head_certificate normalize_term_function].
  all: unfold normalize_term_function; rw bodyLater; destruct body; discriminate.
Defined.
End TermFuel.
