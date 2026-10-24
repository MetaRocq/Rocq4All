(* Distributed under the terms of the MIT license. *)
(** Finite-execution semantics of direct local evaluation. This instance
    reuses the generic singleton simulation and certificate-rank machinery;
    it neither assumes nor proves termination of the new mutual evaluator. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedDirectConversion.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionVerdicts PartialFixpointGraph PartialFixpoint.
From Equations Require Import Equations.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
Import TemplateConversionLocalModel.

Section Model.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation body := (direct_step declarations universes).

Lemma direct_returns_guard_inv {X} (P : hProp) (k : P -> orec direct_request direct_response X) y :
 orec_returns body (o_grd P k) y -> exists h, orec_returns body (k h) y.
Proof. intro execution. depelim execution. exists h. assumption. Qed.

Lemma direct_import_bind_returns {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x y :
 orec_returns body (direct_import tree) x ->
 orec_returns body (direct_import (k x)) y ->
 orec_returns body (direct_import (orec_bind tree k)) y.
Proof.
 revert x. induction tree as [a|P next ih|q next ih]; cbn; intros x first rest.
 - apply orec_returns_ret_inv in first. subst. exact rest.
 - apply direct_returns_guard_inv in first as [h first].
   econstructor. eapply ih; eassumption.
 - destruct q; cbn [direct_rec direct_target direct_target_response] in *;
   (apply orec_returns_call_inv in first as [r [called continued]];
   econstructor; [exact called|]; eapply ih; eassumption).
Qed.

Lemma direct_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 orec_returns body (direct_import (orec_bind tree k)) y ->
 exists x, orec_returns body (direct_import tree) x /\ orec_returns body (direct_import (k x)) y.
Proof.
 induction tree as [a|P next ih|q next ih]; cbn; intro execution.
 - exists a. split; [constructor|exact execution].
 - apply direct_returns_guard_inv in execution as [h execution].
   destruct (ih h execution) as [x [first rest]]. exists x. split; [econstructor; exact first|exact rest].
 - destruct q; cbn [direct_rec direct_target direct_target_response] in *;
   (apply orec_returns_call_inv in execution as [r [called continued]];
   destruct (ih r continued) as [x [first rest]]; exists x; split;
   [econstructor; eassumption|exact rest]).
Qed.

Definition direct_local_model : template_local_model declarations universes.
Proof.
 refine {| template_local_call := fun q result => graph body (direct_local q) result;
           template_local_exec := fun X tree result => orec_returns body (direct_import tree) result;
           template_local_run := fun q => direct_run declarations universes (direct_local q) |}.
 - intros q x y. exact (@graph_functional direct_request direct_response body (direct_local q) x y).
 - intros X x. constructor.
 - intros X x y. apply orec_returns_ret_inv.
 - intros X q k x y called rest. destruct q;
   cbn [direct_import direct_rec direct_target direct_target_response];
   (econstructor; [apply orec_returns_graph; apply orec_graph_returns in called; exact called|exact rest]).
 - intros X q k y execution. destruct q;
   cbn [direct_import direct_rec direct_target direct_target_response] in execution;
   (apply orec_returns_call_inv in execution as [x [called rest]];
   exists x; split; [apply orec_returns_graph; apply orec_graph_returns in called; exact called|exact rest]).
 - exact @direct_import_bind_returns.
 - exact @direct_import_bind_inv.
 - intros q result local.
   change (graph body (direct_local q) result <->
     orec_returns body (direct_import (TemplatePartial.step declarations universes q)) result).
   assert (same : body (direct_local q) = direct_import (TemplatePartial.step declarations universes q)).
   { destruct q; cbn [template_local_request] in local; try discriminate; reflexivity. }
   unfold graph. rewrite same. split.
   + exact (@orec_graph_returns direct_request direct_response body (direct_local q) _ result).
   + exact (@orec_returns_graph direct_request direct_response body (direct_local q) _ result).
 - intros q h. exact (@computational_pfix_graph direct_request direct_response body (direct_local q) h).
 - intros q result. exact (direct_graph_value declarations universes (direct_local q) result).
Defined.

End Model.
