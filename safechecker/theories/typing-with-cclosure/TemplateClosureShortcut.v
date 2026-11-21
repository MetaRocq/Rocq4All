(* Distributed under the terms of the MIT license. *)
(** The optimization attempt is total.  Declining or exhausting its work budget
    executes the original unbounded request machine, never rejection. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateCertifiedStrategy TemplateClosureSyntax TemplateClosureKernel TemplateClosureStack.
From Partial Require Import Partial Util PFix.
From Stdlib Require Import ssreflect.

Module TemplateClosureShortcut.
Lemma return_observe {A} (x y:A) : p_ret x ↦ y -> x=y.
Proof. intros [_ returned]. exact (returned I). Qed.
Definition proposal budget declarations (universes : template_universe_comparison) (q:template_split_request) :
 partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context value) => p_ret
   (option_map (fun result=>Some result)
      (TemplateClosureKernel.evaluate declarations context budget (TemplateClosure.raw value)))
 | _=>p_ret None
 end.
Lemma proposal_sound budget declarations universes :
 CertifiedShortcut.proposal_sound (TemplateSplit.step declarations universes) (proposal budget declarations universes).
Proof.
 intros q result computed. destruct q as [q| |]; cbn [proposal] in computed;
   try (apply return_observe in computed; discriminate).
 destruct q; cbn [proposal] in computed;
   try (apply return_observe in computed;discriminate).
 apply return_observe in computed.
 destruct (TemplateClosureKernel.evaluate declarations Γ budget (TemplateClosure.raw t)) as [value|] eqn:ran;
   cbn in computed; [injection computed as <-|discriminate].
 exact (@TemplateClosureKernel.evaluate_reference declarations universes Γ budget (TemplateClosure.raw t) value ran).
Qed.
Lemma proposal_total budget declarations universes :
 CertifiedShortcut.proposal_total (proposal budget declarations universes).
Proof. intro q. destruct q as [q| |]; [destruct q| |];exact I. Qed.
Definition selected q := match q with split_local (request_whnf _ _) => true|_=>false end.
Definition run budget declarations universes :=
 shortcut_run (TemplateSplit.step declarations universes) (proposal budget declarations universes) selected.

(** Exact equivalence, including failures, on every finite reference execution.
    The budget limits optimization only; reference checking has no such cap. *)
Theorem run_reference budget declarations universes q result :
 run budget declarations universes q ↦ result <-> template_split_run declarations universes q ↦ result.
Proof.
 unfold run,template_split_run.
 etransitivity.
 - exact (@shortcut_run_reference template_split_request template_split_response
     (TemplateSplit.step declarations universes) (proposal budget declarations universes) selected
     (proposal_sound budget declarations universes) (proposal_total budget declarations universes) q result).
 - apply computational_pfix_graph_iff.
Qed.
Theorem run_ready budget declarations universes q :
 defined (template_split_run declarations universes q) -> defined (run budget declarations universes q).
Proof.
 intro ready. assert (observed : template_split_run declarations universes q ↦ value _ ready).
 { split; [exact ready|intros;apply unique_value]. }
 pose proof (proj2 (run_reference budget declarations universes q (value _ ready)) observed) as computed.
 exact (proj1 computed).
Qed.
Definition run_closure budget declarations universes context c :=
 match TemplateClosureKernel.evaluate declarations context budget c with
 | Some value=>p_ret (Some value)
 | None=>run budget declarations universes (split_local(request_whnf context (TemplateClosure.readback c)))
 end.
Theorem run_closure_reference budget declarations universes context c result :
 run_closure budget declarations universes context c ↦ result <->
 template_split_run declarations universes (split_local(request_whnf context (TemplateClosure.readback c))) ↦ result.
Proof.
 unfold run_closure.
 destruct (TemplateClosureKernel.evaluate declarations context budget c) as [answer|] eqn:computed.
 - pose proof (@TemplateClosureKernel.evaluate_reference declarations universes context budget c answer computed) as correct.
   split.
   + intro observed. apply return_observe in observed. subst result.
     apply (proj1 (computational_pfix_graph_iff _ _ _)). exact correct.
   + intro observed. apply (proj2 (computational_pfix_graph_iff _ _ _)) in observed.
     pose proof (graph_functional _ _ _ _ correct observed) as same.
     subst result. apply hasdef_ret.
 - apply run_reference.
Qed.
Definition run_state budget declarations universes context s :=
 run_closure budget declarations universes context
  (TemplateClosureStack.plug s.(TemplateClosureStack.focus) s.(TemplateClosureStack.pending)).
Theorem run_state_reference budget declarations universes context s result :
 run_state budget declarations universes context s ↦ result <->
 template_split_run declarations universes (split_local(request_whnf context (TemplateClosureStack.state_readback s))) ↦ result.
Proof. unfold run_state. rewrite run_closure_reference. rewrite TemplateClosureStack.plug_exact. reflexivity. Qed.
Theorem run_state_ready budget declarations universes context s :
 defined(template_split_run declarations universes (split_local(request_whnf context (TemplateClosureStack.state_readback s)))) ->
 defined(run_state budget declarations universes context s).
Proof.
 intro ready. assert (observed : template_split_run declarations universes
   (split_local(request_whnf context (TemplateClosureStack.state_readback s))) ↦ value _ ready).
 { split;[exact ready|intros;apply unique_value]. }
 exact (proj1 (proj2 (run_state_reference budget declarations universes context s (value _ ready)) observed)).
Qed.
Definition backend budget declarations universes : template_split_backend declarations universes :=
 template_shortcut_backend declarations universes (template_completed_backend declarations universes)
   (proposal budget declarations universes) selected (fun _ _=>false)
   (proposal_sound budget declarations universes) (proposal_total budget declarations universes).
End TemplateClosureShortcut.
