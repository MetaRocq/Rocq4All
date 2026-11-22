(* Distributed under the terms of the MIT license. *)
(** Certified positive comparison of raw bodies in persistent closure
    environments. Used by the real untyped reference probe, after its caller's
    existing arithmetic and lazy-delta proposals have had priority. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut ReflectEq.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureEnvironment TemplateClosureCanonicalCache
 TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentReference TemplateEnvironmentComparison TemplateEnvironmentEquality TemplateEnvironmentMemo TemplateEnvironmentMemoTypes.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateClosureEnvironment.
Module UntypedEnvironment.
Section Computation.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (stop:kername->Instance.t->bool)(work:nat).
Definition attempt context first second:option bool:=
 if TemplateEnvironmentEquality.term_equal first second then Some true else
 if template_native_disjoint first second then None else
 match Untyped.template_relevance declarations context first with
 |Some Irrelevant=>Some true
 |Some Relevant=>
   if TemplateClosureCanonicalCache.check first&&TemplateClosureCanonicalCache.check second then
   match TemplateEnvironmentMemo.pair declarations universes context stop work(fresh first)(fresh second)with
   |Some certificate=>let processes:=proj1_sig certificate in
     if TemplateEnvironmentComparison.processes work(fst processes)(snd processes)then Some true else None
   |None=>None end else None
 |None=>None end.
Definition candidate(q:untyped_request):option(untyped_response q):=
 match q as q return option(untyped_response q)with
 |untyped_conv context first second=>option_map Some(attempt context first second)
 |_=>None end.
(** Definedness must not eagerly evaluate the candidate in strict native code. *)
Definition proposal q:=guarded hTrue(fun _=>candidate q).
End Computation.
Definition selected enabled q:=match q with untyped_conv _ _ _=>enabled|_=>false end.
Definition optimized_body declarations universes`{driver:template_split_driver declarations universes}stop work enabled:=
 if enabled then shortcut_body(Untyped.step declarations universes)(proposal declarations universes stop work)(selected true)
 else Untyped.step declarations universes.
Lemma optimized_disabled declarations universes`{driver:template_split_driver declarations universes}stop work:
 optimized_body declarations universes stop work false=Untyped.step declarations universes.
Proof. reflexivity. Qed.
Section Correctness.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison).
Context`{backend:template_split_backend declarations universes}.
Local Abbreviation split:=(@template_split_body declarations universes backend).
Local Abbreviation body:=(Untyped.step declarations universes).
Definition embedded (a : template_split_request) :
 orec untyped_request untyped_response (template_split_response a) -> template_split_response a -> Prop :=
 match a with
 | split_local q => fun tree r => orec_graph (a := untyped_local q) body tree r
 | split_compare Γ A s Δ B r' t u => fun tree r =>
     orec_graph (a := untyped_split (split_compare Γ A s Δ B r' t u)) body tree r
 | split_neutral Γ Δ t u => fun tree r => orec_graph (a := untyped_split (split_neutral Γ Δ t u)) body tree r
 end.

(** A split derivation is a derivation of the embedded request. *)
Lemma transfer_split_tree a (tree : orec template_split_request template_split_response (template_split_response a)) r :
 orec_graph split tree r -> embedded a (untyped_split_import tree) r.
Proof.
 intro derivation.
 induction derivation as [a x|a P k v h sub ih|a q k v w child ihx subk ihk];
   destruct a; cbn [embedded untyped_split_import] in *.
 all: try constructor.
 all: try exact (grd_graph _ _ _ _ _ ih).
 all: destruct q; cbn [UntypedConversion.split_rec embedded] in *;
   lazymatch goal with
   | |- @orec_graph _ _ _ ?a (o_rec ?request ?continuation) ?result =>
       refine (@rec_graph untyped_request untyped_response body a request continuation v result _ ihk)
   end;
   first [exact ihx | cbn [Untyped.step]].
 all: destruct (template_backend_execute_selected (split_local _)); [|exact ihx].
 all: destruct (@template_split_graph_execute _ _ backend _ _ child) as [ready returned];
   refine (grd_graph _ _ _ _ ready _); rewrite (returned ready); constructor.
Qed.

(** A local request's body is the split checker's local step. *)
Lemma transfer_local q r : graph split (split_local q) r -> graph body (untyped_local q) r.
Proof.
 intro derivation. unfold graph. cbn [Untyped.step].
 destruct (template_backend_execute_selected (split_local q)).
 - destruct (@template_split_graph_execute _ _ backend _ _ derivation) as [ready returned].
   refine (grd_graph _ _ _ _ ready _). rewrite (returned ready). constructor.
 - exact (transfer_split_tree (split_local q) _ _ derivation).
Qed.


Lemma known_call{A}q value(k:untyped_response q->orec untyped_request untyped_response A)result:
 graph body q value->(orec_returns body(o_rec q k)result<->orec_returns body(k value)result).
Proof.
 intro known;split.
 - intro execution;apply orec_returns_call_inv in execution;destruct execution as[answer[called rest]].
   assert(answer=value)by(eapply graph_functional;eassumption);now subst.
 - intro execution;econstructor;[exact known|exact execution].
Qed.
Lemma shortcut_reflexive t:template_partial_shortcut t t=true.
Proof.
 assert(same:eqb_template_term t t=true)by exact(@ReflectEq.eqb_refl term template_term_reflect t).
 destruct t;unfold template_partial_shortcut;fold template_partial_shortcut;now rewrite same.
Qed.
Lemma syntactic_accepts context first second:
 eqb_template_term first second=true->graph body(untyped_conv context first second)(Some true).
Proof.
 intro equal;destruct(eqb_template_term_spec first second)as[same|different];[subst second|discriminate].
 unfold graph;apply orec_returns_graph.
 change(orec_returns body(Untyped.conv_step declarations universes context first first)(Some true)).
 unfold Untyped.conv_step;rewrite shortcut_reflexive;constructor.
Qed.
Lemma irrelevant_accepts context first second:
 Untyped.template_relevance declarations context first=Some Irrelevant->graph body(untyped_conv context first second)(Some true).
Proof.
 intro irrelevant;unfold graph;apply orec_returns_graph.
 change(orec_returns body(Untyped.conv_step declarations universes context first second)(Some true)).
 unfold Untyped.conv_step;destruct(template_partial_shortcut first second);[constructor|].
 unfold Untyped.is_proof;rewrite irrelevant;constructor.
Qed.
Lemma reduced_equal context first second value:
 Untyped.template_relevance declarations context first=Some Relevant->template_native_disjoint first second=false->
 graph body(untyped_local(request_whnf context first))(Some value)->
 graph body(untyped_local(request_whnf context second))(Some value)->
 graph body(untyped_conv context first second)(Some true).
Proof.
 intros relevant binary left right;unfold graph;apply orec_returns_graph.
 change(orec_returns body(Untyped.conv_step declarations universes context first second)(Some true)).
 unfold Untyped.conv_step;destruct(template_partial_shortcut first second);[constructor|].
 unfold Untyped.is_proof;rewrite relevant;cbn[Untyped.bind Untyped.pure];rewrite binary.
 cbn[Untyped.whnf Untyped.bind];rewrite(known_call _ _ _ _ left).
 cbn[Untyped.bind];rewrite(known_call _ _ _ _ right).
 cbn[Untyped.bind];rewrite shortcut_reflexive;constructor.
Qed.
Lemma attempt_sound stop work context first second answer:
 attempt declarations universes stop work context first second=Some answer->
 graph body(untyped_conv context first second)(Some answer).
Proof.
 unfold attempt;rewrite TemplateEnvironmentEquality.term_equal_exact;destruct(eqb_template_term first second)eqn:syntax.
 { intro found;injection found as <-;now apply syntactic_accepts. }
 destruct(template_native_disjoint first second)eqn:binary;[discriminate|].
 destruct(Untyped.template_relevance declarations context first)as[[|]|]eqn:relevance;try discriminate.
 - destruct(TemplateClosureCanonicalCache.check first&&TemplateClosureCanonicalCache.check second)eqn:canonical;[|discriminate].
   apply andb_true_iff in canonical as[first_canonical second_canonical].
   rewrite TemplateClosureCanonicalCache.check_exact in first_canonical.
   rewrite TemplateClosureCanonicalCache.check_exact in second_canonical.
   destruct(TemplateEnvironmentMemo.pair declarations universes context stop work(fresh first)(fresh second))
     as[[[first_process second_process][first_correct second_correct]]|]eqn:evaluated;[|discriminate].
   cbn[proj1_sig fst snd].
   destruct(TemplateEnvironmentComparison.processes work first_process second_process)eqn:equal;[|discriminate].
   intro found;injection found as <-;apply TemplateEnvironmentComparison.processes_sound in equal.
   assert(forall t,split(split_local(request_whnf context t))=
     TemplateSplit.step declarations universes(split_local(request_whnf context t)))as rules.
   {intro t;apply template_split_body_step;reflexivity. }
   apply(reduced_equal context first second(process_readback first_process)relevance binary).
   + apply transfer_local.
     pose proof(first_correct split rules)as sound.
     cbn[configuration_readback]in sound;now rewrite(fresh_exact _ first_canonical)in sound.
   + rewrite equal;apply transfer_local.
     pose proof(second_correct split rules)as sound.
     cbn[configuration_readback]in sound;now rewrite(fresh_exact _ second_canonical)in sound.
 - intro found;injection found as <-;now apply irrelevant_accepts.
Qed.

Lemma proposal_sound stop work:forall q answer,
 proposal declarations universes stop work q ↦ Some answer->graph body q answer.
Proof.
 intros q answer[witness returned];specialize(returned witness).
 change(candidate declarations universes stop work q=Some answer)in returned.
 destruct q;cbn[candidate]in returned;try discriminate.
 destruct(attempt declarations universes stop work Γ t u)eqn:computed;[|discriminate].
 injection returned as <-;now apply(attempt_sound stop work).
Qed.
Lemma proposal_total stop work q:defined(proposal declarations universes stop work q).
Proof. exact I. Qed.
Lemma optimized_sound stop work enabled q answer:
 graph(optimized_body declarations universes stop work enabled)q answer->graph body q answer.
Proof. unfold optimized_body;destruct enabled;[apply shortcut_graph_sound;exact(proposal_sound stop work)|tauto]. Qed.
Lemma optimized_complete stop work enabled q answer:
 graph body q answer->graph(optimized_body declarations universes stop work enabled)q answer.
Proof. unfold optimized_body;destruct enabled;[apply shortcut_graph_complete;[exact(proposal_sound stop work)|exact(proposal_total stop work)]|tauto]. Qed.
Lemma optimized_run_reference stop work enabled q answer:
 computational_pfix(optimized_body declarations universes stop work enabled)q ↦ answer<->graph body q answer.
Proof. unfold optimized_body;destruct enabled.
 - apply shortcut_run_reference;[exact(proposal_sound stop work)|exact(proposal_total stop work)].
 - symmetry;apply computational_pfix_graph_iff.
Qed.
End Correctness.
End UntypedEnvironment.
