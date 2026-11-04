(* Distributed under the terms of the MIT license. *)
(** Prefer the existing abstraction output, then search all finite alternatives
    if its field check rejects. Success is equivalent to an admissible output
    whose field check accepts, assuming those checks terminate. The preferred
    success lemma needs no accessibility or fallback-termination premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionCandidates PartialFixpoint PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityAbstractionTotal.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_returns_functional {Q R}(worker:forall q:Q,orec Q R(R q)) {C} tree (x y:C) :
 orec_returns worker tree x -> orec_returns worker tree y -> x=y.
Proof.
 intros first. induction first in y |- *; intro second; depelim second; try reflexivity.
 - assert(h=h0)as same by apply isprop. subst h0. now apply IHfirst.
 - assert(value=value0)as same by (eapply graph_functional; eassumption).
   subst value0. now apply IHfirst.
Qed.
Fixpoint nested_candidate_search {Q R}(check:Ast.term->orec Q R bool)(candidates:list Ast.term) :orec Q R bool:=
 match candidates with
 | []=>o_ret false
 | candidate::rest=>orec_bind(check candidate)(fun accepted=>
     if accepted then o_ret true else nested_candidate_search check rest)
 end.
Section Search.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (check:Ast.term->orec Q R bool).
Lemma nested_candidate_search_total candidates :
 All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates ->
 exists accepted,orec_returns worker(nested_candidate_search check candidates)accepted.
Proof.
 intro ready. induction ready as [|candidate candidates [accepted checked] ready [tail rest]].
 - exists false. constructor.
 - cbn[nested_candidate_search]. destruct accepted.
   + exists true. eapply orec_returns_bind; [exact checked|constructor].
   + exists tail. eapply orec_returns_bind; eassumption.
Qed.
Lemma nested_candidate_search_sound candidates :
 orec_returns worker(nested_candidate_search check candidates)true ->
 exists candidate,In candidate candidates /\ orec_returns worker(check candidate)true.
Proof.
 induction candidates as [|candidate candidates ih]; cbn[nested_candidate_search]; intro execution.
 - apply orec_returns_ret_inv in execution. discriminate.
 - apply orec_returns_bind_inv in execution as [accepted [checked rest]]. destruct accepted.
   + exists candidate. split; [now left|exact checked].
   + destruct(ih rest)as[output [member accepted]]. exists output. split; [now right|exact accepted].
Qed.
Lemma nested_candidate_search_complete candidates
 (ready:All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates) candidate
 (member:In candidate candidates)(accepted:orec_returns worker(check candidate)true) :
 orec_returns worker(nested_candidate_search check candidates)true.
Proof.
 induction ready as [|head rest [value checked] ready ih]; [contradiction|].
 cbn[nested_candidate_search]. eapply orec_returns_bind; [exact checked|]. destruct value; [constructor|].
 destruct member as [same|member].
 - subst head. pose proof(nested_returns_functional worker _ _ _ checked accepted). discriminate.
 - now apply ih.
Qed.
End Search.
Section Fallback.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
End Fallback.
Section Preferred.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
Context(accessible:Acc(nested_abstraction_descent declarations)source)
 (fields:forall output,abstraction output -> exists accepted,orec_returns worker(check output)accepted).
End Preferred.

(** Keep lifted computations opaque while proving recursive-worker invariants. *)
Lemma nested_candidate_lift_ind {Q R} q pre post {A}(p:partial A)
 (k:A->orec Q R(R q)) :
 (forall result,p ↦ result -> orec_ind_step q pre post(k result)) ->
 orec_ind_step q pre post(orec_bind(o_lift p)k).
Proof.
 intro checked. cbn[o_lift orec_bind orec_ind_step]. intro domain.
 apply checked. apply(proj2(hasdef_equiv _ _ domain)). reflexivity.
Qed.
