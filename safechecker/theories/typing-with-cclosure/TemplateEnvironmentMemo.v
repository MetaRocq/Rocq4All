(* Distributed under the terms of the MIT license. *)
(** Sharing successful head/spine evaluations. A cached answer carries a
    reference-graph certificate; no exhausted or unsupported run is cached.
    The store belongs to one declaration/universe/context scope. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentReference
 TemplateEnvironmentMemoTypes TemplateEnvironmentMemoState.
From Stdlib Require Import List.
Import ListNotations TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateEnvironmentMemoTypes.
Module TemplateEnvironmentMemo.
Section Sharing.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)(stop:kername->Instance.t->bool).
Local Definition store:=TemplateEnvironmentMemoState.state declarations universes context.
Fixpoint run(work:nat)(c:configuration)(memo:store){struct work}:
 option (sig (fun p : process => certified declarations universes context c p))*store.
Proof.
 destruct(TemplateEnvironmentMemoState.lookup declarations universes context c memo)as[[e identical]|].
 - refine(Some(@exist _ _ (answer e) _),memo).
   rewrite identical;exact(correct e).
 - destruct(result declarations universes context c)as[p|]eqn:terminal.
   + assert(certified declarations universes context c p)as sound.
     { intros reference rules;eapply TemplateEnvironmentReference.result_sound;[exact rules|exact terminal]. }
     exact(Some(@exist _ _ p sound),TemplateEnvironmentMemoState.add declarations universes context
       {|key:=c;answer:=p;correct:=sound|}memo).
   + destruct work as[|work];[exact(None,memo)|].
     destruct(step declarations universes context stop c)as[next|]eqn:moved;[|exact(None,memo)].
     destruct(run work next memo)as[[[p correct_next]|]updated].
     * assert(certified declarations universes context c p)as sound.
       { intros reference rules.
         apply(proj2(TemplateEnvironmentReference.step_equivalent declarations universes context
           reference rules stop c next moved(Some(process_readback p)))).
         exact(correct_next reference rules). }
       exact(Some(@exist _ _ p sound),TemplateEnvironmentMemoState.add declarations universes context
         {|key:=c;answer:=p;correct:=sound|}updated).
     * exact(None,updated).
Defined.
Definition pair_states(work:nat)(first second:configuration):
 option (sig (fun p : process*process =>
 certified declarations universes context first(fst p)/\
 certified declarations universes context second(snd p))).
Proof.
 destruct(run work first(TemplateEnvironmentMemoState.empty declarations universes context))as[[[first_answer first_correct]|]memo];[|exact None].
 destruct(run work second memo)as[[[second_answer second_correct]|]updated];[|exact None].
 exact(Some(@exist _ _ (first_answer,second_answer)(conj first_correct second_correct))).
Defined.
Definition pair(work:nat)(first second:closure):
 option (sig (fun p : process*process =>
 certified declarations universes context(seeking first[])(fst p)/\
 certified declarations universes context(seeking second[])(snd p))).
Proof.
 destruct(run work(seeking first[])(TemplateEnvironmentMemoState.empty declarations universes context))as[[[first_answer first_correct]|]memo];[|exact None].
 destruct(run work(seeking second[])memo)as[[[second_answer second_correct]|]updated];[|exact None].
 exact(Some(@exist _ _ (first_answer,second_answer)(conj first_correct second_correct))).
Defined.
End Sharing.
End TemplateEnvironmentMemo.
