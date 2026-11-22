(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateEnvironmentMachine TemplateEnvironmentMemoTypes.
From Stdlib Require Import List.
Import ListNotations TemplateEnvironmentMachine TemplateEnvironmentMemoTypes.
Module TemplateEnvironmentMemoState.
Section State.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)(context:Ast.Env.context).
Definition state:=list(entry declarations universes context).
Definition empty:state:=[].
Definition add(e:entry declarations universes context)(store:state):state:=e::store.
Fixpoint lookup(c:configuration)(store:state){struct store}:
 option (sig (fun e : entry declarations universes context => c = key e)).
Proof.
 destruct store as[|e store];[exact None|].
 destruct(equal_configuration c(key e))eqn:equal.
 - exact(Some(@exist _ _ e(equal_configuration_sound _ _ equal))).
 - exact(lookup c store).
Defined.
End State.
End TemplateEnvironmentMemoState.
