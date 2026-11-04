(* Distributed under the terms of the MIT license. *)
(** Native execution of the context-aware nested-positivity worker on small
    fixtures and on the actual PCUIC typing constructors. The explicit
    definedness argument erases at extraction; these runs do not assert
    universal termination. Block fixtures exercise the Boolean API whose
    comparison-positivity soundness is proved separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness
 TemplateNestedPositivityNativeData PCUICNativeTypingReification TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

(** Metadata fixtures exercise positivity, not constructor typing. *)
Notation "'nt_declaration' name md" :=
 (ltac:(let raw := eval vm_compute in (trans_minductive_body (nested_test_kn name) md) in
   lazymatch raw with
   | Some ?body => exact (nested_test_kn name, Ast.Env.InductiveDecl body)
   | None => fail 1 "positivity fixture has no Template readback"
   end)) (at level 10, name at level 9, md at level 9).
Definition nt_declarations :=
 [nt_declaration "list" nested_test_list_block;
  nt_declaration "phantom" nested_test_phantom_block;
  nt_declaration "AllUnit" indexed_all_block].
Definition nt_self := trans nested_test_self.
Definition nt_list t := Ast.mkApps (Ast.tInd (nested_test_ind "list") []) [t].

Definition ne_input:= (Ast.Env.global_declarations*(kername*(Instance.t*(list nat*nested_template_request))))%type.
Definition ne_pack declarations kn instance arities request:ne_input:=(declarations,(kn,(instance,(arities,request)))).
Definition ne_request declarations depth t:ne_input:=
 ne_pack declarations(nested_test_kn "rose")[][0](nt_argument [] None [] depth t).
Definition nte_compute(input:ne_input):partial bool:=
 let '(declarations,(kn,(instance,(arities,request)))):=input in
 match request with
 |nt_argument heads bound rec depth t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_argument heads bound rec depth t)
 |nt_constructor heads bound rec depth head u reduce t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_constructor heads bound rec depth head u reduce t)
 |_=>p_ret false end.
Definition nte_run input(terminates:defined(nte_compute input)):bool:=value(nte_compute input)terminates.

(** List/phantom argument cases; the complete block fixtures below cover the
    typed reader's remaining integration tests. *)
Definition nte_cases:list(ne_input*bool):=[
 (ne_request nt_declarations 0 (nt_list nt_self), true);
 (ne_request nt_declarations 0 (nt_list (nt_list nt_self)), true);
 (ne_request nt_declarations 0 (Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)), false);
 (ne_request nt_declarations 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "phantom") [])
   [Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)]), true)].
(** The actual quoted PCUIC typing constructors, checked against the native
    environment's universe constraints and retroknowledge as in the kernel. *)
Definition nte_native_compute(t:Ast.term):partial bool:=
 template_nested_typed_exhaustive_constructor nt_native_prefix nt_native_environment
   native_owner.(inductive_mind) (nested_template_instance nt_native_block) nt_native_arities 0 t.
Definition nte_native_run t(terminates:defined(nte_native_compute t)):bool:=
 value(nte_native_compute t)terminates.
Definition nte_native_cases:=nt_native_types.

From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironmentTests.
Definition nte_block_compute(env:Ast.Env.global_env):partial bool:=
 match env.(Ast.Env.declarations)with
 |(kn,Ast.Env.InductiveDecl md)::declarations=>
   template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md
 |_=>p_ret false end.
Definition nte_block_run env(terminates:defined(nte_block_compute env)):bool.
Proof.
 unfold nte_block_compute in terminates.
 destruct env.(Ast.Env.declarations)as[|[kn [constant|md]]declarations].
 - exact false.
 - exact false.
 - exact(check_template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md terminates).
Defined.
Definition nte_block_cases:=[(nested_env_positive,true);(nested_env_repeated,true);
 (nested_env_negative,false);(nested_env_mutual,true)].
