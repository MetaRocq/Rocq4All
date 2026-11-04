(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
 TemplateNestedPositivity TemplateUniformityPrimitives TemplateIndCheck TemplateConversion.

(** Run on the actual native declaration, without reconstructed annotation
    caches or hand-written container fixtures. *)
Definition nt_native_block : Ast.Env.mutual_inductive_body :=
 ltac:(let block := eval vm_compute in native_block in
   lazymatch block with Some ?md => exact md end).
Definition nt_native_prefix := filter
 (fun d => negb (eqb d.1 native_owner.(inductive_mind))) native_env.(Ast.Env.declarations).
Definition nt_native_arities := map
 (fun b => nt_native_block.(Ast.Env.ind_npars) + template_assumptions b.(Ast.Env.ind_indices))
 nt_native_block.(Ast.Env.ind_bodies).
Definition nt_native_types := Eval vm_compute in
 match nt_native_block.(Ast.Env.ind_bodies) with
 | [body] => map (fun cd => name_inductive_block native_owner.(inductive_mind) 1 0
   (nested_template_instance nt_native_block) cd.(Ast.Env.cstr_type)) body.(Ast.Env.ind_ctors)
 | _ => [] end.
(** The universe constraints and retroknowledge passed to the typed container
    reader are those of the native environment, as in the kernel check. *)
Definition nt_native_environment : nested_positivity_environment :=
 {| nested_global_constraints := native_env.(Ast.Env.universes).2;
    nested_retroknowledge := native_env.(Ast.Env.retroknowledge) |}.
