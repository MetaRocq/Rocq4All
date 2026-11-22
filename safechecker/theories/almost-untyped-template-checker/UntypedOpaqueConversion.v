(* Distributed under the terms of the MIT license. *)
(** Opaque speculative arguments, followed by unrestricted ordinary comparison.
    The guard aborts a whole probe before a marked constant's WHNF request.
    False is a declined positive proposal here: only true may authorize the
    production machine to accept, and the retained comparison decides all
    unsuccessful probes. No actual declaration body is removed. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedEnvironment UntypedEnvironmentRecursive.
From MetaRocq.SafeChecker Require Import TemplateConversionRequestGuard
  TemplateConversionStructuralArguments TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateClosureOptions.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From Partial Require Import Util Partial PFix.

Definition opaque_local_allowed declarations (q : template_request) : bool :=
  match q with
  | request_whnf _ (Ast.tConst kn _) =>
      match template_lookup declarations kn with
      | Some (Ast.Env.ConstantDecl cb) =>
          match cb.(Ast.Env.cst_body) with
          | Some _ => negb (Nat.eqb cb.(Ast.Env.cst_height) 0)
          | None => true
          end
      | _ => true
      end
  | _ => true
  end.
Definition opaque_request_allowed declarations (q : untyped_request) : bool :=
  match q with
  | untyped_local request => opaque_local_allowed declarations request
  | untyped_split (split_local request) => opaque_local_allowed declarations request
  | _ => true
  end.

Definition opaque_positive_probe declarations
    (body : forall q, orec untyped_request untyped_response (untyped_response q))
    Γ t u : partial (option bool) :=
  p_bind (RequestGuard.run body (opaque_request_allowed declarations) (untyped_conv Γ t u))
    (fun result => p_ret
      (match result with Some (Some true) => Some true | _ => Some false end)).

Definition opaque_reference_body declarations universes
    `{backend : template_split_driver declarations universes} :=
 Untyped.step declarations universes.
Definition opaque_reference_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations (opaque_reference_body declarations universes).

Definition opaque_frontend_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_reference_probe declarations universes).

Definition opaque_base_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_frontend_probe declarations universes)).

Definition opaque_structural_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_base_probe declarations universes).

(** Keep a recursive comparison available inside argument probes as well.
    Each oracle uses only the preceding independent oracle: this is a finite
    composition, not a recursive call back to the public comparator. Without
    this layer, nested polynomial/dictionary arguments can enter the eager
    reference reducer even when the outer comparison can handle them lazily. *)
Definition opaque_nested_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_structural_probe declarations universes)).

Definition opaque_argument_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_nested_probe declarations universes).

Definition opaque_conversion_reference declarations universes
    `{backend : template_split_driver declarations universes} :=
  untyped_recursive_conversion_with declarations universes
    (opaque_argument_probe declarations universes).

Definition opaque_environment_attempt declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :=
 UntypedEnvironmentRecursive.attempt declarations universes
   (fun key instance => orb
     (negb(opaque_local_allowed declarations(request_whnf nil(Ast.tConst key instance))))
     (@template_backend_execute_selected declarations universes backend
       (split_local(request_whnf nil(Ast.tConst key instance)))))64 Γ t u.

(** Existing arithmetic answers keep priority. Declined environment work
    returns to the retained lazy/structural comparison on the original input. *)
Definition opaque_conversion_mode declarations universes
    `{backend : template_split_driver declarations universes}(enabled:bool)Γ t u:
 partial(option bool):=
 if enabled then
  if template_native_disjoint t u then opaque_conversion_reference declarations universes Γ t u
  else p_bind(@template_backend_conversion_probe declarations universes backend Γ t u)
    (fun proposed=>match proposed with
     |Some answer=>p_ret(Some answer)
     |None=>match opaque_environment_attempt declarations universes Γ t u with
       |Some true=>p_ret(Some true)
       |_=>opaque_conversion_reference declarations universes Γ t u end end)
 else opaque_conversion_reference declarations universes Γ t u.

Definition opaque_conversion declarations universes
    `{backend : template_split_driver declarations universes}Γ t u:=
 opaque_conversion_mode declarations universes
   (TemplateClosureOptions.closure_execution_enabled tt)Γ t u.
Lemma opaque_conversion_disabled declarations universes
    `{backend : template_split_driver declarations universes}Γ t u:
 opaque_conversion_mode declarations universes false Γ t u=
 opaque_conversion_reference declarations universes Γ t u.
Proof. reflexivity. Qed.
