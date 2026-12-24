(* Distributed under the terms of the MIT license. *)
(** Delay a simultaneous substitution while the next weak-head step
    is syntactically determined. Unrecognized heads keep the ordinary
    request, so that the declaration-local WHNF cache still sees them. *)
From Stdlib Require Import List Bool.
From Partial Require Import PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateBetaSpine TemplateConversion
  TemplateConversionPartial.
Import ListNotations.
Local Notation "'let*' x ':=' a 'in' b" :=
 (TemplatePartial.action_bind a (fun x => b)) (at level 10, x pattern, a at level 100, b at level 200).

Definition norm (s : list term) := map (shared_subst0 []) s.

(** In [subst s 0 (let x := a in b)], the substitution on [b] starts
    at one. Eliminating the let first pushes the instantiated [a] in front
    of [s]. Older values require mkApps normalization even on open terms. *)
Fixpoint suspend (Γ : E.context) (s : list term) (body : term) : TemplatePartial.action term :=
  match body with
  | tCast t _ _ => suspend Γ s t
  | tLetIn _ a _ b => suspend Γ (shared_subst0 s a :: norm s) b
  | tApp (tLambda _ _ b) [a] =>
      suspend Γ (shared_subst0 s a :: norm s) b
  | tApp (tLambda _ _ b) (a :: rest) =>
      TemplatePartial.call_whnf Γ (beta_spine (shared_subst0 s a) (norm s) b
                       (map (shared_subst0 s) rest))
  | _ => TemplatePartial.call_whnf Γ (shared_subst0 s body)
  end.

Fixpoint beta (Γ : E.context) newest older body (args : list term) {struct args} :=
  match args with
  | [] => suspend Γ (newest :: older) body
  | a :: rest =>
      match body with
      | tLambda _ _ b => beta Γ a (shared_subst0 [] newest :: older) b rest
      | _ => TemplatePartial.call_whnf Γ (beta_spine newest older body args)
      end
  end.

Section Reduction.
Context (ds : E.global_declarations) (us : template_universe_comparison).

Definition apply_head Γ f args :=
  match f, args with
  | tLambda _ _ b, a :: rest => beta Γ a [] b rest
  | _, _ => TemplatePartial.p_application_step ds us Γ f args
  end.

(** Keep all branch selection and field validation checks. Only the
    selected branch is passed to the suspended reducer. *)
Definition case_head Γ ci (p : predicate term) c (brs : list (branch term)) :=
  match template_inductive ds ci.(ci_ind) with
  | Some (md, id) =>
    match id.(E.ind_relevance) with
    | Relevant =>
      let* c' := TemplatePartial.call_whnf Γ c in
      let '(head,args) := decompose_app c' in
      match head with
      | tConstruct ind k inst =>
        if eqb ind ci.(ci_ind) then
          let* same := TemplatePartial.lift_option (template_masked_compare us ind inst p.(puinst)) in
          if same then
            let* br := TemplatePartial.lift_option (nth_error brs k) in
            let* cd := TemplatePartial.lift_option (nth_error id.(E.ind_ctors) k) in
            let* fields := TemplatePartial.lift_option (template_fields_context ci.(ci_ind) p.(puinst) md cd p.(pparams) br.(bcontext)) in
            let* values := TemplatePartial.lift_option (template_context_values fields (skipn ci.(ci_npar) args)) in
            suspend Γ values br.(bbody)
          else TemplatePartial.lift_option None
        else TemplatePartial.lift_option None
      | tCoFix _ _ => TemplatePartial.lift_option None
      | _ => TemplatePartial.lift_option (Some (tCase ci p c' brs))
      end
    | Irrelevant => TemplatePartial.whnf_step ds us Γ (tCase ci p c brs)
    end
  | None => TemplatePartial.lift_option None
  end.

Definition reduce Γ t :=
  match t with
  | tApp f args =>
      let* f' := TemplatePartial.call_whnf Γ f in
      let '(head,prefix) := decompose_app f' in
      apply_head Γ head (prefix ++ args)
  | tCase ci p c brs => case_head Γ ci p c brs
  | _ => TemplatePartial.whnf_step ds us Γ t
  end.
End Reduction.

(** Unfold once so the extraction hook can refer to the unmodified step. *)
Definition reference := Eval unfold TemplatePartial.step in TemplatePartial.step.
Definition enabled (_ : unit) := false.
Definition step ds us (q : template_request) :
    orec template_request template_response (template_response q) :=
  if enabled tt then
    match q as r return orec template_request template_response (template_response r) with
    | request_whnf Γ t => TemplatePartial.whnf_share ds us Γ t (fun _ => reduce ds us Γ t)
    | other => reference ds us other
    end
  else reference ds us q.

(* Keep these directives local to extractions that request this module.
   The split engine imports local requests through [step]. The reference
   remains available for comparisons with the original reducer. *)
From Stdlib Require Import Extraction.
Extract Constant enabled => "(fun _ -> Syntax_sharing.delayed_reduction)".
Extract Inlined Constant TemplateConversionPartial.TemplatePartial.step =>
  "DelayedReduction.step".
