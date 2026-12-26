(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.

From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateConversionTwoContexts.
From Partial Require Import Util Partial.

Import PCUICEnvironment.

(** The entry matches all scrutinize members of the same mutual inductive.
    Only that declaration is needed to read the prefixes and tag the
    constructor fields. The shape check itself also tests that each
    entry match uses its expected inductive. *)
Definition check_fix_shape (ds : template_staged_declarations)
    (defs : TemplateBasicAst.mfixpoint Ast.term) : bool :=
  let skeleton := map template_guard_definition defs in
  match skeleton with
  | [] => false
  | d :: _ =>
    match PCUICFixPremGuard.structural_view d with
    | Some (_, ind, _, _) =>
      let kn := ind.(inductive_mind) in
      match template_guard_lookup ds kn with
      | Some block =>
        PCUICFixPremGuard.check_fix_shape (add_global_decl empty_global_env (kn, InductiveDecl block))
          skeleton
      | None => false
      end
    | None => false
    end
  end.

(** In the SProp configuration, the relevance of a checked signature
    determines its result class. *)
Definition check_fix (ds : template_staged_declarations)
    (defs : TemplateBasicAst.mfixpoint Ast.term) : bool :=
  template_fix_relevance_uniform defs && check_fix_shape ds defs.

Definition prem_guard_checker : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false else check_fix ds defs |}.

(** Keep the inferred sorts from the signature checks so Template
    PremGuard can check the result class before certifying the block. *)
Fixpoint collect_signature_sorts declarations universes
    `{backend : template_split_driver declarations universes}
    Γ (inputs : list direct_recursive_input) : partial (option (list sort)) :=
  match inputs with
  | [] => p_ret (Some [])
  | (d, (inferred, _)) :: rest =>
      direct_bind (direct_sort declarations universes Γ (inferred tt)) (fun s =>
        if eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
        then direct_bind (collect_signature_sorts declarations universes Γ rest)
          (fun sorts => p_ret (Some (s :: sorts)))
        else p_ret None)
  end.

Definition check_signature_result_class (sorts : list sort) : bool :=
  match sorts with
  | [] => false
  | s :: _ => forallb (fun t => Bool.eqb (Sort.is_propositional t) (Sort.is_propositional s)) sorts
  end.
