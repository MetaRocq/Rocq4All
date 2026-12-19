(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import StringLit.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Export PCUICToTemplateOccurrence.
Import Ast.Env.

(** A recursive field may end in a direct mutual occurrence, possibly beneath
    products and harmless lets. Recursive occurrences in arguments are nesting. *)
Fixpoint positive_argument kn ninds (t : term) : bool :=
  if template_no_ind_occ kn t then true else
  match t with
  | tCast value _ ty => template_no_ind_occ kn ty && positive_argument kn ninds value
  | tProd _ A B => template_no_ind_occ kn A && positive_argument kn ninds B
  | tLetIn _ value A body =>
    template_no_ind_occ kn value && template_no_ind_occ kn A && positive_argument kn ninds body
  | _ =>
    let '(head, args) := decompose_app t in
    match head with
    | tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      forallb (template_no_ind_occ kn) args
    | _ => false
    end
  end.

(** Check fields positively and require the result to name this component.
    Telescope definitions introduce no argument; their declared types may
    mention the block, provided their values are block-free. *)
Fixpoint positive_constructor kn ninds component (t : term) : bool :=
  match t with
  | tCast value _ ty =>
    template_no_ind_occ kn ty && positive_constructor kn ninds component value
  | tProd _ A B => positive_argument kn ninds A && positive_constructor kn ninds component B
  | tLetIn _ value A body => template_no_ind_occ kn value &&
    positive_constructor kn ninds component body
  | _ =>
    let '(head, args) := decompose_app t in
    match head with
    | tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      Nat.eqb ind.(inductive_ind) component && forallb (template_no_ind_occ kn) args
    | _ => false
    end
  end.

(** Template constructor types bind mutual references outside their parameters.
    Open these references with named heads before applying the syntactic check. *)
Definition check_constructor kn (mib : mutual_inductive_body) component (ctor : constructor_body) : bool :=
  let u := Instance.of_level_instance (abstract_instance mib.(ind_universes)) in
  let heads := List.rev (mapi (fun i _ => tInd (mkInd kn i) u) mib.(ind_bodies)) in
  positive_constructor kn #|mib.(ind_bodies)| component (Ast.subst heads 0 ctor.(cstr_type)).

(** Check that every declaration is an assumption, excluding local definitions. *)
Definition assumption_contextb (ctx : context) : bool :=
  forallb (fun decl => match decl.(decl_body) with None => true | Some _ => false end) ctx.

(** Check positivity for every mutual component and exclude lets in parameters and indices. *)
Definition check_syntactic_positivity kn (mib : mutual_inductive_body) : bool :=
  assumption_contextb mib.(ind_params) &&
  forallb (fun body => assumption_contextb body.(ind_indices)) mib.(ind_bodies) &&
  alli (fun i body => forallb (check_constructor kn mib i) body.(ind_ctors)) 0 mib.(ind_bodies).
