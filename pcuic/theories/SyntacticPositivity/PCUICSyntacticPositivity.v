(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityUniformParameters.
Import PCUICEnvironment.

(** Strict positivity of a field, excluding nesting. Harmless lets remain
    binders; inspect their bodies without substituting their values. *)
Fixpoint positive_argument kn ninds (t : term) : bool :=
  if no_ind_occ kn t then true else
  match t with
  | tUp _ _ A | tUpA _ _ A => positive_argument kn ninds A
  | tProd _ _ _ A B => no_ind_occ kn A && positive_argument kn ninds B
  | tLetIn _ _ value A body _ =>
    no_ind_occ kn value && no_ind_occ kn A &&
    positive_argument kn ninds body
  | tInd ind _ args =>
    eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
    forallb (no_ind_occ kn) args
  | _ => false
  end.

(** Inspect the complete constructor type, including result parameters.
    Telescope definitions introduce no argument; only their values must be
    block-free, while typing validates their possibly recursive types. *)
Fixpoint positive_constructor kn ninds component (t : term) : bool :=
  match t with
  | tUp _ _ A | tUpA _ _ A => positive_constructor kn ninds component A
  | tProd _ _ _ A B =>
    positive_argument kn ninds A && positive_constructor kn ninds component B
  | tLetIn _ _ value A body _ =>
    no_ind_occ kn value &&
    positive_constructor kn ninds component body
  | tInd ind _ args =>
    eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
    Nat.eqb ind.(inductive_ind) component && forallb (no_ind_occ kn) args
  | _ => false
  end.

(** Check the constructor shapes and require assumption-only parameter and
    index contexts. *)
Definition check_syntactic_positivity_shape (kn : kername) (mib : mutual_inductive_body) : bool :=
  is_assumption_context mib.(ind_params) &&
  forallb (fun body => is_assumption_context body.(ind_indices)) mib.(ind_bodies) &&
  check_mutual_inductive_body
    (fun i ctor => positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type)) mib.

(** Check the declaration shape and rule out nontrivial lifts on uniform
    arguments. *)
Definition check_syntactic_positivity (Σ : global_env_ext) kn mib : bool :=
  check_syntactic_positivity_shape kn mib && check_uniform_parameter_lifts Σ kn mib.
