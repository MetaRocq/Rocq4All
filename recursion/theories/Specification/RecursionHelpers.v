(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast.
Import PCUICEnvironment.

(** Generate an eliminator type or body for a mutual block, selected component,
    universe instance and target sort. [None] denotes generation failure. *)
Definition pcuic_eliminator_generator :=
  mutual_inductive_body -> inductive -> Instance.t -> sort -> option PCUICAst.term.

(** The Template counterpart, with the same component, instance and target sort. *)
Definition template_eliminator_generator :=
  Ast.Env.mutual_inductive_body -> inductive -> Instance.t -> sort -> option Ast.term.

(** A formation or support condition on a named PCUIC mutual block in an
    environment. The condition may carry evidence in [Type]. *)
Definition pcuic_inductive_predicate :=
  global_env_ext -> kername -> mutual_inductive_body -> Type.

(** An executable positivity check for one PCUIC constructor type.
    The component index identifies its inductive within the mutual block. *)
Definition pcuic_positivity_checker :=
  global_env_ext -> kername -> mutual_inductive_body -> nat -> PCUICAst.term -> bool.

(** Use Boolean acceptance as the constructor certificate required by PCUIC. *)
Definition positivity_criterion_of_bool (pc : pcuic_positivity_checker) : PositivityCriterion :=
  {| positive_constructor Σ kn mib i T := pc Σ kn mib i T = true |}.

(** An executable positivity check on a Template constructor declaration. *)
Definition template_positivity_checker :=
  Ast.Env.global_env_ext -> kername -> Ast.Env.mutual_inductive_body ->
    nat -> Ast.Env.constructor_body -> bool.

(** Recursive field heads use the supplied universe instance, traversing
    product codomains and let bodies. Other inductive blocks are unrestricted. *)
Fixpoint recursive_head_instance kn (u : Instance.t) (ty : term) : Prop :=
  match ty with
  | tProd _ _ _ _ body => recursive_head_instance kn u body
  | tLetIn _ _ _ _ body _ => recursive_head_instance kn u body
  | tInd ind instance _ => eqb kn ind.(inductive_mind) -> instance = u
  | _ => True
  end.

(** Recursive constructor fields use the block's abstract universe instance. *)
Definition recursive_instances_are_abstract kn (mib : mutual_inductive_body) :=
  All (fun component =>
    All (fun ctor =>
      All (fun d => d.(decl_body) = None ->
                    recursive_head_instance kn (abstract_ind_instance mib) d.(decl_type)
        ) ctor.(cstr_args)
      ) component.(ind_ctors)
    ) mib.(ind_bodies).

(** Skip the uniform prefix in declaration order, counting assumptions only.
    The generator leaves a let immediately after the last uniform assumption
    in the non-uniform suffix, so it must be rejected here too. *)
Fixpoint parameters_without_lets (uniform : nat) (params : context) : bool :=
  match params with
  | [] => true
  | d :: params =>
    match uniform, d.(decl_body) with
    | 0, Some _ => false
    | 0, None => parameters_without_lets 0 params
    | S n, None => parameters_without_lets n params
    | S _, Some _ => parameters_without_lets uniform params
    end
  end.

Definition indices_without_lets (mib : mutual_inductive_body) : bool :=
  forallb (fun body => forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) body.(ind_indices))
    mib.(ind_bodies).
