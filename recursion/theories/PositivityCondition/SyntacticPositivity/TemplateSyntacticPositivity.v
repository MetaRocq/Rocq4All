(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
Import Ast.Env.

(** Inspect computational syntax without unfolding definitions. Case inversion
    indices are included; Template has no additional typing annotations. *)
Fixpoint no_block_occurrence (kn : kername) (t : term) : bool :=
  let absent := no_block_occurrence kn in
  match t with
  | tInd ind _ | tConstruct ind _ _ => negb (eqb kn ind.(inductive_mind))
  | tEvar _ args => forallb absent args
  | tProd _ A B | tLambda _ A B => absent A && absent B
  | tLetIn _ value A body => absent value && absent A && absent body
  | tApp f args => absent f && forallb absent args
  | tCase ci p discr branches =>
    negb (eqb kn ci.(ci_ind).(inductive_mind)) &&
    forallb absent p.(pparams) &&
    (match p.(pinvert) with Some indices => forallb absent indices | None => true end) &&
    absent p.(preturn) && absent discr && forallb (fun b => absent b.(bbody)) branches
  | tProj p value => negb (eqb kn p.(proj_ind).(inductive_mind)) && absent value
  | tFix defs _ | tCoFix defs _ => forallb (test_def absent absent) defs
  | tArray _ values default ty => forallb absent values && absent default && absent ty
  | _ => true
  end.

(** A recursive field may end in a direct mutual occurrence, possibly beneath
    products and harmless lets. Recursive occurrences in arguments are nesting. *)
Fixpoint positive_argument kn ninds (t : term) : bool :=
  if no_block_occurrence kn t then true else
  match t with
  | tProd _ A B => no_block_occurrence kn A && positive_argument kn ninds B
  | tLetIn _ value A body =>
    no_block_occurrence kn value && no_block_occurrence kn A && positive_argument kn ninds body
  | _ =>
    let '(head, args) := decompose_app t in
    match head with
    | tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      forallb (no_block_occurrence kn) args
    | _ => false
    end
  end.

(** Check fields positively and require the result to name this component.
    Telescope definitions introduce no argument; their declared types may
    mention the block, provided their values are block-free. *)
Fixpoint positive_constructor kn ninds component (t : term) : bool :=
  match t with
  | tProd _ A B => positive_argument kn ninds A && positive_constructor kn ninds component B
  | tLetIn _ value A body => no_block_occurrence kn value &&
    positive_constructor kn ninds component body
  | _ =>
    let '(head, args) := decompose_app t in
    match head with
    | tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      Nat.eqb ind.(inductive_ind) component && forallb (no_block_occurrence kn) args
    | _ => false
    end
  end.

(** Template constructor types bind mutual references outside their parameters.
    Open these references with named heads before applying the syntactic check. *)
Definition check_constructor kn (mib : mutual_inductive_body) component (ctor : constructor_body) : bool :=
  let u := Instance.of_level_instance (abstract_instance mib.(ind_universes)) in
  let heads := List.rev (mapi (fun i _ => tInd (mkInd kn i) u) mib.(ind_bodies)) in
  positive_constructor kn #|mib.(ind_bodies)| component (Ast.subst heads 0 ctor.(cstr_type)).

Definition assumption_contextb (ctx : context) : bool :=
  forallb (fun decl => match decl.(decl_body) with None => true | Some _ => false end) ctx.

Definition check_syntactic_positivity kn (mib : mutual_inductive_body) : bool :=
  assumption_contextb mib.(ind_params) &&
  forallb (fun body => assumption_contextb body.(ind_indices)) mib.(ind_bodies) &&
  alli (fun i body => forallb (check_constructor kn mib i) body.(ind_ctors)) 0 mib.(ind_bodies).
