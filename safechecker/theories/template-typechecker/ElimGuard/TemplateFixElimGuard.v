(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateStaged.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import
  TemplateSyntacticPositivityEliminators TemplateSyntacticPositivityUniformParameters.
Import Ast.Env OptionMonadNotation.

(** Recognize closed fixpoints by regenerating the eliminator for the
    structural argument of the first definition. Compare the entire mutual
    block modulo binder names, preserving binder relevance and order. *)

(** * Recover the inductive block and motive sort *)

(** Locate the structural domain without reducing it. Lets occupy positions
    in the context but do not consume a recursive argument. *)
Fixpoint get_structural_domain (rarg : nat) (ty : term) {struct ty} : option term :=
  match ty with
  | tProd _ domain codomain =>
      match rarg with
      | 0 => Some domain
      | S preceding => get_structural_domain preceding codomain
      end
  | tLetIn _ _ _ body => get_structural_domain rarg body
  | _ => None
  end.

(** Read the explicit sort at the end of the first motive's type. The motive
    follows the entire uniform telescope, including its local definitions. *)
Definition recover_eliminator_sort (nuniform : nat) (definition : def term) : option sort :=
  let '(telescope, _) := TemplateSyntacticPositivityEliminators.decompose_prod_decls definition.(dtype) in
  let* motive := nth_error (List.rev telescope) nuniform in
  let '(_, result) := TemplateSyntacticPositivityEliminators.decompose_prod_decls motive.(decl_type) in
  match result with
  | tSort target => Some target
  | _ => None
  end.

(** Recover the inputs to eliminator generation from the first definition.
    A pending declaration has no constructors to generate methods for. *)
Definition recover_eliminator_header (ds : template_staged_declarations) (defs : mfixpoint term)
    : option (mutual_inductive_body * inductive * Instance.t * sort) :=
  match defs with
  | [] => None
  | definition :: _ =>
    let* domain := get_structural_domain definition.(rarg) definition.(dtype) in
    let* (ind, u) := direct_destInd domain in
    let kn := ind.(inductive_mind) in
    match staged_completed_lookup ds kn with
    | Some (InductiveDecl mib) =>
        let uniform := (TemplateSyntacticPositivityUniformParameters.split_parameter_prefix
          (count_uniform_parameters kn mib) (List.rev mib.(ind_params))).1 in
        let* target := recover_eliminator_sort #|uniform| definition in
        Some (mib, ind, u, target)
    | _ => None
    end
  end.

(** * Compare syntax modulo binder names *)

(** Erase the name of a binder while preserving its relevance. *)
Definition erase_binder_name (binder : aname) : aname :=
  map_binder_annot (fun _ => nAnon) binder.

(** Compare syntax modulo the names of bound variables. Relevance and the
    number and order of binders remain visible. *)
Fixpoint erase_binder_names (t : term) : term :=
  let erase_def d :=
    {| dname := erase_binder_name d.(dname);
       dtype := erase_binder_names d.(dtype);
       dbody := erase_binder_names d.(dbody);
       rarg := d.(rarg) |} in
  match t with
  | tStr ind ctor value => tStr ind ctor (erase_binder_names value)
  | tEvar ev args => tEvar ev (map erase_binder_names args)
  | tCast value kind ty =>
      tCast (erase_binder_names value) kind (erase_binder_names ty)
  | tProd binder domain codomain =>
      tProd (erase_binder_name binder) (erase_binder_names domain) (erase_binder_names codomain)
  | tLambda binder domain body =>
      tLambda (erase_binder_name binder) (erase_binder_names domain) (erase_binder_names body)
  | tLetIn binder value ty body =>
      tLetIn (erase_binder_name binder) (erase_binder_names value)
        (erase_binder_names ty) (erase_binder_names body)
  | tApp fn args => tApp (erase_binder_names fn) (map erase_binder_names args)
  | tCase info pred scrutinee branches =>
      let pred' :=
        {| puinst := pred.(puinst);
           pparams := map erase_binder_names pred.(pparams);
           pcontext := map erase_binder_name pred.(pcontext);
           preturn := erase_binder_names pred.(preturn);
           pinvert := option_map (map erase_binder_names) pred.(pinvert) |} in
      let branches' := map (fun branch =>
        {| bcontext := map erase_binder_name branch.(bcontext);
           bbody := erase_binder_names branch.(bbody) |}) branches in
      tCase info pred' (erase_binder_names scrutinee) branches'
  | tProj proj value => tProj proj (erase_binder_names value)
  | tFix defs focus => tFix (map erase_def defs) focus
  | tCoFix defs focus => tCoFix (map erase_def defs) focus
  | tArray u values default ty =>
      tArray u (map erase_binder_names values) (erase_binder_names default) (erase_binder_names ty)
  | _ => t
  end.

(** * Check the mutual block *)

(** Check that the selected component exists before generating the block.
    Template retains the component index in the recovered inductive head. *)
Definition generate_block (mib : mutual_inductive_body) (ind : inductive) u target :=
  let* _ := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  TemplateSyntacticPositivityEliminators.gen_elim_block mib ind.(inductive_mind) u target.

(** The guard checks a closed block. SafeChecker checks the kernel's
    well-formedness restrictions separately. *)
Definition check_fix (ds : template_staged_declarations) (_ : context) (defs : mfixpoint term) : bool :=
  closedn 0 (tFix defs 0) &&
  match recover_eliminator_header ds defs with
  | Some (mib, ind, u, target) =>
    match generate_block mib ind u target with
    | Some expected =>
      eqb_template_term (erase_binder_names (tFix defs 0))
        (erase_binder_names (tFix expected 0))
    | None => false
    end
  | None => false
  end.

(** Reject cofixpoints and recognize only the generated closed eliminator shape. *)
Definition elim_view_guard_checker : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix Γ defs =>
       if is_cofix then false else check_fix ds Γ defs |}.

(** Preserve the generated-block check on the adapted syntax. *)
Definition elim_guard_checker : TemplateGuardChecker :=
  guard_on_view elim_view_guard_checker.
