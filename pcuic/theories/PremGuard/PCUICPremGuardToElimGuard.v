(* Distributed under the terms of the MIT license. *)
(** Translate a fixpoint block using the existing dependent eliminator.
    Construction performs no guard or typing verification. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICRecursionSyntax
  PCUICSigmaCalculus PCUICAnnotatedTerm PCUICContextSubst.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
Import PCUICEnvironment.
Import RecursionSyntax.
Set Default Goal Selector "!".

Local Infix "@@" := Basics.apply (at level 20).

Import OptionMonadNotation.

(** Read the declared telescope through the structural argument. *)
Definition read_source_type (source : def sort term) :=
  strip_prods_s (S source.(rarg)) source.(dtype) source.(dsort).

(** Close the remaining result, including trailing products, as a motive. *)
Definition make_motive (ctx : context) (result : term) (result_sort : sort) : term :=
  it_mkLambda_or_LetIn ctx (tSort result_sort) (Sort.super result_sort) result.

(** Apply [f] to [args], instantiating product annotations with [values].
    Lets extend the substitution without consuming arguments; return [None]
    if arguments remain after the exposed telescope ends. *)
Fixpoint apply_arguments_from_type (ty f : term) (values args : list term) : option term :=
  match ty with
  | tUp _ _ A => apply_arguments_from_type A f values args
  | tProd na sA sB A B =>
      match args with
      | [] => Some f
      | arg :: rest =>
          apply_arguments_from_type B
            (tApp na sA sB (subst values 0 A) (subst values 1 B) f arg)
            (arg :: values) rest
      end
  | tLetIn _ _ value _ body _ =>
      apply_arguments_from_type body f (subst values 0 value :: values) args
  | _ =>
      match args with
      | [] => Some f
      | _ => None
      end
  end.

(** Find the entry case below the leading lambdas. Each lift is stored
    with its operand type after the remaining lambda binders. The list
    is in outside-to-inside order and is scoped at the entry case. *)
Fixpoint decompose_entry (remaining : nat) (body : term)
    : option (term * list (term * sort)) :=
  match body with
  | tUp s target inner =>
      match remaining with
      | 0 =>
          let* (entry, lifts) := decompose_entry 0 inner in
          Some (entry, (tSort s, target) :: lifts)
      | S _ => None
      end
  | tUpA arity target inner =>
      let* (_, result) := strip_prods remaining arity in
      let* (entry, lifts) := decompose_entry remaining inner in
      Some (entry, (result, target) :: lifts)
  | tLambda _ _ _ _ _ inner =>
      match remaining with
      | 0 => Some (body, [])
      | S remaining => decompose_entry remaining inner
      end
  | _ =>
      match remaining with
      | 0 => Some (body, [])
      | S _ => None
      end
  end.

(** The residual operand types are scoped outside the constructor fields.
    Add the wrappers before specializing the branch so their cached types
    undergo the same instantiation as its other annotations. *)
Definition apply_entry_lifts (branch_depth : nat) (lifts : list (term * sort))
    (body : term) : term :=
  fold_right (fun '(arity, target) inner => up_at (lift0 branch_depth arity) target inner)
    body lifts.

(** Exchange the fixed prefix and recursive functions below the varying
    binders and constructor fields. The fixed telescope is read from the
    declared type, outside the recursive context. *)
Definition exchange_fixed_arguments (nfix nfixed depth : nat) (body : term) : term :=
  if nfixed == 0 then body else
  rename (shiftn depth (fun n =>
    if n <? nfixed then nfix + n
    else if n <? nfixed + nfix then n - nfixed
    else n)) body.

(** Look up an original recursive-function index [n] in [rargs].
    Return its structural argument's position in an application, or [None]. *)
Fixpoint lookup_recarg (n : nat) (rargs : list (nat * nat)) : option nat :=
  match rargs with
  | [] => None
  | (rec, arg) :: rargs => if n == rec then Some arg else lookup_recarg n rargs
  end.

(** Shift the recursive-function lookup keys beneath [k] source binders.
    Positions of structural arguments within applications remain unchanged. *)
Definition lift_rargs (k : nat) (rargs : list (nat * nat)) : list (nat * nat) :=
  map (fun (recarg : nat * nat) => let '(rec, arg) := recarg in (k + rec, arg)) rargs.

(** Apply IH [f] using product annotations from [ty], instantiated by [values].
    Lets consume no arguments; beyond the exposed telescope, retain the
    supplied application annotations. *)
Fixpoint apply_hypothesis_arguments (ty f : term) (values : list term)
    (args : list app_annot) : term :=
  match ty with
  | tUp _ _ A => apply_hypothesis_arguments A f values args
  | tProd na sA sB A B =>
      match args with
      | [] => f
      | arg :: rest => apply_hypothesis_arguments B
          (tApp na sA sB (subst values 0 A) (subst values 1 B) f arg.(aa_arg))
          (arg.(aa_arg) :: values) rest
      end
  | tLetIn _ _ value _ body _ =>
      apply_hypothesis_arguments body f (subst values 0 value :: values) args
  | _ => mkApps f args
  end.

(** Select the translated structural argument and use the IH immediately after
    its head variable. Read the IH type from the fixed method context, accounting
    for [binder_depth] local binders; append any trailing call arguments. *)
Definition apply_hypothesis (rarg : nat) (ctx_args_indhyp : context) (binder_depth : nat)
    (spine : list app_annot) : option term :=
  let* recursive := nth_error spine rarg in
  let '(head, args) := decompose_app recursive.(aa_arg) in
  match head with
  | tRel arg =>
      let indhyp_index := arg - 1 in
      let context_index := arg - binder_depth - 1 in
      let* indhyp_decl := nth_error ctx_args_indhyp context_index in
      let indhyp_type := lift0 (binder_depth + S context_index) indhyp_decl.(decl_type) in
      let result := apply_hypothesis_arguments indhyp_type (tRel indhyp_index) [] args in
      Some (mkApps result (skipn (S rarg) spine))
  | _ => None
  end.

(** Replace recursive calls identified by [rargs] with adjacent IH applications.
    Preserve the context and ordinary variables. Visit ambient annotations as
    well, since encoding nested fixpoints can introduce calls in them. Read IH
    types from [ctx_args_indhyp] in this same context; retain unmatched calls.
    [spine] accumulates transformed arguments in application order. *)
Fixpoint substitute_reccall (rargs : list (nat * nat))
    (ctx_args_indhyp : context) (binder_depth : nat)
    (t : term) (spine : list app_annot) {struct t} : term :=
  (* helpers *)
  let replace_calls := substitute_reccall rargs ctx_args_indhyp binder_depth in
  let replace_calls_under_binders (k : nat) := substitute_reccall (lift_rargs k rargs) ctx_args_indhyp (k + binder_depth) in
  let apply_spine (t : term) : term := mkApps t spine in
  (* main code *)
  match t with
  | tRel n =>
      let replacement :=
        let* rarg := lookup_recarg n rargs in
        apply_hypothesis rarg ctx_args_indhyp binder_depth spine in
      match replacement with
      | Some result => result
      | None => apply_spine (tRel n)
      end
  | tApp na sA sB A B f arg =>
      let arg' := replace_calls arg [] in
      replace_calls f (mk_app_annot na sA sB (replace_calls A [])
        (replace_calls_under_binders 1 B []) arg' :: spine)
  | tUp s s' A => apply_spine (tUp s s' (replace_calls A []))
  | tUpA T s f => apply_spine (tUpA (replace_calls T []) s (replace_calls f []))
  | tStr names payload e => apply_spine (tStr names payload (replace_calls e []))
  | tNat _ _ => apply_spine t
  | tVar name => apply_spine (tVar name)
  | tEvar key args =>
      let args' := map (fun (a : term) => replace_calls a []) args in
      apply_spine (tEvar key args')
  | tSort s => apply_spine (tSort s)
  | tConst kn u => apply_spine (tConst kn u)
  | tInd ind u args =>
      let args' := map (fun (a : term) => replace_calls a []) args in
      apply_spine (tInd ind u args')
  | tConstruct ind constructor u args =>
      let args' := map (fun (a : term) => replace_calls a []) args in
      apply_spine (tConstruct ind constructor u args')
  | tLambda na sA sB A B body =>
      let A' := replace_calls A [] in
      let body' := replace_calls_under_binders 1 body [] in
      apply_spine (tLambda na sA sB A' (replace_calls_under_binders 1 B []) body')
  | tProd na sA sB A body =>
      let A' := replace_calls A [] in
      let body' := replace_calls_under_binders 1 body [] in
      apply_spine (tProd na sA sB A' body')
  | tLetIn na sA value A body B =>
      let value' := replace_calls value [] in
      let A' := replace_calls A [] in
      let body' := replace_calls_under_binders 1 body [] in
      apply_spine (tLetIn na sA value' A' body' (replace_calls_under_binders 1 B []))
  | tProj pr u params s value =>
      let value' := replace_calls value [] in
      apply_spine (tProj pr u (map (fun p => replace_calls p []) params) s value')
  | tCase ci p value branches =>
      (** Cached contexts are declaration-local schemas, not program terms. *)
      let params := map (fun (a : term) => replace_calls a []) p.(pparams) in
      let indices := map (fun (a : term) => replace_calls a []) p.(pindices) in
      let result := replace_calls_under_binders #|p.(pcontext)| p.(preturn) [] in
      let value' := replace_calls value [] in
      let branches' := map (fun (br : branch term) =>
        let body := replace_calls_under_binders #|br.(bcontext)| br.(bbody) [] in
        {| bcontext := br.(bcontext); bbody := body |}) branches in
      apply_spine (tCase ci {| puinst := p.(puinst); psort := p.(psort); pparams := params;
        pindices := indices; pcontext := p.(pcontext); preturn := result |} value' branches')
  | tFix defs index =>
      let defs' := map (map_def (fun (ty : term) => replace_calls ty [])
        (fun (body : term) => replace_calls_under_binders #|defs| body [])) defs in
      apply_spine (tFix defs' index)
  | tCoFix defs index =>
      let defs' := map (map_def (fun (ty : term) => replace_calls ty [])
        (fun (body : term) => replace_calls_under_binders #|defs| body [])) defs in
      apply_spine (tCoFix defs' index)
  | tPrim p =>
      let p' := map_prim (fun (t : term) => replace_calls t []) p in
      apply_spine (tPrim p')
  end.

(** An entry match is read once per member. Its branches stay under the
    original constructor fields until method instantiation. *)
Record encoding_source := {
  source_motive : term;
  source_branches : list (nat * branch term)
}.

Definition prepare_source (nfixed : nat) (idecl : one_inductive_body)
    (source : def sort term) (varying : context) (result : term) (s : sort)
    : option encoding_source :=
  let* (core, lifts) := decompose_entry (S source.(rarg)) source.(dbody) in
  match core with
  | tCase _ _ (tRel 0) branches =>
      let branch_source br :=
        let wrap := apply_entry_lifts #|br.(bcontext)| lifts in
        (#|br.(bcontext)| + (S source.(rarg) - nfixed), map_branch wrap id br) in
      Some {| source_motive := make_motive varying result s;
              source_branches := map branch_source (firstn #|idecl.(ind_ctors)| branches) |}
  | _ => None
  end.

(** Specialize the generated telescope under the fixed prefix. Branch terms
    are instantiated under the recursive binders until calls have been replaced. *)
Definition encode_method (defs : mfixpoint) (nfixed : nat) (s : sort)
    (method : eliminator_method) (values : list term) (source : nat * branch term) : term :=
  let bbody := exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody) in
  let ctx := subst_context values 0 method.(method_inputs) in
  let depth := #|ctx| in
  let specialize := subst values depth in
  let replacements := map tRel method.(method_field_positions) ++
    List.rev (map specialize method.(method_motive_arguments)) in
  let bbody := inst (fun n =>
    match nth_error replacements n with
    | Some value => lift #|defs| depth value
    | None => tRel (depth + (n - source.1))
    end) bbody in
  let rargs := mapi (fun i (def : def sort term) =>
    (depth + (#|defs| - S i), def.(rarg))) defs in
  let bbody := substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 bbody [] in
  let bbody := rename (shiftn depth (fun n => n - #|defs|)) bbody in
  it_mkLambda_or_LetIn ctx (specialize method.(method_result)) s bbody.

(** Methods are declared in constructor order. Each completed method supplies
    the newest entry of the substitution for the next method. *)
Fixpoint encode_methods (defs : mfixpoint) (nfixed : nat) (s : sort)
    (methods : list eliminator_method) (sources : list (nat * branch term))
    (values : list term) : option (list term) :=
  match methods, sources with
  | [], [] => Some []
  | method :: methods, source :: sources =>
      let encoded := encode_method defs nfixed s method values source in
      option_map (cons encoded) (encode_methods defs nfixed s methods sources (encoded :: values))
  | _, _ => None
  end.

(** Read the fixed telescope and the uniform arguments under it.
    Only the non-uniform parameters and indices are lowered away. *)
Definition recover_encoding_inputs (Σ : global_env) (defs : mfixpoint)
    : option (kername * mutual_inductive_body * Instance.t * context * list term * sort) :=
  let* source := nth_error defs 0 in
  let* (_, ty) := strip_prods source.(rarg) source.(dtype) in
  match strip_up ty with
  | tProd _ _ result_sort domain _ =>
      let* (ind, u, args) := PCUICFixPremGuard.view_appplied_tInd (strip_lifts domain) in
      let kn := ind.(inductive_mind) in
      match lookup_env Σ kn with
      | Some (InductiveDecl mib) =>
          let* component := nth_error mib.(ind_bodies) ind.(inductive_ind) in
          let nuniform := count_uniform_parameters kn mib in
          let nvarying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices) in
          let* (fixed, _) := strip_prods (source.(rarg) - nvarying) source.(dtype) in
          let uniform := map (rename (fun i => i - nvarying)) (firstn nuniform args) in
          Some (kn, mib, u, fixed, uniform, result_sort)
      | _ => None
      end
  | _ => None
  end.

(** Build motives and methods under the fixed prefix and abstract it once
    around the eliminator application. The current encoder generates one
    eliminator at the first member's result sort, so every member must
    have that exact sort. PremGuard only requires a common result class. *)
Definition encode_fix (Σ : global_env_ext) (defs : mfixpoint) (focus : nat) : option term :=
  if PCUICFixPremGuard.check_common_result_sort defs then
    let* (kn, mib, u, fixed, uniform, s) := recover_encoding_inputs Σ.1 defs in
    let nfixed := #|fixed| in
    let* (params, open_methods) := prepare_eliminator
      (fun methods method => method :: methods) [] kn u mib s in
    let* sources := map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, result_sort) := read_source_type source in
      prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result result_sort)
      mib.(ind_bodies) defs) in
    let motives := map source_motive sources in
    let* values := make_context_subst (List.rev (params.(elim_motives) ++ params.(elim_uniform)))
      (uniform ++ motives) [] in
    let* methods := encode_methods defs nfixed s (List.rev open_methods)
      (List.concat (map source_branches sources)) values in
    let* components := gen_elim_components_prepared mib kn u s params in
    let block := map (close_component #|mib.(ind_bodies)| s) components in
    let* selected := nth_error block focus in
    let* encoded := apply_arguments_from_type selected.(dtype) (tFix block focus) []
      (uniform ++ motives ++ methods) in
    let* source := nth_error defs focus in
    let* (fixed, result, result_sort) := strip_prods_s nfixed source.(dtype) source.(dsort) in
    Some (it_mkLambda_or_LetIn fixed result result_sort encoded)
  else None.
