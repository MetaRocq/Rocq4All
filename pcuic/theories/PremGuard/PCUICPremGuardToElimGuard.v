(* Distributed under the terms of the MIT license. *)
(** Translate a fixpoint block using the existing dependent eliminator.
    Construction performs no guard or typing verification. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICRecursionSyntax
  PCUICSigmaCalculus PCUICAnnotatedTerm.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
Import PCUICEnvironment.
Import RecursionSyntax.
Set Default Goal Selector "!".

Local Infix "@@" := Basics.apply (at level 20).

Import OptionMonadNotation.

(** Turn the first [S source.(rarg)] products into motive lambdas.
    The remaining type becomes the motive body, including any trailing products;
    return [None] if the required products are not exposed. *)
Definition compute_motive_of_type (nfixed : nat) (source : def sort term) : option term :=
  let* (ctx, result, result_sort) :=
    strip_prods_s (S source.(rarg)) source.(dtype) source.(dsort) in
  let ctx := firstn (S source.(rarg) - nfixed) ctx in
  Some (it_mkLambda_or_LetIn ctx (tSort result_sort) (Sort.super result_sort) result).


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

(** Remove the source products through its structural argument, then substitute
    [args] in declaration order into the residual type under [depth] target binders.
    Return that type and its stored sort, or [None] if decomposition fails. *)
Definition instantiate_result (nfixed : nat) (source : def sort term) (depth : nat) (args : list term) : option (term * sort) :=
  let* (_, result, result_sort) :=
    strip_prods_s (S source.(rarg)) source.(dtype) source.(dsort) in
  Some (subst (List.rev args) 0 (lift depth (S source.(rarg) - nfixed) result), result_sort).

(** Traverse [decls] in declaration order, consuming [args] for assumptions
    and substituting let values. Accumulate replacements newest first in [values];
    missing arguments fail, while extra arguments are ignored. *)
Fixpoint compute_parameter_substitution (decls : context) (args values : list term)
    : option (list term) :=
  match decls with
  | [] => Some values
  | decl :: decls =>
      match decl.(decl_body) with
      | Some value => compute_parameter_substitution decls args (subst values 0 value :: values)
      | None => match args with
          | arg :: args => compute_parameter_substitution decls args (arg :: values)
          | [] => None
          end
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

Section ComputeMethods.
  Context (kn : kername) (u : Instance.t) (nup : nat)
    (mib : mutual_inductive_body) (defs : mfixpoint) (nfixed : nat) (output_sort : sort)
    (uniform_args : list term).

(** Exchange the fixed prefix and recursive functions below the varying
    binders and constructor fields. The fixed telescope is read from the
    declared type, outside the recursive context. *)
Definition exchange_fixed_arguments (nfix nfixed depth : nat) (body : term) : term :=
  if nfixed == 0 then body else
  rename (shiftn depth (fun n =>
    if n <? nfixed then nfix + n
    else if n <? nfixed + nfix then n - nfixed
    else n)) body.

(** Specialize source indices and the structural argument before inserting IHs.
    Context declarations are stored without fctx; body and result retain its binders. *)
Definition instantiate_indices_struct (source : def sort term) (pos_idecl pos_ctor : nat)
    (ctor : constructor_body) (bbody : term)
    : option (context * context * term * term * sort) :=
  let '(uniform, nonuniform) := get_params_sep nup mib u in
  let* uniform_values := compute_parameter_substitution (List.rev uniform) uniform_args [] in
  let nonuniform_ctx := subst_context uniform_values 0 nonuniform in
  let '(raw_args, raw_indices) := get_args u ctor in
  let args := subst_context uniform_values #|nonuniform| raw_args in
  (* Instantiate constructor indices using the original argument binders. *)
  let depth := #|args| + #|nonuniform_ctx| in
  let nu_args := context_arguments nonuniform_ctx #|args| in
  let parameters := map (lift0 depth) uniform_args ++ nu_args in
  let* parameter_values := compute_parameter_substitution (List.rev (subst_instance u mib.(ind_params))) parameters [] in
  let indices := map (subst (map tRel (seq 0 #|args|) ++ parameter_values) 0) raw_indices in
  (* Reconstruct the structural argument as this constructor applied to its arguments. *)
  let ctor_args := context_arguments args 0 in
  let constructed := tConstruct (mkInd kn pos_idecl) pos_ctor u (parameters ++ ctor_args) in
  let varying := nu_args ++ indices in
  (* Instantiate the source result type with constructor indices and structural argument. *)
  let* (method_result_type, method_result_sort) := instantiate_result nfixed source depth (varying ++ [constructed]) in
  (* Specialize source binders while retaining the mutual fixpoint binders. *)
  let subst_branch_binders := map tRel (seq 0 #|args|) ++ constructed :: List.rev varying in
  let original_depth := #|args| + (S source.(rarg) - nfixed) in
  let assignment (n : nat) : term :=
    match nth_error subst_branch_binders n with
    | Some value => lift #|defs| depth value
    | None => tRel (depth + (n - original_depth))
    end in
  Some (nonuniform_ctx, args, inst assignment bbody,
    lift #|defs| depth method_result_type, method_result_sort).

(** Classify the original argument before uniform substitution, then instantiate the matching
    function's result type and quantify any argument-local binders. Return [Some None]
    for other arguments or let declarations, and [None] when construction fails. *)
Definition compute_recursive_hypothesis (depth : nat)
    (original decl : context_decl) : option (option (term * sort)) :=
  match original.(decl_body) with
  | Some _ => Some None
  | None =>
      let '(_, original_head, _) :=
        decompose_prod_decls original.(decl_type) original.(decl_sort) in
      match PCUICFixPremGuard.view_appplied_tInd original_head with
      | Some (ind, _, _) =>
          if ind.(inductive_mind) == kn then
            let '(locals, head, _) :=
              decompose_prod_decls (lift0 1 decl.(decl_type)) decl.(decl_sort) in
            let* (_, _, args) := PCUICFixPremGuard.view_appplied_tInd head in
            let* source := nth_error defs ind.(inductive_ind) in
            let* arg := apply_arguments_from_type (lift0 (S #|locals|) decl.(decl_type))
              (tRel #|locals|) [] (context_arguments locals 0) in
            let* (result, result_sort) := instantiate_result nfixed source (#|locals| + depth)
              (skipn nup args ++ [arg]) in
            Some (Some (close_prods locals result_sort result))
          else Some None
      | None => Some None
      end
  end.

(** Share argument relocation and IH insertion with eliminator generation.
    Original declarations determine recursion before uniform substitution. *)
Definition compute_method_context (base_depth : nat)
    (args : list (context_decl * context_decl)) (ctx : context)
    (relocated_arg_indices : list nat) : option (context * list nat) :=
  interleave_induction_hypotheses
    (fun ctx original arg => compute_recursive_hypothesis (S #|ctx|) original arg)
    output_sort base_depth args ctx relocated_arg_indices.

(** Insert IH binders and rename the body and result, retaining fctx.
    Return the final method context without fctx, for IH type lookup and abstraction. *)
Definition insert_induction_hypotheses (uctx original_args args : context) (bbody result : term)
    : option (context * term * term) :=
  let* (ctx_args_indhyp, relocated_arg_indices) :=
    compute_method_context #|uctx| (List.rev (combine original_args args)) uctx [] in
  let inserted := #|ctx_args_indhyp| - (#|uctx| + #|args|) in
  let reindex (n : nat) : nat :=
    match nth_error relocated_arg_indices n with
    | Some position => position
    | None => inserted + n
    end in
  Some (ctx_args_indhyp, rename reindex bbody, rename reindex result).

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

(** Specialize one branch, insert IHs, replace recursive calls, then abstract
    over non-uniform parameters, arguments, and IHs. *)
Definition compute_method_of_one_branch (source : def sort term) (pos_idecl : nat)
    (pos_ctor : nat) (ctor : constructor_body) (br : branch term) : option term :=
  (* Exchange Γ, fctx, C, U, I, x, args with Γ, C, fctx↑, U, I, x, args. *)
  let bbody := exchange_fixed_arguments #|defs| nfixed
    (#|ctor.(cstr_args)| + (S source.(rarg) - nfixed)) br.(bbody) in
  (* 1. Instantiate indices and the structural argument
        Gamma, C, fctx, uctx, ictx, x, args |- bbody
        Gamma, C, fctx, uctx, args |- instantiate_indices_struct bbody *)
  let* (uctx, args, bbody, result, result_sort) :=
    instantiate_indices_struct source pos_idecl pos_ctor ctor bbody in
  (* 2. Insert Recursive Calls
        Gamma, C, fctx, uctx, args |- bbody
        Gamma, C, fctx, uctx, args_IHs |- insert_induction_hypotheses bbody *)
  let '(original_args, _) := get_args u ctor in
  let* (ctx_args_indhyp, bbody, result) := insert_induction_hypotheses uctx original_args args bbody result in
  (* 3. Substitute rec_call for induction hypotheses
        Gamma, C, fctx, uctx, args_IHs |- bbody
        Gamma, C, fctx, uctx, args_IHs |- substitute_reccall bbody *)
  let local_depth := #|ctx_args_indhyp| in
  let rargs := mapi (fun (i : nat) (def : def sort term) => (local_depth + (#|defs| - S i), def.(rarg))) defs in
  let bbody := substitute_reccall rargs (lift_context #|defs| 0 ctx_args_indhyp) 0 bbody [] in
  (* 4. Remove the fixpoints which are no longer used
        Gamma, C, fctx, uctx, args_IHs |- bbody
        Gamma, C, uctx, args_IHs |- rename lower bbody *)
  let lower := shiftn local_depth (fun (n : nat) => n - #|defs|) in
  let bbody := rename lower bbody in
  let result := rename lower result in
  (* 5. Abstract the method *)
  Some (it_mkLambda_or_LetIn ctx_args_indhyp result result_sort bbody).

(** Extract the entry match on [tRel 0]. Transfer the entry lifts to
    each method before the constructor indices specialize its annotations. *)
Definition compute_methods_of_body (pos_idecl : nat)
    (idecl : one_inductive_body) (source : def sort term) : option (list term) :=
  let* (core, lifts) := decompose_entry (S source.(rarg)) source.(dbody) in
  match core with
  | tCase _ _ (tRel 0) branches =>
      map_option_out @@ map2i (fun pos_ctor ctor branch =>
        let wrap := apply_entry_lifts #|branch.(bcontext)| lifts in
        compute_method_of_one_branch source pos_idecl pos_ctor ctor (map_branch wrap id branch))
        idecl.(ind_ctors) branches
  | _ => None
  end.

End ComputeMethods.

(** Generate the selected inductive component's eliminator type and body
    at universe instance [u] and result sort [s]; propagate generator failure. *)
Definition get_eliminator (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option (term * term) :=
  let* ty := gen_elim_type mib ind u s in
  let* body := gen_elim_term mib ind u s in
  Some (ty, body).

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
    let* motives := map_option_out (map (compute_motive_of_type nfixed) defs) in
    let* methods := map_option_out
      (map2i (compute_methods_of_body kn u #|uniform| mib defs nfixed s uniform) mib.(ind_bodies) defs) in
    let* (eliminator_type, eliminator) := get_eliminator mib (mkInd kn focus) u s in
    let* encoded := apply_arguments_from_type eliminator_type eliminator [] (uniform ++ motives ++ List.concat methods) in
    let* source := nth_error defs focus in
    let* (fixed, result, result_sort) := strip_prods_s nfixed source.(dtype) source.(dsort) in
    Some (it_mkLambda_or_LetIn fixed result result_sort encoded)
  else None.
