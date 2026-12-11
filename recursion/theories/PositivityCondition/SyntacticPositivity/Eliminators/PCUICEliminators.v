(* Adapted from Rocq's tactics/indrec.ml.
   Copyright INRIA, CNRS and contributors.
   Distributed under the GNU Lesser General Public License version 2.1
   (or, at your option, any later version), as is the Rocq source. *)
(** Dependent eliminators on fully annotated PCUIC syntax. Positions are
    explicit de Bruijn indices. Types carried during construction supply
    annotations, not typing proofs or a binder-management interface. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import PCUICUniformParameters.
Import PCUICEnvironment.

Import OptionMonadNotation.

(** A constructed term, its assigned type, and the sort of that type. *)
Record term_data := {
  generated_value : term;
  generated_type : term;
  generated_sort : sort
}.

Definition context_arguments (ctx : context) (offset : nat) : list term :=
  List.rev (flat_map (fun id =>
    match id.2.(decl_body) with
    | None => [tRel (offset + id.1)]
    | Some _ => []
    end) (mapi (fun i d => (i, d)) ctx)).

Definition close_prods ctx s body : term * sort :=
  (it_mkProd_or_LetIn ctx s body, it_sort_of_prod ctx s).

Definition close_lambdas ctx (body : term_data) : term_data :=
  let Ts := it_type_of_lambda_or_LetIn ctx (body.(generated_type), body.(generated_sort)) in
  {| generated_value := it_mkLambda_or_LetIn ctx body.(generated_type)
       body.(generated_sort) body.(generated_value);
     generated_type := Ts.1; generated_sort := Ts.2 |}.

(** Decompose a known type, retaining lets and the sort of its conclusion. *)
Fixpoint decompose_prod_decls (t : term) (s : sort) : context * term * sort :=
  match t with
  | tProd na sA sB A B =>
    let '(ctx, head, r) := decompose_prod_decls B sB in
    (ctx ++ [vass na sA A], head, r)
  | tLetIn na sA value A B _ =>
    let '(ctx, head, r) := decompose_prod_decls B s in
    (ctx ++ [vdef na sA value A], head, r)
  | _ => ([], t, s)
  end.

(** Apply a known telescope in declaration order. [values] instantiates its
    consumed binders. Let values are substituted only into annotations and
    the assigned result type; the generated computational term is unchanged.
    There is no head reduction or environment lookup. *)
Fixpoint apply_telescope (decls : context) result result_sort
    f (values args : list term) : option term_data :=
  match decls with
  | [] =>
    match args with
    | [] => Some {| generated_value := f; generated_type := subst values 0 result;
                    generated_sort := result_sort |}
    | _ => None
    end
  | d :: decls =>
    match d.(decl_body) with
    | Some value => apply_telescope decls result result_sort f
        (subst values 0 value :: values) args
    | None =>
      match args with
      | [] => None
      | arg :: args =>
        let cod := close_prods (List.rev decls) result_sort result in
        let f := tApp d.(decl_name) d.(decl_sort) cod.2
          (subst values 0 d.(decl_type)) (subst values 1 cod.1) f arg in
        apply_telescope decls result result_sort f (arg :: values) args
      end
    end
  end.

(** Apply a source type without rebuilding its product annotations. In
    particular, a stored codomain sort may be larger than the least sort of
    the remaining telescope. Substitution instantiates binders as they are
    consumed; it does not expose products hidden behind an alias. *)
Fixpoint apply_source_type (ty : term) (s : sort) f (values args : list term)
    : option term_data :=
  match ty with
  | tProd na sA sB A B =>
    match args with
    | [] => None
    | arg :: args =>
      apply_source_type B sB
        (tApp na sA sB (subst values 0 A) (subst values 1 B) f arg)
        (arg :: values) args
    end
  | tLetIn _ _ value _ body _ =>
    apply_source_type body s f (subst values 0 value :: values) args
  | _ =>
    match args with
    | [] => Some {| generated_value := f; generated_type := subst values 0 ty;
                    generated_sort := s |}
    | _ => None
    end
  end.

Definition apply_rel (Γ : context) position args : option term_data :=
  let* d := nth_error Γ position in
  let '(ctx, result, r) := decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) in
  apply_telescope (List.rev ctx) result r (tRel position) [] args.

(** Apply a source field using its declared annotations. *)
Definition apply_source_rel (Γ : context) position args : option term_data :=
  let* d := nth_error Γ position in
  apply_source_type (lift0 (S position) d.(decl_type)) d.(decl_sort)
    (tRel position) [] args.

(* ************************************************************************** *)
(*                          Functions on Parameters                           *)
(* ************************************************************************** *)

Fixpoint split_parameter_prefix (n : nat) (params : context) : context * context :=
  match n, params with
  | 0, _ => ([], params)
  | S n', d :: params =>
    let remaining := match d.(decl_body) with Some _ => n | None => n' end in
    let '(prefix, suffix) := split_parameter_prefix remaining params in
    (d :: prefix, suffix)
  | _, [] => ([], [])
  end.

Definition get_params_sep n (mib : mutual_inductive_body) (u : Instance.t) :=
  let '(uparams, nuparams) := split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))) in
  (List.rev uparams, List.rev nuparams).

(** PCUIC fields already name the mutual block. Only universe instantiation
    is necessary; there is no abstract block to substitute away. *)
Definition get_args (u : Instance.t) (ctor : constructor_body) : context * list term :=
  (subst_instance u ctor.(cstr_args), map (subst_instance u) ctor.(cstr_indices)).

Definition get_indices (u : Instance.t) (ind : one_inductive_body) :=
  subst_instance u ind.(ind_indices).

Definition make_ind kn u component uparams nuparams indices extra :=
  tInd (mkInd kn component) u
    (context_arguments uparams (extra + #|nuparams| + #|indices|) ++
     context_arguments nuparams #|indices| ++ context_arguments indices 0).

Definition make_pred Γ position params indices value :=
  apply_rel Γ position (params ++ indices ++ [value]).

(* ************************************************************************** *)
(*                         Generate Eliminators' Type                         *)
(* ************************************************************************** *)

(** Under U and [extra] fresh declarations, quantify N, indices, and the
    inductive argument. The predicate concludes in the requested sort. *)
Definition make_type_pred kn u component (ind : one_inductive_body) s
    uparams nuparams extra : term * sort :=
  let indices := get_indices u ind in
  let ctx := vass (mkBindAnn nAnon ind.(ind_relevance)) (subst_instance_sort u ind.(ind_sort))
      (make_ind kn u component uparams nuparams indices extra) ::
    lift_context extra #|nuparams| indices ++ lift_context extra 0 nuparams in
  close_prods ctx (Sort.super s) (tSort s).

Definition make_pred_context kn u (mib : mutual_inductive_body) s uparams nuparams :=
  List.rev (mapi (fun i ind =>
    let ty := make_type_pred kn u i ind s uparams nuparams i in
    vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1) mib.(ind_bodies)).

(** [pred_offset] locates the last motive. Rebind the locals of a
    function-valued field, shifting both its position and the motive. *)
Definition make_rec_call_hyp kn (mib : mutual_inductive_body) s n_uparams
    Γ pred_offset arg_position arg_type arg_sort : option (option (term * sort)) :=
  let '(locals, head, _) := decompose_prod_decls arg_type arg_sort in
  match head with
  | tInd ind _ args =>
    if eqb kn ind.(inductive_mind) then
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let pred := pred_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let* value := apply_source_rel (locals ++ Γ) (arg_position + #|locals|) (context_arguments locals 0) in
        let* hyp := make_pred (locals ++ Γ) pred
          (skipn n_uparams (firstn mib.(ind_npars) args))
          (skipn mib.(ind_npars) args) value.(generated_value) in
        Some (Some (close_prods locals s hyp.(generated_value)))
      end
    else Some None
  | _ => Some None
  end.

Definition relocate_fields positions depth t :=
  subst (map tRel positions) 0 (lift depth #|positions| t).

(** Interleave argument declarations with optional IHs. The first declaration
    in each pair retains the original recursive shape; only the second is relocated.
    [base_depth] excludes the initial context from argument relocation. *)
Fixpoint interleave_induction_hypotheses
    (build_hypothesis : context -> context_decl -> context_decl -> option (option (term * sort)))
    (s : sort) (base_depth : nat) (args : list (context_decl * context_decl))
    (ctx : context) (relocated_arg_indices : list nat) : option (context * list nat) :=
  match args with
  | [] => Some (ctx, relocated_arg_indices)
  | (original, arg) :: args =>
      let arg := map_decl
        (relocate_fields relocated_arg_indices (#|ctx| - base_depth)) arg in
      let* hypothesis := build_hypothesis ctx original arg in
      match hypothesis with
      | None => interleave_induction_hypotheses build_hypothesis s base_depth args
          (arg :: ctx) (0 :: map S relocated_arg_indices)
      | Some hyp => interleave_induction_hypotheses build_hypothesis s base_depth args
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1 :: arg :: ctx)
          (map S (0 :: map S relocated_arg_indices))
      end
  end.

(** Build constructor arguments and IHs while uniform parameters remain abstract. *)
Definition make_args_and_rec_calls kn mib (s : sort) n_uparams pred_offset base
    (args ctx : context) (relocated_arg_indices : list nat) : option (context * list nat) :=
  let build_hypothesis (ctx : context) (_original arg : context_decl) :=
    match arg.(decl_body) with
    | Some _ => Some None
    | None => make_rec_call_hyp kn mib s n_uparams (arg :: ctx ++ base)
        (pred_offset + S #|ctx|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)
    end in
  interleave_induction_hypotheses build_hypothesis s 0
    (map (fun arg => (arg, arg)) args) ctx relocated_arg_indices.

(** Constructor premises have non-uniform parameters and interleaved fields
    and hypotheses. [outer] contains U, P and the preceding premises. *)
Definition make_type_ctor kn u (mib : mutual_inductive_body) s
    component constructor ctor uparams nuparams previous outer : option (term * sort) :=
  let '(args, indices) := get_args u ctor in
  let extra := #|mib.(ind_bodies)| + previous in
  let nuparams' := lift_context extra 0 nuparams in
  let base := nuparams' ++ outer in
  let* (fields, positions) := make_args_and_rec_calls kn mib s #|context_arguments uparams 0|
      (#|nuparams| + previous) base (List.rev (lift_context extra #|nuparams| args)) [] [] in
  let depth := #|fields| in
  let params := context_arguments uparams (depth + #|nuparams| + extra) ++
    context_arguments nuparams depth in
  let values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args positions)) in
  let cst := tConstruct (mkInd kn component) constructor u (params ++ values) in
  let indices := map (fun t => relocate_fields positions depth
    (lift extra (#|args| + #|nuparams|) t)) indices in
  let* result := make_pred (fields ++ base)
    (depth + #|nuparams| + previous + (#|mib.(ind_bodies)| - S component))
    (context_arguments nuparams depth) indices cst in
  Some (close_prods (fields ++ nuparams') s result.(generated_value)).

Definition constructors (mib : mutual_inductive_body) :=
  concat (mapi (fun i ind => mapi (fun j ctor => (i, j, ctor)) ind.(ind_ctors)) mib.(ind_bodies)).

Fixpoint make_ctor_context kn u mib s uparams nuparams preds
    (ctors : list (nat * nat * constructor_body)) previous (ctx : context) : option context :=
  match ctors with
  | [] => Some ctx
  | (i, j, ctor) :: ctors =>
    let* ty := make_type_ctor kn u mib s i j ctor uparams nuparams previous (ctx ++ preds ++ uparams) in
    make_ctor_context kn u mib s uparams nuparams preds ctors (S previous)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)
  end.

Definition make_return_context kn u component (ind : one_inductive_body)
    uparams nuparams extra :=
  let indices := get_indices u ind in
  vass (mkBindAnn (nNamed "x") ind.(ind_relevance)) (subst_instance_sort u ind.(ind_sort))
    (make_ind kn u component uparams nuparams indices extra) ::
    lift_context extra #|nuparams| indices ++ lift_context extra 0 nuparams.

Definition make_return_type kn u component (ind : one_inductive_body) s
    uparams nuparams ninds nctors outer : option (term * sort) :=
  let indices := get_indices u ind in
  let ctx := make_return_context kn u component ind uparams nuparams (ninds + nctors) in
  let* result := make_pred (ctx ++ outer)
    (#|nuparams| + #|indices| + 1 + nctors + (ninds - S component))
    (context_arguments nuparams (S #|indices|)) (context_arguments indices 1) (tRel 0) in
  Some (close_prods ctx s result.(generated_value)).

Definition gen_elim_type (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  let* body := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let kn := ind.(inductive_mind) in
  let '(uparams, nuparams) := get_params_sep (count_uniform_parameters kn mib) mib u in
  let preds := make_pred_context kn u mib s uparams nuparams in
  let* ctors := make_ctor_context kn u mib s uparams nuparams preds (constructors mib) 0 [] in
  let outer := ctors ++ preds ++ uparams in
  let* result := make_return_type kn u ind.(inductive_ind) body s
    uparams nuparams #|preds| #|ctors| outer in
  Some (close_prods outer result.2 result.1).1.


(* ************************************************************************** *)
(*                         Generate Eliminators' Body                         *)
(* ************************************************************************** *)

Definition make_rec_call_proof kn (mib : mutual_inductive_body) n_uparams
    Γ (shared_args : list term) fix_offset arg_position arg_type arg_sort : option (option term) :=
  let '(locals, head, _) := decompose_prod_decls arg_type arg_sort in
  match head with
  | tInd ind _ args =>
    if eqb kn ind.(inductive_mind) then
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let fix_position := fix_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let* value := apply_source_rel (locals ++ Γ) (arg_position + #|locals|) (context_arguments locals 0) in
        let* call := apply_rel (locals ++ Γ) fix_position (map (lift0 #|locals|) shared_args ++ skipn n_uparams args ++ [value.(generated_value)]) in
        Some (Some (close_lambdas locals call).(generated_value))
      end
    else Some None
  | _ => Some None
  end.

(** Branch fields keep their indices in the complete branch context. Lift
    each declaration's type over itself and the following declarations. *)
Fixpoint compute_args_fix kn mib n_uparams Γ shared_args fix_offset
    (fields : list (nat * context_decl)) : option (list term) :=
  match fields with
  | [] => Some []
  | (i, d) :: fields =>
    let* rest := compute_args_fix kn mib n_uparams Γ shared_args fix_offset fields in
    match d.(decl_body) with
    | Some _ => Some rest
    | None =>
      let* call := make_rec_call_proof kn mib n_uparams Γ shared_args fix_offset i
        (lift0 (S i) d.(decl_type)) d.(decl_sort) in
      Some (tRel i :: match call with Some t => t :: rest | None => rest end)
    end
  end.

(** The context is F, U, P, C, N, I, x. Case predicates add fresh indices and
    a fresh scrutinee. Branches instead add constructor fields. Working
    contexts are lifted to those depths; case caches retain declaration
    contexts, which PCUIC instantiates using the case parameters and instance. *)
Definition make_case kn u (mib : mutual_inductive_body) (s : sort) component
    (ind : one_inductive_body) uparams nuparams nctors shared Γ : option term_data :=
  let ninds := #|mib.(ind_bodies)| in
  let indices := get_indices u ind in
  let nindices := #|indices| in
  let extra := ninds + nctors in
  let local_depth := #|nuparams| + nindices + 1 in
  let params := context_arguments uparams (extra + local_depth) ++
    context_arguments nuparams (S nindices) in
  let pred_indices := lift_context (S nindices) 0 (lift_context extra #|nuparams| indices) in
  let pred_ctx := vass (mkBindAnn nAnon ind.(ind_relevance)) (subst_instance_sort u ind.(ind_sort))
      (tInd (mkInd kn component) u (map (lift0 nindices) params ++ context_arguments pred_indices 0)) :: pred_indices in
  let* pred_return := make_pred (pred_ctx ++ Γ)
    (local_depth + nctors + (ninds - S component) + S nindices)
    (context_arguments nuparams (S nindices + S nindices))
    (context_arguments indices 1) (tRel 0) in
  let pred := {| puinst := u; pparams := params; pindices := context_arguments indices 1;
    psort := s; pcontext := ind_predicate_context (mkInd kn component) mib ind; preturn := pred_return.(generated_value) |} in
  let previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn component mib.(ind_bodies)) 0 in
  let* branches := map_option_out (mapi (fun j ctor =>
    let args := (get_args u ctor).1 in
    let args := lift_context (S nindices) 0 (lift_context extra #|nuparams| args) in
    let* values := compute_args_fix kn mib #|context_arguments uparams 0| (args ++ Γ)
      (context_arguments shared (#|args| + local_depth))
      (#|args| + local_depth + #|shared|) (List.rev (mapi (fun i d => (i, d)) args)) in
    let* result := apply_rel (args ++ Γ)
      (#|args| + local_depth + (nctors - S (previous + j)))
      (context_arguments nuparams (#|args| + S nindices) ++ values) in
    Some {| bcontext := cstr_branch_context (mkInd kn component) mib ctor;
      bbody := result.(generated_value) |}) ind.(ind_ctors)) in
  let* result := make_pred Γ (local_depth + nctors + (ninds - S component))
    (context_arguments nuparams (S nindices)) (context_arguments indices 1) (tRel 0) in
  Some {| generated_value := tCase
    {| ci_ind := mkInd kn component; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    pred (tRel 0) branches;
    generated_type := result.(generated_value); generated_sort := s |}.

(** Build each component under its full recursive context. The shared
    parameters, motives and methods are bound inside every fixpoint body. *)
Definition gen_elim_block (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) : option mfixpoint :=
  let n_uparams := count_uniform_parameters kn mib in
  let '(uparams, nuparams) := get_params_sep n_uparams mib u in
  let preds := make_pred_context kn u mib s uparams nuparams in
  let* ctors := make_ctor_context kn u mib s uparams nuparams preds (constructors mib) 0 [] in
  let outer := ctors ++ preds ++ uparams in
  let ninds := #|mib.(ind_bodies)| in
  let* types := map_option_out (mapi (fun i body =>
    make_return_type kn u i body s uparams nuparams ninds #|ctors| outer) mib.(ind_bodies)) in
  let types := map (fun ty => close_prods outer ty.2 ty.1) types in
  let shared := lift_context ninds 0 outer in
  let fix_ctx := List.rev (mapi (fun i ty => vass (mkBindAnn (nNamed "F") (relevance_of_sort s))
    ty.2 (lift0 i ty.1)) types) in
  map_option_out (mapi (fun i body =>
    let* ty := nth_error types i in
    (* Keep the shared binders in place and lift references beyond them. *)
    let ctx := lift_context ninds #|outer|
      (make_return_context kn u i body uparams nuparams (ninds + #|ctors|)) in
    let* value := make_case kn u mib s i body uparams nuparams #|ctors| shared (ctx ++ shared ++ fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1; dsort := ty.2;
      dbody := (close_lambdas shared (close_lambdas ctx value)).(generated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - n_uparams) + #|context_arguments body.(ind_indices) 0|) |}) mib.(ind_bodies)).

(** Select the requested component of the generated block. *)
Definition gen_elim_term (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  let* _ := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let* defs := gen_elim_block mib ind.(inductive_mind) u s in
  Some (tFix defs ind.(inductive_ind)).
