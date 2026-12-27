(* Adapted from Rocq's tactics/indrec.ml.
   Copyright INRIA, CNRS and contributors.
   Distributed under the GNU Lesser General Public License version 2.1
   (or, at your option, any later version), as is the Rocq source. *)
(** Dependent eliminators on fully annotated PCUIC syntax.

    First build the parameters, motives and methods shared by the block.
    Each component then gets an open signature and, once all recursive
    types are known, a case under its input binders. Closing a signature
    builds products. Closing a component also builds the lambdas.

    For [nat_rect], the inputs in binding order are [P, P0, PS, n].
    The open result is [P n] and the open case is
    [match n with O => P0 | S k => PS k (F P P0 PS k) end]. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst.
From MetaRocq.PCUIC.SyntacticPositivity Require Export PCUICSyntacticPositivityUniformParameters.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm.
Import PCUICEnvironment.

Import OptionMonadNotation.

(** ** Functions on Parameters *)

(** PCUIC fields already name the mutual block. Only universe instantiation
    is necessary; there is no abstract block to substitute away. *)
Definition get_args (u : Instance.t) (ctor : constructor_body) : context * list term :=
  (subst_instance u ctor.(cstr_args), map (subst_instance u) ctor.(cstr_indices)).

(** Instantiate the index context of one inductive component at [u]. *)
Definition get_indices (u : Instance.t) (ind : one_inductive_body) :=
  subst_instance u ind.(ind_indices).

(** Apply a component to the parameters and indices in scope, accounting for [extra] intervening binders. *)
Definition make_ind kn u component uparams nuparams indices extra :=
  tInd (mkInd kn component) u
    (context_arguments uparams (extra + #|nuparams| + #|indices|) ++
     context_arguments nuparams #|indices| ++ context_arguments indices 0).

(** Apply the motive at [position] to the supplied parameters, indices, and scrutinee. *)
Definition make_pred Γ position params indices value :=
  apply_rel Γ position (params ++ indices ++ [value]).

(** ** Eliminator types *)

(** Under U and [extra] fresh declarations, quantify N, indices, and the
    inductive argument. The predicate concludes in the requested sort. *)
Definition make_type_pred kn u component (ind : one_inductive_body) s
    uparams nuparams extra : term * sort :=
  let indices := get_indices u ind in
  let ctx := vass (mkBindAnn nAnon ind.(ind_relevance)) (subst_instance_sort u ind.(ind_sort))
      (make_ind kn u component uparams nuparams indices extra) ::
    lift_context extra #|nuparams| indices ++ lift_context extra 0 nuparams in
  close_prods ctx (Sort.super s) (tSort s).

(** Build one motive binder per component of the mutual block. *)
Definition make_pred_context kn u (mib : mutual_inductive_body) s uparams nuparams :=
  List.rev (mapi (fun i ind =>
    let ty := make_type_pred kn u i ind s uparams nuparams i in
    vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1) mib.(ind_bodies)).

(** Read a direct recursive field of the given mutual block. The field may
    quantify over arguments, and ordinary universe lifts are transparent. *)
Definition recursive_field_view (kn : kername) (ty : term) (s : sort)
    : option (context * inductive * list term) :=
  let '(locals, head, _) := decompose_prod_decls ty s in
  match head with
  | tInd ind _ args =>
      if eqb kn ind.(inductive_mind) then Some (locals, ind, args) else None
  | _ => None
  end.

(** [pred_offset] locates the last motive. Rebind the locals of a
    function-valued field, shifting both its position and the motive. *)
Definition make_rec_call_hyp kn (mib : mutual_inductive_body) s n_uparams
    Γ pred_offset arg_position arg_type arg_sort : option (option (term * sort)) :=
  match recursive_field_view kn arg_type arg_sort with
  | Some (locals, ind, args) =>
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let pred := pred_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let* value := apply_source_rel (locals ++ Γ) (arg_position + #|locals|)
          (context_arguments locals 0) in
        let* hyp := make_pred (locals ++ Γ) pred
          (skipn n_uparams (firstn mib.(ind_npars) args))
          (skipn mib.(ind_npars) args) value.(annotated_value) in
        Some (Some (close_prods locals s hyp.(annotated_value)))
      end
  | None => Some None
  end.

(** Map old field indices to [positions] and shift references outside the fields by [depth]. *)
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

(** A constructor method under the uniform parameters, motives and preceding
    methods. The arguments to the motive are scoped under [method_inputs]. *)
Record eliminator_method := {
  method_inputs : context;
  method_field_positions : list nat;
  method_motive_arguments : list term;
  method_result : term
}.

(** Constructor premises have non-uniform parameters and interleaved fields
    and hypotheses. [outer] contains U, P and the preceding premises. *)
Definition make_eliminator_method kn u (mib : mutual_inductive_body) s
    component constructor ctor uparams nuparams previous outer : option eliminator_method :=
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
  let varying := context_arguments nuparams depth in
  let* result := make_pred (fields ++ base)
    (depth + #|nuparams| + previous + (#|mib.(ind_bodies)| - S component))
    varying indices cst in
  Some {| method_inputs := fields ++ nuparams';
          method_field_positions := positions;
          method_motive_arguments := varying ++ indices ++ [cst];
          method_result := result.(annotated_value) |}.

Definition close_method s method : term * sort :=
  close_prods method.(method_inputs) s method.(method_result).

Definition make_type_ctor kn u mib s component constructor ctor uparams nuparams previous outer :=
  option_map (close_method s)
    (make_eliminator_method kn u mib s component constructor ctor uparams nuparams previous outer).

(** Enumerate constructors in block order with their component and constructor indices. *)
Definition constructors (mib : mutual_inductive_body) :=
  concat (mapi (fun i ind => mapi (fun j ctor => (i, j, ctor)) ind.(ind_ctors)) mib.(ind_bodies)).

(** Build each method under the preceding method declarations. The accumulator
    lets consumers retain the open methods in the same traversal. *)
Fixpoint fold_eliminator_methods {A : Type} (collect : A -> eliminator_method -> A)
    kn u mib s uparams nuparams preds
    (ctors : list (nat * nat * constructor_body)) previous (ctx : context) (acc : A)
    : option (context * A) :=
  match ctors with
  | [] => Some (ctx, acc)
  | (i, j, ctor) :: rest =>
    let* method := make_eliminator_method kn u mib s i j ctor uparams nuparams previous
      (ctx ++ preds ++ uparams) in
    let ty := close_method s method in
    fold_eliminator_methods collect kn u mib s uparams nuparams preds rest (S previous)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)
      (collect acc method)
  end.

Definition make_ctor_context kn u mib s uparams nuparams preds ctors previous ctx : option context :=
  option_map fst (fold_eliminator_methods (fun (_ : unit) _ => tt)
    kn u mib s uparams nuparams preds ctors previous ctx tt).

Lemma make_ctor_context_nil kn u mib s uparams nuparams preds previous ctx :
  make_ctor_context kn u mib s uparams nuparams preds [] previous ctx = Some ctx.
Proof. reflexivity. Qed.

Lemma make_ctor_context_cons kn u mib s uparams nuparams preds i j ctor rest previous ctx :
  make_ctor_context kn u mib s uparams nuparams preds ((i, j, ctor) :: rest) previous ctx =
  (let* ty := make_type_ctor kn u mib s i j ctor uparams nuparams previous
      (ctx ++ preds ++ uparams) in
    make_ctor_context kn u mib s uparams nuparams preds rest (S previous)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx)).
Proof.
  unfold make_ctor_context, make_type_ctor. cbn [fold_eliminator_methods].
  destruct make_eliminator_method; reflexivity.
Qed.

Lemma fold_eliminator_methods_context {A} (collect : A -> eliminator_method -> A)
    kn u mib s uparams nuparams preds ctors previous ctx acc :
  option_map fst (fold_eliminator_methods collect kn u mib s uparams nuparams preds
    ctors previous ctx acc) =
  make_ctor_context kn u mib s uparams nuparams preds ctors previous ctx.
Proof.
  induction ctors as [|[[i j] ctor] rest IH] in previous, ctx, acc |- *.
  - reflexivity.
  - rewrite make_ctor_context_cons.
    unfold make_type_ctor. cbn [fold_eliminator_methods].
    destruct make_eliminator_method; cbn [option_map]; auto.
Qed.

(** ** Parameters shared by the mutual block *)

(** Uniform parameters precede the motives and methods. Non-uniform
    parameters are bound separately for each component, before its indices.
    [elim_uniform_count] counts arguments, whereas contexts also contain lets. *)
Record eliminator_parameters := {
  elim_uniform_count : nat;
  elim_uniform : context;
  elim_nonuniform : context;
  elim_motives : context;
  elim_methods : context
}.

(** Split the parameters once and build the motives before their methods. *)
Definition prepare_eliminator {A : Type} (collect : A -> eliminator_method -> A)
    (acc : A) kn u (mib : mutual_inductive_body) s : option (eliminator_parameters * A) :=
  let n := count_uniform_parameters kn mib in
  let '(uniform, nonuniform) := get_params_sep n mib u in
  let motives := make_pred_context kn u mib s uniform nonuniform in
  let* (methods, acc) := fold_eliminator_methods collect kn u mib s uniform nonuniform motives
    (constructors mib) 0 [] acc in
  Some ({| elim_uniform_count := n;
           elim_uniform := uniform;
           elim_nonuniform := nonuniform;
           elim_motives := motives;
           elim_methods := methods |}, acc).

Definition make_eliminator_parameters kn u mib s : option eliminator_parameters :=
  option_map fst (prepare_eliminator (fun (_ : unit) _ => tt) tt kn u mib s).

Lemma prepare_eliminator_parameters {A} (collect : A -> eliminator_method -> A)
    acc kn u mib s :
  option_map fst (prepare_eliminator collect acc kn u mib s) =
  (let n := count_uniform_parameters kn mib in
   let '(uniform, nonuniform) := get_params_sep n mib u in
   let motives := make_pred_context kn u mib s uniform nonuniform in
   let* methods := make_ctor_context kn u mib s uniform nonuniform motives
     (constructors mib) 0 [] in
   Some {| elim_uniform_count := n; elim_uniform := uniform;
           elim_nonuniform := nonuniform; elim_motives := motives; elim_methods := methods |}).
Proof.
  unfold prepare_eliminator.
  destruct get_params_sep.
  rewrite <- fold_eliminator_methods_context with (collect := collect) (acc := acc).
  destruct fold_eliminator_methods as [[methods result]|]; reflexivity.
Qed.

Lemma make_eliminator_parameters_equation kn u mib s :
  make_eliminator_parameters kn u mib s =
  (let n := count_uniform_parameters kn mib in
   let '(uniform, nonuniform) := get_params_sep n mib u in
   let motives := make_pred_context kn u mib s uniform nonuniform in
   let* methods := make_ctor_context kn u mib s uniform nonuniform motives
     (constructors mib) 0 [] in
   Some {| elim_uniform_count := n; elim_uniform := uniform;
           elim_nonuniform := nonuniform; elim_motives := motives; elim_methods := methods |}).
Proof. apply prepare_eliminator_parameters. Qed.

(** The prefix of every component's input telescope, innermost binder first. *)
Definition shared_inputs (p : eliminator_parameters) : context :=
  p.(elim_methods) ++ p.(elim_motives) ++ p.(elim_uniform).

(** ** Open signatures *)

(** The result is a motive application in the full input context, outside
    the fixpoint. [elim_rarg] is the position of the scrutinee among arguments. *)
Record eliminator_signature := {
  elim_inputs : context;
  elim_result : term;
  elim_result_sort : sort;
  elim_rarg : nat
}.

(** Build the local telescope of non-uniform parameters, indices, and the scrutinee. *)
Definition make_return_context kn u component (ind : one_inductive_body)
    uparams nuparams extra :=
  let indices := get_indices u ind in
  vass (mkBindAnn (nNamed "x") ind.(ind_relevance)) (subst_instance_sort u ind.(ind_sort))
    (make_ind kn u component uparams nuparams indices extra) ::
    lift_context extra #|nuparams| indices ++ lift_context extra 0 nuparams.

(** Extend the shared prefix with this component's local binders and
    apply its motive to the non-uniform parameters, indices and scrutinee. *)
Definition make_signature kn u (mib : mutual_inductive_body) s
    (p : eliminator_parameters) i (ind : one_inductive_body)
    : option eliminator_signature :=
  let ninds := #|mib.(ind_bodies)| in
  let nctors := #|p.(elim_methods)| in
  let nuparams := p.(elim_nonuniform) in
  let indices := get_indices u ind in
  let shared := shared_inputs p in
  let locals := make_return_context kn u i ind p.(elim_uniform) nuparams (ninds + nctors) in
  let inputs := locals ++ shared in
  let* result := make_pred inputs
    (#|nuparams| + #|indices| + 1 + nctors + (ninds - S i))
    (context_arguments nuparams (S #|indices|)) (context_arguments indices 1) (tRel 0) in
  let nnonuniform := mib.(ind_npars) - p.(elim_uniform_count) in
  let nindices := #|context_arguments ind.(ind_indices) 0| in
  Some {| elim_inputs := inputs;
          elim_result := result.(annotated_value);
          elim_result_sort := s;
          elim_rarg := context_assumptions shared + (nnonuniform + nindices) |}.

(** Quantify the inputs to obtain the component type and its product sort. *)
Definition close_signature (sg : eliminator_signature) : term * sort :=
  close_prods sg.(elim_inputs) sg.(elim_result_sort) sg.(elim_result).

(** Generate just the requested type, without building any bodies or sibling signatures. *)
Definition gen_elim_type (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  let* body := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let kn := ind.(inductive_mind) in
  let* p := make_eliminator_parameters kn u mib s in
  let* sg := make_signature kn u mib s p ind.(inductive_ind) body in
  Some (close_signature sg).1.

(** ** Eliminator bodies *)

(** Build the recursive call that supplies a method's induction hypothesis.
    A function-valued field is applied under its own binders and the result
    is abstracted over those binders. *)
Definition make_rec_call_proof kn (mib : mutual_inductive_body) n_uparams
    Γ (shared_args : list term) fix_offset arg_position arg_type arg_sort : option (option term) :=
  match recursive_field_view kn arg_type arg_sort with
  | Some (locals, ind, args) =>
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let fix_position :=
          fix_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let* value := apply_source_rel (locals ++ Γ) (arg_position + #|locals|)
          (context_arguments locals 0) in
        let* call := apply_rel (locals ++ Γ) fix_position
          (map (lift0 #|locals|) shared_args ++ skipn n_uparams args ++
           [value.(annotated_value)]) in
        Some (Some (close_lambdas locals call).(annotated_value))
      end
  | None => Some None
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
    (ind : one_inductive_body) uparams nuparams nctors shared Γ : option annotated_term :=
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
    psort := s; pcontext := ind_predicate_context (mkInd kn component) mib ind; preturn := pred_return.(annotated_value) |} in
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
      bbody := result.(annotated_value) |}) ind.(ind_ctors)) in
  let* result := make_pred Γ (local_depth + nctors + (ninds - S component))
    (context_arguments nuparams (S nindices)) (context_arguments indices 1) (tRel 0) in
  Some {| annotated_value := tCase
    {| ci_ind := mkInd kn component; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}
    pred (tRel 0) branches;
    annotated_type := result.(annotated_value); annotated_sort := s |}.

(** ** Open components and recursive blocks *)

(** The signature lives outside the recursive block. Its case lives under
    the recursive definitions and all the input binders. *)
Record eliminator_component := {
  component_signature : eliminator_signature;
  component_case : annotated_term
}.

(** Move the entire input telescope under the mutual fixpoint, preserving
    references between its binders. *)
Definition component_body_context (ninds : nat) (sg : eliminator_signature) : context :=
  lift_context ninds 0 sg.(elim_inputs).

(** Each recursive declaration sees the preceding declarations in the block. *)
Definition make_fix_context (signatures : list eliminator_signature) : context :=
  List.rev (mapi (fun i sg =>
    let ty := close_signature sg in
    vass (mkBindAnn (nNamed "F") (relevance_of_sort sg.(elim_result_sort)))
      ty.2 (lift0 i ty.1)) signatures).

(** Generate all signatures before constructing the cases, since any
    branch can recursively call another component of the block. *)
Definition gen_elim_components_prepared (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) (p : eliminator_parameters) : option (list eliminator_component) :=
  let* signatures := map_option_out (mapi (make_signature kn u mib s p) mib.(ind_bodies)) in
  let fix_ctx := make_fix_context signatures in
  let ninds := #|mib.(ind_bodies)| in
  let shared := lift_context ninds 0 (shared_inputs p) in
  map_option_out (mapi (fun i body =>
    let* sg := nth_error signatures i in
    let* value := make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
      #|p.(elim_methods)| shared (component_body_context ninds sg ++ fix_ctx) in
    Some {| component_signature := sg; component_case := value |}) mib.(ind_bodies)).

Definition gen_elim_components mib kn u s : option (list eliminator_component) :=
  let* p := make_eliminator_parameters kn u mib s in
  gen_elim_components_prepared mib kn u s p.

(** Close the type outside the recursive block and abstract the case over
    the same inputs inside the block. *)
Definition close_component (ninds : nat) (s : sort) (c : eliminator_component) :=
  let sg := c.(component_signature) in
  let ty := close_signature sg in
  let body := close_lambdas (component_body_context ninds sg) c.(component_case) in
  {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
     dtype := ty.1;
     dsort := ty.2;
     dbody := body.(annotated_value);
     rarg := sg.(elim_rarg) |}.

(** Assemble the fixpoint in mutual declaration order. *)
Definition gen_elim_block (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) : option mfixpoint :=
  option_map (map (close_component #|mib.(ind_bodies)| s)) (gen_elim_components mib kn u s).

(** Select the requested component of the generated block. *)
Definition gen_elim_term (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  let* _ := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let* defs := gen_elim_block mib ind.(inductive_mind) u s in
  Some (tFix defs ind.(inductive_ind)).

(** ** Equations for proofs over the local and shared telescopes *)

(** The common prefix of all component telescopes, innermost binder first. *)
Definition make_shared_context (uniform motives methods : context) : context :=
  methods ++ motives ++ uniform.

(** Close the selected motive application over the local scrutinee telescope. *)
Definition make_return_type kn u component (ind : one_inductive_body) s
    uparams nuparams ninds nctors outer : option (term * sort) :=
  let indices := get_indices u ind in
  let ctx := make_return_context kn u component ind uparams nuparams (ninds + nctors) in
  let* result := make_pred (ctx ++ outer)
    (#|nuparams| + #|indices| + 1 + nctors + (ninds - S component))
    (context_arguments nuparams (S #|indices|)) (context_arguments indices 1) (tRel 0) in
  Some (close_prods ctx s result.(annotated_value)).

(** Place the local telescope under the recursive block. References to the
    shared parameters, motives and methods stay at the same indices. *)
Definition make_body_context kn u i body uparams nuparams ninds nctors (shared : context) :=
  lift_context ninds #|shared|
    (make_return_context kn u i body uparams nuparams (ninds + nctors)).

Local Lemma seq_map {A B} (f : A -> B) l :
  option_map (map f) (map_option_out l) =
  map_option_out (map (option_map f) l).
Proof.
  induction l as [|[a|] l IH]; [reflexivity| |reflexivity].
  cbn [map map_option_out]. rewrite <- IH. now destruct (map_option_out l).
Qed.
Local Lemma ext {A} (l l' : list A) (H : forall i, nth_error l i = nth_error l' i) : l = l'.
Proof.
  induction l in l', H |- *; destruct l' as [|b l']; try (specialize (H 0); discriminate); try reflexivity.
  f_equal. now injection (H 0). apply IHl. intro i. exact (H (S i)).
Qed.

Local Definition old_ret kn u (mib : mutual_inductive_body) s p i b :=
  make_return_type kn u i b s p.(elim_uniform) p.(elim_nonuniform)
    #|mib.(ind_bodies)| #|p.(elim_methods)| (shared_inputs p).
Local Definition close_outer p (t : term * sort) := close_prods (shared_inputs p) t.2 t.1.

Local Lemma one_return kn u mib s p i b :
  option_map close_signature (make_signature kn u mib s p i b) =
  option_map (close_outer p) (old_ret kn u mib s p i b).
Proof.
  unfold make_signature, old_ret, make_return_type.
  destruct (make_pred _ _ _ _ _); [|reflexivity].
  cbn [option_map close_signature elim_inputs elim_result_sort elim_result close_outer close_prods fst snd].
  unfold close_signature, close_outer, close_prods. cbn [elim_inputs elim_result_sort elim_result fst snd]. rewrite it_mkProd_or_LetIn_app, it_sort_of_prod_app. reflexivity.
Qed.


(** Expose the local return telescope in the selected type. *)
Lemma gen_elim_type_equation (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) :
  gen_elim_type mib ind u s =
  (let* body := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let kn := ind.(inductive_mind) in
  let '(uparams, nuparams) := get_params_sep (count_uniform_parameters kn mib) mib u in
  let preds := make_pred_context kn u mib s uparams nuparams in
  let* ctors := make_ctor_context kn u mib s uparams nuparams preds (constructors mib) 0 [] in
  let outer := make_shared_context uparams preds ctors in
  let* result := make_return_type kn u ind.(inductive_ind) body s
    uparams nuparams #|preds| #|ctors| outer in
  Some (close_prods outer result.2 result.1).1).
Proof.
  unfold gen_elim_type.
  rewrite make_eliminator_parameters_equation. cbv zeta.
  destruct (nth_error _ _) as [b|]; [|reflexivity].
  destruct (get_params_sep _ _ _) as [un nu].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [cs|]; [|reflexivity].
  assert (length_pred : #|make_pred_context (inductive_mind ind) u mib s un nu| = #|mib.(ind_bodies)|).
  { unfold make_pred_context. now rewrite List.length_rev, mapi_length. }
  rewrite length_pred.
  match goal with
  | |- context[make_signature ?kn _ _ _ ?p ?i _] =>
    pose proof (one_return kn u mib s p i b) as E
  end.
  unfold old_ret, shared_inputs in E.
  cbn [elim_uniform elim_nonuniform elim_methods elim_motives] in E.
  unfold make_shared_context.
  destruct (make_signature _ _ _ _ _ _ _), (make_return_type _ _ _ _ _ _ _ _ _ _) in *;
    try discriminate; try reflexivity.
  cbn [option_map] in E. exact (f_equal (option_map fst) E).
Qed.

Local Lemma all_returns kn u mib s p :
  option_map (map close_signature) (map_option_out (mapi (make_signature kn u mib s p) mib.(ind_bodies))) =
  option_map (map (close_outer p)) (map_option_out (mapi (old_ret kn u mib s p) mib.(ind_bodies))).
Proof.
  rewrite !seq_map, !map_mapi. f_equal. apply mapi_ext. intros i b. apply one_return.
Qed.

Local Lemma fix_ctx_eq kn u mib s p sigs
  (H : map_option_out (mapi (make_signature kn u mib s p) mib.(ind_bodies)) = Some sigs) :
  make_fix_context sigs =
  List.rev (mapi (fun i (ty : term * sort) =>
    vass (mkBindAnn (nNamed "F") (relevance_of_sort s)) ty.2 (lift0 i ty.1))
    (map close_signature sigs)).
Proof.
  unfold make_fix_context. f_equal. rewrite mapi_map. apply ext. intro i. rewrite !nth_error_mapi.
  pose proof (proj2 (sequence_options_spec _ _ H) i) as found. rewrite nth_error_mapi in found.
  destruct (nth_error sigs i) as [sg|]; [|reflexivity].
  destruct (nth_error _ i) as [b|] in found; [|discriminate].
  cbn [option_map] in found. unfold make_signature in found.
  destruct (make_pred _ _ _ _ _) in found; [|discriminate].
  now inversion found.
Qed.
Local Definition new_block (mib : mutual_inductive_body) kn u s p :=
  let ninds := #|mib.(ind_bodies)| in
  option_map (map (close_component ninds s)) (
  let* signatures := map_option_out (mapi (make_signature kn u mib s p) mib.(ind_bodies)) in
  let fix_ctx := make_fix_context signatures in
  let shared := lift_context ninds 0 (shared_inputs p) in
  map_option_out (mapi (fun i body =>
    let* sg := nth_error signatures i in
    let* value := make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
      #|p.(elim_methods)| shared (component_body_context ninds sg ++ fix_ctx) in
    Some {| component_signature := sg; component_case := value |}) mib.(ind_bodies))).

Local Definition old_block (mib : mutual_inductive_body) kn u s p :=
  let ninds := #|mib.(ind_bodies)| in
  let outer := shared_inputs p in
  let* types := map_option_out (mapi (old_ret kn u mib s p) mib.(ind_bodies)) in
  let types := map (close_outer p) types in
  let shared := lift_context ninds 0 outer in
  let fix_ctx := List.rev (mapi (fun i ty => vass (mkBindAnn (nNamed "F") (relevance_of_sort s))
    ty.2 (lift0 i ty.1)) types) in
  map_option_out (mapi (fun i body =>
    let* ty := nth_error types i in
    let ctx := make_body_context kn u i body p.(elim_uniform) p.(elim_nonuniform)
      ninds #|p.(elim_methods)| outer in
    let* value := make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
      #|p.(elim_methods)| shared (ctx ++ shared ++ fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1;
      dsort := ty.2;
      dbody := (close_lambdas shared (close_lambdas ctx value)).(annotated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - p.(elim_uniform_count)) + #|context_arguments body.(ind_indices) 0|) |}) mib.(ind_bodies)).

Local Lemma blocks_equal mib kn u s p : new_block mib kn u s p = old_block mib kn u s p.
Proof.
  unfold new_block, old_block.
  pose proof (all_returns kn u mib s p) as E.
  destruct (map_option_out (mapi (make_signature _ _ _ _ _) _)) as [sigs|] eqn:Sig;
    destruct (map_option_out (mapi (old_ret _ _ _ _ _) _)) as [tys|] eqn:Ty;
    try discriminate; try reflexivity.
  cbn [option_map] in E. injection E as E.
  rewrite <- E, (fix_ctx_eq _ _ _ _ _ _ Sig), seq_map, map_mapi.
  f_equal. apply ext. intro i. rewrite !nth_error_mapi.
  pose proof (proj2 (sequence_options_spec _ _ Sig) i) as found. rewrite nth_error_mapi in found.
  destruct (nth_error mib.(ind_bodies) i) as [b|]; [|reflexivity].
  cbn [option_map] in found |- *. rewrite nth_error_map.
  destruct (nth_error sigs i) as [sg|]; [|reflexivity].
  unfold make_signature in found. destruct (make_pred _ _ _ _ _) in found; [|discriminate].
  cbn [option_map] in found. apply (f_equal (fun o => match o with Some (Some x) => x | _ => sg end)) in found; cbn beta iota in found; subst sg.
  unfold component_body_context, make_body_context.
  cbn [option_map elim_inputs].
  pose proof (split := lift_context_app). unfold app_context in split.
  rewrite split, Nat.add_0_r, <- List.app_assoc.
  destruct (make_case _ _ _ _ _ _ _ _ _ _ _) as [v|]; [|reflexivity].
  unfold close_component, component_body_context.
  cbn [option_map component_signature component_case elim_inputs elim_result_sort elim_rarg].
  rewrite split, Nat.add_0_r, close_lambdas_app. reflexivity.
Qed.

(** Expose the two telescopes separately when reasoning about the fixpoint. *)
Lemma gen_elim_block_equation (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) :
  gen_elim_block mib kn u s =
  (let n_uparams := count_uniform_parameters kn mib in
  let '(uparams, nuparams) := get_params_sep n_uparams mib u in
  let preds := make_pred_context kn u mib s uparams nuparams in
  let* ctors := make_ctor_context kn u mib s uparams nuparams preds (constructors mib) 0 [] in
  let outer := make_shared_context uparams preds ctors in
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
    let ctx := make_body_context kn u i body uparams nuparams ninds #|ctors| outer in
    let* value := make_case kn u mib s i body uparams nuparams #|ctors| shared
      (ctx ++ shared ++ fix_ctx) in
    Some {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
      dtype := ty.1;
      dsort := ty.2;
      dbody := (close_lambdas shared (close_lambdas ctx value)).(annotated_value);
      rarg := context_assumptions outer + ((mib.(ind_npars) - n_uparams) + #|context_arguments body.(ind_indices) 0|) |}) mib.(ind_bodies))).
Proof.
  unfold gen_elim_block, gen_elim_components, gen_elim_components_prepared.
  rewrite make_eliminator_parameters_equation. cbv zeta.
  destruct (get_params_sep _ _ _) as [un nu].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [cs|]; [|reflexivity].
  exact (blocks_equal mib kn u s
    {| elim_uniform_count := count_uniform_parameters kn mib;
       elim_uniform := un; elim_nonuniform := nu; elim_motives := make_pred_context kn u mib s un nu;
       elim_methods := cs |}).
Qed.
