(* Adapted from Rocq's tactics/indrec.ml.
   Copyright INRIA, CNRS and contributors.
   Distributed under the GNU Lesser General Public License version 2.1
   (or, at your option, any later version), as is the Rocq source. *)
(** Generate dependent eliminator types and bodies using de Bruijn indices
    directly. There are no binder keys, implicit weakening, or typing and
    positivity hypotheses. Quotation belongs to the tests only. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker.SyntacticPositivity Require Export TemplateSyntacticPositivityUniformParameters.
Import TemplateBasicAst Ast.Env OptionMonadNotation.

(* ************************************************************************** *)
(*                          Functions on Parameters                           *)
(* ************************************************************************** *)

(** Contexts are stored innermost first. Lets occupy an index but contribute
    no argument to an application. [offset] counts declarations above [ctx]. *)
Definition context_arguments (ctx : context) (offset : nat) : list term :=
  List.rev (flat_map (fun id =>
    match id.2.(decl_body) with
    | None => [tRel (offset + id.1)]
    | Some _ => []
    end) (mapi (fun i d => (i, d)) ctx)).

(** Lift free variables across each declaration, accounting for its position in the context. *)
Definition lift_context n k (ctx : context) : context :=
  mapi (fun i d => map_decl (Ast.lift n (k + #|ctx| - S i)) d) ctx.

(** Abstract assumptions as products and retain local definitions as lets. *)
Definition close_prods (ctx : context) (body : term) : term :=
  fold_left (fun body d =>
    match d.(decl_body) with
    | None => tProd d.(decl_name) d.(decl_type) body
    | Some value => tLetIn d.(decl_name) value d.(decl_type) body
    end) ctx body.

(** Abstract assumptions as lambdas and retain local definitions as lets. *)
Definition close_lambdas (ctx : context) (body : term) : term :=
  fold_left (fun body d =>
    match d.(decl_body) with
    | None => tLambda d.(decl_name) d.(decl_type) body
    | Some value => tLetIn d.(decl_name) value d.(decl_type) body
    end) ctx body.

(** Replace Template's abstract mutual references, bound outside parameters
    and fields in reverse component order, by named inductive heads. *)
Definition get_args kn u (mib : mutual_inductive_body) (ctor : constructor_body)
    : context * list term :=
  let inds := List.rev (mapi (fun i _ => tInd (mkInd kn i) u) mib.(ind_bodies)) in
  let npars := #|mib.(ind_params)| in
  let args := ctor.(cstr_args) in
  (mapi (fun i d => map_decl
     (fun t => Ast.subst inds (npars + (#|args| - S i))
       (Ast.subst_instance_constr u t)) d) args,
   map (fun t => Ast.subst inds (npars + #|args|)
     (Ast.subst_instance_constr u t)) ctor.(cstr_indices)).

(** Instantiate the component index telescope at the selected universe instance. *)
Definition get_indices u (ind : one_inductive_body) :=
  map_context (Ast.subst_instance_constr u) ind.(ind_indices).

(** Apply the selected mutual component to its uniform parameters, non-uniform parameters and indices. *)
Definition make_ind kn u component uparams nuparams indices extra :=
  mkApps (tInd (mkInd kn component) u)
    (context_arguments uparams (extra + #|nuparams| + #|indices|) ++
     context_arguments nuparams #|indices| ++ context_arguments indices 0).

(** Apply the motive at [position] to parameters, indices and its scrutinee. *)
Definition make_pred position params indices value :=
  mkApps (tRel position) (params ++ indices ++ [value]).

(* ************************************************************************** *)
(*                         Generate Eliminators' Type                         *)
(* ************************************************************************** *)

(** Outside this telescope: uniform parameters, then [extra] declarations.
    Inside: non-uniform parameters, indices, and the inductive argument.
    Insert [extra] below the non-uniform parameters in the source indices. *)
Definition make_type_pred kn u component (ind : one_inductive_body) s
    uparams nuparams extra :=
  let indices := get_indices u ind in
  close_prods (lift_context extra 0 nuparams)
    (close_prods (lift_context extra #|nuparams| indices)
      (tProd (mkBindAnn nAnon ind.(ind_relevance))
        (make_ind kn u component uparams nuparams indices extra) (tSort s))).

(** Build one motive declaration per mutual component, retaining their mutual order. *)
Definition make_pred_context kn u (mib : mutual_inductive_body) s uparams nuparams :=
  List.rev (mapi (fun i ind =>
    vass (mkBindAnn (nNamed "P") Relevant)
      (make_type_pred kn u i ind s uparams nuparams i)) mib.(ind_bodies)).

(** Peel products and lets without reducing their values or their bodies. *)
Fixpoint decompose_prod_decls (t : term) : context * term :=
  match t with
  | tCast value _ _ => decompose_prod_decls value
  | tProd na A B =>
    let '(ctx, head) := decompose_prod_decls B in (ctx ++ [vass na A], head)
  | tLetIn na value A B =>
    let '(ctx, head) := decompose_prod_decls B in (ctx ++ [vdef na value A], head)
  | _ => ([], t)
  end.

(** [pred_offset] is the index of the last motive in the current context.
    Locals of a function-valued field shift both the motive and the field.
    [None] inside [Some] means that no direct recursive head was found. *)
Definition make_rec_call_hyp kn (mib : mutual_inductive_body) n_uparams
    pred_offset arg_position arg_type : option (option term) :=
  let '(locals, head) := decompose_prod_decls arg_type in
  let '(head, args) := decompose_cast_application head in
  match head with
  | tInd ind _ =>
    if eqb kn ind.(inductive_mind) then
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let pred := pred_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let value := mkApps (tRel (arg_position + #|locals|)) (context_arguments locals 0) in
        Some (Some (close_prods locals (make_pred pred
          (skipn n_uparams (firstn mib.(ind_npars) args))
          (skipn mib.(ind_npars) args) value)))
      end
    else Some None
  | _ => Some None
  end.

(** Original fields are mapped to their current indices by [positions], in
    context order. [depth] counts all generated fields and hypotheses.
    Lifting first preserves references outside the original field context;
    substitution then replaces only those original field variables. *)
Definition relocate_fields positions depth t :=
  Ast.subst (map tRel positions) 0 (Ast.lift depth #|positions| t).

(** Interleave argument declarations with optional IHs. The first declaration
    in each pair retains the original recursive shape; only the second is relocated.
    [base_depth] excludes the initial context from argument relocation. *)
Fixpoint interleave_induction_hypotheses
    (build_hypothesis : context -> context_decl -> context_decl -> option (option term))
    (s : sort) (base_depth : nat) (args : list (context_decl * context_decl))
    (ctx : context) (relocated_arg_indices : list nat) : option (context * list nat) :=
  match args with
  | [] => Some (ctx, relocated_arg_indices)
  | (original, arg) :: args =>
      let arg := map_decl
        (relocate_fields relocated_arg_indices (#|ctx| - base_depth)) arg in
      match build_hypothesis ctx original arg with
      | None => None
      | Some None => interleave_induction_hypotheses build_hypothesis s base_depth args
          (arg :: ctx) (0 :: map S relocated_arg_indices)
      | Some (Some hyp) => interleave_induction_hypotheses build_hypothesis s base_depth args
          (vass (mkBindAnn nAnon (relevance_of_sort s)) hyp :: arg :: ctx)
          (map S (0 :: map S relocated_arg_indices))
      end
  end.

(** Build constructor arguments and IHs while uniform parameters remain abstract. *)
Definition make_args_and_rec_calls kn mib (s : sort) n_uparams pred_offset
    (args ctx : context) (relocated_arg_indices : list nat) : option (context * list nat) :=
  let build_hypothesis (ctx : context) (_original arg : context_decl) :=
    match arg.(decl_body) with
    | Some _ => Some None
    | None => make_rec_call_hyp kn mib n_uparams
        (pred_offset + S #|ctx|) 0 (lift0 1 arg.(decl_type))
    end in
  interleave_induction_hypotheses build_hypothesis s 0
    (map (fun arg => (arg, arg)) args) ctx relocated_arg_indices.

(** A constructor premise lives under uniform parameters, all motives, and
    [previous] premises. Its local telescope adds non-uniform parameters and
    the interleaved fields/hypotheses. Constructor applications skip both
    hypotheses and lets; result indices use the same field substitution. *)
Definition make_type_ctor kn u (mib : mutual_inductive_body) s
    component constructor ctor uparams nuparams previous : option term :=
  let '(args, indices) := get_args kn u mib ctor in
  let extra := #|mib.(ind_bodies)| + previous in
  let lifted_args := lift_context extra #|nuparams| args in
  match make_args_and_rec_calls kn mib s #|context_arguments uparams 0|
      (#|nuparams| + previous) (List.rev lifted_args) [] [] with
  | None => None
  | Some (fields, positions) =>
    let depth := #|fields| in
    let params := context_arguments uparams (depth + #|nuparams| + extra) ++
      context_arguments nuparams depth in
    let values := List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine args positions)) in
    let cst := mkApps (tConstruct (mkInd kn component) constructor u) (params ++ values) in
    let indices := map (fun t => relocate_fields positions depth
      (Ast.lift extra (#|args| + #|nuparams|) t)) indices in
    let result := make_pred
      (depth + #|nuparams| + previous + (#|mib.(ind_bodies)| - S component))
      (context_arguments nuparams depth) indices cst in
    Some (close_prods (lift_context extra 0 nuparams) (close_prods fields result))
  end.

(** Enumerate constructors together with their component and constructor indices. *)
Definition constructors (mib : mutual_inductive_body) :=
  concat (mapi (fun i ind => mapi (fun j ctor => (i, j, ctor)) ind.(ind_ctors))
    mib.(ind_bodies)).

(** Build method declarations in constructor order, shifting references past preceding methods. *)
Fixpoint make_ctor_context kn u mib s uparams nuparams
    (ctors : list (nat * nat * constructor_body)) previous (ctx : context) : option context :=
  match ctors with
  | [] => Some ctx
  | (i, j, ctor) :: ctors =>
    match make_type_ctor kn u mib s i j ctor uparams nuparams previous with
    | None => None
    | Some ty => make_ctor_context kn u mib s uparams nuparams ctors (S previous)
        (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty :: ctx)
    end
  end.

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
Definition make_eliminator_parameters kn u (mib : mutual_inductive_body) s
    : option eliminator_parameters :=
  let n := count_uniform_parameters kn mib in
  let '(uniform, nonuniform) := get_params_sep n mib u in
  let motives := make_pred_context kn u mib s uniform nonuniform in
  let* methods := make_ctor_context kn u mib s uniform nonuniform
    (constructors mib) 0 [] in
  Some {| elim_uniform_count := n;
          elim_uniform := uniform;
          elim_nonuniform := nonuniform;
          elim_motives := motives;
          elim_methods := methods |}.

(** The prefix of every component's input telescope, innermost binder first. *)
Definition shared_inputs (p : eliminator_parameters) : context :=
  p.(elim_methods) ++ p.(elim_motives) ++ p.(elim_uniform).

(** ** Open signatures *)

(** The result is a motive application under the whole input telescope. *)
Record eliminator_signature := {
  elim_inputs : context;
  elim_result : term;
  elim_rarg : nat
}.

(** Return telescope under uniform parameters and [extra] fresh declarations:
    non-uniform parameters, indices, and finally the scrutinee [x]. *)
Definition make_return_context kn u component (ind : one_inductive_body)
    uparams nuparams extra :=
  let indices := get_indices u ind in
  vass (mkBindAnn (nNamed "x") ind.(ind_relevance))
    (make_ind kn u component uparams nuparams indices extra) ::
    lift_context extra #|nuparams| indices ++ lift_context extra 0 nuparams.

(** Add the non-uniform parameters, indices and scrutinee to the shared prefix. *)
Definition make_signature kn u (mib : mutual_inductive_body)
    (p : eliminator_parameters) i (ind : one_inductive_body) : eliminator_signature :=
  let ninds := #|mib.(ind_bodies)| in
  let nctors := #|p.(elim_methods)| in
  let nuparams := p.(elim_nonuniform) in
  let indices := get_indices u ind in
  let shared := shared_inputs p in
  let locals := make_return_context kn u i ind p.(elim_uniform) nuparams (ninds + nctors) in
  let result := make_pred (#|nuparams| + #|indices| + 1 + nctors + (ninds - S i))
    (context_arguments nuparams (S #|indices|)) (context_arguments indices 1) (tRel 0) in
  let nnonuniform := mib.(ind_npars) - p.(elim_uniform_count) in
  let nindices := #|context_arguments ind.(ind_indices) 0| in
  {| elim_inputs := locals ++ shared;
     elim_result := result;
     elim_rarg := #|context_arguments shared 0| + (nnonuniform + nindices) |}.

(** Quantify the inputs to obtain the component type. *)
Definition close_signature (sg : eliminator_signature) : term :=
  close_prods sg.(elim_inputs) sg.(elim_result).

(** Generate just the requested type without building any bodies. *)
Definition gen_elim_type (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  let* body := nth_error mib.(ind_bodies) ind.(inductive_ind) in
  let kn := ind.(inductive_mind) in
  let* p := make_eliminator_parameters kn u mib s in
  Some (close_signature (make_signature kn u mib p ind.(inductive_ind) body)).

(* ************************************************************************** *)
(*                         Generate Eliminators' Body                         *)
(* ************************************************************************** *)

(** Like the recursive hypothesis, but close locals with lambdas and apply
    the corresponding fixpoint to the shared arguments and the smaller input. *)
Definition make_rec_call_proof kn (mib : mutual_inductive_body) n_uparams
    (shared_args : list term) fix_offset arg_position arg_type : option (option term) :=
  let '(locals, head) := decompose_prod_decls arg_type in
  let '(head, args) := decompose_cast_application head in
  match head with
  | tInd ind _ =>
    if eqb kn ind.(inductive_mind) then
      match nth_error mib.(ind_bodies) ind.(inductive_ind) with
      | None => None
      | Some _ =>
        let fix_position := fix_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals| in
        let value := mkApps (tRel (arg_position + #|locals|)) (context_arguments locals 0) in
        Some (Some (close_lambdas locals
          (mkApps (tRel fix_position) (map (lift0 #|locals|) shared_args ++ skipn n_uparams args ++
            [value]))))
      end
    else Some None
  | _ => Some None
  end.

(** Fields are visited in declaration order, with their indices in the full
    branch context. A declaration's type must be lifted over itself and all
    subsequent fields. Lets are present in that context but are not arguments. *)
Fixpoint compute_args_fix kn mib n_uparams shared_args fix_offset
    (fields : list (nat * context_decl)) : option (list term) :=
  match fields with
  | [] => Some []
  | (i, d) :: fields =>
    match compute_args_fix kn mib n_uparams shared_args fix_offset fields with
    | None => None
    | Some rest =>
      match d.(decl_body) with
      | Some _ => Some rest
      | None =>
        match make_rec_call_proof kn mib n_uparams shared_args fix_offset i (lift0 (S i) d.(decl_type)) with
        | None => None
        | Some call => Some (tRel i :: match call with Some t => t :: rest | None => rest end)
        end
      end
    end
  end.

(** In a fixpoint body the context is F, U, P, C, N, I, x (outermost first).
    Case predicates add fresh indices and a scrutinee; branches add fields.
    These additions affect positions only, never the source parameter values. *)
Definition make_case kn u (mib : mutual_inductive_body) (s : sort) component
    (ind : one_inductive_body) uparams nuparams nctors (shared : context) : option term :=
  let ninds := #|mib.(ind_bodies)| in
  let indices := get_indices u ind in
  let nindices := #|indices| in
  let extra := ninds + nctors in
  let local_depth := #|nuparams| + nindices + 1 in
  let params := context_arguments uparams (extra + local_depth) ++
    context_arguments nuparams (S nindices) in
  let pred :=
    {| puinst := u; pparams := params;
       pcontext := mkBindAnn (nNamed ind.(ind_name)) ind.(ind_relevance) :: map decl_name indices;
       preturn := make_pred
         (local_depth + nctors + (ninds - S component) + S nindices)
         (context_arguments nuparams (S nindices + S nindices))
         (context_arguments indices 1) (tRel 0);
       pinvert := Some (context_arguments indices 1) |} in
  let previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn component mib.(ind_bodies)) 0 in
  let branches := mapi (fun j ctor =>
    let args := (get_args kn u mib ctor).1 in
    let args := lift_context (S nindices) 0 (lift_context extra #|nuparams| args) in
    match compute_args_fix kn mib #|context_arguments uparams 0|
        (context_arguments shared (#|args| + local_depth))
        (#|args| + local_depth + #|shared|) (List.rev (mapi (fun i d => (i, d)) args)) with
    | None => None
    | Some values => Some
        {| bcontext := map decl_name args;
           bbody := mkApps (tRel (#|args| + local_depth + (nctors - S (previous + j))))
             (context_arguments nuparams (#|args| + S nindices) ++ values) |}
    end) ind.(ind_ctors) in
  option_map (fun branches =>
    tCase {| ci_ind := mkInd kn component; ci_npar := mib.(ind_npars);
             ci_relevance := relevance_of_sort s |} pred (tRel 0) branches)
    (map_option_out branches).

(** ** Open components and recursive blocks *)

(** The signature lives outside the recursive block. Its case lives under
    the recursive definitions and all the input binders. *)
Record eliminator_component := {
  component_signature : eliminator_signature;
  component_case : term
}.

(** Move the input telescope under the mutual fixpoint. *)
Definition component_body_context (ninds : nat) (sg : eliminator_signature) : context :=
  lift_context ninds 0 sg.(elim_inputs).

(** Construct cases under their input binders. Template recursive
    applications only need the positions of the recursive definitions. *)
Definition gen_elim_components (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) : option (list eliminator_component) :=
  let* p := make_eliminator_parameters kn u mib s in
  let ninds := #|mib.(ind_bodies)| in
  let shared := lift_context ninds 0 (shared_inputs p) in
  map_option_out (mapi (fun i body =>
    let* value := make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
      #|p.(elim_methods)| shared in
    Some {| component_signature := make_signature kn u mib p i body;
            component_case := value |}) mib.(ind_bodies)).

(** Close the signature and the case over the component's inputs. *)
Definition close_component (ninds : nat) (s : sort) (c : eliminator_component) :=
  let sg := c.(component_signature) in
  {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
     dtype := close_signature sg;
     dbody := close_lambdas (component_body_context ninds sg) c.(component_case);
     rarg := sg.(elim_rarg) |}.

(** Assemble the fixpoint in mutual declaration order. *)
Definition gen_elim_block (mib : mutual_inductive_body) (kn : kername)
    (u : Instance.t) (s : sort) : option (mfixpoint term) :=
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

(** Close the return telescope over the selected motive applied to the scrutinee. *)
Definition make_return_type kn u component (ind : one_inductive_body)
    uparams nuparams ninds nctors :=
  let indices := get_indices u ind in
  close_prods (make_return_context kn u component ind uparams nuparams (ninds + nctors))
    (make_pred (#|nuparams| + #|indices| + 1 + nctors + (ninds - S component))
      (context_arguments nuparams (S #|indices|)) (context_arguments indices 1) (tRel 0)).

(** Place the local telescope under the recursive block. References to the
    shared parameters, motives and methods stay at the same indices. *)
Definition make_body_context kn u i body uparams nuparams ninds nctors (shared : context) :=
  lift_context ninds #|shared|
    (make_return_context kn u i body uparams nuparams (ninds + nctors)).

Local Lemma lift_input_app n (locals shared : context) :
  lift_context n 0 (locals ++ shared) =
  lift_context n #|shared| locals ++ lift_context n 0 shared.
Proof.
  unfold lift_context. rewrite mapi_app, length_app.
  f_equal.
  - unfold mapi. apply mapi_ext_size. intros i x bounded.
    replace (0 + (#|locals| + #|shared|) - S i)
      with (#|shared| + #|locals| - S i) by lia. reflexivity.
  - apply mapi_ext. intros i x. f_equal. f_equal. rewrite !Nat.add_0_l, <- Nat.add_succ_r. change (length locals + length shared - (length locals + S i) = length shared - S i); lia.
Qed.

Local Lemma seq_map {A B} (f : A -> B) l :
  option_map (map f) (map_option_out l) =
  map_option_out (map (option_map f) l).
Proof.
  induction l as [|[a|] l IH]; [reflexivity| |reflexivity].
  cbn [map map_option_out]. rewrite <- IH. now destruct (map_option_out l).
Qed.
(** Expose the local return telescope in the selected type. *)
Lemma gen_elim_type_equation (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) :
  gen_elim_type mib ind u s =
  (match nth_error mib.(ind_bodies) ind.(inductive_ind) with
  | None => None
  | Some body =>
    let kn := ind.(inductive_mind) in
    let '(uparams, nuparams) := get_params_sep (count_uniform_parameters kn mib) mib u in
    let preds := make_pred_context kn u mib s uparams nuparams in
    match make_ctor_context kn u mib s uparams nuparams (constructors mib) 0 [] with
    | None => None
    | Some ctors => Some (close_prods (make_shared_context uparams preds ctors)
        (make_return_type kn u ind.(inductive_ind) body uparams nuparams #|preds| #|ctors|))
    end
  end).
Proof.
  unfold gen_elim_type, make_eliminator_parameters.
  destruct (nth_error _ _) as [b|]; [|reflexivity].
  destruct (get_params_sep _ _ _) as [un nu].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _) as [cs|]; [|reflexivity].
  assert (motives_length : forall kn, #|make_pred_context kn u mib s un nu| = #|mib.(ind_bodies)|).
  { intro kn. unfold make_pred_context. now rewrite List.length_rev, mapi_length. }
  rewrite motives_length.
  unfold close_signature, make_signature, make_return_type, close_prods.
  cbn [elim_inputs elim_result elim_methods elim_uniform elim_nonuniform].
  now rewrite fold_left_app.
Qed.

(** Expose the two telescopes separately when reasoning about the fixpoint. *)
Lemma gen_elim_term_equation (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) :
  gen_elim_term mib ind u s =
  (match nth_error mib.(ind_bodies) ind.(inductive_ind) with
  | None => None
  | Some _ =>
    let kn := ind.(inductive_mind) in
    let n_uparams := count_uniform_parameters kn mib in
    let '(uparams, nuparams) := get_params_sep n_uparams mib u in
    let preds := make_pred_context kn u mib s uparams nuparams in
    match make_ctor_context kn u mib s uparams nuparams (constructors mib) 0 [] with
    | None => None
    | Some ctors =>
      let ninds := #|mib.(ind_bodies)| in
      let shared := make_shared_context uparams preds ctors in
      let defs := mapi (fun i body =>
        option_map (fun body_term =>
          {| dname := mkBindAnn (nNamed "F") (relevance_of_sort s);
             dtype := close_prods shared (make_return_type kn u i body uparams nuparams ninds #|ctors|);
             dbody := close_lambdas (lift_context ninds 0 shared)
               (close_lambdas (make_body_context kn u i body uparams nuparams ninds #|ctors| shared) body_term);
             rarg := #|context_arguments shared 0| + ((mib.(ind_npars) - n_uparams) + #|context_arguments
               body.(ind_indices) 0|) |})
          (make_case kn u mib s i body uparams nuparams #|ctors| (lift_context ninds 0 shared)))
            mib.(ind_bodies) in
      option_map (fun defs => tFix defs ind.(inductive_ind)) (map_option_out defs)
    end
  end).
Proof.
  unfold gen_elim_term, gen_elim_block, gen_elim_components, make_eliminator_parameters.
  destruct (nth_error _ _) as [b|]; [|reflexivity].
  destruct (get_params_sep _ _ _) as [un nu].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _) as [cs|]; [|reflexivity].
  rewrite seq_map, map_mapi.
  match goal with
  | |- (let* defs := ?xs in _) = option_map ?f ?ys =>
    change (option_map f xs = option_map f ys)
  end.
  f_equal. f_equal. apply mapi_ext. intros i body.
    unfold shared_inputs, make_shared_context.
    cbn [elim_uniform elim_nonuniform elim_methods elim_motives].
    destruct (make_case _ _ _ _ _ _ _ _ _ _) as [v|]; [|reflexivity].
    unfold close_component, component_body_context, close_signature, make_signature.
    unfold make_body_context, make_return_type.
    cbn [option_map component_signature component_case elim_inputs elim_result elim_rarg
         elim_uniform elim_nonuniform elim_methods elim_uniform_count].
    unfold shared_inputs. cbn [elim_uniform elim_motives elim_methods].
    rewrite lift_input_app. unfold close_prods, close_lambdas.
    now rewrite !fold_left_app.
Qed.
