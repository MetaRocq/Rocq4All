(* Adapted from Rocq's tactics/indrec.ml.
   Copyright INRIA, CNRS and contributors.
   Distributed under the GNU Lesser General Public License version 2.1
   (or, at your option, any later version), as is the Rocq source. *)
(** Generate PElim eliminator signatures from the declarations of a mutual block. *)
From MetaRocq.Common Require Import Environment.
From MetaRocq.Utils Require Import utils MROption monad_utils.
From MetaRocq.PElim Require Import PElimAst PElimAstUtils PElimEnvironmentTyping.
Import PElimEnvironment PElimLookup.
Import MRMonadNotation.
Local Open Scope monad_scope.

(** Only original parameter binders have an identity. Local definitions
    occupy a position in the context but are never unfolded. *)
Definition parameter_reference (refs : list (option nat)) (t : term) : option nat :=
  match t with
  | tRel i => nth i refs None
  | _ => None
  end.

(** Read parameters in declaration order, assigning identities only to
    assumptions. Lets still occupy a position in the de Bruijn context. *)
Fixpoint parameter_references (params : context) (next : nat)
    (refs : list (option nat)) : list (option nat) :=
  match params with
  | [] => refs
  | d :: params =>
    match d.(decl_body) with
    | None => parameter_references params (S next) (Some next :: refs)
    | Some _ =>
      parameter_references params next (None :: refs)
    end
  end.

(** Count the initial arguments that are the corresponding parameters.
    A later unchanged parameter cannot extend a prefix broken earlier. *)
Fixpoint uniform_prefix (refs : list (option nat)) (next remaining : nat)
    (args : list term) : nat :=
  match remaining, args with
  | S remaining, arg :: args =>
    match parameter_reference refs arg with
    | Some p =>
      if Nat.eqb p next then S (uniform_prefix refs (S next) remaining args)
      else 0
    | None => 0
    end
  | _, _ => 0
  end.

(** Inspect a constructor field. Positivity lets us ignore product domains.
    Recursive heads name the mutual block directly. Foreign heads and their
    arguments are ignored: nesting is not supported. *)
Fixpoint uniform_argument kn ninds npars (refs : list (option nat))
    (ty : term) : nat :=
  match ty with
  | tProd _ _ _ _ body =>
    uniform_argument kn ninds npars (None :: refs) body
  | tLetIn _ _ _ _ body _ =>
    uniform_argument kn ninds npars (None :: refs) body
  | _ =>
    match ty with
    | tInd ind _ args =>
      if eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)
      then uniform_prefix refs 0 npars args else npars
    | _ => npars
    end
  end.

(** Read constructor arguments in declaration order, tracking binder positions.
    Definitions introduce no recursive argument of their own. *)
Fixpoint uniform_arguments kn ninds npars (refs : list (option nat))
    (arguments : context) : nat :=
  match arguments with
  | [] => npars
  | d :: arguments =>
    match d.(decl_body) with
    | Some _ =>
      uniform_arguments kn ninds npars (None :: refs) arguments
    | None =>
      Nat.min (uniform_argument kn ninds npars refs d.(decl_type))
        (uniform_arguments kn ninds npars (None :: refs) arguments)
    end
  end.

(** Take the common uniform prefix across every constructor of the block.
    Without direct recursive arguments, all parameters are uniform. The result
    counts assumptions, not parameter lets, just like [ind_npars]. *)
Definition count_uniform_parameters (kn : kername) (mib : mutual_inductive_body) : nat :=
  let refs := parameter_references (List.rev mib.(ind_params)) 0 [] in
  let ninds := #|mib.(ind_bodies)| in
  let npars := context_assumptions mib.(ind_params) in
  fold_left (fun count ind =>
    fold_left (fun count ctor =>
      Nat.min count (uniform_arguments kn ninds npars refs (List.rev ctor.(cstr_args))))
      ind.(ind_ctors) count) mib.(ind_bodies) npars.

(** A constructed term, its assigned type, and the sort of that type. *)
Record term_data := {
  generated_value : term;
  generated_type : term;
  generated_sort : sort
}.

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
  mlet d <- nth_error Γ position ;;
  let '(ctx, result, r) := decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort) in
  apply_telescope (List.rev ctx) result r (tRel position) [] args.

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
  let params := subst_instance u mib.(ind_params) in
  if Nat.eqb n (context_assumptions params) then (params, [])
  else
    let '(uniform, varying) := split_parameter_prefix n (List.rev params) in
    (List.rev uniform, List.rev varying).

(** Instantiate the constructor arguments and indices at the chosen universe. *)
Definition get_args (u : Instance.t) (ctor : constructor_body) : context * list term :=
  (subst_instance u ctor.(cstr_args), map (subst_instance u) ctor.(cstr_indices)).

Definition get_indices (u : Instance.t) (ind : one_inductive_body) :=
  subst_instance u ind.(ind_indices).

(** A predicate or recursive application in the scope extended by the first
    argument. The inductive arguments include all parameters and indices. *)
Definition recursive_application_builder :=
  forall (depth : nat) (ind : inductive) (inductive_args : list term)
    (scrutinee : term), option term_data.

(** The builders receive an argument and its type in their current scope.
    Building a type uses the supplied predicates. Building its inhabitant
    uses the supplied recursive applications and may introduce other
    eliminators. *)
Record induction_hypothesis := {
  build_hypothesis_type :
    forall (elimination_sort : sort) (argument_type argument : term)
      (argument_sort : sort) (apply_predicate : recursive_application_builder),
      option (term * sort);
  build_hypothesis_value :
    forall (elimination_sort : sort) (argument_type argument : term)
      (argument_sort : sort) (apply_eliminator : recursive_application_builder),
      option term_data
}.

(** Analyze the declared argument before local substitution. [Some None]
    contributes no hypothesis and [None] signals an unsupported argument. *)
Definition induction_hypothesis_scheme :=
  forall (Σ : global_env_ext) (kn : kername) (mib : mutual_inductive_body)
    (argument : context_decl), option (option induction_hypothesis).

Definition direct_hypothesis_application (build : recursive_application_builder)
    (arg_type arg : term) (arg_sort : sort) : option (context * term_data) :=
  let '(locals, head, _) := decompose_prod_decls arg_type arg_sort in
  match head with
  | tInd ind _ args =>
    let depth := #|locals| in
    mlet value <- apply_source_type (lift0 depth arg_type) arg_sort (lift0 depth arg)
      [] (to_extended_list locals) ;;
    mlet result <- build depth ind args value.(generated_value) ;;
    Some (locals, result)
  | _ => None
  end.

Definition direct_induction_hypothesis : induction_hypothesis :=
  {| build_hypothesis_type := fun s arg_type arg arg_sort predicate =>
       mlet '(locals, result) <- direct_hypothesis_application predicate arg_type arg arg_sort ;;
       Some (close_prods locals s result.(generated_value));
     build_hypothesis_value := fun _ arg_type arg arg_sort recursive_call =>
       mlet '(locals, result) <- direct_hypothesis_application recursive_call arg_type arg arg_sort ;;
       Some (close_lambdas locals result) |}.

Definition direct_induction_hypotheses : induction_hypothesis_scheme :=
  fun _ kn mib arg =>
    let '(_, head, _) := decompose_prod_decls arg.(decl_type) arg.(decl_sort) in
    match head with
    | tInd ind _ _ =>
      if eqb kn ind.(inductive_mind) then
        if ind.(inductive_ind) <? #|mib.(ind_bodies)|
        then Some (Some direct_induction_hypothesis) else None
      else if no_ind_occ kn arg.(decl_type) then Some None else None
    | _ => if no_ind_occ kn arg.(decl_type) then Some None else None
    end.

(** The scrutinee telescope in the scope of the uniform parameters. *)
Definition argument_context kn u component (idecl : one_inductive_body)
    (uniform varying : context) : context :=
  let indices := get_indices u idecl in
  vass (mkBindAnn (nNamed "x") idecl.(ind_relevance)) (subst_instance_sort u idecl.(ind_sort))
    (tInd (mkInd kn component) u (to_extended_list (indices ++ varying ++ uniform))) ::
    (indices ++ varying).

Definition make_pred Γ position params indices value :=
  apply_rel Γ position (params ++ indices ++ [value]).

Definition make_pred_context kn u (mib : mutual_inductive_body) s uniform varying :=
  List.rev (mapi (fun i idecl =>
    let arguments := lift_context i 0 (argument_context kn u i idecl uniform varying) in
    let ty := close_prods arguments (Sort.super s) (tSort s) in
    vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1) mib.(ind_bodies)).

Definition relocate_arguments positions depth t :=
  subst (map tRel positions) 0 (lift depth #|positions| t).

(** Interleave argument declarations with optional induction hypotheses. Each
    pair contains the original declaration and its version in the method scope. *)
Fixpoint interleave_induction_hypotheses
    (build_hypothesis : context -> context_decl -> context_decl -> option (option (term * sort)))
    (args : list (context_decl * context_decl))
    (ctx : context) (relocated_arg_indices : list nat) : option (context * list nat) :=
  match args with
  | [] => Some (ctx, relocated_arg_indices)
  | (original, arg) :: args =>
      let arg := map_decl
        (relocate_arguments relocated_arg_indices #|ctx|) arg in
      mlet hypothesis <- build_hypothesis ctx original arg ;;
      match hypothesis with
      | None => interleave_induction_hypotheses build_hypothesis args
          (arg :: ctx) (0 :: map S relocated_arg_indices)
      | Some hyp => interleave_induction_hypotheses build_hypothesis args
          (vass (mkBindAnn nAnon (relevance_of_sort hyp.2)) hyp.2 hyp.1 :: arg :: ctx)
          (map S (0 :: map S relocated_arg_indices))
      end
  end.

(** Build constructor arguments and IHs while uniform parameters remain abstract. *)
Definition make_args_and_rec_calls (scheme : induction_hypothesis_scheme)
    Σ kn (mib : mutual_inductive_body) (s : sort) n_uparams pred_offset base
    (args : list (context_decl * context_decl)) : option (context * list nat) :=
  let build_hypothesis (ctx : context) (original arg : context_decl) :=
    match original.(decl_body) with
    | Some _ => Some None
    | None =>
      mlet hypothesis <- scheme Σ kn mib original ;;
      match hypothesis with
      | None => Some None
      | Some hypothesis =>
        let predicate depth ind args value :=
          (* Apply the selected predicate after shifting its type under the
             binders introduced by the hypothesis builder. *)
          let position := pred_offset + S #|ctx| +
            (#|mib.(ind_bodies)| - S ind.(inductive_ind)) in
          mlet decl <- nth_error (arg :: ctx ++ base) position ;;
          let '(locals, result, result_sort) :=
            decompose_prod_decls (lift0 (depth + S position) decl.(decl_type)) decl.(decl_sort) in
          apply_telescope (List.rev locals) result result_sort (tRel (depth + position)) []
            (skipn n_uparams args ++ [value]) in
        mlet hypothesis <- hypothesis.(build_hypothesis_type) s
          (lift0 1 arg.(decl_type)) (tRel 0) arg.(decl_sort) predicate ;;
        Some (Some hypothesis)
      end
    end in
  interleave_induction_hypotheses build_hypothesis args [] [].

(** Constructor premises have non-uniform parameters and interleaved fields
    and hypotheses. [outer] contains U, P and the preceding premises. *)
Definition make_type_ctor scheme Σ kn u (mib : mutual_inductive_body) s
    component constructor ctor uparams nuparams previous outer : option (term * sort) :=
  let '(args, indices) := get_args u ctor in
  let extra := #|mib.(ind_bodies)| + previous in
  let nuparams' := lift_context extra 0 nuparams in
  let base := nuparams' ++ outer in
  mlet '(arguments, positions) <- make_args_and_rec_calls scheme Σ kn mib s #|to_extended_list_k uparams 0|
    (#|nuparams| + previous) base
    (combine (List.rev ctor.(cstr_args)) (List.rev (lift_context extra #|nuparams| args))) ;;
  let depth := #|arguments| in
  let params := to_extended_list_k uparams (depth + #|nuparams| + extra) ++
    to_extended_list_k nuparams depth in
  let values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args positions)) in
  let cst := tConstruct (mkInd kn component) constructor u (params ++ values) in
  let indices := map (fun t => relocate_arguments positions depth
    (lift extra (#|args| + #|nuparams|) t)) indices in
  mlet result <- make_pred (arguments ++ base)
    (depth + #|nuparams| + previous + (#|mib.(ind_bodies)| - S component))
    (to_extended_list_k nuparams depth) indices cst ;;
  Some (close_prods (arguments ++ nuparams') s result.(generated_value)).

Definition constructors (mib : mutual_inductive_body) :=
  concat (mapi (fun i ind => mapi (fun j ctor => (i, j, ctor)) ind.(ind_ctors)) mib.(ind_bodies)).

Fixpoint make_ctor_context scheme Σ kn u mib s uparams nuparams preds
    (ctors : list (nat * nat * constructor_body)) previous (ctx : context) : option context :=
  match ctors with
  | [] => Some ctx
  | (i, j, ctor) :: ctors =>
    mlet ty <- make_type_ctor scheme Σ kn u mib s i j ctor uparams nuparams previous (ctx ++ preds ++ uparams) ;;
    make_ctor_context scheme Σ kn u mib s uparams nuparams preds ctors (S previous)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort ty.2)) ty.2 ty.1 :: ctx)
  end.

(** The number of supplied assumptions through the structural argument. *)
Definition eliminator_arity (Σ : global_env_ext) (ind : inductive) : option nat :=
  mlet '(mib, idecl) <- lookup_inductive Σ.1 ind ;;
  Some (S (context_assumptions mib.(ind_params) + #|mib.(ind_bodies)| +
    #|constructors mib| + context_assumptions idecl.(ind_indices))).

(** Place the varying arguments after the predicate and method telescopes. *)
Definition eliminator_context (uniform predicates methods arguments : context) : context :=
  lift_context (#|methods| + #|predicates|) 0 arguments ++ methods ++ predicates ++ uniform.

(** Apply the focused predicate to the bound varying arguments and scrutinee. *)
Definition eliminator_result_type (component predicate_count : nat) (methods arguments : context)
    (s : sort) : term :=
  let depth := #|arguments| in
  let position := depth + (#|methods| + (predicate_count - S component)) in
  let predicate_arguments := lift_context (depth + (#|methods| + predicate_count)) 0 arguments in
  mkApps (tRel position)
    (app_spine predicate_arguments (Sort.super s) (tSort s) (to_extended_list arguments)).

(** Generate the eliminator telescope and its result from the same declaration
    data that determines the positions used by computation. *)
Definition eliminator_signature (scheme : induction_hypothesis_scheme)
    (Σ : global_env_ext) (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option (context * term) :=
  match mib.(ind_finite) with
  | CoFinite => None
  | _ =>
    mlet idecl <- nth_error mib.(ind_bodies) ind.(inductive_ind) ;;
    let kn := ind.(inductive_mind) in
    let '(uniform, varying) := get_params_sep (count_uniform_parameters kn mib) mib u in
    let predicates := make_pred_context kn u mib s uniform varying in
    mlet methods <- make_ctor_context scheme Σ kn u mib s uniform varying predicates
      (constructors mib) 0 [] ;;
    let arguments := argument_context kn u ind.(inductive_ind) idecl uniform varying in
    Some (eliminator_context uniform predicates methods arguments,
      eliminator_result_type ind.(inductive_ind) #|mib.(ind_bodies)| methods arguments s)
  end.

Definition generate_eliminator_type (scheme : induction_hypothesis_scheme)
    (Σ : global_env_ext) (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) : option term :=
  mlet '(telescope, result) <- eliminator_signature scheme Σ mib ind u s ;;
  Some (it_mkProd_or_LetIn telescope s result).

(** The same elementary telescope construction serves both syntaxes. *)
Module EmptyEliminatorSignature (T : Term) (E : EnvironmentSig T).
Import T E.

(** The component indices and empty value under the uniform parameters. *)
Definition argument_context (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) : context :=
  let params := subst_instance u mib.(ind_params) in
  let indices := subst_instance u idecl.(ind_indices) in
  vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
    (subst_instance_sort u idecl.(ind_sort))
    (tInd ind u (to_extended_list (params ,,, indices))) ::
  indices.

(** Declare a motive for each component under the uniform parameters. *)
Definition motive_context (ind : inductive) (mib : mutual_inductive_body)
    (u : Instance.t) (s : sort) : context :=
  List.rev (mapi (fun i idecl =>
    let arguments := lift_context i 0
      (argument_context (mkInd ind.(inductive_mind) i) mib idecl u) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod arguments (Sort.super s))
      (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))) mib.(ind_bodies)).

(** Uniform parameter telescope, motives, indices and value. *)
Definition eliminator_context (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort) : context :=
  let motives := motive_context ind mib u s in
  lift_context #|motives| 0 (argument_context ind mib idecl u) ++
  motives ++ subst_instance u mib.(ind_params).

(** Apply the selected motive under [depth] declarations after the motives. *)
Definition apply_motive (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (depth : nat) (values : list term) : term :=
  let count := #|mib.(ind_bodies)| in
  let arguments := lift_context (depth + count) 0 (argument_context ind mib idecl u) in
  mkApps (tRel (depth + (count - S ind.(inductive_ind))))
    (app_spine arguments (Sort.super s) (tSort s) values).

(** The result is the motive applied to the current indices and value. *)
Definition result_type (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort) : term :=
  let arguments := argument_context ind mib idecl u in
  apply_motive ind mib idecl u s #|arguments| (to_extended_list arguments).

Definition eliminator_type (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort) : term :=
  it_mkProd_or_LetIn (eliminator_context ind mib idecl u s) s
    (result_type ind mib idecl u s).
End EmptyEliminatorSignature.

Module PElimEmptySignature := EmptyEliminatorSignature
  PElimAst.PElimTerm PElimAst.PElimEnvironment.

(** Specialize the indices and scrutinee type to the actual parameters.
    Expand the parameter lets before substituting the supplied assumptions. *)
Definition motive_arguments (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (params : list term) : context :=
  subst_context (List.rev params) 0
    (expand_lets_ctx (subst_instance u mib.(ind_params))
      (PElimEmptySignature.argument_context ind mib idecl u)).

(** Apply an empty eliminator with annotations from its declaration and a
    motive whose binders come from the focused component. *)
Definition empty_case_application (ind : inductive) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort) (names : list aname)
    (params indices : list term) (return_type scrutinee : term) : term :=
  let arguments := motive_arguments ind mib idecl u params in
  let focused := map2 set_binder_name names arguments in
  let motive := it_mkLambda_or_LetIn focused (tSort s) (Sort.super s) return_type in
  mkApps (tElim ind u s)
    (app_spine (PElimEmptySignature.eliminator_context ind mib idecl u s) s
      (PElimEmptySignature.result_type ind mib idecl u s)
      (params ++ [motive] ++ indices ++ [scrutinee])).
