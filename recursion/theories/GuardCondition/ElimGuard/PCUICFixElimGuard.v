(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICAstUtils PCUICSigmaCalculus
  PCUICAnnotationSkeleton PCUICNamelessDef PCUICReflect.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters.
Import PCUICEnvironment OptionMonadNotation.

(** Locate the structural domain, counting assumptions and skipping lets. *)
Fixpoint structural_domain (rarg : nat) (ty : term) {struct ty} : option term :=
  match ty with
  | tProd _ _ _ A B =>
      match rarg with 0 => Some A | S i => structural_domain i B end
  | tLetIn _ _ _ _ B _ => structural_domain rarg B
  | _ => None
  end.

(** Read the target sort from the first motive's codomain. *)
Definition eliminator_sort (nuniform : nat) (def : BasicAst.def sort term) : option sort :=
  let '(telescope, _, _) := decompose_prod_decls def.(dtype) def.(dsort) in
  let* motive := nth_error (List.rev telescope) nuniform in
  let '(_, result, _) := decompose_prod_decls motive.(decl_type) motive.(decl_sort) in
  match result with tSort s => Some s | _ => None end.

(** Identify the inductive declaration and motive sort, then generate the
    corresponding eliminator block with its telescope inside the fixpoint. *)
Definition expected_eliminator_layout (Σ : global_env) (defs : mfixpoint)
    : option mfixpoint :=
  match defs with
  | [] => None
  | def :: _ =>
    match structural_domain def.(rarg) def.(dtype) with
    | Some (tInd ind u _) =>
      let kn := ind.(inductive_mind) in
      match lookup_env Σ kn with
      | Some (InductiveDecl mib) =>
        let mib := guard_block_skeleton mib in
        let* idecl := nth_error mib.(ind_bodies) 0 in
        (* An arity view does not yet have the constructor layout. *)
        let* _ := idecl.(ind_kelim) in
        let uniform := (split_parameter_prefix
          (count_uniform_parameters kn mib) (List.rev mib.(ind_params))).1 in
        let* s := eliminator_sort #|uniform| def in
        gen_elim_block mib kn u s
      | _ => None
      end
    | _ => None
    end
  end.

(** Compare the entire block to the expected syntax modulo binder names
    and annotations. Conversion plays no role in the comparison. *)
Definition check_eliminator_layout (Σ : global_env) (defs : mfixpoint) : bool :=
  match expected_eliminator_layout Σ defs with
  | Some canonical =>
    eqb_term (nl (tFix defs 0)) (nl (annotation_skeleton (tFix canonical 0)))
  | None => false
  end.

(** Recover and compare only the retained syntax. *)
Definition check_eliminator_shape (Σ : global_env) (defs : mfixpoint) : bool :=
  let shape := map skeleton_def defs in
  closedn 0 (tFix shape 0) && check_eliminator_layout Σ shape.

(** Keep the distinctions that the model reads from sorts and discard the
    typing caches. The bound of an informative product stays symbolic so
    comparison does not require a universe valuation. *)
Fixpoint model_sort_view (t : term) : term :=
  let name := mkBindAnn nAnon Relevant in
  let dummy := tSort sProp in
  let sort_flag s := if Sort.is_propositional s then sProp else Sort.type0 in
  match t with
  | tProd _ sa sb A B =>
      tProd name sProp
        (if Sort.is_propositional sb then sProp else Sort.sort_of_product sa sb)
        (model_sort_view A) (model_sort_view B)
  | tLambda _ _ sb A _ body =>
      tLambda name sProp (sort_flag sb) (model_sort_view A) dummy (model_sort_view body)
  | tLetIn _ _ value _ body _ =>
      tLetIn name sProp (model_sort_view value) dummy (model_sort_view body) dummy
  | tApp _ _ sb _ _ f arg =>
      tApp name sProp (sort_flag sb) dummy dummy (model_sort_view f) (model_sort_view arg)
  | tInd ind u args => tInd ind u (map model_sort_view args)
  | tConstruct ind k u args => tConstruct ind k u (map model_sort_view args)
  | tCase ci p value branches =>
      tCase ci
        {| puinst := p.(puinst); psort := sort_flag p.(psort);
           pparams := map model_sort_view p.(pparams); pindices := [];
           pcontext := []; preturn := dummy |}
        (model_sort_view value)
        (map_branches model_sort_view (map (fun _ => vass name Sort.type0 dummy)) branches)
  | tProj p _ _ s value => tProj p Instance.empty [] (sort_flag s) (model_sort_view value)
  | tFix defs i =>
      tFix (map (fun d => {| dname := name; dsort := sProp;
        dtype := model_sort_view d.(dtype); dbody := model_sort_view d.(dbody); rarg := 0 |}) defs) i
  | tRel _ | tSort _ | tConst _ _ => t
  | _ => tCoFix [] 0
  end.

(** Read the result sort stored on the terminal match. *)
Fixpoint match_result_sort (body : term) : option sort :=
  match body with
  | tLambda _ _ _ _ _ body | tLetIn _ _ _ _ body _ =>
      match_result_sort body
  | tCase _ predicate _ _ => Some predicate.(psort)
  | _ => None
  end.

(** The model uses the motive's propositional status when interpreting
    both the declared result type and the match. *)
Fixpoint eliminator_result_sort (ty : term) (s : sort) : option sort :=
  match ty with
  | tProd _ _ codomain_sort _ codomain =>
      eliminator_result_sort codomain codomain_sort
  | tLetIn _ _ _ _ body _ => eliminator_result_sort body s
  | tApp _ _ _ _ _ _ _ => Some s
  | _ => None
  end.

(** Compare the sort at the motive application with the target and match sorts. *)
Definition check_result_sorts (s : sort) (def : BasicAst.def sort term) : bool :=
  match eliminator_result_sort def.(dtype) def.(dsort), match_result_sort def.(dbody) with
  | Some result_sort, Some match_sort =>
      Bool.eqb (Sort.is_propositional s) (Sort.is_propositional result_sort) &&
      Bool.eqb (Sort.is_propositional s) (Sort.is_propositional match_sort)
  | _, _ => false
  end.

(** Read the common target sort from the first component's checked layout. *)
Definition check_block_result_sorts (Σ : global_env) (defs : mfixpoint) : bool :=
  match defs with
  | def :: _ =>
    let def := skeleton_def def in
    match structural_domain def.(rarg) def.(dtype) with
    | Some (tInd ind _ _) =>
      match lookup_env Σ ind.(inductive_mind) with
      | Some (InductiveDecl mib) =>
        let mib := guard_block_skeleton mib in
        let uniform := (split_parameter_prefix
          (count_uniform_parameters ind.(inductive_mind) mib)
          (List.rev mib.(ind_params))).1 in
        match eliminator_sort #|uniform| def with
        | Some s => forallb (check_result_sorts s) defs
        | None => false
        end
      | _ => false
      end
    | _ => false
    end
  | [] => false
  end.

(** Recover the checked header from the skeleton and generate using the
    original declaration to preserve the annotations copied from it. *)
Definition expected_model_eliminator (Σ : global_env) (defs : mfixpoint) : option mfixpoint :=
  match defs with
  | [] => None
  | def :: _ =>
    let def := skeleton_def def in
    match structural_domain def.(rarg) def.(dtype) with
    | Some (tInd ind u _) =>
      let kn := ind.(inductive_mind) in
      match lookup_env Σ kn with
      | Some (InductiveDecl mib) =>
        let skeleton := guard_block_skeleton mib in
        let uniform := (split_parameter_prefix
          (count_uniform_parameters kn skeleton) (List.rev skeleton.(ind_params))).1 in
        let* s := eliminator_sort #|uniform| def in
        gen_elim_block mib kn u s
      | _ => None
      end
    | _ => None
    end
  end.

(** Read the spine flags used to enter the case and the domains and local
    definitions used in the semantic telescope. *)
Fixpoint eliminator_type_model_view (ty : term) : term :=
  let name := mkBindAnn nAnon Relevant in
  let dummy := tSort sProp in
  match ty with
  | tProd _ _ sb domain codomain =>
      let flag := if Sort.is_propositional sb then sProp else Sort.type0 in
      tProd name sProp flag (model_sort_view domain) (eliminator_type_model_view codomain)
  | tLetIn _ _ value _ body _ =>
      tLetIn name sProp (model_sort_view value) dummy (eliminator_type_model_view body) dummy
  | _ => model_sort_view ty
  end.

(** Opening the body reads entry let values and then interprets the
    selected branch. The shape check tracks the binders and branches. *)
Fixpoint eliminator_body_model_view (body : term) : list term * list term :=
  match body with
  | tLambda _ _ _ _ _ tail => eliminator_body_model_view tail
  | tLetIn _ _ value _ tail _ =>
      let '(lets, branches) := eliminator_body_model_view tail in
      (model_sort_view value :: lets, branches)
  | tCase _ _ _ branches => ([], map (fun branch => model_sort_view branch.(bbody)) branches)
  | _ => ([], [])
  end.

(** Compare projected terms. Only product bounds use the universe comparison.
    Explicit sorts and universe instances still belong to the syntactic layout. *)
Fixpoint compare_model_views (equal_bound : sort -> sort -> bool) (lhs rhs : term) : bool :=
  let compare := compare_model_views equal_bound in
  match lhs, rhs with
  | tProd _ _ s A B, tProd _ _ s' A' B' =>
      equal_bound s s' && compare A A' && compare B B'
  | tLambda _ _ s A _ b, tLambda _ _ s' A' _ b' =>
      eqb s s' && compare A A' && compare b b'
  | tLetIn _ _ v _ b _, tLetIn _ _ v' _ b' _ =>
      compare v v' && compare b b'
  | tApp _ _ s _ _ f a, tApp _ _ s' _ _ f' a' =>
      eqb s s' && compare f f' && compare a a'
  | tInd ind u args, tInd ind' u' args' =>
      eqb ind ind' && eqb u u' && forallb2 compare args args'
  | tConstruct ind k u args, tConstruct ind' k' u' args' =>
      eqb ind ind' && eqb k k' && eqb u u' && forallb2 compare args args'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' && eqb p.(puinst) p'.(puinst) && eqb p.(psort) p'.(psort) &&
      forallb2 compare p.(pparams) p'.(pparams) && compare c c' &&
      forallb2 (fun b b' => Nat.eqb #|b.(bcontext)| #|b'.(bcontext)| &&
        compare b.(bbody) b'.(bbody)) brs brs'
  | tProj p _ _ s c, tProj p' _ _ s' c' =>
      eqb p p' && eqb s s' && compare c c'
  | tFix defs i, tFix defs' i' =>
      Nat.eqb i i' &&
      forallb2 (fun d d' => compare d.(dtype) d'.(dtype) &&
        compare d.(dbody) d'.(dbody)) defs defs'
  | _, _ => eqb_term lhs rhs
  end.

(** Compare the copied terms and sort information that the set model
    uses when rebuilding a constructor step. *)
Definition check_component_model_view (equal_bound : sort -> sort -> bool)
    (def canonical : BasicAst.def sort term) : bool :=
  let '(lets, branches) := eliminator_body_model_view def.(dbody) in
  let '(canonical_lets, canonical_branches) := eliminator_body_model_view canonical.(dbody) in
  compare_model_views equal_bound (eliminator_type_model_view def.(dtype))
    (eliminator_type_model_view canonical.(dtype)) &&
  forallb2 (compare_model_views equal_bound) lets canonical_lets &&
  forallb2 (compare_model_views equal_bound) branches canonical_branches.

Definition equal_model_bound (Σ : global_env_ext) : sort -> sort -> bool :=
  let prepared := prepare_universes (global_ext_constraints Σ) in
  fun s s' =>
    if eqb s s' then true
    else if eq_sort__dec (prepared_universe_eq_dec prepared) s s' then true else false.

Lemma equal_model_bound_spec Σ s s' :
  equal_model_bound Σ s s' = true <-> eq_sort (global_ext_constraints Σ) s s'.
Proof.
  unfold equal_model_bound.
  destruct (eqb_spec s s') as [->|].
  - split; [intros _; reflexivity|reflexivity].
  - destruct (eq_sort__dec
      (prepared_universe_eq_dec (prepare_universes (global_ext_constraints Σ))) s s').
    + now split.
    + split; [discriminate|contradiction].
Qed.

(** Compare each component with the annotated generation of its block. *)
Definition check_model_layout (Σ : global_env_ext) (defs : mfixpoint) : bool :=
  match expected_model_eliminator Σ.1 defs with
  | Some canonical =>
    forallb2 (check_component_model_view (equal_model_bound Σ)) defs canonical
  | None => false
  end.

(** Recover the completed inductive declaration from the retained syntax. *)
Definition eliminator_header (Σ : global_env) (defs : mfixpoint) : option (mutual_inductive_body * kername * Instance.t * sort) :=
  match defs with
  | [] => None
  | def :: _ =>
    match structural_domain def.(rarg) def.(dtype) with
    | Some (tInd ind u _) =>
      let kn := ind.(inductive_mind) in
      match lookup_env Σ kn with
      | Some (InductiveDecl mib) =>
        let skeleton := guard_block_skeleton mib in
        let* idecl := nth_error skeleton.(ind_bodies) 0 in
        let* _ := idecl.(ind_kelim) in
        let uniform := (split_parameter_prefix
          (count_uniform_parameters kn skeleton) (List.rev skeleton.(ind_params))).1 in
        let* s := eliminator_sort #|uniform| def in
        Some (mib, kn, u, s)
      | _ => None
      end
    | _ => None
    end
  end.

(** Compare the syntax and the model annotations with the same reference. *)
Definition check_fix (Σ : global_env_ext) (_ : context) (defs : mfixpoint) : bool :=
  let shape := map skeleton_def defs in
  closedn 0 (tFix shape 0) &&
  match eliminator_header Σ.1 shape with
  | Some (mib, kn, u, s) =>
    match gen_elim_block mib kn u s with
    | Some canonical =>
      eqb_term (nl (tFix shape 0)) (nl (annotation_skeleton (tFix canonical 0))) &&
      forallb (check_result_sorts s) defs &&
      forallb2 (check_component_model_view (equal_model_bound Σ)) defs canonical
    | None => false
    end
  | None => false
  end.

(** This checker rejects CoFix and produces no typing obligations. *)
Definition elim_guard_checker : GuardChecker :=
  {| guard kind Σ Γ defs :=
       match kind with
       | Fix => check_fix Σ Γ defs = true
       | CoFix => False
       end;
     guard_obligations _ _ := [] |}.
