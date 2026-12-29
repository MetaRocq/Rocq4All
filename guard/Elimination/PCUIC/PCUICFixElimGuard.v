(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm PCUICRecursionSyntax.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICAstUtils PCUICSigmaCalculus
  PCUICAnnotationSkeleton PCUICNamelessDef PCUICReflect.
From MetaRocq.PCUIC.SyntacticPositivity
  Require Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters.
Import PCUICEnvironment OptionMonadNotation.
Import RecursionSyntax.
Import PCUICAnnotatedTerm.

(** Recognize closed fixpoints by regenerating the eliminator for the
    structural argument of the first definition. Compare the entire mutual
    block modulo binder names, preserving binder relevance and order. *)

(** * Recover the inductive block and motive sort *)

(** Locate the structural domain, counting assumptions and traversing lets
    and explicit lifts. The guard reads this header on annotation skeletons. *)
Fixpoint get_structural_domain (rarg : nat) (ty : term) {struct ty} : option term :=
  match ty with
  | tUp _ _ A | tUpA _ _ A => get_structural_domain rarg A
  | tProd _ _ _ A B =>
      match rarg with 0 => Some A | S i => get_structural_domain i B end
  | tLetIn _ _ _ _ B _ => get_structural_domain rarg B
  | _ => None
  end.

(** Read the target sort from the first motive's codomain. *)
Definition recover_eliminator_sort (nuniform : nat) (def : BasicAst.def sort term) : option sort :=
  let '(telescope, _, _) := decompose_prod_decls def.(dtype) def.(dsort) in
  let* motive := nth_error (List.rev telescope) nuniform in
  let '(_, result, _) := decompose_prod_decls motive.(decl_type) motive.(decl_sort) in
  match result with tSort s => Some s | _ => None end.

(** Recover the completed inductive declaration from the retained syntax. *)
Definition recover_eliminator_header (Σ : global_env) (defs : mfixpoint)
    : option (mutual_inductive_body * kername * Instance.t * sort) :=
  match defs with
  | [] => None
  | def :: _ =>
    match get_structural_domain def.(rarg) def.(dtype) with
    | Some (tInd ind u _) =>
      let kn := ind.(inductive_mind) in
      match lookup_env Σ kn with
      | Some (InductiveDecl mib) =>
        let skeleton := guard_block_skeleton mib in
        let* idecl := nth_error skeleton.(ind_bodies) 0 in
        let* _ := idecl.(ind_kelim) in
        let uniform := (split_parameter_prefix
          (count_uniform_parameters kn skeleton) (List.rev skeleton.(ind_params))).1 in
        let* s := recover_eliminator_sort #|uniform| def in
        Some (mib, kn, u, s)
      | _ => None
      end
    | _ => None
    end
  end.

(** * Check the result sorts *)

(** Read the result sort stored on the terminal match, traversing explicit
    lifts as the interpretation does. Inner match annotations remain visible. *)
Fixpoint match_result_sort (body : term) : option sort :=
  match body with
  | tUp _ _ tail | tUpA _ _ tail => match_result_sort tail
  | tLambda _ _ _ _ _ body | tLetIn _ _ _ _ body _ =>
      match_result_sort body
  | tCase _ predicate _ _ => Some predicate.(psort)
  | _ => None
  end.

(** The model uses the motive's propositional status when interpreting
    both the declared result type and the match. *)
Fixpoint eliminator_result_sort (ty : term) (s : sort) : option sort :=
  match ty with
  | tUp source _ A => eliminator_result_sort A source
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

(** * Compare annotations used by the set model *)

(** Keep the distinctions that the model reads from sorts and discard the
    typing caches. The model reads whether a product is propositional. *)
Fixpoint model_sort_view (t : term) : term :=
  let name := mkBindAnn nAnon Relevant in
  let dummy := tSort sProp in
  let sort_flag s := if Sort.is_propositional s then sProp else Sort.type0 in
  match t with
  | tUp _ _ A => model_sort_view A
  | tUpA _ _ f => model_sort_view f
  | tProd _ _ sb A B =>
      tProd name sProp (sort_flag sb)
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
           pparams := map model_sort_view p.(pparams); pindices := map model_sort_view p.(pindices);
           pcontext := []; preturn := dummy |}
        (model_sort_view value)
        (map_branches model_sort_view (map (fun _ => vass name Sort.type0 dummy)) branches)
  | tProj p _ _ s value => tProj p Instance.empty [] (sort_flag s) (model_sort_view value)
  | tFix defs i =>
      tFix (map (fun d => {| dname := name; dsort := sProp;
        dtype := model_sort_view d.(dtype); dbody := model_sort_view d.(dbody); rarg := 0 |}) defs) i
  | tStr n info e => tStr n info (model_sort_view e)
  | tRel _ | tSort _ | tConst _ _ | tNat _ _ => t
  | _ => tCoFix [] 0
  end.

(** Opening the body reads entry let values and then interprets the
    selected branch. Traverse lifts transparently, preserving the model views
    of values and branches underneath them. The shape check still checks the
    complete erased computational syntax against the generated reference. *)
Fixpoint eliminator_body_model_view (body : term) : list term * list term :=
  match body with
  | tUp _ _ tail | tUpA _ _ tail => eliminator_body_model_view tail
  | tLambda _ _ _ _ _ tail => eliminator_body_model_view tail
  | tLetIn _ _ value _ tail _ =>
      let '(lets, branches) := eliminator_body_model_view tail in
      (model_sort_view value :: lets, branches)
  | tCase _ _ _ branches => ([], map (fun branch => model_sort_view branch.(bbody)) branches)
  | _ => ([], [])
  end.

(** The model opens the leading binders of the body against the products
    and lets of the declared type. Record, in order, what it reads at each
    binder: the domain and the codomain sort flag of a lambda, the value of
    a let. Lifts are transparent, as in [eliminator_body_model_view]. *)
Fixpoint eliminator_prefix_model_view (body : term) : list term :=
  let name := mkBindAnn nAnon Relevant in
  let dummy := tSort sProp in
  let sort_flag s := if Sort.is_propositional s then sProp else Sort.type0 in
  match body with
  | tUp _ _ tail | tUpA _ _ tail => eliminator_prefix_model_view tail
  | tLambda _ _ sb A _ tail =>
      tLambda name sProp (sort_flag sb) (model_sort_view A) dummy dummy ::
      eliminator_prefix_model_view tail
  | tLetIn _ _ value _ tail _ =>
      tLetIn name sProp (model_sort_view value) dummy dummy dummy ::
      eliminator_prefix_model_view tail
  | _ => []
  end.

(** Compare the copied terms and sort information that the set model
    uses when rebuilding a constructor step. The binder prefix of the body
    is compared with the generated one, whose lambda domains are the
    domains of the declared products. *)
Definition check_component_model_view
    (def canonical : BasicAst.def sort term) : bool :=
  let '(lets, branches) := eliminator_body_model_view def.(dbody) in
  let '(canonical_lets, canonical_branches) := eliminator_body_model_view canonical.(dbody) in
  eqb_term (model_sort_view def.(dtype))
    (model_sort_view canonical.(dtype)) &&
  forallb2 eqb_term lets canonical_lets &&
  forallb2 eqb_term branches canonical_branches &&
  forallb2 eqb_term (eliminator_prefix_model_view def.(dbody))
    (eliminator_prefix_model_view canonical.(dbody)).

(** * Check the mutual block *)

(** Recover the header from the skeleton, then generate from the original
    declaration. Erasure before generation can expose products under lifts
    and change the generated telescope. Share the reference across checks. *)
Definition check_fix (Σ : global_env_ext) (_ : context) (defs : mfixpoint) : bool :=
  let shape := map skeleton_def defs in
  closedn 0 (tFix shape 0) &&
  match recover_eliminator_header Σ.1 shape with
  | Some (mib, kn, u, s) =>
    match gen_elim_block mib kn u s with
    | Some canonical =>
      eqb_term (nl (tFix shape 0)) (nl (annotation_skeleton (tFix canonical 0))) &&
      forallb (check_result_sorts s) defs &&
      forallb2 check_component_model_view defs canonical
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
     guard_obligations _ _ := [];
     guard_depth _ _ := 0 |}.
