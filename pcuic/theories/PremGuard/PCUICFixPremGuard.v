(* Distributed under the terms of the MIT license. *)
(** Recursor-shaped Fix guard for mutual blocks.
    This executable module depends only on PCUIC syntax, not on typing. *)
From Stdlib Require Import ssreflect ssrbool ssrfun.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICOnFreeVars
  PCUICAnnotationSkeleton PCUICNamelessDef PCUICReflect PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
Import RecursionSyntax.
Import PCUICEnvironment.
From MetaRocq.PCUIC.SyntacticPositivity
  Require PCUICSyntacticPositivityUniformParameters.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityEliminators.
Module UniformParameters := PCUICSyntacticPositivityUniformParameters.
Set Primitive Projections.
Set Mangle Names.

(** * Constructor fields and tagged contexts *)

Inductive subterm_spec := NotSubterm | StrictSubterm | LargeSubterm.

Definition eq_subterm_spec x y :=
  match x, y with
  | NotSubterm, NotSubterm | StrictSubterm, StrictSubterm | LargeSubterm, LargeSubterm => true
  | _, _ => false
  end.

Definition is_spec_strictly_smaller spec := eq_subterm_spec spec StrictSubterm.


(* -------------------------------------------------------------------------- *)
(** * 2. Recursive Arguments *)

(** Classify constructor fields using the same view as IH generation.
    Local definitions introduce no constructor argument. *)
Definition recursive_field_selection (ind : inductive) (ctx : context) : list bool :=
  map (fun d => negb (isSome d.(decl_body)) &&
    isSome (PCUICSyntacticPositivityEliminators.recursive_field_view ind.(inductive_mind) d.(decl_type) d.(decl_sort))) ctx.

Definition subterm_context := list (context_decl * subterm_spec).

Definition tag_var_only (spec : subterm_spec) (d : context_decl) : context_decl * subterm_spec :=
  (d, match d.(decl_body) with Some _ => NotSubterm | None => spec end).

Definition tag_context (spec : subterm_spec) (ctx : context) : subterm_context :=
  map (tag_var_only spec) ctx.

Fixpoint tag_selected_context (selection : list bool) (spec : subterm_spec) (ctx : context) : subterm_context :=
  match ctx with
  | [] => []
  | d :: ctx =>
        (d, if hd false selection then spec else NotSubterm)
      :: tag_selected_context (tl selection) spec ctx
  end.

(** Branch fields are read from the declaration, never from cached branch
    types. Missing metadata and mismatched binder counts supply no smallness. *)
Definition recursive_branch_selection_block (mib : mutual_inductive_body)
    (ci : case_info) (k : nat) : list bool :=
  if ci.(ci_npar) == mib.(ind_npars) then
    match nth_error mib.(ind_bodies) ci.(ci_ind).(inductive_ind) with
    | Some oib =>
      match nth_error oib.(ind_ctors) k with
      | Some cb => recursive_field_selection ci.(ci_ind) cb.(cstr_args)
      | None => []
      end
    | None => []
    end
  else [].

Definition recursive_branch_selection (Σ : global_env) (ci : case_info) (k : nat) : list bool :=
  match lookup_env Σ ci.(ci_ind).(inductive_mind) with
  | Some (InductiveDecl mib) => recursive_branch_selection_block mib ci k
  | _ => []
  end.

Definition tag_branch_context (Σ : global_env) (ci : case_info) (k : nat)
    (spec : subterm_spec) (ctx : context) : subterm_context :=
  let selection := recursive_branch_selection Σ ci k in
  tag_selected_context (if #|selection| == #|ctx| then selection else []) spec ctx.

Definition check_branch {A} (guard_fn : subterm_context -> term -> A)
    (Σ : global_env) (Γ : subterm_context) (ci : case_info)
    (scrutinee_spec : subterm_spec) (k : nat) (br : branch term) :=
  guard_fn (tag_branch_context Σ ci k scrutinee_spec br.(bcontext) ++ Γ) br.(bbody).


(** If [tRel i] refers to one of [mfix]'s recursive functions below
  the local context extension [Δ], return its structural-argument position.
  The relevant index window is [#|Δ|, #|Δ| + #|mfix|); definition order is
  reversed because the last function is the innermost binder. [nfix] is the
  cached length of [mfix]. Otherwise
  return [None]. *)
Definition is_fix_struct {A} (nfix : nat) (mfix : mfixpoint) (Δ : list A) (i : nat) : option nat :=
  if (#|Δ| <=? i) && (i <? #|Δ| + nfix) then
    match nth_error mfix (nfix - 1 - (i - #|Δ|)) with
    | None => None
    | Some fi => Some fi.(rarg)
    end
  else
    None.

(** Peel lambdas through the structural argument. Earlier arguments receive
  [NotSubterm], and the structural one receives [LargeSubterm]. Return [None]
  if too few lambdas are present or a parameter type refers to the recursive
  block. [depth] counts peeled binders above that block; [nfix] is its size.
  The context is accumulated in de Bruijn order. *)
Fixpoint decompose_fix_body (nfix depth rarg : nat) (Δ : subterm_context) (t : term)
    {struct rarg} : option (subterm_context * term) :=
  match t with
  | tLambda na sA _ ty _ body =>
      if on_free_vars (fun i => (i <? depth) || (depth + nfix <=? i)) (annotation_skeleton ty) then
        match rarg with
        | 0 => Some (Δ ,, (vass na sA ty, LargeSubterm), body)
        | S n => decompose_fix_body nfix (S depth) n
            (Δ ,, (vass na sA ty, NotSubterm)) body
        end
      else None
  | _ => None
  end.

(** Find a tagged variable through applications. *)
Fixpoint direct_subterm_spec (Δ : subterm_context) (t : term) : subterm_spec :=
  match t with
  | tRel n =>
    match nth_error Δ n with
    | Some (_, spec) => spec
    | None => NotSubterm
    end
  | tApp _ _ _ _ _ f _ => direct_subterm_spec Δ f
  | _ => NotSubterm
  end.

Import OptionMonadNotation.

Fixpoint view_appplied_tInd (t : term) : option (inductive * Instance.t * list term) :=
  match t with
  | tInd ind u args => Some (ind, u, args)
  | tApp _ _ _ _ _ head arg =>
      let* (ind, u, args) := view_appplied_tInd head in
      Some (ind, u, args ++ [arg])
  | _ => None
  end.

(** A fixed argument is the corresponding outermost binder, shifted by
    every binder introduced before reaching the call. *)
Definition check_fixed_prefix (depth nfixed : nat) (spine : list term) : bool :=
  forallb (fun j =>
    match nth_error spine j with
    | Some (tRel n) => n == depth - S j
    | _ => false
    end) (seq 0 nfixed).

(** Ignore binder names and the caches erased by the annotation skeleton. *)
Definition prefix_term (t : term) : term :=
  nl (annotation_skeleton t).

Record fixpoint_prefix := {
  prefix_nfixed : nat;
  prefix_fixed : context;
  prefix_uniform : list term;
}.

Definition structural_type_view (rarg : nat) (dtype : term) :
    option (context * inductive * Instance.t * list term) :=
  let* (tele, ty) := strip_prods rarg dtype in
  match ty with
  | tProd _ _ _ domain _ =>
    let* (ind, u, args) := view_appplied_tInd domain in
    Some (tele, ind, u, args)
  | _ => None
  end.

Definition structural_view (def : def sort term) :=
  structural_type_view def.(rarg) (nl def.(dtype)).

Definition read_prefix_data (npars nuniform nindices rarg : nat)
    (tele : context) (args : list term) : option fixpoint_prefix :=
  let nvarying := npars - nuniform + nindices in
  let uniform := firstn nuniform args in
  let lowered := map (rename (fun i => i - nvarying)) uniform in
  if (nvarying <=? rarg) && (#|args| == npars + nindices) &&
    (skipn nuniform args == map tRel (List.rev (seq 0 nvarying))) &&
    (map (lift0 nvarying) lowered == uniform)
  then Some
    {| prefix_nfixed := rarg - nvarying;
       prefix_fixed := map (map_decl_anon prefix_term) (skipn nvarying tele);
       prefix_uniform := map prefix_term lowered |}
  else None.

Definition read_prefix (mib : mutual_inductive_body) (component : one_inductive_body)
    (kn : kername) (def : def sort term) : option (inductive * Instance.t * fixpoint_prefix) :=
  let* (tele, ind, u, args) := structural_view def in
  let n := UniformParameters.count_uniform_parameters kn (guard_block_skeleton mib) in
  let* prefix := read_prefix_data mib.(ind_npars) n
    (context_assumptions component.(ind_indices)) def.(rarg) tele args in
  Some (ind, u, prefix).

Definition recover_fixpoint_block (Σ : global_env) (defs : mfixpoint)
    : option (kername * mutual_inductive_body * Instance.t * fixpoint_prefix) :=
  match defs with
  | [] => None
  | def :: _ =>
    let* (_, ind, _, _) := structural_view def in
    let kn := ind.(inductive_mind) in
    match lookup_env Σ kn with
    | Some (InductiveDecl mib) =>
      let* component := nth_error mib.(ind_bodies) 0 in
      let* _ := component.(ind_kelim) in
      let* (_, u, prefix) := read_prefix mib component kn def in
      Some (kn, mib, u, prefix)
    | _ => None
    end
  end.

Definition check_fixpoint_prefix mib component kn u (prefix : fixpoint_prefix) i def :=
  match read_prefix mib component kn def with
  | Some (ind, u', prefix') =>
    (ind == mkInd kn i) && (u' == u) &&
    (prefix'.(prefix_nfixed) == prefix.(prefix_nfixed)) &&
    (prefix'.(prefix_fixed) == prefix.(prefix_fixed)) &&
    (prefix'.(prefix_uniform) == prefix.(prefix_uniform))
  | None => false
  end.

Section GuardDefinitions.
  Context (nfix : nat) (mfix : mfixpoint) (nfixed : nat).

  Fixpoint guard_fix_body_spine (Δ : subterm_context) (t : term)
      (spine : list term) {struct t} : bool :=
    match t with
    | tApp _ _ _ _ _ f a =>
        guard_fix_body_spine Δ a [] &&
        guard_fix_body_spine Δ f (a :: spine)

    | tRel n =>
        match is_fix_struct nfix mfix Δ n with
        | Some rarg =>
          check_fixed_prefix #|Δ| nfixed spine &&
          match nth_error spine rarg with
          | None => false
          | Some arg => is_spec_strictly_smaller (direct_subterm_spec Δ arg)
          end
        | None => true
        end

    | tLambda na sA _ ty _ body =>
        guard_fix_body_spine Δ ty [] &&
        guard_fix_body_spine (Δ ,, (vass na sA ty, NotSubterm)) body []

    | tLetIn na sA def ty body _ =>
        guard_fix_body_spine Δ def [] &&
        guard_fix_body_spine Δ ty [] &&
        guard_fix_body_spine (Δ ,, (vdef na sA def ty, NotSubterm)) body []

    | tProd na sA _ ty body =>
        let type_result := guard_fix_body_spine Δ ty [] in
        let body_result := guard_fix_body_spine (Δ ,, (vass na sA ty, NotSubterm)) body [] in
        type_result && body_result

    | tFix mfix' _ | tCoFix mfix' _ =>
        let Δfix := tag_context NotSubterm (fix_context mfix') ++ Δ in
        forallb (fun fi => guard_fix_body_spine Δ fi.(dtype) [] && guard_fix_body_spine Δfix fi.(dbody) []) mfix'

    | tProj _ _ _ _ c => guard_fix_body_spine Δ c []

    | tCase ci p scrutinee brs =>
        let parameters_result := forallb (fun t => guard_fix_body_spine Δ t []) p.(pparams) in
        let indices_result := forallb (fun t => guard_fix_body_spine Δ t []) p.(pindices) in
        let return_type_result := guard_fix_body_spine (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] in
        let scrutinee_result := guard_fix_body_spine Δ scrutinee [] in
        let branches_result := forallb (fun br => guard_fix_body_spine
            (tag_context NotSubterm br.(bcontext) ++ Δ) br.(bbody) []) brs in
        parameters_result && indices_result && scrutinee_result && return_type_result && branches_result

    | tPrim p => test_prim (fun t => guard_fix_body_spine Δ t []) p

    | tInd _ _ args | tConstruct _ _ _ args => forallb (fun t => guard_fix_body_spine Δ t []) args

    | tStr _ _ value | tUp _ _ value | tUpA _ _ value =>
        guard_fix_body_spine Δ value []
    | tVar _ | tEvar _ _ | tSort _ | tConst _ _ | tNat _ _ => true
    end.

End GuardDefinitions.

(** The initial match must immediately follow the structural binder. *)
Definition check_elim_case (Σ : global_env) (nfix : nat) (mfix : mfixpoint) (nfixed : nat) (Δ : subterm_context) (body : term) : bool :=
  match body with
  | tCase ci p (tRel n) brs =>
      (0 <? #|Δ|) && (n == 0) &&
      (* Check the parameters *)
      forallb (fun t => guard_fix_body_spine nfix mfix nfixed Δ t []) p.(pparams) &&
      (* Check the stored indices *)
      forallb (fun t => guard_fix_body_spine nfix mfix nfixed Δ t []) p.(pindices) &&
      (* Check the return predicate *)
      guard_fix_body_spine nfix mfix nfixed (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] &&
      (* Check the branches *)
      forallb id (mapi (check_branch (fun Δ t => guard_fix_body_spine nfix mfix nfixed Δ t []) Σ Δ ci StrictSubterm) brs)
  | _ => false
  end.

Definition check_one_fix_with_prefix (Σ : global_env) (nfix : nat)
    (mfix : mfixpoint) (nfixed : nat) (expected_ind : inductive)
    (rarg : nat) (body : term) : bool :=
  match decompose_fix_body nfix 0 rarg [] body with
  | Some (Δ, tCase ci p scrutinee branches as core) =>
      (ci.(ci_ind) == expected_ind) &&
      check_elim_case Σ nfix mfix nfixed Δ core
  | _ => false
  end.

(** Check the declared prefix and the direct-match body shape. *)
Definition check_fixpoint_definition (Σ : global_env) (nfix : nat)
    (defs : mfixpoint) kn mib u prefix i def component : bool :=
  check_fixpoint_prefix mib component kn u prefix i def &&
  check_one_fix_with_prefix Σ nfix defs prefix.(prefix_nfixed) (mkInd kn i) def.(rarg) def.(dbody).

(** Pair functions with all inductive components, exactly in declaration order. *)
Definition check_fix_shape (Σ : global_env) (mfix : mfixpoint) : bool :=
  let defs := map skeleton_def mfix in
  match recover_fixpoint_block Σ defs with
  | Some (kn, mib, u, prefix) =>
    forallb2 (fun '(i, def) component =>
      check_fixpoint_definition Σ #|defs| defs kn mib u prefix i def component)
      (mapi (fun i def => (i, def)) defs) mib.(ind_bodies)
  | None => false
  end.

(** Read the exposed entry match for the legacy encoding checks. *)
Definition initial_match_sort (n : nat) (body : term) : option sort :=
  match strip_lambdas n body with
  | Some (tCase _ p (tRel 0) _) => Some p.(psort)
  | _ => None
  end.

Definition check_initial_match_sort (propositional : bool) (def : def sort term) : bool :=
  match initial_match_sort (S def.(rarg)) def.(dbody) with
  | Some s => Bool.eqb propositional (Sort.is_propositional s)
  | None => false
  end.
(** Inspect only the sort annotations of applications to the recursive
    block. Use the same recursive binder window as the shape check. A
    surrounding application supplies a codomain annotation for its head,
    and the check at a recursive head reads the spine through the structural
    argument. Other applications can have any result sort. *)
Fixpoint check_recursive_app_sorts_spine
    (rargs : list nat) (result_is_prop : bool)
    (depth : nat) (t : term) (spine : list bool) {struct t} : bool :=
  let check := fun depth t => check_recursive_app_sorts_spine rargs result_is_prop depth t [] in
  match t with
  | tRel n =>
      if (depth <=? n) && (n <? depth + #|rargs|) then
        match nth_error rargs (#|rargs| - 1 - (n - depth)) with
        | None => false
        | Some rarg => forallb (Bool.eqb result_is_prop) (firstn (S rarg) spine)
        end
      else true
  | tApp _ _ sB _ _ f a =>
      check depth a &&
      check_recursive_app_sorts_spine rargs result_is_prop depth f
        (Sort.is_propositional sB :: spine)
  | tUp _ _ A | tUpA _ _ A =>
      check_recursive_app_sorts_spine rargs result_is_prop depth A spine
  | tLambda _ _ _ A _ b | tProd _ _ _ A b => check depth A && check (S depth) b
  | tLetIn _ _ v A b _ => check depth v && check depth A && check (S depth) b
  | tInd _ _ args | tConstruct _ _ _ args => forallb (check depth) args
  | tCase _ p c brs =>
      forallb (check depth) p.(pparams) &&
      forallb (check depth) p.(pindices) &&
      check (depth + #|p.(pcontext)|) p.(preturn) &&
      check depth c &&
      forallb (fun b => check (depth + #|b.(bcontext)|) b.(bbody)) brs
  | tProj _ _ _ _ c => check depth c
  | tFix ds _ | tCoFix ds _ =>
      forallb (fun d => check depth d.(dtype) &&
        check (depth + #|ds|) d.(dbody)) ds
  | tPrim p => test_prim (check depth) p
  | tStr _ _ e => check depth e
  | tEvar _ _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
  end.

Definition check_recursive_app_sorts (defs : mfixpoint) is_prop t :=
  check_recursive_app_sorts_spine (map rarg defs) is_prop 0 t [].

(** A recursive binder retains the structural argument position of its
    definition. The last definition is the innermost binder. *)
Definition recursive_argument_position (rargs : list nat) (depth index : nat) : option nat :=
  if (depth <=? index) && (index <? depth + #|rargs|) then
    nth_error rargs (#|rargs| - 1 - (index - depth))
  else None.

(** Read a local variable through ordinary applications only. The shape
    check independently requires the variable to be a recursive field. *)
Fixpoint raw_field_head (depth : nat) (t : term) : option nat :=
  match t with
  | tRel index => if index <? depth then Some index else None
  | tApp _ _ _ _ _ f _ => raw_field_head depth f
  | _ => None
  end.

(** A recursive call must reach its structural argument through ordinary
    applications. Reset the spine at a universe lift so that a lift around
    an already sufficiently applied call remains admissible. Each spine entry
    records the local head of its argument, when exposed by applications.

    Working restriction for the eliminator encoding: fixed arguments must
    be literal variables. The annotation check requires an exposed local
    head at those positions, and the skeleton check requires the whole
    argument to erase to the corresponding variable. Together they rule
    out both applications and lift wrappers on fixed arguments. *)
Fixpoint check_recursive_app_syntax_spine_with_fixed
    (rargs : list nat) (nfixed depth : nat) (t : term)
    (spine : list (option nat)) {struct t} : bool :=
  let check depth t := check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t [] in
  match t with
  | tRel index =>
      match recursive_argument_position rargs depth index with
      | Some rarg =>
          forallb (fun position =>
            match nth_error spine position with
            | Some (Some _) => true
            | _ => false
            end) (seq 0 nfixed) &&
          match nth_error spine rarg with
          | Some (Some _) => true
          | _ => false
          end
      | None => true
      end
  | tApp _ _ _ _ _ f a =>
      check depth a &&
      check_recursive_app_syntax_spine_with_fixed rargs nfixed depth f (raw_field_head depth a :: spine)
  | tUp _ _ A | tUpA _ _ A => check depth A
  | tLambda _ _ _ A _ b | tProd _ _ _ A b => check depth A && check (S depth) b
  | tLetIn _ _ v A b _ => check depth v && check depth A && check (S depth) b
  | tInd _ _ args | tConstruct _ _ _ args => forallb (check depth) args
  | tCase _ p c brs =>
      forallb (check depth) p.(pparams) &&
      forallb (check depth) p.(pindices) &&
      check (depth + #|p.(pcontext)|) p.(preturn) &&
      check depth c &&
      forallb (fun b => check (depth + #|b.(bcontext)|) b.(bbody)) brs
  | tProj _ _ _ _ c => check depth c
  | tFix ds _ | tCoFix ds _ =>
      forallb (fun d => check depth d.(dtype) &&
        check (depth + #|ds|) d.(dbody)) ds
  | tPrim p => test_prim (check depth) p
  | tStr _ _ e => check depth e
  | tEvar _ _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
  end.

Definition check_recursive_app_syntax_spine rargs :=
  check_recursive_app_syntax_spine_with_fixed rargs 0.

Definition check_recursive_app_syntax_with_fixed nfixed (defs : mfixpoint) : bool :=
  forallb (fun d =>
    check_recursive_app_syntax_spine_with_fixed (map rarg defs) nfixed 0 d.(dbody) []) defs.

Definition check_recursive_app_syntax := check_recursive_app_syntax_with_fixed 0.

(** Read the propositionality of the result immediately after the structural
    argument, and check that all preceding codomain sorts have that class.
    Lifts on products do not change the stored codomain sorts. *)
Fixpoint fix_telescope_propositional (n : nat) (ty : term) {struct ty} : option bool :=
  match ty with
  | tUp _ _ A | tUpA _ _ A => fix_telescope_propositional n A
  | tProd _ _ codomain_sort _ codomain =>
      let is_prop := Sort.is_propositional codomain_sort in
      match n with
      | 0 => None
      | 1 => Some is_prop
      | S k =>
          match fix_telescope_propositional k codomain with
          | Some result => if Bool.eqb is_prop result then Some result else None
          | None => None
          end
      end
  | _ => None
  end.

(** Compare the result classes without imposing equality of universe levels.
    The body check receives the common class, for its use at recursive calls. *)
Definition check_block_sorts (check_body : bool -> def sort term -> bool)
    (defs : mfixpoint) : bool :=
  match defs with
  | [] => false
  | d :: _ =>
      match fix_telescope_propositional (S d.(rarg)) d.(dtype) with
      | None => false
      | Some is_prop =>
          forallb (fun d =>
            match fix_telescope_propositional (S d.(rarg)) d.(dtype) with
            | None => false
            | Some d_is_prop => Bool.eqb is_prop d_is_prop && check_body is_prop d
            end) defs
      end
  end.


(** The shared result class is needed for recursive applications and
    entry matches. The encoder can impose additional universe constraints
    when choosing a target sort for its eliminator. *)
Definition check_common_result_class (defs : mfixpoint) : bool :=
  check_block_sorts (fun _ _ => true) defs.

(** The common sort is read at the structural product of each definition.
    A root raise leaves this annotation unchanged. *)
Fixpoint fix_result_sort (n : nat) (ty : term) : option sort :=
  match ty with
  | tUp _ _ A => fix_result_sort n A
  | tProd _ _ codomain_sort _ codomain =>
      match n with
      | 0 => Some codomain_sort
      | S n => fix_result_sort n codomain
      end
  | _ => None
  end.

(** Exact equality is needed by the encoder that uses the first member's
    universe for every motive. *)
Definition check_common_result_sort (defs : mfixpoint) : bool :=
  match defs with
  | [] => false
  | d :: _ =>
      match fix_result_sort d.(rarg) d.(dtype) with
      | Some s => forallb (fun d => fix_result_sort d.(rarg) d.(dtype) == Some s) defs
      | None => false
      end
  end.

(** The body and type annotations are tested on the original PCUIC terms.
    The sort comparison is independent of the structural descent check. *)
Definition check_sort_classes (_ : global_env) (defs : mfixpoint) : bool :=
  check_block_sorts (fun is_prop d =>
    check_recursive_app_sorts defs is_prop d.(dbody) &&
    check_initial_match_sort is_prop d) defs.

(** Inspect recursive references in annotations for the encoding proofs
    and check scope in the initial telescope and uniform arguments. Within a copied
    annotation, inspect all ambient occurrences. Case contexts are
    declaration-local schemas. *)
Fixpoint annotation_free_vars (inside_annotation : bool) (p : nat -> bool) (t : term) : bool :=
  match t with
  | tRel i => if inside_annotation then p i else true
  | tEvar ev args => List.forallb (annotation_free_vars inside_annotation p) args
  | tUp _ _ A => annotation_free_vars inside_annotation p A
  | tUpA T _ f => annotation_free_vars true p T && annotation_free_vars inside_annotation p f
  | tProd _ _ _ T M => annotation_free_vars inside_annotation p T && annotation_free_vars inside_annotation (shiftnP 1 p) M
  | tLambda _ _ _ T C M =>
    [&& annotation_free_vars inside_annotation p T, annotation_free_vars true (shiftnP 1 p) C & annotation_free_vars inside_annotation (shiftnP 1 p) M]
  | tApp _ _ _ A B u v =>
    [&& annotation_free_vars true p A, annotation_free_vars true (shiftnP 1 p) B, annotation_free_vars inside_annotation p u
      & annotation_free_vars inside_annotation p v]
  | tLetIn na _ b t b' T =>
    [&& annotation_free_vars inside_annotation p b, annotation_free_vars inside_annotation p t, annotation_free_vars inside_annotation (shiftnP 1 p) b'
      & annotation_free_vars true (shiftnP 1 p) T]
  | tCase ind pred c brs =>
    [&& forallb (annotation_free_vars inside_annotation p) pred.(pparams) &&
        forallb (annotation_free_vars inside_annotation p) pred.(pindices),
      annotation_free_vars inside_annotation (shiftnP #|pred.(pcontext)| p) pred.(preturn),
      annotation_free_vars inside_annotation p c &
      forallb (fun br =>
        annotation_free_vars inside_annotation (shiftnP #|br.(bcontext)| p) br.(bbody)) brs]
  | tProj _ _ pars _ c =>
    forallb (annotation_free_vars true p) pars && annotation_free_vars inside_annotation p c
  | tInd _ _ args | tConstruct _ _ _ args => forallb (annotation_free_vars inside_annotation p) args
  | tFix mfix idx | tCoFix mfix idx =>
    List.forallb (test_def (annotation_free_vars inside_annotation p) (annotation_free_vars inside_annotation (shiftnP #|mfix| p))) mfix
  | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
  | tStr _ _ e => annotation_free_vars inside_annotation p e
  | tPrim pr => test_prim (annotation_free_vars inside_annotation p) pr
  end.

Definition fixpoint_annotations_free (defs : mfixpoint) : bool :=
  forallb (fun def => annotation_free_vars false (fun i => #|defs| <=? i) def.(dbody)) defs.

(** Read the structural application's arguments without erasing any of
    their annotations. The prefix shape is checked separately. *)
Definition structural_arguments (rarg : nat) (dtype : term) : option (list term) :=
  let* (_, ty) := strip_prods rarg dtype in
  match strip_up ty with
  | tProd _ _ _ domain _ =>
      let* (_, _, args) := view_appplied_tInd (strip_lifts domain) in
      Some args
  | _ => None
  end.

(** The uniform arguments are moved outside the non-uniform parameters and
    indices. They may refer to any fixed argument or ambient variable. *)
Definition check_uniform_arguments (nuniform nfixed : nat) (def : def sort term) : bool :=
  match structural_arguments def.(rarg) def.(dtype) with
  | Some args =>
      forallb (annotation_free_vars true (fun i => def.(rarg) - nfixed <=? i))
        (firstn nuniform args)
  | None => false
  end.

Definition check_uniform_scopes (Σ : global_env) (defs : mfixpoint) : bool :=
  match recover_fixpoint_block Σ (map skeleton_def defs) with
  | Some (_, _, _, prefix) =>
      forallb (check_uniform_arguments #|prefix.(prefix_uniform)| prefix.(prefix_nfixed)) defs &&
      check_recursive_app_syntax_with_fixed prefix.(prefix_nfixed) defs
  | None => false
  end.

Definition check_fix_annotations (Σ : global_env) (defs : mfixpoint) : bool :=
  (check_sort_classes Σ defs && fixpoint_annotations_free defs) &&
    check_uniform_scopes Σ defs.

(** A spine entry records the original argument and the sort of the
    application codomain. Both are inspected at the recursive head. *)
Definition check_recursive_call (Δ : subterm_context) (nfixed rarg : nat)
    (propositional : bool) (spine : list (term * sort)) : bool :=
  match nth_error spine rarg with
  | Some (argument, _) =>
      check_fixed_prefix #|Δ| nfixed (map fst spine) &&
      is_spec_strictly_smaller (direct_subterm_spec Δ argument) &&
      forallb (fun entry => Bool.eqb propositional (Sort.is_propositional entry.2))
        (firstn (S rarg) spine)
  | None => false
  end.

Section AnnotatedBody.
Context (nfix : nat) (defs : mfixpoint) (nfixed : nat) (propositional : bool).

Fixpoint check_annotated_body (Δ : subterm_context) (t : term)
    (spine : list (term * sort)) {struct t} : bool :=
  let check t := check_annotated_body Δ t [] in
  match t with
  | tRel index =>
      match is_fix_struct nfix defs Δ index with
      | Some rarg => check_recursive_call Δ nfixed rarg propositional spine
      | None => true
      end
  | tApp na sA sB A B f arg =>
      check A &&
      check_annotated_body (Δ ,, (vass na sA A, NotSubterm)) B [] &&
      check arg && check_annotated_body Δ f ((arg, sB) :: spine)
  | tLambda na sA _ A B body =>
      let extended := Δ ,, (vass na sA A, NotSubterm) in
      check A && check_annotated_body extended B [] && check_annotated_body extended body []
  | tLetIn na sA value A body B =>
      let extended := Δ ,, (vdef na sA value A, NotSubterm) in
      check value && check A && check_annotated_body extended B [] &&
      check_annotated_body extended body []
  | tProd na sA _ A B =>
      check A && check_annotated_body (Δ ,, (vass na sA A, NotSubterm)) B []
  | tUp _ _ t | tStr _ _ t => check t
  | tUpA A _ t => check A && check t
  | tProj _ _ pars _ c => forallb check pars && check c
  | tCase _ p c brs =>
      forallb check p.(pparams) && forallb check p.(pindices) && check c &&
      check_annotated_body (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] &&
      forallb (fun br =>
        check_annotated_body (tag_context NotSubterm br.(bcontext) ++ Δ) br.(bbody) []) brs
  | tFix nested _ | tCoFix nested _ =>
      let extended := tag_context NotSubterm (fix_context nested) ++ Δ in
      forallb (fun d => check d.(dtype) && check_annotated_body extended d.(dbody) []) nested
  | tInd _ _ args | tConstruct _ _ _ args => forallb check args
  | tPrim p => test_prim check p
  | tVar _ | tEvar _ _ | tSort _ | tConst _ _ | tNat _ _ => true
  end.

Definition check_entry_case (Σ : global_env) (expected : inductive)
    (Δ : subterm_context) (body : term) : bool :=
  let check t := check_annotated_body Δ t [] in
  match body with
  | tCase ci p (tRel 0) brs =>
      (ci.(ci_ind) == expected) &&
      Bool.eqb propositional (Sort.is_propositional p.(psort)) &&
      forallb check p.(pparams) && forallb check p.(pindices) &&
      check_annotated_body (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] &&
      forallb id (mapi (check_branch (fun tags body => check_annotated_body tags body [])
        Σ Δ ci StrictSubterm) brs)
  | _ => false
  end.

(** Body checking can introduce an arity lift around an initial lambda.
    Casts can also introduce lifts between lambdas or around the entry match.
    These wrappers do not introduce binders. The stored arity of [tUpA]
    is checked in the current context, like other body annotations. *)
Fixpoint check_annotated_definition (Σ : global_env) (expected : inductive)
    (Δ : subterm_context) (remaining : nat) (body : term) {struct body} : bool :=
  match body with
  | tUp _ _ body => check_annotated_definition Σ expected Δ remaining body
  | tUpA A _ body =>
      check_annotated_body Δ A [] &&
      check_annotated_definition Σ expected Δ remaining body
  | tLambda na sA _ A B body =>
      match remaining with
      | 0 => false
      | S preceding =>
          let extended := Δ ,, (vass na sA A, NotSubterm) in
          let tags := match preceding with 0 => LargeSubterm | S _ => NotSubterm end in
          annotation_free_vars true (fun i => (i <? #|Δ|) || (#|Δ| + nfix <=? i)) A &&
          check_annotated_body extended B [] &&
          check_annotated_definition Σ expected (Δ ,, (vass na sA A, tags)) preceding body
      end
  | tCase _ _ _ _ =>
      match remaining with
      | 0 => check_entry_case Σ expected Δ body
      | S _ => false
      end
  | _ => false
  end.

End AnnotatedBody.

(** An entry lift must cross every lambda before the structural match.
    An arity may retain products after that match when the result is a family.
    At zero remaining binders, there is no product prefix to check. *)
Fixpoint check_entry_lifts (remaining : nat) (body : term) {struct body} : bool :=
  match remaining with
  | 0 => true
  | S k =>
      match body with
      | tLambda _ _ _ _ _ inner => check_entry_lifts k inner
      | tUpA arity _ inner =>
          isSome (strip_prods remaining arity) && check_entry_lifts remaining inner
      | _ => false
      end
  end.

Definition check_annotated_block (Σ : global_env) (defs : mfixpoint) : bool :=
  let signatures := map (map_def annotation_skeleton id) defs in
  match recover_fixpoint_block Σ signatures with
  | Some (kn, mib, u, prefix) =>
      check_common_result_class defs &&
      forallb2 (fun '(i, d) component =>
        check_fixpoint_prefix mib component kn u prefix i (map_def annotation_skeleton id d) &&
        check_uniform_arguments #|prefix.(prefix_uniform)| prefix.(prefix_nfixed) d &&
        match fix_telescope_propositional (S d.(rarg)) d.(dtype) with
        | Some propositional =>
            check_entry_lifts (S d.(rarg)) d.(dbody) &&
            check_annotated_definition #|defs| defs prefix.(prefix_nfixed)
              propositional Σ (mkInd kn i) [] (S d.(rarg)) d.(dbody)
        | None => false
        end)
      (mapi (fun i d => (i,d)) defs) mib.(ind_bodies)
  | None => false
  end.

Definition check_fix (Σ : global_env_ext) (_ : context) (defs : mfixpoint) : bool :=
  check_annotated_block Σ.1 defs.

(** PremGuard rejects cofixpoints and creates no typing obligations. *)
Definition prem_guard_checker : GuardChecker :=
  {| guard kind Σ Γ defs :=
       match kind with
       | Fix => check_fix Σ Γ defs = true
       | CoFix => False
       end;
     guard_obligations _ _ := [] |}.
