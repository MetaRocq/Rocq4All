(* Distributed under the terms of the MIT license. *)
(** Recursor-shaped Fix guard for mutual blocks.
    This executable module depends only on PCUIC syntax, not on typing. *)
From Stdlib Require Import ssreflect ssrbool ssrfun.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICOnFreeVars
  PCUICAnnotationSkeleton PCUICNamelessDef PCUICReflect PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax PCUICAnnotatedTerm.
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

(** Classify the field by the same product decomposition and inductive head
    test used to generate the eliminator's induction hypothesis. *)
Definition recursive_field_view (kn : kername) (ty : term) (s : sort)
    : option (context * inductive * list term) :=
  let '(locals, head, _) := decompose_prod_decls ty s in
  match head with
  | tInd ind _ args =>
      if kn == ind.(inductive_mind) then Some (locals, ind, args) else None
  | _ => None
  end.

(** Classify constructor fields using the same view as IH generation.
    Local definitions introduce no constructor argument. *)
Definition recursive_field_selection (ind : inductive) (ctx : context) : list bool :=
  map (fun d => negb (isSome d.(decl_body)) &&
    isSome (recursive_field_view ind.(inductive_mind) d.(decl_type) d.(decl_sort))) ctx.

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

(** Check that the recursive call is applied through its structural argument. *)
Definition check_recursive_call (Δ : subterm_context) (nfixed rarg : nat)
    (spine : list term) : bool :=
  match nth_error spine rarg with
  | Some argument =>
      check_fixed_prefix #|Δ| nfixed spine &&
      is_spec_strictly_smaller (direct_subterm_spec Δ argument)
  | None => false
  end.

Section AnnotatedBody.
Context (nfix : nat) (defs : mfixpoint) (nfixed : nat).

Fixpoint check_annotated_body (Δ : subterm_context) (t : term)
    (spine : list term) {struct t} : bool :=
  let check t := check_annotated_body Δ t [] in
  match t with
  | tRel index =>
      match is_fix_struct nfix defs Δ index with
      | Some rarg => check_recursive_call Δ nfixed rarg spine
      | None => true
      end
  | tApp na sA sB A B f arg =>
      check A &&
      check_annotated_body (Δ ,, (vass na sA A, NotSubterm)) B [] &&
      check arg && check_annotated_body Δ f (arg :: spine)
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
      forallb check p.(pparams) && forallb check p.(pindices) &&
      check_annotated_body (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] &&
      forallb id (mapi (check_branch (fun tags body => check_annotated_body tags body [])
        Σ Δ ci StrictSubterm) brs)
  | _ => false
  end.

(** Handle lift nodes on raw syntax for the syntactic guard laws.
    The stored arity of [tUpA] is checked in the current context. *)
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

(** The initial match must immediately follow the structural binder. *)
Definition check_elim_case (Σ : global_env) (nfix : nat) (mfix : mfixpoint) (nfixed : nat) (Δ : subterm_context) (body : term) : bool :=
  match body with
  | tCase ci p (tRel n) brs =>
      (0 <? #|Δ|) && (n == 0) &&
      (* Check the parameters *)
      forallb (fun t => check_annotated_body nfix mfix nfixed Δ t []) p.(pparams) &&
      (* Check the stored indices *)
      forallb (fun t => check_annotated_body nfix mfix nfixed Δ t []) p.(pindices) &&
      (* Check the return predicate *)
      check_annotated_body nfix mfix nfixed (tag_context NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] &&
      (* Check the branches *)
      forallb id (mapi (check_branch (fun Δ t => check_annotated_body nfix mfix nfixed Δ t []) Σ Δ ci StrictSubterm) brs)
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

Definition check_annotated_block (Σ : global_env) (defs : mfixpoint) : bool :=
  let signatures := map (map_def annotation_skeleton id) defs in
  match recover_fixpoint_block Σ signatures with
  | Some (kn, mib, u, prefix) =>
      forallb2 (fun '(i, d) component =>
        check_fixpoint_prefix mib component kn u prefix i (map_def annotation_skeleton id d) &&
        check_uniform_arguments #|prefix.(prefix_uniform)| prefix.(prefix_nfixed) d &&
        check_annotated_definition #|defs| defs prefix.(prefix_nfixed)
          Σ (mkInd kn i) [] (S d.(rarg)) d.(dbody))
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
