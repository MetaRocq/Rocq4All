(* Distributed under the terms of the MIT license. *)
(** * TemplateRed.v — [red1t], one-step reduction in every position of an
      erased Template term (WP-C1 of the lazy port, LAZY_PORT_PLAN.md §2.4).

    [red1t Σ Γ t t'] is the erased image of [EngineSpec.red1a]: one rule per
    rule of [red1a], read on the Template syntax that [PCUICToTemplate.trans]
    produces ([mkApps]-normal, no casts, branch and predicate contexts as
    names only, the case indices in [pinvert]).  It is what the lazy engine
    computes (the IL's [cred] reflects into it, WP-D1) and what the origin
    lemma lifts back to [red1a] ([OriginSyntactic.origin_syntactic]).

    Side conditions are the syntactic ones of the [red1a] rule each rule
    images, read off the erased term and the erased declarations:
    - ι: the DECLARED relevance of the inductive is [Relevant] (a case on an
      [Irrelevant] inductive is the driver's head), no universe instance check
      (as [ra_iota]); the branch's let-bound fields come from the
      declaration's [cstr_args] (an erased branch context is names only), as
      in the driver's [template_fields_context]
      ([safechecker/theories/TemplateConversion.v:166]).
    - fix: the recursive argument's head is a constructor and the relevance
      of the recursive binder of the fixpoint's declared type is [Relevant]
      ([template_fix_relevance], [TemplateConversion.v:78]); [ra_fix] reads
      the same fact off the annotated application node ([isSortRel aa_sdom]).
    - binder contexts: those of [red1a]'s congruences, computed from the
      declarations ([case_predicate_context], [case_branch_context],
      [fix_context]).

    List positions are written [l1 ++ a :: l2] rather than with [OnOne2], so
    that [red1t] is a plain (non-nested) inductive with its generated
    induction principle; the two forms are equivalent.

    The helpers below are copies of the driver's ([TemplateConversion.v:
    52-170], prefix [template_] there, [tred_] here), because the [lazy]
    sub-project is built before [safechecker] and cannot import it.  One
    difference: [tred_branch_context] restores the block's inductive types
    at the declaration's ABSTRACT instance and instantiates afterwards (the
    driver restores at the instance of the match), so no consistency of the
    instance is needed for the restoration to be exact. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Local Open Scope type_scope.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** Declarations *)

Fixpoint tred_lookup (Σ : E.global_declarations) kn : option E.global_decl :=
  match Σ with
  | [] => None
  | (name, d) :: Σ => if eqb name kn then Some d else tred_lookup Σ kn
  end.

Definition tred_constant (Σ : E.global_declarations) kn : option E.constant_body :=
  match tred_lookup Σ kn with
  | Some (E.ConstantDecl cb) => Some cb
  | _ => None
  end.

Definition tred_inductive (Σ : E.global_declarations) (ind : inductive) :
    option (E.mutual_inductive_body * E.one_inductive_body) :=
  match tred_lookup Σ ind.(inductive_mind) with
  | Some (E.InductiveDecl md) =>
      option_map (fun id => (md, id)) (nth_error md.(E.ind_bodies) ind.(inductive_ind))
  | _ => None
  end.

(** ** Fixpoints *)

Definition tred_recursive_subst (is_cofix : bool) (ds : B.mfixpoint T.term) : list T.term :=
  let fix walk (n : nat) : list T.term := match n with 0 => [] | S k =>
    (if is_cofix then T.tCoFix ds k else T.tFix ds k) :: walk k end in walk (List.length ds).

Definition tred_unfold (is_cofix : bool) (ds : B.mfixpoint T.term) idx : option (nat * T.term) :=
  option_map (fun d => (d.(B.rarg), T.subst0 (tred_recursive_subst is_cofix ds) d.(B.dbody)))
    (nth_error ds idx).

(** The [k]-th product binder of a declared type, skipping local definitions. *)
Fixpoint tred_telescope_binder (k : nat) (t : T.term) : option aname :=
  match t with
  | T.tProd na _ B => match k with 0 => Some na | S k => tred_telescope_binder k B end
  | T.tLetIn _ _ _ t => tred_telescope_binder k t
  | _ => None
  end.

Definition tred_fix_relevance (ds : B.mfixpoint T.term) idx : option relevance :=
  let* d := nth_error ds idx in
  option_map binder_relevance (tred_telescope_binder d.(B.rarg) d.(B.dtype)).

Definition tred_fix_context (ds : B.mfixpoint T.term) : E.context :=
  List.rev (mapi (fun k d => E.vass d.(B.dname) (T.lift k 0 d.(B.dtype))) ds).

(** The head of an erased application spine is a constructor. *)
Definition tred_isConstruct_app (t : T.term) : bool :=
  match fst (AstUtils.decompose_app t) with
  | T.tConstruct _ _ _ => true
  | _ => false
  end.

(** ** Contexts *)

(** Materialize the values of a telescope's binders from its assumption
    arguments; let-bound binders contribute their substituted body. *)
Fixpoint tred_context_values_outer (ctx : E.context) (values args : list T.term) :
    option (list T.term * list T.term) :=
  match ctx with
  | [] => Some (values, args)
  | d :: ctx => match d.(B.decl_body) with
    | Some body => tred_context_values_outer ctx (T.subst0 values body :: values) args
    | None => match args with
      | [] => None
      | a :: args => tred_context_values_outer ctx (a :: values) args
      end
    end
  end.

Definition tred_context_values ctx args : option (list T.term) :=
  let* (values, rest) := tred_context_values_outer (List.rev ctx) [] args in
  match rest with [] => Some values | _ => None end.

Fixpoint tred_subst_context subs k (ctx : E.context) : E.context :=
  match ctx with
  | [] => []
  | d :: ctx => B.map_decl (T.subst subs (List.length ctx + k)) d :: tred_subst_context subs k ctx
  end.

Fixpoint tred_context_names names (ctx : E.context) : option E.context :=
  match names, ctx with
  | [], [] => Some []
  | name :: names, d :: ctx =>
    option_map (fun ctx => B.mkdecl name d.(B.decl_body) d.(B.decl_type) :: ctx)
      (tred_context_names names ctx)
  | _, _ => None
  end.

Fixpoint tred_context_arguments (ctx : E.context) k : list T.term :=
  match ctx with
  | [] => []
  | d :: ctx =>
    match d.(B.decl_body) with
    | None => tred_context_arguments ctx (S k) ++ [T.tRel k]
    | Some _ => tred_context_arguments ctx (S k)
    end
  end.

(** The inductive types of a mutual block, as the substitution for the
    block's abstracted references in its constructors' declarations
    ([PCUICToTemplate.abstract_inductive_block]). *)
Definition tred_block_values kn (u : Instance.t) (bodies : list E.one_inductive_body) : list T.term :=
  List.rev (mapi (fun i _ => T.tInd (mkInd kn i) u) bodies).

Definition tred_abstract_instance (md : E.mutual_inductive_body) : Instance.t :=
  Instance.of_level_instance (abstract_instance md.(E.ind_universes)).

Definition tred_parameter_values md inst (params : list T.term) :=
  tred_context_values (B.map_context (subst_instance inst) md.(E.ind_params)) params.

(** The context of a branch: the constructor's fields at the instance and
    the parameters of the match, named by the branch.  Image of
    [case_branch_context] (and, on a well-formed branch, of
    [inst_case_branch_context]). *)
Definition tred_branch_context ind md (cd : E.constructor_body) inst params names :=
  let* values := tred_parameter_values md inst params in
  let fields := tred_subst_context
    (tred_block_values ind.(inductive_mind) (tred_abstract_instance md) md.(E.ind_bodies))
    (List.length md.(E.ind_params)) cd.(E.cstr_args) in
  let fields := B.map_context (subst_instance inst) fields in
  tred_context_names names (tred_subst_context values 0 fields).

(** The context of a match's return type: the self binder over the indices
    at the instance and parameters of the match.  Image of
    [case_predicate_context]. *)
Definition tred_predicate_context ci md (id : E.one_inductive_body) (p : T.predicate T.term) :=
  let* values := tred_parameter_values md p.(T.puinst) p.(T.pparams) in
  let indices := tred_subst_context values 0 (B.map_context (subst_instance p.(T.puinst)) id.(E.ind_indices)) in
  match p.(T.pcontext) with
  | [] => None
  | selfName :: names =>
    let* indices := tred_context_names names indices in
    let count := List.length indices in
    let selfType := T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst))
      (List.map (T.lift count 0) p.(T.pparams) ++ tred_context_arguments indices 0) in
    Some (E.vass selfName selfType :: indices)
  end.

(** ** Record updates *)

Definition tred_set_pparams (p : T.predicate T.term) params : T.predicate T.term :=
  {| T.puinst := p.(T.puinst); T.pparams := params; T.pcontext := p.(T.pcontext);
     T.preturn := p.(T.preturn); T.pinvert := p.(T.pinvert) |}.
Definition tred_set_pinvert (p : T.predicate T.term) indices : T.predicate T.term :=
  {| T.puinst := p.(T.puinst); T.pparams := p.(T.pparams); T.pcontext := p.(T.pcontext);
     T.preturn := p.(T.preturn); T.pinvert := Some indices |}.
Definition tred_set_preturn (p : T.predicate T.term) ret : T.predicate T.term :=
  {| T.puinst := p.(T.puinst); T.pparams := p.(T.pparams); T.pcontext := p.(T.pcontext);
     T.preturn := ret; T.pinvert := p.(T.pinvert) |}.
Definition tred_set_dtype (d : B.def T.term) ty : B.def T.term :=
  {| B.dname := d.(B.dname); B.dtype := ty; B.dbody := d.(B.dbody); B.rarg := d.(B.rarg) |}.
Definition tred_set_dbody (d : B.def T.term) body : B.def T.term :=
  {| B.dname := d.(B.dname); B.dtype := d.(B.dtype); B.dbody := body; B.rarg := d.(B.rarg) |}.

(** ** [red1t] *)

Section Red1t.
Context (Σ : E.global_declarations).

Inductive red1t (Γ : E.context) : T.term -> T.term -> Type :=
(** β ([ra_beta]) through a flattened spine. *)
| rt_beta na A b a args :
    red1t Γ (T.tApp (T.tLambda na A b) (a :: args)) (T.mkApps (T.subst0 [a] b) args)
(** ζ ([ra_zeta]). *)
| rt_zeta na b A t :
    red1t Γ (T.tLetIn na b A t) (T.subst0 [b] t)
(** δ of a let-bound variable ([ra_rel]). *)
| rt_rel i d body :
    nth_error Γ i = Some d -> d.(B.decl_body) = Some body ->
    red1t Γ (T.tRel i) (T.lift (S i) 0 body)
(** δ of a constant ([ra_delta]). *)
| rt_delta c u cb body :
    tred_constant Σ c = Some cb -> cb.(E.cst_body) = Some body ->
    red1t Γ (T.tConst c u) (subst_instance u body)
(** ι on a relevant inductive ([ra_iota]); no instance check. *)
| rt_iota ci p c u args brs md id cd br fields values :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    id.(E.ind_relevance) = Relevant ->
    nth_error id.(E.ind_ctors) c = Some cd ->
    nth_error brs c = Some br ->
    tred_branch_context ci.(ci_ind) md cd p.(T.puinst) p.(T.pparams) br.(T.bcontext) = Some fields ->
    ci.(ci_npar) <= List.length args ->
    tred_context_values fields (skipn ci.(ci_npar) args) = Some values ->
    red1t Γ (T.tCase ci p (T.mkApps (T.tConstruct ci.(ci_ind) c u) args) brs)
            (T.subst0 values br.(T.bbody))
(** fix unfolding on a constructor argument of relevant type ([ra_fix]). *)
| rt_fix mfix idx args narg fn arg :
    tred_unfold false mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    tred_isConstruct_app arg = true ->
    tred_fix_relevance mfix idx = Some Relevant ->
    red1t Γ (T.tApp (T.tFix mfix idx) args) (T.mkApps fn args)
(** cofix unfolding under a projection ([ra_cofix_proj]). *)
| rt_cofix_proj p mfix idx args narg fn :
    tred_unfold true mfix idx = Some (narg, fn) ->
    red1t Γ (T.tProj p (T.mkApps (T.tCoFix mfix idx) args)) (T.tProj p (T.mkApps fn args))
(** projection of a constructor ([ra_proj]). *)
| rt_proj p u args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    red1t Γ (T.tProj p (T.mkApps (T.tConstruct p.(proj_ind) 0 u) args)) arg

(** Congruences. *)
| rt_prod_l na A A' B :
    red1t Γ A A' -> red1t Γ (T.tProd na A B) (T.tProd na A' B)
| rt_prod_r na A B B' :
    red1t (E.vass na A :: Γ) B B' -> red1t Γ (T.tProd na A B) (T.tProd na A B')
| rt_lam_l na A A' t :
    red1t Γ A A' -> red1t Γ (T.tLambda na A t) (T.tLambda na A' t)
| rt_lam_r na A t t' :
    red1t (E.vass na A :: Γ) t t' -> red1t Γ (T.tLambda na A t) (T.tLambda na A t')
| rt_let_d na b b' A t :
    red1t Γ b b' -> red1t Γ (T.tLetIn na b A t) (T.tLetIn na b' A t)
| rt_let_ty na b A A' t :
    red1t Γ A A' -> red1t Γ (T.tLetIn na b A t) (T.tLetIn na b A' t)
| rt_let_b na b A t t' :
    red1t (E.vdef na b A :: Γ) t t' -> red1t Γ (T.tLetIn na b A t) (T.tLetIn na b A t')
(** The head of a spine ([ra_app_l] along the spine). *)
| rt_app_l f f' args :
    red1t Γ f f' -> red1t Γ (T.tApp f args) (T.mkApps f' args)
(** An argument of a spine: [ra_app_r], and [ra_ind_arg]/[ra_construct_arg]
    (the erasure of a saturated node is an application spine). *)
| rt_app_r f l1 a a' l2 :
    red1t Γ a a' -> red1t Γ (T.tApp f (l1 ++ a :: l2)) (T.tApp f (l1 ++ a' :: l2))
| rt_case_par ci p l1 a a' l2 c brs :
    p.(T.pparams) = l1 ++ a :: l2 -> red1t Γ a a' ->
    red1t Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_pparams p (l1 ++ a' :: l2)) c brs)
| rt_case_ind ci p l1 a a' l2 c brs :
    p.(T.pinvert) = Some (l1 ++ a :: l2) -> red1t Γ a a' ->
    red1t Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_pinvert p (l1 ++ a' :: l2)) c brs)
| rt_case_ret ci p md id Δ ret' c brs :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    tred_predicate_context ci md id p = Some Δ ->
    red1t (Δ ++ Γ) p.(T.preturn) ret' ->
    red1t Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_preturn p ret') c brs)
| rt_case_scr ci p c c' brs :
    red1t Γ c c' -> red1t Γ (T.tCase ci p c brs) (T.tCase ci p c' brs)
| rt_case_br ci p c l1 br b' l2 md id cd Δ :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    nth_error id.(E.ind_ctors) (List.length l1) = Some cd ->
    tred_branch_context ci.(ci_ind) md cd p.(T.puinst) p.(T.pparams) br.(T.bcontext) = Some Δ ->
    red1t (Δ ++ Γ) br.(T.bbody) b' ->
    red1t Γ (T.tCase ci p c (l1 ++ br :: l2))
      (T.tCase ci p c (l1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b' |} :: l2))
| rt_proj_c p c c' :
    red1t Γ c c' -> red1t Γ (T.tProj p c) (T.tProj p c')
| rt_fix_ty l1 d ty' l2 idx :
    red1t Γ d.(B.dtype) ty' ->
    red1t Γ (T.tFix (l1 ++ d :: l2) idx) (T.tFix (l1 ++ tred_set_dtype d ty' :: l2) idx)
| rt_fix_body l1 d body' l2 idx :
    red1t (tred_fix_context (l1 ++ d :: l2) ++ Γ) d.(B.dbody) body' ->
    red1t Γ (T.tFix (l1 ++ d :: l2) idx) (T.tFix (l1 ++ tred_set_dbody d body' :: l2) idx)
| rt_cofix_ty l1 d ty' l2 idx :
    red1t Γ d.(B.dtype) ty' ->
    red1t Γ (T.tCoFix (l1 ++ d :: l2) idx) (T.tCoFix (l1 ++ tred_set_dtype d ty' :: l2) idx)
| rt_cofix_body l1 d body' l2 idx :
    red1t (tred_fix_context (l1 ++ d :: l2) ++ Γ) d.(B.dbody) body' ->
    red1t Γ (T.tCoFix (l1 ++ d :: l2) idx) (T.tCoFix (l1 ++ tred_set_dbody d body' :: l2) idx).

End Red1t.

(** ** The rule correspondence with [EngineSpec.red1a] (29 rules)

    | [red1a]            | [red1t]          |
    |--------------------|------------------|
    | [ra_beta]          | [rt_beta]        |
    | [ra_zeta]          | [rt_zeta]        |
    | [ra_rel]           | [rt_rel]         |
    | [ra_delta]         | [rt_delta]       |
    | [ra_iota]          | [rt_iota]        |
    | [ra_fix]           | [rt_fix]         |
    | [ra_cofix_proj]    | [rt_cofix_proj]  |
    | [ra_proj]          | [rt_proj]        |
    | [ra_prod_l]/[_r]   | [rt_prod_l]/[_r] |
    | [ra_lam_l]/[_r]    | [rt_lam_l]/[_r]  |
    | [ra_let_d]/[_ty]/[_b] | [rt_let_d]/[_ty]/[_b] |
    | [ra_app_l]         | [rt_app_l]       |
    | [ra_app_r]         | [rt_app_r]       |
    | [ra_ind_arg]       | [rt_app_r] (the erased node is [tApp (tInd ..) args]) |
    | [ra_construct_arg] | [rt_app_r] (likewise) |
    | [ra_case_par]      | [rt_case_par]    |
    | [ra_case_ind]      | [rt_case_ind] (the indices are [pinvert]) |
    | [ra_case_ret]      | [rt_case_ret]    |
    | [ra_case_scr]      | [rt_case_scr]    |
    | [ra_case_br]       | [rt_case_br]     |
    | [ra_proj_c]        | [rt_proj_c]      |
    | [ra_fix_ty]/[_body]   | [rt_fix_ty]/[_body]   |
    | [ra_cofix_ty]/[_body] | [rt_cofix_ty]/[_body] |

    Every [red1t] rule is the image of exactly one [red1a] rule except
    [rt_app_r], which images three (the erasure merges a saturated node's
    arguments with the spine applied to it; on typed terms no saturated node
    is applied, [OriginSyntactic.origin_ready]); [OriginSyntactic] proves
    that each [red1t] step lifts. *)
