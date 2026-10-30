(* Distributed under the terms of the MIT license. *)
(** * EngineSpec.v — what the Template conversion driver needs from its two
      reduction engines, stated against Rocq4All's own definitions.

    This is the FINAL specification (v4) of the port of il2's verified lazy
    machine ([plazy_lazy], proof-lazy-vm-compute/il2) and, later, of its VM,
    into Rocq4All.  It replaces the drafts ConvEngineSpec.v v1–v3 (abstract
    vocabulary, Rocq 9.2, MetaRocq).  Everything here is Rocq4All's: the
    annotated PCUIC [term], the erased Template [Ast.term], the erasure
    [PCUICToTemplate.trans], [typing], [wf], [cumulSpec0], [whnf]
    ([PCUICDeepNormal]), [Property1].  No MetaRocq, no second AST.

    The product is the Template-level driver ([safechecker/theories/
    TemplateConversion.v]).  Its reducer today is [template_whnf], one of the
    fuelled mutual fixpoints ([TemplateConversion.v:585-646]); every other
    use of reduction in the driver goes through the same function
    ([template_infer_step], [template_sort], [template_compare_step],
    [template_compare_neutral]: [:649-690]).  The engines REPLACE it, as in
    Rocq's kernel: the lazy engine for general conversion, the VM engine for
    the [VMcast] path, no reducer of the checker's own.  The one head the
    driver keeps is the irrelevant case ([template_case_step], [:530-561]),
    whose ι step Rocq4All defines by a comparison of two types
    ([cumul_iota_irrel], [PCUICCumulativitySpec.v:1124-1166]); whether such a
    term is a redex is a conversion question, i.e. a call back into the
    driver, which no reducer can answer alone.

    What the driver's proofs consume from a reducer (verified in the tree):
    - the ORIGIN certificate [template_whnf_origin Σ Γ t A raw :=
      ∑ u, trans u = raw * (cumulSpec0 typing Σ Γ Conv t u A * whnf Σ Γ u)]
      ([TemplateConversionWhnfSimulation.v:30-31]), the only fact about
      [template_whnf] that the verdict theorems use
      ([template_complete_heads], [TemplateConversionCompleteness.v:39-43];
      the generic positive/complete proofs take the reducer as a Section
      variable [head] with exactly this hypothesis,
      [TemplateConversionPositive.v:159-164]);
    - the syntactic readiness of its output, [template_head_ready]
      ([TemplateConversionReadiness.v:13-20]: no cast, no let at the head,
      application spines flattened with a non-λ head), a consequence of
      [reduce_origin] below ([trans] produces [mkApps]-normal terms and a
      [whnf_s] head is neither a let nor a β-redex);
    - fuel independence of answers ([template_direct_fuel_consistent],
      [TemplateConversionCompleteness.v:233-243]);
    - termination, which is open for the current driver ([progress.md] §6:
      "General comparison progress still needs to be proved").  An engine
      that is the sole reducer must be total on typed input; the driver's
      remaining recursion (comparison, inference) is then no longer mixed
      with weak-head reduction.

    Layout of this file:
    - Part A: [red1a], annotated any-position reduction, and the
      normalization assumption [SN] (the form a call-by-need machine's
      termination proof can use; il2 proves termination from MetaRocq's
      [NormalizationIn], which is [SN] for MetaRocq's [cored],
      [il2/theories/TransSN.v:33-45]).
    - Part B: [whnf_s], weak-head normality modulo the driver's head.
    - Part C: [LAZY_ENGINE].  Part D: [VM_ENGINE].
    Each clause says why the driver needs it and which il2 theorem it comes
    from.  Clauses are [Axiom]s of a [Module Type]: an instance proves them. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICOnOne.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require StagedAgree LazyAstLemmas.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part A — [red1a]: annotated one-step reduction in every erased position

    One rule per reduction rule of [cumulSpec0] ([PCUICCumulativitySpec.v:
    1041-1218]), with its SYNTACTIC side conditions only (no typing
    premise): the declared relevance of the inductive for ι
    ([cumul_iota_rel]'s [idecl.(ind_relevance) = Relevant]; a case on an
    [Irrelevant] inductive is the driver's head and never a [red1a] step),
    the relevance of the recursive argument for fix unfolding
    ([cumul_fix]'s [is_relevant … Targ], read off the application node's
    stored domain sort as [dn_whne_fix_irrel] does, [PCUICDeepNormal.v:
    278-281]).  ι does not check the universe instances: on typed terms the
    check holds by [Property1] ([property1_ind_injective],
    [PCUICNormalInjectivity.v:546-554]), which is how the origin lemma
    discharges [cumul_iota_rel]'s [cmp_universe_instance] premise.

    Congruences: every position that [trans] keeps ([PCUICToTemplate.v:
    27-70]) and nothing else — not the annotation fields ([sA], [sB], the
    [tApp] node's [A]/[B], a let's [T]), which the engine never reduces.
    Binder contexts are those of [cumulSpec0]'s congruences
    ([case_predicate_context], [case_branch_context], [fix_context],
    [PCUICCumulativitySpec.v:932-1010]): under a wrong context the δ rule
    [ra_rel] could unfold the wrong body, and [SN] would be false.

    This relation exists for ONE purpose: to state [SN], and to be the
    target of the syntactic origin lemma ("a [red1t] step of the erasure
    lifts to a [red1a] step of an annotated origin"), from which the typed
    origin lemma ([red1a] on a typed term is a [cumulSpec0] step) and
    subject reduction ([cumul_typing], [PCUICAnnotatedCumulTyping.v:13])
    give the chain that transports il2's termination proof. *)

Section Red1a.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Inductive red1a (Γ : context) : term -> term -> Type :=
(** β: [cumul_beta].  The two annotation sets of a well-typed redex are
    convertible, not identical, so both are free here. *)
| ra_beta na sA sB A B na' sA' sB' A' B' t a :
    red1a Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a})
(** ζ: [cumul_zeta]. *)
| ra_zeta na sA a A t B :
    red1a Γ (tLetIn na sA a A t B) (t {0 := a})
(** δ of a let-bound variable: [cumul_rel]. *)
| ra_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
    red1a Γ (tRel i) (lift0 (S i) body)
(** δ of a constant: [cumul_delta]. *)
| ra_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    red1a Γ (tConst c u) body@[u]
(** ι on a relevant inductive: [cumul_iota_rel]. *)
| ra_iota ci mdecl idecl c u args p brs br :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    red1a Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
            (iota_red ci.(ci_npar) p args br)
(** fix unfolding on a constructor argument of relevant type: [cumul_fix]. *)
| ra_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    red1a Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
(** cofix unfolding under a projection: [cumul_cofix_proj] (there is no
    cofix-case rule: "Case analysis forbids CoFinite scrutinees"). *)
| ra_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    red1a Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
            (tProj p u pars s (mkApps fn args))
(** projection of a constructor: [cumul_proj]. *)
| ra_proj p u pars s u' args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    red1a Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg

(** Congruences, erased positions only. *)
| ra_prod_l na sA sB A A' B :
    red1a Γ A A' -> red1a Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| ra_prod_r na sA sB A B B' :
    red1a (Γ ,, vass na sA A) B B' -> red1a Γ (tProd na sA sB A B) (tProd na sA sB A B')
| ra_lam_l na sA sB A A' B t :
    red1a Γ A A' -> red1a Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| ra_lam_r na sA sB A B t t' :
    red1a (Γ ,, vass na sA A) t t' -> red1a Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| ra_let_d na sA a a' A t B :
    red1a Γ a a' -> red1a Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| ra_let_ty na sA a A A' t B :
    red1a Γ A A' -> red1a Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| ra_let_b na sA a A t t' B :
    red1a (Γ ,, vdef na sA a A) t t' -> red1a Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| ra_app_l na sA sB A B f f' a :
    red1a Γ f f' -> red1a Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| ra_app_r na sA sB A B f a a' :
    red1a Γ a a' -> red1a Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| ra_ind_arg ind u args args' :
    OnOne2 (red1a Γ) args args' -> red1a Γ (tInd ind u args) (tInd ind u args')
| ra_construct_arg ind k u args args' :
    OnOne2 (red1a Γ) args args' -> red1a Γ (tConstruct ind k u args) (tConstruct ind k u args')
| ra_case_par ci p params' c brs :
    OnOne2 (red1a Γ) p.(pparams) params' ->
    red1a Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
(** The indices are erased into [pinvert] ([PCUICToTemplate.v:51]), so
    they are an erased position. *)
| ra_case_ind ci p indices' c brs :
    OnOne2 (red1a Γ) p.(pindices) indices' ->
    red1a Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| ra_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1a (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1a Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| ra_case_scr ci p c c' brs :
    red1a Γ c c' -> red1a Γ (tCase ci p c brs) (tCase ci p c' brs)
| ra_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1a (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1a Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| ra_proj_c p u pars s c c' :
    red1a Γ c c' -> red1a Γ (tProj p u pars s c) (tProj p u pars s c')
| ra_fix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1a Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a Γ (tFix mfix idx) (tFix mfix' idx)
| ra_fix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1a (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a Γ (tFix mfix idx) (tFix mfix' idx)
| ra_cofix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1a Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| ra_cofix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1a (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a Γ (tCoFix mfix idx) (tCoFix mfix' idx).

(** The normalization assumption of the engines: well-typed terms are
    strongly normalizing for [red1a].  [Acc] wants a [Prop] relation, hence
    the squash.  Rocq4All's checker assumes [DeepNormalizationIn]
    ([PCUICNormalCertificate.v:884]), the existence of deep normal
    DERIVATIONS; a call-by-need machine forces a shared thunk once for all
    its occurrences, so its run is not a weak-head chain and its termination
    does not follow from weak-head accessibility.  il2 proves termination
    from strong normalization ([TransSN.v], [ILLazyTerm.eval_halts]); [SN]
    is that assumption in Rocq4All's vocabulary.  In v1 the checker assumes
    both ([SN] for the engines' totality, [DeepNormalizationIn] for the
    driver's completeness); deriving the latter from the former is a
    separate, optional work package. *)
Definition SN : Type :=
  forall Γ t A, typing Σ Γ t A -> Acc (fun u v => ∥ red1a Γ v u ∥) t.

(** ** Part B — [whnf_s]: weak-head normal modulo the driver's head

    [PCUICDeepNormal.whnf] ([:240-291]) with ONE extra neutral: a case on an
    [Irrelevant] inductive, whatever its shape, with no requirement on the
    scrutinee.  The engine freezes every such case; the driver decides the
    singleton guard ([template_case_step], [TemplateConversion.v:530-561])
    and reduces or accepts it as neutral ([dn_whne_case_irrel] when the
    guard fails, [dn_whne_case_empty] for an empty inductive; the other
    shapes are excluded on typed terms by
    [TemplateConversionWhnfCaseShape.v]).  A second extra neutral is the
    other driver head, a projection of a cofixpoint ([ws_proj_cofix]): its
    unfolding is the driver wrapper's step.  The rest is a copy, so that the
    driver's lemma "[whnf_s u] and neither head at the bottom of the
    spine implies [whnf u]" is by induction with one trivial case per rule. *)

Inductive whne_s (Γ : context) : term -> Type :=
| ws_rel i :
    option_map decl_body (nth_error Γ i) = Some None -> whne_s Γ (tRel i)
| ws_const c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None -> whne_s Γ (tConst c u)
| ws_app na sA sB A B f a :
    whne_s Γ f -> PCUICNormalSyntax.isFixApp f = false -> whne_s Γ (tApp na sA sB A B f a)
| ws_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> whne_s Γ c ->
    whne_s Γ (tCase ci p c brs)
(** The driver's head. *)
| ws_case_irrel ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    whne_s Γ (tCase ci p c brs)
| ws_proj p u pars s c :
    whne_s Γ c -> whne_s Γ (tProj p u pars s c)
(** The driver's head: a projection of a cofixpoint.  The engine keeps
    cofixpoints inert (Q2, plan §10), so [ra_cofix_proj]'s unfolding is
    the driver wrapper's step, not the engine's, and the engine answers
    such a term as it is.  No il2 source theorem (il2 has no cofix). *)
| ws_proj_cofix p u pars s mfix idx args :
    whne_s Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
| ws_fix_undef mfix idx :
    unfold_fix mfix idx = None -> whne_s Γ (tFix mfix idx)
| ws_fix_short mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = None ->
    whne_s Γ (mkApps (tFix mfix idx) args)
| ws_fix_stuck mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = Some a ->
    whne_s Γ a ->
    whne_s Γ (mkApps (tFix mfix idx) args)
| ws_fix_irrel mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant ->
    whne_s Γ (mkApps (tFix mfix idx) args).

Inductive whnf_s (Γ : context) : term -> Type :=
| wf_ne t : whne_s Γ t -> whnf_s Γ t
| wf_sort s : whnf_s Γ (tSort s)
| wf_prod na sA sB A B : whnf_s Γ (tProd na sA sB A B)
| wf_lambda na sA sB A B t : whnf_s Γ (tLambda na sA sB A B t)
| wf_ind i u args : whnf_s Γ (tInd i u args)
| wf_construct i k u args : whnf_s Γ (tConstruct i k u args)
| wf_cofix mfix idx : whnf_s Γ (tCoFix mfix idx)
| wf_cofix_app mfix idx args : whnf_s Γ (mkApps (tCoFix mfix idx) args).

End Red1a.

(** ** No cofixpoints (W-PLAN §14)

    Cofixpoints are outside the value engines: the front end declines a
    request whose goal, context or reachable declarations contain one
    ([LazyFront.Lbad], as for [tVar] and primitives), and the driver
    checks such a request with its own algorithm.  Totality (L3, VL3) is
    therefore stated for cofix-free requests: no [tCoFix] in the erased
    goal, in the erased context's bodies, in a constant body, in an
    inductive's parameter bodies or in a constructor's argument bodies. *)
Definition cofree_node (t : Ast.term) : bool :=
  match t with Ast.tCoFix _ _ | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tArray _ _ _ _ => false | _ => true end.
Definition cofree : Ast.term -> bool := LazyAstLemmas.htest cofree_node.

Definition ctx_cofree (Γ : Ast.Env.context) : Prop :=
  forall d b, In d Γ -> d.(TemplateBasicAst.decl_body) = Some b -> cofree b = true.

Definition decl_cofree (d : Ast.Env.global_decl) : Prop :=
  match d with
  | Ast.Env.ConstantDecl cb => forall b, cb.(Ast.Env.cst_body) = Some b -> cofree b = true
  | Ast.Env.InductiveDecl md => ctx_cofree md.(Ast.Env.ind_params) /\
      forall id cd, In id md.(Ast.Env.ind_bodies) -> In cd id.(Ast.Env.ind_ctors) -> ctx_cofree cd.(Ast.Env.cstr_args)
  end.

Definition decls_cofree (ds : Ast.Env.global_declarations) : Prop :=
  forall kn d, In (kn, d) ds -> decl_cofree d.

(** A request: the declarations, the erased context and the erased goals. *)
Definition request_cofree (ds : Ast.Env.global_declarations) (Γ : Ast.Env.context) (ts : list Ast.term) : Prop :=
  (decls_cofree ds /\ ctx_cofree Γ /\ forallb cofree ts = true)%type.

(** ** Part C — LAZY: the driver's sole reducer

    The function works on the driver's data: the erased Template term in
    the erased context, with the erased declarations ([Ast.Env.
    global_declarations], what [template_whnf] takes as its [Σ],
    [TemplateConversion.v:49] in [Section Algorithm]).  The link to the
    annotated world is the driver's own: [trans_global_decls Σ.1.(declarations)
    = Some declarations] ([TemplateConversionWhnfSimulation.v:35-36]).  No
    universe oracle: the engine's rules need none (ι's instance check is
    discharged by [Property1]; δ is [subst_instance]).  No session state in
    v1: a pure function of its inputs (the per-call front end is measured
    by the prototype milestone; a session is a later refinement whose
    theorems il2 already has, [TransEndSession.v]). *)

Module Type LAZY_ENGINE.

(** L0.  Fuel-indexed, no proof inputs.  [None] means "fuel exhausted" and
    nothing else on typed input (L3).  Instance: il2's front end
    ([TransTables.lazy_front]) restated on [Ast.term], the tree evaluator
    [ILLazyMachine.whnf] (moved as is), and a weak-head readback (the
    decoding of the value: thunks read back as their code, nothing forced,
    nothing re-run — NOT il2's force-mode [trb], which builds full normal
    forms; the driver wants weak heads). *)
Parameter reduce : nat -> Ast.Env.global_declarations -> Ast.Env.context -> Ast.term -> option Ast.term.

Section Spec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** The premises are written into each clause (an [Axiom] in a Section is
    generalized only over the section variables its statement mentions, so
    unused [Context] hypotheses would silently disappear).  For the same
    reason [spec_env] takes the guard checker's correctness [gcc]
    explicitly ([using]): no clause mentions it, the instances' proofs use it. *)
#[using="gcc"] Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.

(** L1.  Origin and head exposure: every answer on the erasure of a typed
    term is the erasure of a convertible annotated term in [whnf_s].  This
    is the whole interface to the driver's verdict theorems: from it,
    [template_complete_heads] ([TemplateConversionCompleteness.v:39-43]) is
    rebuilt for the new reducer (plus the driver's own singleton step, whose
    origin proof exists, [TemplateConversionWhnfSingleton.v:73-131]).
    il2: [TransEndTree.tree_sound_front] ([TransEndTree.v:41-47]: the output
    is a [red_F Fp_all] reduct and [pnormal]), through the restated
    front end and readback, and the origin lemma for any-position steps
    (Rocq4All side; head cases exist, [template_head_contraction_sound],
    [TemplateConversionHeadReduction.v:167-182], and argument/scrutinee
    congruences, [PCUICComputationalNormalSound.v:271-365]). *)
Axiom reduce_origin : spec_env -> forall n Γ t A raw',
  typing Σ Γ t A ->
  reduce n declarations (trans_local Γ) (trans t) = Some raw' ->
  ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × whnf_s Σ Γ u ∥.

(** L2.  Fuel monotonicity: the driver's answers do not depend on the fuel
    found ([template_direct_fuel_consistent]).  il2: [ILLazyMono.eval_mono]
    ([ILLazyMono.v:533]) and [TransEnd.plazy_lazy_mono] ([TransEnd.v:228]). *)
Axiom reduce_mono : forall n n' Γ raw raw',
  n <= n' -> reduce n declarations Γ raw = Some raw' -> reduce n' declarations Γ raw = Some raw'.

(** L3.  Totality on typed input under [SN]: the driver has no other
    reducer.  il2: [TransEndTreeTotal.tree_total_proof] ([:36-39], the
    first run halts) from [ILLazyTerm.eval_halts] ([ILLazyTerm.v:2664],
    [Acc (cred F)] of the goal's image) and [TransSN.sn_cred_open]
    ([TransSN.v:50-72]), under MetaRocq's [NormalizationIn].  Port: the
    same, with [SN Σ] transported through the origin lemma (every erased
    step is a [red1a] step of an annotated origin, typing preserved by
    [cumul_typing]).  For cofix-free requests ([request_cofree], W-PLAN
    §14): on a cofixpoint the front end declines. *)
Axiom reduce_total : spec_env -> SN Σ -> forall Γ t A,
  typing Σ Γ t A -> request_cofree declarations (trans_local Γ) [trans t] ->
  exists n raw', reduce n declarations (trans_local Γ) (trans t) = Some raw'.

End Spec.
End LAZY_ENGINE.

(** ** Part D — VM: the [VMcast] path, a FINAL decision

    Rocq's kernel: [check_cast … VMcast] calls [Vconv.vm_conv]
    ([kernel/typeops.ml:336-337]); a [NotConvertible] from the VM's value
    comparison is final, only a compiler failure falls back to the generic
    conversion ([kernel/vconv.ml:243-258]).  The same here: [decide] answers
    [Some false] only inside its fragment, where it is COMPLETE, so a
    rejection is sound; [None] (outside the fragment) routes the pair to
    the lazy engine's comparison.  Completeness on the fragment is what
    il2's VM lacks today: its comparison [eqE] ([VMEqE.v:333]) is syntactic
    equality of strict readbacks modulo annotation erasure, with no η and
    no proof irrelevance; the fragment must either exclude what that
    comparison cannot decide (V5 fixes a floor: closed first-order
    computation, no SProp, no cofix, no primitives) or the comparison must
    gain η and irrelevance.  The decision takes the common type, as the
    driver's comparison does ([template_compare fuel Γ A s t u]).

    il2 sources: [vm_front]/[vm_run]/[vm_rb RBstrict]/[eqE] as composed in
    [vm_cast_sound] ([LinkVMCast.v:284-310]); soundness via ETC
    ([ErasedTyped.erase_typed_conv], [ErasedTyped.v:1277], to be re-proved
    on Rocq4All's typing); totality [vm_complete_s]/[vm_readback_total_s]
    and stability [vm_answers_s] ([VMSessionTop.v:58-99]). *)

Module Type VM_ENGINE.

Parameter decide : nat -> Ast.Env.global_declarations -> Ast.Env.context ->
  Ast.term (* the common type *) -> Ast.term -> Ast.term -> option bool.
Parameter vm_fragment : Ast.Env.global_declarations -> Ast.Env.context -> Ast.term -> bool.

(** V0.  Outside the fragment the VM declines; so a [Some false] is always a
    rejection inside the fragment, where V4 applies. *)
Axiom decide_outside : forall n Σ Γ A t1 t2,
  vm_fragment Σ Γ t1 && vm_fragment Σ Γ t2 = false -> decide n Σ Γ A t1 t2 = None.

(** V5.  The fragment's floor: at least the core fragment, a syntactic
    predicate the instance may enlarge but not shrink.  [vm_core_term]: no
    cofixpoint, evar, variable, cast or primitive, every binder and case
    relevant (the syntactic approximation of "no SProp" on erased syntax);
    [vm_core_env]: every constant body of the environment is such a term,
    so that δ never leaves the fragment. *)
Fixpoint vm_core_term (t : Ast.term) : bool :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | Ast.tProd na A B | Ast.tLambda na A B =>
      eqb na.(binder_relevance) Relevant && vm_core_term A && vm_core_term B
  | Ast.tLetIn na b A t => eqb na.(binder_relevance) Relevant && vm_core_term b && vm_core_term A && vm_core_term t
  | Ast.tApp f args => vm_core_term f && forallb vm_core_term args
  | Ast.tCase ci p c brs =>
      eqb ci.(ci_relevance) Relevant && forallb vm_core_term p.(Ast.pparams) &&
      vm_core_term p.(Ast.preturn) && vm_core_term c && forallb (fun br => vm_core_term br.(Ast.bbody)) brs
  | Ast.tProj _ c => vm_core_term c
  | Ast.tFix mfix _ => forallb (fun d => eqb d.(TemplateBasicAst.dname).(binder_relevance) Relevant &&
      vm_core_term d.(TemplateBasicAst.dtype) && vm_core_term d.(TemplateBasicAst.dbody)) mfix
  | Ast.tVar _ | Ast.tEvar _ _ | Ast.tCast _ _ _ | Ast.tCoFix _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tArray _ _ _ _ => false
  end.
Definition vm_core_env (Σ : Ast.Env.global_declarations) : bool :=
  forallb (fun kd => match snd kd with
    | Ast.Env.ConstantDecl cb => match cb.(Ast.Env.cst_body) with Some b => vm_core_term b | None => true end
    | Ast.Env.InductiveDecl _ => true end) Σ.
Axiom vm_fragment_core : forall Σ Γ t,
  vm_core_env Σ = true -> vm_core_term t = true -> vm_fragment Σ Γ t = true.

Section Spec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** The premises are written into each clause (an [Axiom] in a Section is
    generalized only over the section variables its statement mentions, so
    unused [Context] hypotheses would silently disappear).  For the same
    reason [spec_env] takes the guard checker's correctness [gcc]
    explicitly ([using]): no clause mentions it, the instances' proofs use it. *)
#[using="gcc"] Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.

(** V1.  Soundness of acceptance.  il2: [vm_cast_sound]. *)
Axiom decide_sound : spec_env -> forall n Γ A t1 t2,
  typing Σ Γ t1 A -> typing Σ Γ t2 A ->
  decide n declarations (trans_local Γ) (trans A) (trans t1) (trans t2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t1 t2 A ∥.

(** V4.  Completeness of every returned answer: convertible inputs are never
    rejected.  With V0 this makes a rejection final.  New for the port
    (il2 has no VM completeness; see the header). *)
Axiom decide_complete : spec_env -> forall n Γ A t1 t2 b,
  typing Σ Γ t1 A -> typing Σ Γ t2 A ->
  cumulSpec0 typing Σ Γ Conv t1 t2 A ->
  decide n declarations (trans_local Γ) (trans A) (trans t1) (trans t2) = Some b -> b = true.

(** V2.  Totality inside the fragment under [SN]: the VM path never hangs.
    il2: [vm_complete_s], [vm_readback_total_s]. *)
Axiom decide_total : spec_env -> SN Σ -> forall Γ A t1 t2,
  typing Σ Γ t1 A -> typing Σ Γ t2 A ->
  vm_fragment declarations (trans_local Γ) (trans t1) = true ->
  vm_fragment declarations (trans_local Γ) (trans t2) = true ->
  exists n b, decide n declarations (trans_local Γ) (trans A) (trans t1) (trans t2) = Some b.

(** V3.  Fuel stability.  il2: [vm_answers_s]. *)
Axiom decide_mono : forall n n' Γ A r1 r2 b,
  n <= n' -> decide n declarations Γ A r1 r2 = Some b -> decide n' declarations Γ A r1 r2 = Some b.

End Spec.
End VM_ENGINE.

(** ** The driver's use of the two (for the record; the code is WP-D)

    - General conversion: every reduction call of the driver's mutual block
      is [LAZY.reduce] wrapped by the singleton step (the driver's own
      [template_case_step] branch, which calls the comparator) — the only
      place the driver still "reduces" by itself.
    - [VMcast]: [VM.decide n Σ Γ A t1 t2]; [Some b] is the verdict;
      [None] continues with the general conversion.
    No other reducer; no fallback. *)
