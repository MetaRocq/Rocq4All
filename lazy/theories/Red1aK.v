(* Distributed under the terms of the MIT license. *)
(** * Red1aK.v — the kernel's one-step reduction [red1a_k] and [SN_k] (plan §2.6, addendum 3)

    [red1a_k] is [EngineSpec.red1a] plus the kernel's case inversion
    ([cClosure.ml], [FCaseInvert]): an irrelevant singleton match steps to
    upstream's reduct [ic_reduct] (projections of the scrutinee for the
    constructor's fields, [PCUICDeepNormal.v:91]) when the guard holds — the
    motive at the stored indices and scrutinee against the branch's type,
    convertible under the branch's fields ([dn_iota_irrel]'s
    [normal_case_guard], [vsingleton]'s [vtypes … = Some true]) — and the
    constructor has no arguments (the kernel's [should_invert_case]; then the
    reduct is the branch body, [ic_reduct_nil]).  With proof fields the rule
    loops: [projection_fixpoint], [full_singleton_not_wf] (plan §2.12 F3).
    The rule is closed under the congruences of [red1a] (one rule per
    position, the same binder contexts); [red1a] itself is embedded by
    [rk_red1a].

    Lean's quotient reductions (PR #8, plan §2.14 U3): [rk_quot_lift] and
    [rk_quot_ind] are upstream's certificate rules [dn_quot_lift],
    [dn_quot_ind] verbatim (keyed on the declared kinds, the matched node a
    relevant [Quot.mk] spine, the reduct's node read off the schema).  They
    live here and not in [EngineSpec.red1a] (il2's relation, whose subject
    reduction must not need the neutral injectivity the reduct's retyping
    uses); the driver takes the step ([vquot]).  Subject reduction:
    [Red1aKQuot].

    The (co)fixpoint congruences of [red1a_k] carry [red1a] steps only (the
    guard of a block reduced by [rk_sing] is not derivable; [Red1aKTyping]
    proves subject reduction for [red1a_k]).  [red1a_kb] is the same relation
    with [rk_sing] also inside blocks (K1's [red1a_k]); [red1a_k_kb]:
    [red1a_k ⊆ red1a_kb].

    [SN_k] ("typed terms are strongly normalising for the kernel's
    reduction", over [red1a_kb], plan §2.13 F8) is the lazy/eager engines'
    assumption (with the two quotient rules since §2.14: the ι-rules of the
    inductive encoding of [Quot], no one-step cycle); [SN_k_SN]: it implies [EngineSpec.SN] ([red1a ⊆ red1a_kb]),
    through which every existing consumer of [SN] is fed.  [isub_red_kb]: a
    [red1a_kb] step of an immediate subterm is one of the whole, so
    [Red1aOrd]'s order over [red1a_kb] is well founded, and with it [olt_k]
    ([red1a_k] steps and all immediate subterms, [Acc_sub_red_k]).
    [rk_sing_typing]: subject reduction of the head rule, from upstream's
    [irrelevant_iota_step_comparison_sound]. *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec PCUICOnOne.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICComputationalNormalSound PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICSigmaCalculus PCUICRenameTyp PCUICEquality PCUICContextSubst
  PCUICSubslet PCUICSubstitution PCUICWeakeningTyp PCUICClosedTyp PCUICGlobalEnv PCUICCaseInstantiation
  PCUICIrrelevantFields PCUICIrrelevantIota PCUICAnnotatedTypingBoundary.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import Red1aOrd.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section RedK.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext).

(** The guard of the kernel's case inversion: the constructor has no
    arguments ([Inductive.should_invert_case]: its arguments are exactly the
    parameters), and the conversion of the motive at the stored indices and
    scrutinee against the branch's type.  Field-less, the reduct is the
    branch body ([ic_reduct_nil]) and the conversion is in [Γ]
    ([ic_context_nil]).  With fields the rule is not normalising: see
    [projection_fixpoint] below (plan §2.12 F3). *)
Definition rk_guard {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) : Type :=
  (d.(ic_cdecl).(cstr_args) = []) ×
  cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d) (tSort p.(psort)).

Section Nil.
Context {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
  (e : d.(ic_cdecl).(cstr_args) = []).

Lemma ic_bcontext_nil : d.(ic_branch).(bcontext) = [].
Proof.
  pose proof (All2_length (ic_branch_context d)) as hl.
  rewrite cstr_branch_context_length, e in hl. now apply length_zero_iff_nil.
Qed.

Lemma ic_fields_nil :
  (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1 = [].
Proof.
  unfold case_branch_result. rewrite case_branch_type_fst, (case_branch_context_eq (ic_branch_context d)).
  apply length_zero_iff_nil. rewrite inst_case_branch_context_length, ic_bcontext_nil. reflexivity.
Qed.

Lemma ic_context_nil : ic_context d = Γ.
Proof. unfold ic_context. rewrite ic_fields_nil. reflexivity. Qed.

Lemma ic_reduct_nil : ic_reduct d = d.(ic_branch).(bbody).
Proof.
  unfold ic_reduct. cbv zeta. rewrite ic_fields_nil. cbn [make_projections List.rev].
  unfold iota_red, inst_case_branch_context. rewrite ic_bcontext_nil. cbn.
  rewrite expand_lets_nil. apply subst_empty.
Qed.

Lemma ic_nil_fields_are_proofs : constructor_fields_are_proofs d.(ic_cdecl) = true.
Proof. unfold constructor_fields_are_proofs. rewrite e. reflexivity. Qed.
End Nil.

Inductive red1a_k (Γ : context) : term -> term -> Type :=
| rk_red1a t u : EngineSpec.red1a Σ Γ t u -> red1a_k Γ t u
| rk_sing ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) :
    rk_guard d -> red1a_k Γ (tCase ci p c brs) (ic_reduct d)
(** Lean's quotient reductions: upstream's certificate rules [dn_quot_lift],
    [dn_quot_ind] ([PCUICDeepNormal.v]) verbatim — the eliminator applied to
    exactly the nodes its schema binds (further nodes by [rk_app_l]), keyed on
    the declared KIND of the head and of the [Quot.mk] node, the matched node
    relevant, the reduct's node read off the schema ([quot_function_domain]).
    Their subject reduction is upstream's ([Red1aKQuot]). *)
| rk_quot_lift lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_k Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
| rk_quot_ind ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n5.(aa_sdom) Relevant ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_k Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
(** Congruences: [EngineSpec.red1a]'s, verbatim, except that the (co)fixpoint
    congruences (types and bodies of a block) carry [EngineSpec.red1a] steps
    only: no [rk_sing] inside a block (plan §2.12, decision on K3: the guard of
    the reduced block is not derivable from [GuardCheckerCorrect] for a
    singleton step, [Red1aKTyping]). *)
| rk_prod_l na sA sB A A' B :
    red1a_k Γ A A' -> red1a_k Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| rk_prod_r na sA sB A B B' :
    red1a_k (Γ ,, vass na sA A) B B' -> red1a_k Γ (tProd na sA sB A B) (tProd na sA sB A B')
| rk_lam_l na sA sB A A' B t :
    red1a_k Γ A A' -> red1a_k Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| rk_lam_r na sA sB A B t t' :
    red1a_k (Γ ,, vass na sA A) t t' -> red1a_k Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| rk_let_d na sA a a' A t B :
    red1a_k Γ a a' -> red1a_k Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| rk_let_ty na sA a A A' t B :
    red1a_k Γ A A' -> red1a_k Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| rk_let_b na sA a A t t' B :
    red1a_k (Γ ,, vdef na sA a A) t t' -> red1a_k Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| rk_app_l na sA sB A B f f' a :
    red1a_k Γ f f' -> red1a_k Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| rk_app_r na sA sB A B f a a' :
    red1a_k Γ a a' -> red1a_k Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| rk_ind_arg ind u args args' :
    OnOne2 (red1a_k Γ) args args' -> red1a_k Γ (tInd ind u args) (tInd ind u args')
| rk_construct_arg ind k u args args' :
    OnOne2 (red1a_k Γ) args args' -> red1a_k Γ (tConstruct ind k u args) (tConstruct ind k u args')
| rk_case_par ci p params' c brs :
    OnOne2 (red1a_k Γ) p.(pparams) params' ->
    red1a_k Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
| rk_case_ind ci p indices' c brs :
    OnOne2 (red1a_k Γ) p.(pindices) indices' ->
    red1a_k Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| rk_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1a_k (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1a_k Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| rk_case_scr ci p c c' brs :
    red1a_k Γ c c' -> red1a_k Γ (tCase ci p c brs) (tCase ci p c' brs)
| rk_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1a_k (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1a_k Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| rk_proj_c p u pars s c c' :
    red1a_k Γ c c' -> red1a_k Γ (tProj p u pars s c) (tProj p u pars s c')
| rk_fix_ty mfix mfix' idx :
    OnOne2 (fun d d' => EngineSpec.red1a Σ Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a_k Γ (tFix mfix idx) (tFix mfix' idx)
| rk_fix_body mfix mfix' idx :
    OnOne2 (fun d d' => EngineSpec.red1a Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a_k Γ (tFix mfix idx) (tFix mfix' idx)
| rk_cofix_ty mfix mfix' idx :
    OnOne2 (fun d d' => EngineSpec.red1a Σ Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a_k Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| rk_cofix_body mfix mfix' idx :
    OnOne2 (fun d d' => EngineSpec.red1a Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a_k Γ (tCoFix mfix idx) (tCoFix mfix' idx).

(** [red1a_kb]: the kernel's reduction with [rk_sing] also inside (co)fixpoint
    blocks — [red1a_k] as first stated (K1, fa9c0f829), the relation of the
    assumption [SN_k] (plan §2.13 F8: an order whose block edges are strict
    needs strong normalisation for the relation whose block congruences
    carry it).  [red1a_k] above is the relation the engine's proofs step by
    (subject reduction, [Red1aKTyping]); [red1a_k_kb]: it is included. *)
Inductive red1a_kb (Γ : context) : term -> term -> Type :=
| rkb_red1a t u : EngineSpec.red1a Σ Γ t u -> red1a_kb Γ t u
| rkb_sing ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) :
    rk_guard d -> red1a_kb Γ (tCase ci p c brs) (ic_reduct d)
(** The quotient reductions, as in [red1a_k]. *)
| rkb_quot_lift lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_kb Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
| rkb_quot_ind ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n5.(aa_sdom) Relevant ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_kb Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
(** Congruences: [EngineSpec.red1a]'s, verbatim, (co)fixpoint blocks included. *)
| rkb_prod_l na sA sB A A' B :
    red1a_kb Γ A A' -> red1a_kb Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| rkb_prod_r na sA sB A B B' :
    red1a_kb (Γ ,, vass na sA A) B B' -> red1a_kb Γ (tProd na sA sB A B) (tProd na sA sB A B')
| rkb_lam_l na sA sB A A' B t :
    red1a_kb Γ A A' -> red1a_kb Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| rkb_lam_r na sA sB A B t t' :
    red1a_kb (Γ ,, vass na sA A) t t' -> red1a_kb Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| rkb_let_d na sA a a' A t B :
    red1a_kb Γ a a' -> red1a_kb Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| rkb_let_ty na sA a A A' t B :
    red1a_kb Γ A A' -> red1a_kb Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| rkb_let_b na sA a A t t' B :
    red1a_kb (Γ ,, vdef na sA a A) t t' -> red1a_kb Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| rkb_app_l na sA sB A B f f' a :
    red1a_kb Γ f f' -> red1a_kb Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| rkb_app_r na sA sB A B f a a' :
    red1a_kb Γ a a' -> red1a_kb Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| rkb_ind_arg ind u args args' :
    OnOne2 (red1a_kb Γ) args args' -> red1a_kb Γ (tInd ind u args) (tInd ind u args')
| rkb_construct_arg ind k u args args' :
    OnOne2 (red1a_kb Γ) args args' -> red1a_kb Γ (tConstruct ind k u args) (tConstruct ind k u args')
| rkb_case_par ci p params' c brs :
    OnOne2 (red1a_kb Γ) p.(pparams) params' ->
    red1a_kb Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
| rkb_case_ind ci p indices' c brs :
    OnOne2 (red1a_kb Γ) p.(pindices) indices' ->
    red1a_kb Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| rkb_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1a_kb (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1a_kb Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| rkb_case_scr ci p c c' brs :
    red1a_kb Γ c c' -> red1a_kb Γ (tCase ci p c brs) (tCase ci p c' brs)
| rkb_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1a_kb (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1a_kb Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| rkb_proj_c p u pars s c c' :
    red1a_kb Γ c c' -> red1a_kb Γ (tProj p u pars s c) (tProj p u pars s c')
| rkb_fix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1a_kb Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a_kb Γ (tFix mfix idx) (tFix mfix' idx)
| rkb_fix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1a_kb (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a_kb Γ (tFix mfix idx) (tFix mfix' idx)
| rkb_cofix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1a_kb Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1a_kb Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| rkb_cofix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1a_kb (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1a_kb Γ (tCoFix mfix idx) (tCoFix mfix' idx).


(** The assumption: typed terms are strongly normalising for [red1a_kb]. *)
Definition SN_k : Type :=
  forall Γ t A, typing Σ Γ t A -> Acc (fun u v => ∥ red1a_kb Γ v u ∥) t.

Lemma SN_k_SN : SN_k -> EngineSpec.SN Σ.
Proof.
  intros sn Γ t A ht. refine (Acc_incl _ _ _ _ t (sn Γ t A ht)). intros u v [r]. sq. exact (rkb_red1a Γ v u r).
Qed.

(** [red1a_k ⊆ red1a_kb]. *)
Fixpoint red1a_k_kb Γ t u (r : red1a_k Γ t u) {struct r} : red1a_kb Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_k Δ) l l') {struct o} : OnOne2 (red1a_kb Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (red1a_kb Δ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (red1a_k_kb _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - exact (rkb_red1a _ _ _ r).
  - exact (rkb_sing _ _ _ _ _ d r).
  - eapply rkb_quot_lift; eassumption.
  - eapply rkb_quot_ind; eassumption.
  - exact (rkb_prod_l _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_prod_r _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_lam_l _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_lam_r _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_let_d _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_let_ty _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_let_b _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_app_l _ _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_app_r _ _ _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_ind_arg _ _ _ _ _ (onone _ _ _ o)).
  - exact (rkb_construct_arg _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (rkb_case_par _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (rkb_case_ind _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (rkb_case_ret _ _ _ _ _ _ _ _ d (red1a_k_kb _ _ _ r)).
  - exact (rkb_case_scr _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - exact (rkb_case_br _ _ _ _ _ _ _ _ _ _ _ d e e0 (red1a_k_kb _ _ _ r)).
  - exact (rkb_proj_c _ _ _ _ _ _ _ (red1a_k_kb _ _ _ r)).
  - apply rkb_fix_ty. refine (OnOne2_impl o _). intros d d' [h e]. exact (rkb_red1a _ _ _ h, e).
  - apply rkb_fix_body. refine (OnOne2_impl o _). intros d d' [h e]. exact (rkb_red1a _ _ _ h, e).
  - apply rkb_cofix_ty. refine (OnOne2_impl o _). intros d d' [h e]. exact (rkb_red1a _ _ _ h, e).
  - apply rkb_cofix_body. refine (OnOne2_impl o _). intros d d' [h e]. exact (rkb_red1a _ _ _ h, e).
Defined.

(** A step of an immediate subterm is a step of the whole. *)
Lemma isub_red_kb : forall y x u, isub Σ y x -> red1a_kb (fst y) (snd y) u ->
  exists x', ∥ red1a_kb (fst x) (snd x) x' ∥ /\ isub Σ (fst y, u) (fst x, x').
Proof.
  intros y x u H R; destruct H; cbn in R |- *.
  - eexists; split; [sq; apply rkb_prod_l; exact R|constructor].
  - eexists; split; [sq; apply rkb_prod_r; exact R|constructor].
  - eexists; split; [sq; apply rkb_lam_l; exact R|constructor].
  - eexists; split; [sq; apply rkb_lam_r; exact R|constructor].
  - eexists; split; [sq; apply rkb_let_d; exact R|constructor].
  - eexists; split; [sq; apply rkb_let_ty; exact R|constructor].
  - eexists; split; [sq; apply rkb_let_b; exact R|constructor].
  - eexists; split; [sq; apply rkb_app_l; exact R|constructor].
  - eexists; split; [sq; apply rkb_app_r; exact R|constructor].
  - eexists; split; [sq; apply rkb_ind_arg; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    econstructor. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply rkb_construct_arg; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    econstructor. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply rkb_case_par; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    eapply is_case_par. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; apply rkb_case_ind; exact (lset_OnOne2 _ _ _ _ _ H R)|].
    eapply is_case_ind. exact (lset_nth _ _ _ u H).
  - eexists; split; [sq; eapply rkb_case_ret; [exact H|exact R]|].
    exact (is_case_ret Σ Γ ci mdecl idecl (set_preturn p u) c brs H).
  - eexists; split; [sq; apply rkb_case_scr; exact R|constructor].
  - eexists; split; [sq; eapply rkb_case_br; [exact H|exact H0|exact H1|exact R]|].
    rewrite (lset_firstn _ _ _ _ H0).
    exact (is_case_br Σ Γ ci mdecl idecl p c _ i {| bcontext := br.(bcontext); bbody := u |} cdecl H
      (lset_nth _ _ _ _ H0) H1).
  - eexists; split; [sq; apply rkb_proj_c; exact R|constructor].
  - eexists; split.
    + sq; apply rkb_fix_ty. refine (lset_OnOne2 _ _ _ _ (set_dtype d u) H _). split; [exact R|reflexivity].
    + exact (is_fix_ty Σ Γ _ idx i (set_dtype d u) (lset_nth _ _ _ _ H)).
  - eexists; split.
    + sq; apply rkb_fix_body. refine (lset_OnOne2 _ _ _ _ (set_dbody d u) H _). split; [exact R|reflexivity].
    + pose proof (is_fix_body Σ Γ _ idx i (set_dbody d u) (lset_nth _ _ _ _ H)) as K.
      rewrite (fix_context_lset_body _ _ _ _ H) in K. exact K.
  - eexists; split.
    + sq; apply rkb_cofix_ty. refine (lset_OnOne2 _ _ _ _ (set_dtype d u) H _). split; [exact R|reflexivity].
    + exact (is_cofix_ty Σ Γ _ idx i (set_dtype d u) (lset_nth _ _ _ _ H)).
  - eexists; split.
    + sq; apply rkb_cofix_body. refine (lset_OnOne2 _ _ _ _ (set_dbody d u) H _). split; [exact R|reflexivity].
    + pose proof (is_cofix_body Σ Γ _ idx i (set_dbody d u) (lset_nth _ _ _ _ H)) as K.
      rewrite (fix_context_lset_body _ _ _ _ H) in K. exact K.
Qed.

(** The order [⊲] over [red1a_k]: a [red1a_k] step in the same context, or an
    immediate subterm (all positions, (co)fixpoint blocks included).  It is
    included in [Red1aOrd]'s order over [red1a_kb], which is well founded on
    typed terms from [SN_k] ([isub_red_kb]). *)
Definition ostep_k (y x : cterm) : Prop := (fst y = fst x /\ ∥ red1a_k (fst x) (snd x) (snd y) ∥) \/ isub Σ y x.
Definition olt_k : cterm -> cterm -> Prop := clos_trans cterm ostep_k.
Definition ole_k : cterm -> cterm -> Prop := clos_refl_trans cterm ostep_k.

Lemma ostep_k_kb y x : ostep_k y x -> ostepR Σ red1a_kb y x.
Proof. intros [[e [r]]|h]; [left; split; [exact e|sq; exact (red1a_k_kb _ _ _ r)]|right; exact h]. Qed.

Lemma olt_k_kb y x : olt_k y x -> oltR Σ red1a_kb y x.
Proof. intros H. induction H; [apply t_step; apply ostep_k_kb; assumption|eapply t_trans; eassumption]. Qed.

Theorem Acc_sub_red_k (sn : SN_k) Γ t A : typing Σ Γ t A -> Acc olt_k (Γ, t).
Proof.
  intros ht. exact (Acc_incl _ _ _ olt_k_kb _ (sn_oltR Σ red1a_kb isub_red_kb Γ t (sn Γ t A ht))).
Qed.

Lemma olt_k_red Γ t u : ∥ red1a_k Γ t u ∥ -> olt_k (Γ, u) (Γ, t).
Proof. intros H. apply t_step. left. split; [reflexivity|exact H]. Qed.

Lemma olt_k_sub y x : isub Σ y x -> olt_k y x.
Proof. intros H. apply t_step. right. exact H. Qed.

(** [⊲] over [red1a] is included in [⊲] over [red1a_k]. *)
Lemma ostep_ostep_k y x : ostep Σ y x -> ostep_k y x.
Proof. intros [[e [r]]|h]; [left; split; [exact e|sq; apply rk_red1a; exact r]|right; exact h]. Qed.

Lemma olt_olt_k y x : olt Σ y x -> olt_k y x.
Proof. intros H. induction H; [apply t_step; apply ostep_ostep_k; assumption|eapply t_trans; eassumption]. Qed.

Lemma ole_ole_k y x : ole Σ y x -> ole_k y x.
Proof. intros H. induction H; [apply rt_step; apply ostep_ostep_k; assumption|apply rt_refl|eapply rt_trans; eassumption]. Qed.

Lemma red_olt_k Γ t u : ∥ EngineSpec.red1a Σ Γ t u ∥ -> olt_k (Γ, u) (Γ, t).
Proof. intros [r]. apply olt_k_red. sq. exact (rk_red1a Γ t u r). Qed.

(** Subject reduction of the head rule [rk_sing]: upstream's soundness of
    the irrelevant ι ([irrelevant_iota_step_comparison_sound]) and the
    conversion boundary. *)
Lemma rk_sing_typing (wfΣ : wf Σ) {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs) :
  rk_guard d -> typing Σ Γ (tCase ci p c brs) T -> typing Σ Γ (ic_reduct d) T.
Proof.
  intros [hf hg] ht.
  exact (cumul_typing wfΣ _ _ _ _ _ (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ d
    (ic_nil_fields_are_proofs d hf) hg ht)).2.
Qed.

End RedK.

Arguments red1a_k {cf gc} Σ Γ _ _.
Arguments red1a_kb {cf gc} Σ Γ _ _.
Arguments SN_k {cf gc} Σ.

(** The lazy/eager engines' assumption (plan §2.7 (iv), addendum 3): at every
    universe context of the environment, typed terms are strongly
    normalising for the kernel's reduction, and [Property1].  Its [SN]
    projection is what the existing consumers take. *)
Definition sn_k_assumptions {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Prop :=
  forall φ, ∥ SN_k (Σ.1, φ) ∥ /\ ∥ PCUICNormalInjectivity.Property1 (Σ.1, φ) ∥.

Lemma sn_k_assumptions_sn {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} :
  sn_k_assumptions Σ -> forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Proof. intros h φ. destruct (h φ) as [[sn] _]. sq. exact (SN_k_SN _ sn). Qed.

(** * F3: with constructor fields the guarded singleton step loops (plan §2.12)

    The rule as accepted before §2.12 ([rk_guard_full]: fields that are
    proofs instead of no fields) is not normalising: [ic_reduct] substitutes
    [make_projections] for the fields, and the projection [P] of a field is
    itself an irrelevant singleton match on the same scrutinee, with a
    constant motive and the field's variable as branch body.  Its own guard
    holds (both sides are β-redexes of the constant motive) and its own
    reduct is [P] again ([projection_fixpoint]).  So no relation containing
    the unrestricted step is well founded on typed terms as soon as one
    typed irrelevant singleton match with a field exists
    ([full_singleton_not_wf]).  The kernel inverts argument-less
    constructors only, which is [rk_guard]. *)
Section Projections.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Definition rk_guard_full {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) : Type :=
  (constructor_fields_are_proofs d.(ic_cdecl) = true) ×
  cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d) (tSort p.(psort)).

Lemma make_projections_app ci c pars inds u pctx bctx ctx pre Δ :
  ∑ Q, (make_projections ci c pars inds u pctx bctx ctx (pre ++ Δ) =
    Q ++ make_projections ci c pars inds u pctx bctx ctx Δ) × (#|Q| = context_assumptions pre).
Proof.
  induction pre as [|[na [b|] A s] pre [Q [e l]]]; cbn.
  - exists []. split; reflexivity.
  - exists Q. split; assumption.
  - eexists (_ :: Q). split; [rewrite e; reflexivity|cbn; lia].
Qed.

Lemma extended_subst_alpha Δ Δ' n :
  eq_context_upto_names Δ Δ' -> extended_subst Δ n = extended_subst Δ' n.
Proof.
  intros h. revert n. induction h as [|d d' Δ Δ' hd h ih]; intros n; [reflexivity|].
  pose proof (All2_length h) as hl.
  pose proof (eq_context_upto_names_context_assumptions _ _ h) as ha.
  destruct hd; cbn; rewrite ih; [reflexivity|].
  now rewrite ha.
Qed.

Lemma make_projections_alpha ci c pars inds u pctx bctx ctx Δ Δ' :
  eq_context_upto_names Δ Δ' ->
  make_projections ci c pars inds u pctx bctx ctx Δ = make_projections ci c pars inds u pctx bctx ctx Δ'.
Proof.
  induction 1 as [|d d' Δ Δ' hd h ih]; [reflexivity|].
  destruct hd; cbn; rewrite ih; [|reflexivity].
  unfold expand_lets, expand_lets_k.
  now rewrite (extended_subst_alpha _ _ _ h), (All2_length h),
    (eq_context_upto_names_context_assumptions _ _ h).
Qed.

Lemma context_subst_split_nth {Ξ args σ pre na sd A rest Q P R} :
  context_subst Ξ args σ -> Ξ = pre ++ vass na sd A :: rest ->
  args = List.rev (Q ++ P :: R) -> #|R| = context_assumptions rest ->
  nth_error σ #|pre| = Some P.
Proof.
  intros h -> -> hR.
  destruct (context_subst_app h) as [_ h2].
  cbn [context_assumptions decl_body vass] in h2.
  rewrite List.rev_app_distr in h2. cbn [List.rev] in h2.
  rewrite firstn_app, List.length_app, List.length_rev in h2. cbn [length] in h2.
  rewrite firstn_all2 in h2 by (rewrite List.length_app, List.length_rev; cbn; lia).
  replace (S (context_assumptions rest) - (#|R| + 1)) with 0 in h2 by lia.
  rewrite firstn_O, app_nil_r in h2.
  rewrite <- (Nat.add_0_r #|pre|), <- nth_error_skipn.
  remember (List.rev R ++ [P]) as args' eqn:ea.
  depelim h2. match goal with H : skipn _ _ = _ |- _ => rewrite H end.
  apply app_inj_tail in ea as [_ ->]. reflexivity.
Qed.

(** The witness of F3.  For any typed irrelevant singleton match whose
    constructor's fields are proofs, and any field (an assumption at depth
    [#|pre|] of the branch context), the projection [P] of that field — the
    element of [d]'s own reduct arguments [projs] at position
    [context_assumptions pre] — is a typed irrelevant singleton match with
    data [dP], satisfies the unrestricted guard, and is its own reduct. *)
Theorem projection_fixpoint {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs)
    pre na sd A rest :
  constructor_fields_are_proofs d.(ic_cdecl) = true ->
  typing Σ Γ (tCase ci p c brs) T ->
  (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1 =
    pre ++ vass na sd A :: rest ->
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let cbty := case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl) in
  let projs := make_projections ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    (cstr_branch_context ci.(ci_ind) d.(ic_mdecl) d.(ic_cdecl)) cbty.1 cbty.1 in
  ∑ pP brP (dP : irrelevant_case_data Σ Γ ci_br pP c [brP]) X,
    (nth_error projs (context_assumptions pre) = Some (tCase ci_br pP c [brP])) ×
    typing Σ Γ (tCase ci_br pP c [brP]) X × typing Σ Γ X (tSort sSProp) ×
    rk_guard_full dP ×
    (ic_reduct dP = tCase ci_br pP c [brP]) ×
    (* the same data, certified (upstream's [dn_iota_irrel]) *)
    ∑ cdP : PCUICNormalCertificate.TypingCertificates.irrelevant_case_data Σ Γ ci_br pP c [brP],
      (PCUICNormalCertificate.TypingCertificates.ic_sort cdP = sSProp) ×
      (PCUICNormalCertificate.TypingCertificates.ic_cdecl cdP = d.(ic_cdecl)) ×
      (PCUICNormalCertificate.TypingCertificates.ic_reduct cdP = tCase ci_br pP c [brP]).
Proof.
  intros hfields ht hsplit ci_br cbty projs.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hside hb]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  set (md := d.(ic_mdecl)) in *. set (id := d.(ic_idecl)) in *.
  set (cd := d.(ic_cdecl)) in *. set (br := d.(ic_branch)) in *.
  assert (hcd : nth_error id.(ind_ctors) 0 = Some cd)
    by (unfold id, cd; rewrite (ic_one_constructor d); reflexivity).
  assert (hbr : nth_error brs 0 = Some br) by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  pose proof (hrel := ic_relevance d). pose proof (helim := ic_elimination d).
  destruct hb as [_ hb].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hbr) as [cd' [hcd' hbranch]].
  rewrite hcd in hcd'. injection hcd' as <-.
  destruct hbranch as [ha [hw [hbody hbodysort]]].
  set (predctx := case_predicate_context ci md id p) in *.
  set (cbctx := (case_branch_type ci md id p br (case_motive predctx p) 0 cd).1) in *.
  assert (hsplit' : cbctx = pre ++ vass na sd A :: rest) by exact hsplit.
  (* the field is a proof *)
  pose proof (hpr := irrelevant_branch_fields (p := p) hd hrel helim hcd hfields ha).
  change (assumptions_prop cbctx) in hpr. rewrite hsplit' in hpr.
  apply Forall_app in hpr as [_ hpr].
  assert (esd : sd = sSProp) by exact (Forall_inv hpr eq_refl). subst sd.
  pose proof (hpr0 := Forall_inv_tail hpr).
  (* the projections of the outer fields *)
  destruct (projections_subslet (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw hbodysort
    rest (pre ++ [vass na sSProp A]) ltac:(rewrite <- app_assoc; exact hsplit')) as [s [hcs hsub]].
  assert (hA : Σ ;;; Γ ,,, rest |- A : tSort sSProp).
  { pose proof (hw' := hw). change (wf_local Σ (Γ ,,, cbctx)) in hw'.
    rewrite hsplit' in hw'. unfold app_context in hw'. rewrite <- app_assoc in hw'.
    exact (unlift_TypUniv (All_local_env_tip (All_local_env_app_inv hw').1).2). }
  set (X := subst0 s A).
  assert (hX : Σ ;;; Γ |- X : tSort sSProp) by exact (substitution (Δ := []) hsub hA).
  pose proof (hPt := projection_field_typing (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw
    hbodysort pre rest na A s hsplit' hpr0 hsub hA).
  set (bctx := cstr_branch_context ci md cd) in *.
  set (pP := projection_predicate (ci := ci) (md := md) (id := id) (p := p) X sSProp).
  set (brP := mk_branch bctx (tRel #|pre|)).
  set (P := tCase ci_br pP c [brP]).
  set (prj := make_projections ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) bctx cbctx).
  (* [P] is the projection of the field in [d]'s reduct *)
  assert (hwp : wf_predicate md id p) by (destruct hside; assumption).
  assert (eP : prj (vass na sSProp A :: rest) = P :: prj rest).
  { unfold prj. cbn [make_projections decl_body decl_type decl_sort vass].
    pose proof (ex := context_subst_subst_expand_lets _ _ _ A 0 hcs).
    rewrite List.rev_involutive in ex.
    assert (e1 : #|cbctx| - S #|rest| = #|pre|) by (rewrite hsplit', length_app; cbn; lia).
    rewrite e1. unfold P, pP, brP, projection_predicate, X. rewrite ex.
    rewrite (case_predicate_context_length (ci := ci) hwp). reflexivity. }
  destruct (make_projections_app ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) bctx cbctx pre
    (vass na sSProp A :: rest)) as [Q [eQ lQ]].
  rewrite <- hsplit' in eQ. change (projs = Q ++ prj (vass na sSProp A :: rest)) in eQ.
  rewrite eP in eQ.
  assert (hnth : nth_error projs (context_assumptions pre) = Some P).
  { rewrite eQ, nth_error_app2, lQ, Nat.sub_diag by lia. reflexivity. }
  (* its data *)
  assert (hncc : normal_case_constraints Σ ci_br pP pP.(psort) md id).
  { destruct (ic_constraints d). constructor; try assumption; [apply helim|reflexivity|reflexivity]. }
  assert (hbc : eq_context_upto_names brP.(bcontext) (cstr_branch_context ci_br.(ci_ind) md cd))
    by reflexivity.
  pose (dP := @Build_irrelevant_case_data cf Σ Γ ci_br pP c [brP] md id cd brP
    hd hrel helim (ic_one_constructor d) eq_refl hncc hbc).
  (* its branch context, the two sides of its guard *)
  set (canonctx := inst_case_context p.(pparams) p.(puinst) bctx).
  assert (hctx : (case_branch_result ci_br md id pP brP cd).1 = canonctx)
    by exact (projection_branch_context (ci := ci) (md := md) (id := id) (cd := cd) (p := p) X sSProp (tRel #|pre|)).
  destruct (projection_branch_constant (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw hbodysort
    X sSProp (tRel #|pre|) hX) as [hbt hbeta].
  pose proof (hside' := projection_side_conditions (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw
    hbodysort X).
  pose proof (hi := case_predicate_ctx_inst (wfΣ := wfΣ) (ci := ci_br) (p := pP) (typing_wf_local hc) hd hside' hc).
  assert (hwp' : wf_local Σ (Γ ,,, predctx)) by (destruct hside; assumption).
  destruct (annotated_constant_application (wfΣ := wfΣ) hwp' hi hX) as [hct hcst].
  pose proof (hwc := typing_wf_local hbt).
  pose proof (hl := weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := canonctx) hwc
    (wf_local_closed_context (typing_wf_local hc)) hcst).
  (* its reduct is itself *)
  assert (hred : iota_red 0 pP (List.rev (make_projections ci_br c p.(pparams) p.(pindices) p.(puinst)
      p.(pcontext) bctx canonctx canonctx)) brP = P).
  { pose proof (hal := canonical_branch_alpha (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw hbodysort).
    change (eq_context_upto_names cbctx canonctx) in hal.
    rewrite (make_projections_ctx_length _ _ _ _ _ _ _ canonctx cbctx) by (symmetry; exact (All2_length hal)).
    rewrite <- (make_projections_alpha _ _ _ _ _ _ _ _ _ _ hal).
    change (iota_red 0 pP (List.rev projs) brP = P).
    destruct (projections_subslet (wfΣ := wfΣ) hd hcd hrel helim hfields hc hside ha hw hbodysort
      cbctx [] eq_refl) as [σ [hσ _]].
    change (context_subst cbctx (List.rev projs) σ) in hσ.
    pose proof (hn := context_subst_split_nth hσ hsplit' (f_equal (@List.rev _) eQ)
      ltac:(unfold prj; rewrite make_projections_length; reflexivity)).
    pose proof (ex := context_subst_subst_expand_lets _ _ _ (tRel #|pre|) 0 (context_subst_alpha hal hσ)).
    rewrite List.rev_involutive in ex.
    unfold iota_red. cbn [skipn]. rewrite List.rev_involutive.
    change (subst0 projs (expand_lets_k canonctx 0 (tRel #|pre|)) = P).
    rewrite <- ex. cbn [subst]. rewrite Nat.sub_0_r, hn. apply lift0_id. }
  exists pP, brP, dP, X. refine (hnth, (hPt, (hX, (_, (_, _))))).
  - (* the guard *)
    split; [exact hfields|].
    unfold ic_context, ic_left, ic_right, case_comparison_left. cbn [ic_mdecl ic_idecl ic_cdecl ic_branch dP].
    rewrite hctx.
    eapply cumul_Trans; [exact (wf_local_closed_context hwc)|exact hl|].
    apply cumul_Sym. exact hbeta.
  - (* the reduct *)
    unfold ic_reduct. cbv zeta. cbn [ic_mdecl ic_idecl ic_cdecl ic_branch dP].
    rewrite hctx. exact hred.
  - (* certified *)
    pose proof (ComputationalSoundness.annotated_ind_is_irrelevant wfΣ hd hrel
      (projT2 (annotated_typing_boundary hc))) as hirl.
    assert (hPc : Σ ;;; Γ |- P : case_result_type ci_br md id pP pP.(pindices) c).
    { eapply type_Cumul; [exact hPt|exact hct|]. apply cumul_Sym. exact hcst. }
    assert (hwc' : wf_local Σ (Γ ,,, (case_branch_result ci_br md id pP brP cd).1)) by (rewrite hctx; exact hwc).
    assert (hlt : Σ ;;; Γ ,,, (case_branch_result ci_br md id pP brP cd).1 |-
      case_comparison_left ci_br md id pP brP cd pP.(pindices) c : tSort sSProp).
    { unfold case_comparison_left. rewrite hctx.
      exact (weakening Σ Γ canonctx _ (tSort sSProp) wfΣ hwc hct). }
    assert (hrt : Σ ;;; Γ ,,, (case_branch_result ci_br md id pP brP cd).1 |-
      (case_branch_result ci_br md id pP brP cd).2 : tSort sSProp) by (rewrite hctx; exact hbt).
    exists (@PCUICNormalCertificate.TypingCertificates.Build_irrelevant_case_data cf gc Σ Γ ci_br pP c [brP] md id cd brP sSProp
      hd hrel helim hc hirl (ic_one_constructor d) eq_refl hPc hwc' hlt hrt).
    refine (eq_refl, (eq_refl, _)).
    unfold PCUICNormalCertificate.TypingCertificates.ic_reduct. cbv zeta. cbn [PCUICNormalCertificate.TypingCertificates.ic_mdecl PCUICNormalCertificate.TypingCertificates.ic_idecl
      PCUICNormalCertificate.TypingCertificates.ic_cdecl PCUICNormalCertificate.TypingCertificates.ic_branch].
    rewrite hctx. exact hred.
Qed.

Lemma not_Acc_self {A} (R : A -> A -> Prop) x : R x x -> ~ Acc R x.
Proof. intros r a. induction a as [x _ ih]. exact (ih x r r). Qed.

(** No relation containing the unrestricted step is well founded on typed
    terms (in particular not [red1a_k] with [rk_guard_full], the rule of
    a7150e583), as soon as one typed irrelevant singleton match whose
    constructor has a proof field exists — e.g. [match h return A with
    sconj a b => a end] for [Inductive sAnd (A B : SProp) : SProp :=
    sconj : A -> B -> sAnd A B]. *)
Corollary full_singleton_not_wf {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs)
    pre na sd A rest :
  constructor_fields_are_proofs d.(ic_cdecl) = true ->
  typing Σ Γ (tCase ci p c brs) T ->
  (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1 =
    pre ++ vass na sd A :: rest ->
  forall R : context -> term -> term -> Type,
  (forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs),
    rk_guard_full d -> R Γ (tCase ci p c brs) (ic_reduct d)) ->
  ~ (forall Γ t A, typing Σ Γ t A -> Acc (fun u v => ∥ R Γ v u ∥) t).
Proof.
  intros hf ht hs R hR sn.
  destruct (projection_fixpoint d pre na sd A rest hf ht hs)
    as [pP [brP [dP [X [_ [hPt [_ [hg [he _]]]]]]]]].
  pose proof (r := hR _ _ _ _ _ dP hg). rewrite he in r.
  exact (not_Acc_self _ _ (sq r) (sn _ _ _ hPt)).
Qed.

(** Upstream's normalisation judgement has the same one-step loop
    ([dn_iota_irrel] on the certified data of [P]) — but it does NOT make
    [DeepNormalizationIn] unsatisfiable through [P]: [P]'s type is a strict
    proposition, and a certificate of a term at a type of sort [SProp] is
    [dn_normal_proof] and nothing else ([deep_normal_sprop]): it never
    reduces the term.  [projection_normal]: under [DeepNormalizationIn], [P]
    is normalised at its type, to [nfProof]. *)
Lemma deep_normal_sprop {Γ t n A nA} :
  PCUICNormalCertificate.TypingCertificates.deep_normal Σ Γ t n A nA sSProp -> n = nfProof nA.
Proof. intros h. depelim h; [discriminate|reflexivity]. Qed.

Corollary projection_normal {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs)
    pre na sd A rest :
  constructor_fields_are_proofs d.(ic_cdecl) = true ->
  typing Σ Γ (tCase ci p c brs) T ->
  (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1 =
    pre ++ vass na sd A :: rest ->
  ∑ ci' pP brP X, let P := tCase ci' pP c [brP] in
    typing Σ Γ P X × typing Σ Γ X (tSort sSProp) ×
    (* the certified loop *)
    (∑ cdP : PCUICNormalCertificate.TypingCertificates.irrelevant_case_data Σ Γ ci' pP c [brP],
      forall nl nr,
      PCUICNormalCertificate.TypingCertificates.deep_type Σ
        (PCUICNormalCertificate.TypingCertificates.ic_context cdP)
        (PCUICNormalCertificate.TypingCertificates.ic_left cdP) nl sSProp ->
      PCUICNormalCertificate.TypingCertificates.deep_type Σ
        (PCUICNormalCertificate.TypingCertificates.ic_context cdP)
        (PCUICNormalCertificate.TypingCertificates.ic_right cdP) nr sSProp ->
      normal_form_eqb Σ nl nr = true ->
      PCUICNormalCertificate.TypingCertificates.certified_derivation Σ (nj_step Γ P P)) ×
    (* and its normalisation, which does not step *)
    (PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ ->
      ∑ nX, PCUICNormalCertificate.TypingCertificates.deep_normal Σ Γ P (nfProof nX) X nX sSProp).
Proof.
  intros hf ht hs.
  destruct (projection_fixpoint d pre na sd A rest hf ht hs)
    as [pP [brP [dP [X [_ [hPt [hX [_ [_ [cdP [es [ecd er]]]]]]]]]]]].
  exists (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant), pP, brP, X. refine (hPt, (hX, (_, _))).
  - exists cdP. intros nl nr hl hr hg.
    assert (hl' : PCUICNormalCertificate.TypingCertificates.certified_derivation Σ
      (nj_type (PCUICNormalCertificate.TypingCertificates.ic_context cdP)
        (PCUICNormalCertificate.TypingCertificates.ic_left cdP) nl
        (PCUICNormalCertificate.TypingCertificates.ic_sort cdP))) by (rewrite es; exact hl).
    assert (hr' : PCUICNormalCertificate.TypingCertificates.certified_derivation Σ
      (nj_type (PCUICNormalCertificate.TypingCertificates.ic_context cdP)
        (PCUICNormalCertificate.TypingCertificates.ic_right cdP) nr
        (PCUICNormalCertificate.TypingCertificates.ic_sort cdP))) by (rewrite es; exact hr).
    assert (hg' : normal_case_guard Σ (PCUICNormalCertificate.TypingCertificates.ic_cdecl cdP) nl nr = true)
      by (apply normal_case_guard_intro; [rewrite ecd; exact hf|exact hg]).
    pose proof (PCUICNormalCertificate.TypingCertificates.dn_iota_irrel Σ _ _ _ _ _ cdP nl nr hl' hr' hg') as h.
    rewrite er in h. exact h.
  - intros hn.
    destruct (PCUICNormalCertificate.TypingCertificates.deep_type_normalization_in (Σ := Σ) hPt hX)
      as [nX [n hn']].
    pose proof (deep_normal_sprop hn') as ->. exists nX. exact hn'.
Qed.

End Projections.
