(* Distributed under the terms of the MIT license. *)
(** One reduction step on annotated terms, and [guard_red1_stable]: the guard
    and the typing of its obligations are preserved along it.  Upstream
    MetaRocq's [guard_red1] was a field of [GuardCheckerCorrect]; on this
    branch [GuardCheckerCorrect] is proved for concrete guards
    ([safechecker/theories/GuardChecker]), so the stability is a separate
    proposition, assumed by the value engines of [lazy/] as part of their
    engine assumptions (a certificate hypothesis, like [SN_k]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICOnOne.

(** ** One reduction step, for the guard's stability

    One step of reduction anywhere in an annotated term: every contraction
    rule of [cumulSpec0] with its syntactic side conditions (the declared
    relevance for iota, the recorded relevance of the recursive argument for
    fix unfolding; no cofix-case rule), closed under every position that the
    erasure to Template keeps, with the binder contexts of [cumulSpec0]'s
    congruences.  It is the relation [red1a] of [lazy/theories/EngineSpec.v]
    rule for rule (that file is downstream and cannot be imported here); the
    lazy engine's typed origin lemma ([lazy/theories/OriginTyped.v]) embeds
    [red1a] into it.  No typing premise. *)
Inductive red1_guard (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| rg_beta na sA sB A B na' sA' sB' A' B' t a :
    red1_guard Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a})
| rg_zeta na sA a A t B :
    red1_guard Σ Γ (tLetIn na sA a A t B) (t {0 := a})
| rg_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
    red1_guard Σ Γ (tRel i) (lift0 (S i) body)
| rg_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    red1_guard Σ Γ (tConst c u) body@[u]
| rg_iota ci mdecl idecl c u args p brs br :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    red1_guard Σ Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
            (iota_red ci.(ci_npar) p args br)
| rg_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    red1_guard Σ Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| rg_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    red1_guard Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
            (tProj p u pars s (mkApps fn args))
| rg_proj p u pars s u' args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    red1_guard Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
| rg_prod_l na sA sB A A' B :
    red1_guard Σ Γ A A' -> red1_guard Σ Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| rg_prod_r na sA sB A B B' :
    red1_guard Σ (Γ ,, vass na sA A) B B' ->
    red1_guard Σ Γ (tProd na sA sB A B) (tProd na sA sB A B')
| rg_lam_l na sA sB A A' B t :
    red1_guard Σ Γ A A' ->
    red1_guard Σ Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| rg_lam_r na sA sB A B t t' :
    red1_guard Σ (Γ ,, vass na sA A) t t' ->
    red1_guard Σ Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| rg_let_d na sA a a' A t B :
    red1_guard Σ Γ a a' -> red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| rg_let_ty na sA a A A' t B :
    red1_guard Σ Γ A A' -> red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| rg_let_b na sA a A t t' B :
    red1_guard Σ (Γ ,, vdef na sA a A) t t' ->
    red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| rg_app_l na sA sB A B f f' a :
    red1_guard Σ Γ f f' -> red1_guard Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| rg_app_r na sA sB A B f a a' :
    red1_guard Σ Γ a a' -> red1_guard Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| rg_ind_arg ind u args args' :
    OnOne2 (red1_guard Σ Γ) args args' -> red1_guard Σ Γ (tInd ind u args) (tInd ind u args')
| rg_construct_arg ind k u args args' :
    OnOne2 (red1_guard Σ Γ) args args' ->
    red1_guard Σ Γ (tConstruct ind k u args) (tConstruct ind k u args')
| rg_case_par ci p params' c brs :
    OnOne2 (red1_guard Σ Γ) p.(pparams) params' ->
    red1_guard Σ Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
| rg_case_ind ci p indices' c brs :
    OnOne2 (red1_guard Σ Γ) p.(pindices) indices' ->
    red1_guard Σ Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| rg_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1_guard Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1_guard Σ Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| rg_case_scr ci p c c' brs :
    red1_guard Σ Γ c c' -> red1_guard Σ Γ (tCase ci p c brs) (tCase ci p c' brs)
| rg_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1_guard Σ (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1_guard Σ Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| rg_proj_c p u pars s c c' :
    red1_guard Σ Γ c c' -> red1_guard Σ Γ (tProj p u pars s c) (tProj p u pars s c')
| rg_fix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1_guard Σ Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1_guard Σ Γ (tFix mfix idx) (tFix mfix' idx)
| rg_fix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1_guard Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1_guard Σ Γ (tFix mfix idx) (tFix mfix' idx)
| rg_cofix_ty mfix mfix' idx :
    OnOne2 (fun d d' => red1_guard Σ Γ d.(dtype) d'.(dtype) ×
      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
      mfix mfix' ->
    red1_guard Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| rg_cofix_body mfix mfix' idx :
    OnOne2 (fun d d' => red1_guard Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
      mfix mfix' ->
    red1_guard Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx).


(** ** Stability of the guard along one step

    A step inside a guarded (co)fixpoint block gives a guarded block, and for
    fixpoints the obligations of the reduced block are typed when those of
    the original block are ([type_Fix], [cumul_Fix]). *)
Definition guard_red1_stable {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  forall Γ mfix mfix' idx,
    (red1_guard Σ Γ (tFix mfix idx) (tFix mfix' idx) -> fix_guard Σ Γ mfix ->
      fix_guard Σ Γ mfix' ×
      (All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix'))) ×
    (red1_guard Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx) -> cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix').

(** The stability of the guard in every well-formed environment, as a class:
    the value engines of [lazy/] take it next to [GuardCheckerCorrect]
    (squashed, as a part of their engine assumptions). *)
Class GuardRed1Stable {cf : checker_flags} {gc : GuardChecker} : Type :=
  guard_red1_stability : forall Σ : global_env_ext, wf Σ -> guard_red1_stable Σ.
