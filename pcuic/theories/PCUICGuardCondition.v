(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv PCUICOnOne.

(* AXIOM postulate correctness of the guard condition checker *)

Definition tFixCoFix (b:FixCoFix) := match b with Fix => tFix | CoFix => tCoFix end.

Definition nl_mfix (mfix : mfixpoint) := map (map_def_anon nl nl) mfix.

(* A definition's recorded sort moves under a universe instance, as it does in
   [subst_instance_constr] at [tFix], so this is [map_def_su]: the axiom below
   has to speak about the mfixpoint the instantiation of a [tFix] node actually
   contains. *)
Definition subst_instance_mfix (mfix : mfixpoint) u :=
  map (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u)) mfix.

Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (List.length mfix) σ))) mfix.

Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.

(* [guard_red1] of upstream MetaRocq was stated with [red1], which lives in
   the legacy [PCUICReduction.v], out of this branch.  It is restored below,
   stated with [red1_guard], a self-contained one-step reduction on annotated
   terms. *)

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

Class GuardCheckerCorrect `{checker_flags} :=
{
  guard_eq_term b Σ Γ mfix mfix' idx :
    upto_names (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
    guard b Σ Γ mfix ->
    guard b Σ Γ mfix' ;

  (* Stability along LOOKUP AGREEMENT rather than along [extends].  A guard
     condition reads the environment only to look declarations up, so it is
     stable under any environment that answers those lookups the same way and
     declares at least as much; every concrete checker satisfies that.  The
     weaker relation is what the ARITIES environments satisfy, and a constructor's
     type, its arguments and its indices are typed there, so weakening an
     [on_global_decl] needs the axiom at this shape.  [extends] does not do: its
     declaration component compares whole [lookup_globals] lists, and putting the
     same declaration in front of both sides makes the target's list at that name
     gain an entry. *)
  guard_extends b (Σ Σ':global_env_ext) Γ mfix :
    lookup_agree Σ.1 Σ'.1 ->
    guard b Σ Γ mfix ->
    guard b Σ' Γ mfix ;

  (* Finishing a block replaces its non-eliminable arity view with the
     checked declaration. The checker must not rely on the absence of its
     constructors while checking terms in the arity environment. *)
  guard_complete b (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md ->
    guard b (arities_env Σ kn md) Γ mfix ->
    guard b Σ Γ mfix ;

  guard_context_cumulativity `{checker_flags} b Σ Γ Γ' mfix :
    All2_fold (cumul_decls (cumulSpec0 typing)
                (fun Σ => compare_sort Σ Conv) Σ) Γ' Γ ->
    guard b Σ Γ mfix ->
    guard b Σ Γ' mfix ;

  guard_subst_instance `{checker_flags} b Σ Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    guard b Σ Γ mfix ->
    guard b (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  guard_inst `{checker_flags} b Σ Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ ->
    guard b Σ Δ mfix ->
    guard b Σ Γ (inst_mfix mfix σ) ;

  guard_rename `{checker_flags} b P Σ Γ Δ mfix f :
    urenaming P Γ Δ f ->
    guard b Σ Γ mfix ->
    guard b Σ Δ (rename_mfix mfix f) ;

  (* The guard is preserved under one reduction step in a fix/cofix block
     (cf. upstream MetaRocq [guard_red1]).  Required by [lazy/] OriginTyped:
     [cumul_Fix]/[cumul_CoFix] carry the guard of the reduced block, so the
     congruence of a step inside a block needs it. *)
  guard_red1 b Σ Γ mfix mfix' idx :
    red1_guard Σ Γ (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
    guard b Σ Γ mfix ->
    guard b Σ Γ mfix' ;

}.

Axiom guard_checking_correct : forall `{checker_flags}, GuardCheckerCorrect.
#[global] Existing Instance guard_checking_correct.

Definition fix_guard_eq_term `{checker_flags} := guard_eq_term Fix.
Definition fix_guard_subst_instance `{checker_flags} := guard_subst_instance Fix.
Definition fix_guard_complete `{checker_flags} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.
Definition fix_guard_inst `{checker_flags} := guard_inst Fix.
Definition fix_guard_rename `{checker_flags} := guard_rename Fix.
Definition fix_guard_red1 `{checker_flags} := guard_red1 Fix.

Definition cofix_guard_eq_term `{checker_flags} := guard_eq_term CoFix.
Definition cofix_guard_subst_instance `{checker_flags} := guard_subst_instance CoFix.
Definition cofix_guard_complete `{checker_flags} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
Definition cofix_guard_inst `{checker_flags} := guard_inst CoFix.
Definition cofix_guard_rename `{checker_flags} := guard_rename CoFix.
Definition cofix_guard_red1 `{checker_flags} := guard_red1 CoFix.
