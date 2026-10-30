(* Distributed under the terms of the MIT license. *)
(** * TemplateRedNb.v — [red1t_cnb], the non-block fragment of [TemplateRed.red1t_cnb]
      (W2-WIRING-PLAN §3 item 1, packet F1b / urp-cnb)

    [red1t_cnb] is [red1t_cnb] without the four block congruences ([rt_fix_ty], [rt_fix_body],
    [rt_cofix_ty], [rt_cofix_body]) and without [rt_cofix_proj]: the erased image of
    [Red1aNb.red1a_nb] restricted to cofixpoint-free steps.  It is what [ILRed.cred_nb] reflects
    into ([LazyReflectNb]) and what [OriginSyntacticNb] lifts to [red1a_nb].

    [rt_cofix_proj] is dropped (the plan kept it): [cred_nb] never produces it (the reflection
    excludes cofixpoint leaves, [LazyReflectNb.HNoCofix]), and C0 removes the cofixpoint
    material; the copy is thereby cofixpoint-free.  The constructors are named [rtn_*] after the
    [rt_*] they copy, with the same arguments. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import TemplateRed.


Local Open Scope type_scope.

Section Red1tCnb.
Context (Σ : E.global_declarations).

Inductive red1t_cnb (Γ : E.context) : T.term -> T.term -> Type :=
(** β ([ra_beta]) through a flattened spine. *)
| rtn_beta na A b a args :
    red1t_cnb Γ (T.tApp (T.tLambda na A b) (a :: args)) (T.mkApps (T.subst0 [a] b) args)
(** ζ ([ra_zeta]). *)
| rtn_zeta na b A t :
    red1t_cnb Γ (T.tLetIn na b A t) (T.subst0 [b] t)
(** δ of a let-bound variable ([ra_rel]). *)
| rtn_rel i d body :
    nth_error Γ i = Some d -> d.(B.decl_body) = Some body ->
    red1t_cnb Γ (T.tRel i) (T.lift (S i) 0 body)
(** δ of a constant ([ra_delta]). *)
| rtn_delta c u cb body :
    tred_constant Σ c = Some cb -> cb.(E.cst_body) = Some body ->
    red1t_cnb Γ (T.tConst c u) (subst_instance u body)
(** ι on a relevant inductive ([ra_iota]); no instance check. *)
| rtn_iota ci p c u args brs md id cd br fields values :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    id.(E.ind_relevance) = Relevant ->
    nth_error id.(E.ind_ctors) c = Some cd ->
    nth_error brs c = Some br ->
    tred_branch_context ci.(ci_ind) md cd p.(T.puinst) p.(T.pparams) br.(T.bcontext) = Some fields ->
    ci.(ci_npar) <= List.length args ->
    tred_context_values fields (skipn ci.(ci_npar) args) = Some values ->
    red1t_cnb Γ (T.tCase ci p (T.mkApps (T.tConstruct ci.(ci_ind) c u) args) brs)
            (T.subst0 values br.(T.bbody))
(** fix unfolding on a constructor argument of relevant type ([ra_fix]). *)
| rtn_fix mfix idx args narg fn arg :
    tred_unfold false mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    tred_isConstruct_app arg = true ->
    tred_fix_relevance mfix idx = Some Relevant ->
    red1t_cnb Γ (T.tApp (T.tFix mfix idx) args) (T.mkApps fn args)
(** projection of a constructor ([ra_proj]). *)
| rtn_proj p u args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    red1t_cnb Γ (T.tProj p (T.mkApps (T.tConstruct p.(proj_ind) 0 u) args)) arg

(** Congruences. *)
| rtn_prod_l na A A' B :
    red1t_cnb Γ A A' -> red1t_cnb Γ (T.tProd na A B) (T.tProd na A' B)
| rtn_prod_r na A B B' :
    red1t_cnb (E.vass na A :: Γ) B B' -> red1t_cnb Γ (T.tProd na A B) (T.tProd na A B')
| rtn_lam_l na A A' t :
    red1t_cnb Γ A A' -> red1t_cnb Γ (T.tLambda na A t) (T.tLambda na A' t)
| rtn_lam_r na A t t' :
    red1t_cnb (E.vass na A :: Γ) t t' -> red1t_cnb Γ (T.tLambda na A t) (T.tLambda na A t')
| rtn_let_d na b b' A t :
    red1t_cnb Γ b b' -> red1t_cnb Γ (T.tLetIn na b A t) (T.tLetIn na b' A t)
| rtn_let_ty na b A A' t :
    red1t_cnb Γ A A' -> red1t_cnb Γ (T.tLetIn na b A t) (T.tLetIn na b A' t)
| rtn_let_b na b A t t' :
    red1t_cnb (E.vdef na b A :: Γ) t t' -> red1t_cnb Γ (T.tLetIn na b A t) (T.tLetIn na b A t')
(** The head of a spine ([ra_app_l] along the spine). *)
| rtn_app_l f f' args :
    red1t_cnb Γ f f' -> red1t_cnb Γ (T.tApp f args) (T.mkApps f' args)
(** An argument of a spine: [ra_app_r], and [ra_ind_arg]/[ra_construct_arg]
    (the erasure of a saturated node is an application spine). *)
| rtn_app_r f l1 a a' l2 :
    red1t_cnb Γ a a' -> red1t_cnb Γ (T.tApp f (l1 ++ a :: l2)) (T.tApp f (l1 ++ a' :: l2))
| rtn_case_par ci p l1 a a' l2 c brs :
    p.(T.pparams) = l1 ++ a :: l2 -> red1t_cnb Γ a a' ->
    red1t_cnb Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_pparams p (l1 ++ a' :: l2)) c brs)
| rtn_case_ind ci p l1 a a' l2 c brs :
    p.(T.pinvert) = Some (l1 ++ a :: l2) -> red1t_cnb Γ a a' ->
    red1t_cnb Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_pinvert p (l1 ++ a' :: l2)) c brs)
| rtn_case_ret ci p md id Δ ret' c brs :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    tred_predicate_context ci md id p = Some Δ ->
    red1t_cnb (Δ ++ Γ) p.(T.preturn) ret' ->
    red1t_cnb Γ (T.tCase ci p c brs) (T.tCase ci (tred_set_preturn p ret') c brs)
| rtn_case_scr ci p c c' brs :
    red1t_cnb Γ c c' -> red1t_cnb Γ (T.tCase ci p c brs) (T.tCase ci p c' brs)
| rtn_case_br ci p c l1 br b' l2 md id cd Δ :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    nth_error id.(E.ind_ctors) (List.length l1) = Some cd ->
    tred_branch_context ci.(ci_ind) md cd p.(T.puinst) p.(T.pparams) br.(T.bcontext) = Some Δ ->
    red1t_cnb (Δ ++ Γ) br.(T.bbody) b' ->
    red1t_cnb Γ (T.tCase ci p c (l1 ++ br :: l2))
      (T.tCase ci p c (l1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b' |} :: l2))
| rtn_proj_c p c c' :
    red1t_cnb Γ c c' -> red1t_cnb Γ (T.tProj p c) (T.tProj p c').

(** The inclusion: every [red1t_cnb] step is a [red1t] step. *)
Lemma red1t_cnb_red1t Γ t u : red1t_cnb Γ t u -> red1t Σ Γ t u.
Proof.
  induction 1.
  all: first [ econstructor; eassumption | econstructor; eauto ].
Qed.

End Red1tCnb.
