(* Distributed under the terms of the MIT license. *)
(** * Red1aNb.v — the steps outside every (co)fixpoint block, and their subject reduction (W-PLAN §4.4, packet W0)

    Taken from branch [urp-g2] (guard packet G1/G2, [TypedModBlocks.v] §1 and §1b, [Red1aK.v]'s
    [red1a_kn], [Red1aKTyping.v]'s [red1a_kn_cumul]) and nothing else of [TypedModBlocks*]:

    - [red1a_nb]: [EngineSpec.red1a] without the four block congruences ([ra_fix_ty], [ra_fix_body],
      [ra_cofix_ty], [ra_cofix_body]); [red1a_of_nb] embeds it; [red1a_nb_rect_nested] is its recursor
      with the induction hypothesis under the [OnOne2] of the list congruences;
    - [red1a_nb_sound]/[red1a_nb_cumul]/[red1a_nb_typing]: subject reduction with NO guard hypothesis,
      assembled from [OriginTyped]'s per-rule lemmas (none of which reads [lazy_guard_stable]);
    - [reds_nb]: many [red1a_nb] steps; [reds_nb_cumul] (conversion and subject reduction along it);
    - [red1a_kn]: the typed stepping relation of the kernel's reduction — [Red1aK.red1a_k] with
      [rk_red1a] restricted to [red1a_nb] and without the block congruences; [red1a_kn ⊆ red1a_k ⊆
      red1a_kb] ([red1a_kn_k], [red1a_kn_kb]); [red1a_kn_cumul]/[red1a_kn_typing] (the hooks' head
      rules [rkn_sing], [rkn_quot_*] included), again with no guard hypothesis.

    Why (W-PLAN §1, §2 fact 2): the machine never reduces inside a block, so every typed chain of the
    engine is a [red1a_nb]/[red1a_kn] chain, and its subject reduction needs no [GuardRed1Stable]
    (false for the structural guard).  [Red1aK.red1a_k_cumul] (which does need it, through
    [OriginTyped.red1a_cumul]) is left in place for its existing consumers; packet W3/W4 retire it. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICOnOne PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICIrrelevantIota.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped Red1aK Red1aKQuot Red1aKTyping.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** §1 [red1a_nb]: the steps outside every block *)

Section Nb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Inductive red1a_nb (Γ : context) : term -> term -> Type :=
| rn_beta na sA sB A B na' sA' sB' A' B' t a :
    red1a_nb Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a})
| rn_zeta na sA a A t B :
    red1a_nb Γ (tLetIn na sA a A t B) (t {0 := a})
| rn_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
    red1a_nb Γ (tRel i) (lift0 (S i) body)
| rn_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    red1a_nb Γ (tConst c u) body@[u]
| rn_iota ci mdecl idecl c u args p brs br :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    red1a_nb Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
            (iota_red ci.(ci_npar) p args br)
| rn_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    red1a_nb Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| rn_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    red1a_nb Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
            (tProj p u pars s (mkApps fn args))
| rn_proj p u pars s u' args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    red1a_nb Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
| rn_prod_l na sA sB A A' B :
    red1a_nb Γ A A' -> red1a_nb Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| rn_prod_r na sA sB A B B' :
    red1a_nb (Γ ,, vass na sA A) B B' -> red1a_nb Γ (tProd na sA sB A B) (tProd na sA sB A B')
| rn_lam_l na sA sB A A' B t :
    red1a_nb Γ A A' -> red1a_nb Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| rn_lam_r na sA sB A B t t' :
    red1a_nb (Γ ,, vass na sA A) t t' -> red1a_nb Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| rn_let_d na sA a a' A t B :
    red1a_nb Γ a a' -> red1a_nb Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| rn_let_ty na sA a A A' t B :
    red1a_nb Γ A A' -> red1a_nb Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| rn_let_b na sA a A t t' B :
    red1a_nb (Γ ,, vdef na sA a A) t t' -> red1a_nb Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| rn_app_l na sA sB A B f f' a :
    red1a_nb Γ f f' -> red1a_nb Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| rn_app_r na sA sB A B f a a' :
    red1a_nb Γ a a' -> red1a_nb Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| rn_ind_arg ind u args args' :
    OnOne2 (red1a_nb Γ) args args' -> red1a_nb Γ (tInd ind u args) (tInd ind u args')
| rn_construct_arg ind k u args args' :
    OnOne2 (red1a_nb Γ) args args' -> red1a_nb Γ (tConstruct ind k u args) (tConstruct ind k u args')
| rn_case_par ci p params' c brs :
    OnOne2 (red1a_nb Γ) p.(pparams) params' ->
    red1a_nb Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
| rn_case_ind ci p indices' c brs :
    OnOne2 (red1a_nb Γ) p.(pindices) indices' ->
    red1a_nb Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| rn_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1a_nb (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1a_nb Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| rn_case_scr ci p c c' brs :
    red1a_nb Γ c c' -> red1a_nb Γ (tCase ci p c brs) (tCase ci p c' brs)
| rn_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1a_nb (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1a_nb Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| rn_proj_c p u pars s c c' :
    red1a_nb Γ c c' -> red1a_nb Γ (tProj p u pars s c) (tProj p u pars s c').

(** The embedding. *)
Fixpoint red1a_of_nb {Γ t u} (r : red1a_nb Γ t u) {struct r} : EngineSpec.red1a Σ Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_nb Δ) l l') {struct o}
      : OnOne2 (EngineSpec.red1a Σ Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (EngineSpec.red1a Σ Δ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (red1a_of_nb _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - apply EngineSpec.ra_beta.
  - apply EngineSpec.ra_zeta.
  - eapply EngineSpec.ra_rel; eassumption.
  - eapply EngineSpec.ra_delta; eassumption.
  - eapply EngineSpec.ra_iota; eassumption.
  - eapply EngineSpec.ra_fix; eassumption.
  - eapply EngineSpec.ra_cofix_proj; eassumption.
  - eapply EngineSpec.ra_proj; eassumption.
  - apply EngineSpec.ra_prod_l. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_prod_r. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_lam_l. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_lam_r. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_let_d. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_let_ty. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_let_b. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_app_l. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_app_r. exact (red1a_of_nb _ _ _ r).
  - apply EngineSpec.ra_ind_arg. exact (onone _ _ _ o).
  - apply EngineSpec.ra_construct_arg. exact (onone _ _ _ o).
  - apply EngineSpec.ra_case_par. exact (onone _ _ _ o).
  - apply EngineSpec.ra_case_ind. exact (onone _ _ _ o).
  - eapply EngineSpec.ra_case_ret; [eassumption|exact (red1a_of_nb _ _ _ r)].
  - apply EngineSpec.ra_case_scr. exact (red1a_of_nb _ _ _ r).
  - eapply EngineSpec.ra_case_br; [eassumption|eassumption|eassumption|exact (red1a_of_nb _ _ _ r)].
  - apply EngineSpec.ra_proj_c. exact (red1a_of_nb _ _ _ r).
Defined.

(** A recursor with induction hypotheses under [OnOne2]. *)
Section Rect.
Context (P : context -> term -> term -> Type).
Abbreviation RN := (fun Γ x y => red1a_nb Γ x y × P Γ x y).
Context
  (h_beta : forall Γ na sA sB A B na' sA' sB' A' B' t a,
     P Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}))
  (h_zeta : forall Γ na sA a A t B, P Γ (tLetIn na sA a A t B) (t {0 := a}))
  (h_rel : forall Γ i decl body,
     nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
     P Γ (tRel i) (lift0 (S i) body))
  (h_delta : forall Γ c decl body u,
     declared_constant Σ c decl -> decl.(cst_body) = Some body ->
     P Γ (tConst c u) body@[u])
  (h_iota : forall Γ ci mdecl idecl c u args p brs br,
     declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     idecl.(ind_relevance) = Relevant ->
     nth_error brs c = Some br ->
     #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
     P Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
         (iota_red ci.(ci_npar) p args br))
  (h_fix : forall Γ mfix idx args narg fn arg,
     unfold_fix mfix idx = Some (narg, fn) ->
     is_constructor narg (map aa_arg args) = true ->
     nth_error args narg = Some arg ->
     isSortRel arg.(aa_sdom) Relevant ->
     P Γ (mkApps (tFix mfix idx) args) (mkApps fn args))
  (h_cofix_proj : forall Γ p u pars s mfix idx args narg fn,
     unfold_cofix mfix idx = Some (narg, fn) ->
     P Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
         (tProj p u pars s (mkApps fn args)))
  (h_proj : forall Γ p u pars s u' args arg,
     nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
     P Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg)
  (h_prod_l : forall Γ na sA sB A A' B,
     red1a_nb Γ A A' -> P Γ A A' -> P Γ (tProd na sA sB A B) (tProd na sA sB A' B))
  (h_prod_r : forall Γ na sA sB A B B',
     red1a_nb (Γ ,, vass na sA A) B B' -> P (Γ ,, vass na sA A) B B' ->
     P Γ (tProd na sA sB A B) (tProd na sA sB A B'))
  (h_lam_l : forall Γ na sA sB A A' B t,
     red1a_nb Γ A A' -> P Γ A A' ->
     P Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t))
  (h_lam_r : forall Γ na sA sB A B t t',
     red1a_nb (Γ ,, vass na sA A) t t' -> P (Γ ,, vass na sA A) t t' ->
     P Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t'))
  (h_let_d : forall Γ na sA a a' A t B,
     red1a_nb Γ a a' -> P Γ a a' -> P Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B))
  (h_let_ty : forall Γ na sA a A A' t B,
     red1a_nb Γ A A' -> P Γ A A' -> P Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B))
  (h_let_b : forall Γ na sA a A t t' B,
     red1a_nb (Γ ,, vdef na sA a A) t t' -> P (Γ ,, vdef na sA a A) t t' ->
     P Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B))
  (h_app_l : forall Γ na sA sB A B f f' a,
     red1a_nb Γ f f' -> P Γ f f' -> P Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a))
  (h_app_r : forall Γ na sA sB A B f a a',
     red1a_nb Γ a a' -> P Γ a a' -> P Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a'))
  (h_ind_arg : forall Γ ind u args args',
     OnOne2 (RN Γ) args args' -> P Γ (tInd ind u args) (tInd ind u args'))
  (h_construct_arg : forall Γ ind k u args args',
     OnOne2 (RN Γ) args args' -> P Γ (tConstruct ind k u args) (tConstruct ind k u args'))
  (h_case_par : forall Γ ci p params' c brs,
     OnOne2 (RN Γ) p.(pparams) params' ->
     P Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs))
  (h_case_ind : forall Γ ci p indices' c brs,
     OnOne2 (RN Γ) p.(pindices) indices' ->
     P Γ (tCase ci p c brs)
       (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                    puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs))
  (h_case_ret : forall Γ ci mdecl idecl p ret' c brs,
     declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     red1a_nb (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
     P (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
     P Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs))
  (h_case_scr : forall Γ ci p c c' brs,
     red1a_nb Γ c c' -> P Γ c c' -> P Γ (tCase ci p c brs) (tCase ci p c' brs))
  (h_case_br : forall Γ ci mdecl idecl p c brs i br cdecl b',
     declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     red1a_nb (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
       br.(bbody) b' ->
     P (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
       br.(bbody) b' ->
     P Γ (tCase ci p c brs)
       (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)))
  (h_proj_c : forall Γ p u pars s c c',
     red1a_nb Γ c c' -> P Γ c c' -> P Γ (tProj p u pars s c) (tProj p u pars s c')).

Fixpoint red1a_nb_rect_nested Γ t u (r : red1a_nb Γ t u) {struct r} : P Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_nb Δ) l l') {struct o}
      : OnOne2 (RN Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (RN Δ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_nb_rect_nested _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - apply h_beta.
  - apply h_zeta.
  - eapply h_rel; eassumption.
  - eapply h_delta; eassumption.
  - eapply h_iota; eassumption.
  - eapply h_fix; eassumption.
  - eapply h_cofix_proj; eassumption.
  - eapply h_proj; eassumption.
  - apply h_prod_l; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_prod_r; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_lam_l; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_lam_r; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_let_d; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_let_ty; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_let_b; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_app_l; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_app_r; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_ind_arg. exact (onone _ _ _ o).
  - apply h_construct_arg. exact (onone _ _ _ o).
  - apply h_case_par. exact (onone _ _ _ o).
  - apply h_case_ind. exact (onone _ _ _ o).
  - eapply h_case_ret; [eassumption|exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_case_scr; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - eapply h_case_br; [eassumption|eassumption|eassumption|exact r|exact (red1a_nb_rect_nested _ _ _ r)].
  - apply h_proj_c; [exact r|exact (red1a_nb_rect_nested _ _ _ r)].
Defined.
End Rect.

End Nb.

(** ** §1b Subject reduction for [red1a_nb], with no guard hypothesis

    Every rule of [red1a_nb] is a rule of [red1a] whose soundness lemma in
    [OriginTyped] takes no guard hypothesis; the four block congruences,
    which would need the reduct block's guard, are not rules of [red1a_nb]
    (and their lemmas are gone from [OriginTyped], guard packet G2). *)

Section NbSound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma OnOne2_nb_sound {Γ l l'} :
  OnOne2 (fun x y => red1a_nb Σ Γ x y × red1a_sound (Σ := Σ) Γ x y) l l' ->
  OnOne2 (fun x y => EngineSpec.red1a Σ Γ x y × red1a_sound (Σ := Σ) Γ x y) l l'.
Proof. intro o. eapply OnOne2_impl; [exact o|]. intros x y [r h]. exact (red1a_of_nb Σ r, h). Qed.

Theorem red1a_nb_sound {Γ t u} : red1a_nb Σ Γ t u -> red1a_sound (Σ := Σ) Γ t u.
Proof.
  intro r. revert Γ t u r.
  apply (red1a_nb_rect_nested Σ (red1a_sound (Σ := Σ))).
  - intros; eapply beta_sound; eassumption.
  - intros; eapply zeta_sound; eassumption.
  - intros; eapply rel_sound; eassumption.
  - intros; eapply delta_sound; eassumption.
  - intros; eapply iota_sound; eassumption.
  - intros; eapply fix_sound; eassumption.
  - intros; eapply cofix_proj_sound; eassumption.
  - intros; eapply proj_sound; eassumption.
  - intros; now apply prod_l_sound.
  - intros; now apply prod_r_sound.
  - intros; now apply lam_l_sound.
  - intros; now apply lam_r_sound.
  - intros; now apply let_d_sound.
  - intros; now apply let_ty_sound.
  - intros; now apply let_b_sound.
  - intros; now apply app_l_sound.
  - intros; now apply app_r_sound.
  - intros; eapply ind_arg_sound; [..|exact (OnOne2_nb_sound X)]; assumption.
  - intros; eapply construct_arg_sound; [..|exact (OnOne2_nb_sound X)]; assumption.
  - intros; eapply case_par_sound; [..|exact (OnOne2_nb_sound X)]; assumption.
  - intros; eapply case_ind_sound; [..|exact (OnOne2_nb_sound X)]; assumption.
  - intros; eapply case_ret_sound; eassumption.
  - intros; now apply case_scr_sound.
  - intros; eapply case_br_sound; eassumption.
  - intros; now apply proj_c_sound.
Qed.

Corollary red1a_nb_cumul {Γ t u A} :
  typing Σ Γ t A -> red1a_nb Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof. intros h r. exact (red1a_nb_sound r A h). Qed.

Corollary red1a_nb_typing {Γ t u A} : typing Σ Γ t A -> red1a_nb Σ Γ t u -> typing Σ Γ u A.
Proof. intros h r. exact (cumul_typing wfΣ _ _ _ _ _ (red1a_nb_cumul h r)).2. Qed.

End NbSound.

(** ** §2 Chains of non-block steps *)

Section RedsNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Inductive reds_nb (Γ : context) : term -> term -> Type :=
| rnb_refl t : reds_nb Γ t t
| rnb_step t u w : red1a_nb Σ Γ t u -> reds_nb Γ u w -> reds_nb Γ t w.

Lemma reds_nb_one {Γ t u} : red1a_nb Σ Γ t u -> reds_nb Γ t u.
Proof. intro r. exact (rnb_step _ _ _ _ r (rnb_refl _ _)). Qed.

Lemma reds_nb_trans {Γ t u w} : reds_nb Γ t u -> reds_nb Γ u w -> reds_nb Γ t w.
Proof. induction 1 as [|t u w' r _ IH]; intros h; [exact h|]. eapply rnb_step; [exact r|exact (IH h)]. Qed.

Lemma reds_nb_map {Γ Γ'} (f : term -> term) :
  (forall x y, red1a_nb Σ Γ' x y -> red1a_nb Σ Γ (f x) (f y)) ->
  forall x y, reds_nb Γ' x y -> reds_nb Γ (f x) (f y).
Proof.
  intros hf x y r. induction r as [|t u w r _ IH]; [constructor|].
  eapply rnb_step; [exact (hf _ _ r)|exact IH].
Qed.

End RedsNb.

(** ** §2b Chains of annotated steps ([reds_a], moved from [ValueRep] by W3d-1, W3-PLAN §2): the chain
    half of [ValueTypedChain.rredc] and the measure's chain; here so that [ValueTypedChain] does not
    import [ValueRep].  [ValueRep] keeps abbreviations of the four names for its qualified users. *)

Section Reds.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Inductive reds_a (Γ : context) : term -> term -> Type :=
| rs_refl t : reds_a Γ t t
| rs_step t u w : red1a Σ Γ t u -> reds_a Γ u w -> reds_a Γ t w.

Lemma reds_trans {Γ t u w} : reds_a Γ t u -> reds_a Γ u w -> reds_a Γ t w.
Proof. induction 1 as [|t u w' r _ IH]; intros H; [exact H|]. exact (rs_step _ _ _ _ r (IH H)). Qed.

(** The embedding of non-block chains ([red1a_of_nb] stepwise). *)
Lemma reds_a_of_nb {Γ t u} : reds_nb Σ Γ t u -> reds_a Γ t u.
Proof. induction 1 as [t|t u w r _ IH]; [exact (rs_refl _ t)|exact (rs_step _ _ _ _ (red1a_of_nb Σ r) IH)]. Qed.

End Reds.
Arguments rs_refl {Σ Γ}.
Arguments rs_step {Σ Γ}.

Section RedsNbSound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Conversion and subject reduction along a non-block chain: no guard hypothesis. *)
Lemma reds_nb_cumul {Γ t u A} : typing Σ Γ t A -> reds_nb Σ Γ t u ->
  cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A.
Proof.
  intros h r. induction r as [t|t u w r _ IH] in A, h |- *.
  - split; [exact (cumul_Refl typing Σ Γ Conv t A h)|exact h].
  - pose proof (c := red1a_nb_cumul wfΣ hInj h r).
    pose proof (hu := snd (cumul_typing wfΣ _ _ _ _ _ c)).
    destruct (IH A hu) as [c' hw]. split; [|exact hw].
    exact (cumul_Trans typing Σ Γ Conv t u w A (wf_local_closed_context (typing_wf_local h)) c c').
Qed.

End RedsNbSound.

(** ** §3 [red1a_kn]: the typed stepping relation of the kernel's reduction *)

Section RedKn.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Inductive red1a_kn (Γ : context) : term -> term -> Type :=
| rkn_red1a t u : red1a_nb Σ Γ t u -> red1a_kn Γ t u
| rkn_sing ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) :
    rk_guard Σ d -> red1a_kn Γ (tCase ci p c brs) (ic_reduct d)
| rkn_quot_lift lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_kn Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
| rkn_quot_ind ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n5.(aa_sdom) Relevant ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    red1a_kn Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))
| rkn_prod_l na sA sB A A' B :
    red1a_kn Γ A A' -> red1a_kn Γ (tProd na sA sB A B) (tProd na sA sB A' B)
| rkn_prod_r na sA sB A B B' :
    red1a_kn (Γ ,, vass na sA A) B B' -> red1a_kn Γ (tProd na sA sB A B) (tProd na sA sB A B')
| rkn_lam_l na sA sB A A' B t :
    red1a_kn Γ A A' -> red1a_kn Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
| rkn_lam_r na sA sB A B t t' :
    red1a_kn (Γ ,, vass na sA A) t t' -> red1a_kn Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
| rkn_let_d na sA a a' A t B :
    red1a_kn Γ a a' -> red1a_kn Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
| rkn_let_ty na sA a A A' t B :
    red1a_kn Γ A A' -> red1a_kn Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
| rkn_let_b na sA a A t t' B :
    red1a_kn (Γ ,, vdef na sA a A) t t' -> red1a_kn Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
| rkn_app_l na sA sB A B f f' a :
    red1a_kn Γ f f' -> red1a_kn Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| rkn_app_r na sA sB A B f a a' :
    red1a_kn Γ a a' -> red1a_kn Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
| rkn_ind_arg ind u args args' :
    OnOne2 (red1a_kn Γ) args args' -> red1a_kn Γ (tInd ind u args) (tInd ind u args')
| rkn_construct_arg ind k u args args' :
    OnOne2 (red1a_kn Γ) args args' -> red1a_kn Γ (tConstruct ind k u args) (tConstruct ind k u args')
| rkn_case_par ci p params' c brs :
    OnOne2 (red1a_kn Γ) p.(pparams) params' ->
    red1a_kn Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
| rkn_case_ind ci p indices' c brs :
    OnOne2 (red1a_kn Γ) p.(pindices) indices' ->
    red1a_kn Γ (tCase ci p c brs)
      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
| rkn_case_ret ci mdecl idecl p ret' c brs :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    red1a_kn (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
    red1a_kn Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
| rkn_case_scr ci p c c' brs :
    red1a_kn Γ c c' -> red1a_kn Γ (tCase ci p c brs) (tCase ci p c' brs)
| rkn_case_br ci mdecl idecl p c brs i br cdecl b' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error brs i = Some br ->
    nth_error idecl.(ind_ctors) i = Some cdecl ->
    red1a_kn (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
      br.(bbody) b' ->
    red1a_kn Γ (tCase ci p c brs)
      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
| rkn_proj_c p u pars s c c' :
    red1a_kn Γ c c' -> red1a_kn Γ (tProj p u pars s c) (tProj p u pars s c').

(** [red1a_kn ⊆ red1a_k]. *)
Fixpoint red1a_kn_k Γ t u (r : red1a_kn Γ t u) {struct r} : red1a_k Σ Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_kn Δ) l l') {struct o} : OnOne2 (red1a_k Σ Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (red1a_k Σ Δ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (red1a_kn_k _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - apply rk_red1a. exact (red1a_of_nb Σ r).
  - eapply rk_sing; eassumption.
  - eapply rk_quot_lift; eassumption.
  - eapply rk_quot_ind; eassumption.
  - apply rk_prod_l. exact (red1a_kn_k _ _ _ r).
  - apply rk_prod_r. exact (red1a_kn_k _ _ _ r).
  - apply rk_lam_l. exact (red1a_kn_k _ _ _ r).
  - apply rk_lam_r. exact (red1a_kn_k _ _ _ r).
  - apply rk_let_d. exact (red1a_kn_k _ _ _ r).
  - apply rk_let_ty. exact (red1a_kn_k _ _ _ r).
  - apply rk_let_b. exact (red1a_kn_k _ _ _ r).
  - apply rk_app_l. exact (red1a_kn_k _ _ _ r).
  - apply rk_app_r. exact (red1a_kn_k _ _ _ r).
  - apply rk_ind_arg. exact (onone _ _ _ o).
  - apply rk_construct_arg. exact (onone _ _ _ o).
  - apply rk_case_par. exact (onone _ _ _ o).
  - apply rk_case_ind. exact (onone _ _ _ o).
  - eapply rk_case_ret; [eassumption|exact (red1a_kn_k _ _ _ r)].
  - apply rk_case_scr. exact (red1a_kn_k _ _ _ r).
  - eapply rk_case_br; [eassumption|eassumption|eassumption|exact (red1a_kn_k _ _ _ r)].
  - apply rk_proj_c. exact (red1a_kn_k _ _ _ r).
Defined.

(** [red1a_kn ⊆ red1a_kb]. *)
Definition red1a_kn_kb Γ t u (r : red1a_kn Γ t u) : red1a_kb Σ Γ t u := red1a_k_kb Σ Γ t u (red1a_kn_k Γ t u r).

End RedKn.

Section RedKnTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

Fixpoint red1a_kn_sound_all Γ t u (r : red1a_kn Σ Γ t u) {struct r} : red1a_sound (Σ := Σ) Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_kn Σ Δ) l l') {struct o}
      : OnOne2 (fun a a' => red1a_kn Σ Δ a a' × red1a_sound (Σ := Σ) Δ a a') l l' :=
    match o in OnOne2 _ l l'
      return OnOne2 (fun a a' => red1a_kn Σ Δ a a' × red1a_sound (Σ := Σ) Δ a a') l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_kn_sound_all _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - exact (red1a_nb_sound wfΣ hInj r).
  - exact (sing_sound wfΣ d r).
  - intros T ht. eapply (quot_lift_sound wfΣ hInj); eassumption.
  - intros T ht. eapply (quot_ind_sound wfΣ hInj); eassumption.
  - exact (prod_l_sound wfΣ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (prod_r_sound wfΣ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (lam_l_sound wfΣ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (lam_r_sound wfΣ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (let_d_sound wfΣ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (let_ty_sound wfΣ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (let_b_sound wfΣ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (app_l_sound wfΣ _ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (app_r_sound wfΣ _ _ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - exact (ind_arg_sound_R wfΣ _ _ _ _ _ (onone _ _ _ o)).
  - exact (construct_arg_sound_R wfΣ _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_par_sound_R wfΣ hInj _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_ind_sound_R wfΣ _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_ret_sound wfΣ _ _ _ _ _ _ _ _ d (red1a_kn_sound_all _ _ _ r)).
  - exact (case_scr_sound wfΣ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
  - eapply (case_br_sound wfΣ); [eassumption|eassumption|eassumption|exact (red1a_kn_sound_all _ _ _ r)].
  - exact (proj_c_sound wfΣ _ _ _ _ _ _ _ (red1a_kn_sound_all _ _ _ r)).
Qed.

(** Subject reduction for the typed stepping relation, with no guard
    hypothesis. *)
Theorem red1a_kn_cumul Γ t u A :
  typing Σ Γ t A -> red1a_kn Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof. intros ht r. exact (red1a_kn_sound_all Γ t u r A ht). Qed.

Corollary red1a_kn_typing Γ t u A : typing Σ Γ t A -> red1a_kn Σ Γ t u -> typing Σ Γ u A.
Proof. intros ht r. exact (cumul_typing wfΣ _ _ _ _ _ (red1a_kn_cumul Γ t u A ht r)).2. Qed.

End RedKnTyping.
