(* Distributed under the terms of the MIT license. *)
(** * OriginTyped.v — the typed origin lemma (WP-C2)

    A [red1a] step of a well-typed annotated term is a [cumulSpec0] step at
    the term's type:

      [red1a_cumul : wf Σ -> Property1 Σ -> typing Σ Γ t A ->
                     red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A]

    by induction on [red1a] ([red1a_rect_nested] below, which supplies the
    induction hypothesis under the [OnOne2] of the list congruences).

    The head rules reuse Rocq4All's comparison soundness lemmas
    ([PCUICComputationalNormalSound]); the congruences invert the node's
    typing, apply the matching [cumul_*] congruence with reflexivity on the
    untouched components and the induction hypothesis on the reduced one, and
    retype the result at [A] with [conversion_retype]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICOnOne PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine
  PCUICAnnotatedProjection PCUICAlphaAdmissible PCUICBranchInstantiation
  PCUICTelescopeWf PCUICGlobalEnv PCUICWfUniverses PCUICCtxInst PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Lazy Require Import EngineSpec.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** A recursor for [red1a] with induction hypotheses under [OnOne2]

    The generated [red1a_rect] gives no hypothesis for the reduced element of
    an [OnOne2] list (the argument lists of [tInd]/[tConstruct], the case
    parameters and indices, the definitions of a (co)fixpoint block).  This
    one does: each list congruence receives the [OnOne2] of the step paired
    with the motive. *)

Section Red1aRect.
Context {cf : checker_flags} (Σ : global_env_ext).
Context (P : context -> term -> term -> Type).

Definition fixdef_step (R : context -> term -> term -> Type) Γ (d d' : def sort term) : Type :=
  R Γ d.(dtype) d'.(dtype) ×
  ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))).

Definition fixbody_step (R : context -> term -> term -> Type) Γ mfix (d d' : def sort term) : Type :=
  R (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
  ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))).

Abbreviation RP := (fun Γ x y => red1a Σ Γ x y × P Γ x y).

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
     red1a Σ Γ A A' -> P Γ A A' -> P Γ (tProd na sA sB A B) (tProd na sA sB A' B))
  (h_prod_r : forall Γ na sA sB A B B',
     red1a Σ (Γ ,, vass na sA A) B B' -> P (Γ ,, vass na sA A) B B' ->
     P Γ (tProd na sA sB A B) (tProd na sA sB A B'))
  (h_lam_l : forall Γ na sA sB A A' B t,
     red1a Σ Γ A A' -> P Γ A A' ->
     P Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t))
  (h_lam_r : forall Γ na sA sB A B t t',
     red1a Σ (Γ ,, vass na sA A) t t' -> P (Γ ,, vass na sA A) t t' ->
     P Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t'))
  (h_let_d : forall Γ na sA a a' A t B,
     red1a Σ Γ a a' -> P Γ a a' -> P Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B))
  (h_let_ty : forall Γ na sA a A A' t B,
     red1a Σ Γ A A' -> P Γ A A' -> P Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B))
  (h_let_b : forall Γ na sA a A t t' B,
     red1a Σ (Γ ,, vdef na sA a A) t t' -> P (Γ ,, vdef na sA a A) t t' ->
     P Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B))
  (h_app_l : forall Γ na sA sB A B f f' a,
     red1a Σ Γ f f' -> P Γ f f' -> P Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a))
  (h_app_r : forall Γ na sA sB A B f a a',
     red1a Σ Γ a a' -> P Γ a a' -> P Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a'))
  (h_ind_arg : forall Γ ind u args args',
     OnOne2 (RP Γ) args args' -> P Γ (tInd ind u args) (tInd ind u args'))
  (h_construct_arg : forall Γ ind k u args args',
     OnOne2 (RP Γ) args args' -> P Γ (tConstruct ind k u args) (tConstruct ind k u args'))
  (h_case_par : forall Γ ci p params' c brs,
     OnOne2 (RP Γ) p.(pparams) params' ->
     P Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs))
  (h_case_ind : forall Γ ci p indices' c brs,
     OnOne2 (RP Γ) p.(pindices) indices' ->
     P Γ (tCase ci p c brs)
       (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                    puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs))
  (h_case_ret : forall Γ ci mdecl idecl p ret' c brs,
     declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     red1a Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
     P (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
     P Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs))
  (h_case_scr : forall Γ ci p c c' brs,
     red1a Σ Γ c c' -> P Γ c c' -> P Γ (tCase ci p c brs) (tCase ci p c' brs))
  (h_case_br : forall Γ ci mdecl idecl p c brs i br cdecl b',
     declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     red1a Σ (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
       br.(bbody) b' ->
     P (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
       br.(bbody) b' ->
     P Γ (tCase ci p c brs)
       (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)))
  (h_proj_c : forall Γ p u pars s c c',
     red1a Σ Γ c c' -> P Γ c c' -> P Γ (tProj p u pars s c) (tProj p u pars s c'))
  (h_fix_ty : forall Γ mfix mfix' idx,
     OnOne2 (fixdef_step RP Γ) mfix mfix' -> P Γ (tFix mfix idx) (tFix mfix' idx))
  (h_fix_body : forall Γ mfix mfix' idx,
     OnOne2 (fixbody_step RP Γ mfix) mfix mfix' -> P Γ (tFix mfix idx) (tFix mfix' idx))
  (h_cofix_ty : forall Γ mfix mfix' idx,
     OnOne2 (fixdef_step RP Γ) mfix mfix' -> P Γ (tCoFix mfix idx) (tCoFix mfix' idx))
  (h_cofix_body : forall Γ mfix mfix' idx,
     OnOne2 (fixbody_step RP Γ mfix) mfix mfix' -> P Γ (tCoFix mfix idx) (tCoFix mfix' idx)).

Fixpoint red1a_rect_nested Γ t u (r : red1a Σ Γ t u) {struct r} : P Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a Σ Δ) l l') {struct o}
      : OnOne2 (RP Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (RP Δ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_rect_nested _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  pose (ondef := fix aux Δ l l'
      (o : OnOne2 (fun d d' => red1a Σ Δ d.(dtype) d'.(dtype) ×
             ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))) l l')
      {struct o} : OnOne2 (fixdef_step RP Δ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (fixdef_step RP Δ) l l' with
    | OnOne2_hd hd hd' tl (s, e) =>
        @OnOne2_hd _ _ hd hd' tl ((s, red1a_rect_nested _ _ _ s), e)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  pose (onbody := fun mfix0 => fix aux Δ l l'
      (o : OnOne2 (fun d d' => red1a Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
             ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))) l l')
      {struct o} : OnOne2 (fixbody_step RP Δ mfix0) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (fixbody_step RP Δ mfix0) l l' with
    | OnOne2_hd hd hd' tl (s, e) =>
        @OnOne2_hd _ _ hd hd' tl ((s, red1a_rect_nested _ _ _ s), e)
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
  - apply h_prod_l; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_prod_r; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_lam_l; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_lam_r; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_let_d; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_let_ty; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_let_b; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_app_l; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_app_r; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_ind_arg. exact (onone _ _ _ o).
  - apply h_construct_arg. exact (onone _ _ _ o).
  - apply h_case_par. exact (onone _ _ _ o).
  - apply h_case_ind. exact (onone _ _ _ o).
  - eapply h_case_ret; [eassumption|exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_case_scr; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - eapply h_case_br; [eassumption|eassumption|eassumption|exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_proj_c; [exact r|exact (red1a_rect_nested _ _ _ r)].
  - apply h_fix_ty. exact (ondef _ _ _ o).
  - apply h_fix_body. exact (onbody _ _ _ _ o).
  - apply h_cofix_ty. exact (ondef _ _ _ o).
  - apply h_cofix_body. exact (onbody _ _ _ _ o).
Defined.

End Red1aRect.

(** ** The typed origin lemma *)

Section OriginTyped.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The motive: the step is a conversion at every type of its source. *)
Definition red1a_sound Γ t u : Type :=
  forall A, typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A.

(** *** Head rules *)

(** A well typed ι redex: the constructor's instance agrees with the
    predicate's.  [Property1] reads it off the two types of the scrutinee
    (the constructor's own node type and the inductive the case eliminates). *)
Lemma iota_instance_agreement {Γ ci p brs k inst args T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T ->
  normal_form_eqb Σ (normal_instance inst) (normal_instance p.(puinst)) = true.
Proof.
  intro typed.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  pose proof (shape := head_type_unique wfΣ head
    (head_Construct Σ Γ ci.(ci_ind) k inst args md' id' cd constructor)).
  rw shape /cstr_node_type in principal, chain.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted_left sorted_right converted)
    as [md0 [id0 [declared0 [cu [cu' [instances arguments]]]]]].
  apply (normal_instance_eqb_spec Σ). exact instances.
Qed.

(** The same for a projection of a constructor (the proof of
    [template_projection_instance_agreement], safechecker side). *)
Lemma projection_instance_agreement {Γ p u pars s args inst T} :
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) T ->
  normal_form_eqb Σ (normal_instance u) (normal_instance inst) = true.
Proof.
  intro typed.
  destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
  pose proof (constructor := declared_projection_constructor' declared).
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  assert (shape : A = tInd p.(proj_ind) inst
    (List.firstn (context_assumptions md.(ind_params)) args)).
  { rw (head_type_unique wfΣ head (head_Construct Σ Γ p.(proj_ind) 0 inst args md id cd constructor)).
    rw /cstr_node_type /cstr_node_indices
      (ComputationalSoundness.record_cstr_indices_nil wfΣ declared) /= app_nil_r.
    reflexivity. }
  rw shape in principal, chain.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj Γ p.(proj_ind) inst u
    (List.firstn (context_assumptions md.(ind_params)) args) pars sleft sright sleft
    sorted_left sorted_right converted) as [md' [id' [declared' [cu [cu' [instances arguments]]]]]].
  apply normal_form_eqb_sym. apply (normal_instance_eqb_spec Σ). exact instances.
Qed.

Lemma beta_sound Γ na sA sB A B na' sA' sB' A' B' t a :
  red1a_sound Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}).
Proof. intros T ht. exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj ht). Qed.

Lemma zeta_sound Γ na sA a A t B : red1a_sound Γ (tLetIn na sA a A t B) (t {0 := a}).
Proof. intros T ht. exact (ComputationalSoundness.let_step_comparison_sound wfΣ ht). Qed.

Lemma rel_sound Γ i decl body :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  red1a_sound Γ (tRel i) (lift0 (S i) body).
Proof.
  intros e eb T ht. eapply ComputationalSoundness.rel_step_comparison_sound;
    [exact wfΣ| |exact ht].
  now rw e /= eb.
Qed.

Lemma delta_sound Γ c decl body u :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  red1a_sound Γ (tConst c u) body@[u].
Proof.
  intros hd eb T ht. exact (ComputationalSoundness.constant_step_comparison_sound wfΣ hd eb ht).
Qed.

Lemma iota_sound Γ ci mdecl idecl c u args p brs br :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  red1a_sound Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
    (iota_red ci.(ci_npar) p args br).
Proof.
  intros hd hrel hbr hlen T ht.
  exact (ComputationalSoundness.iota_step_comparison_injective wfΣ hInj hd hrel hbr hlen
    (iota_instance_agreement ht) ht).
Qed.

Lemma fix_sound Γ mfix idx args narg fn arg :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  isSortRel arg.(aa_sdom) Relevant ->
  red1a_sound Γ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  intros eu ec ea er T ht.
  exact (ComputationalSoundness.fix_step_comparison_sound wfΣ ht eu ec ea er).
Qed.

Lemma cofix_proj_sound Γ p u pars s mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  red1a_sound Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)).
Proof.
  intros eu T ht. exact (ComputationalSoundness.cofix_projection_comparison_sound wfΣ ht eu).
Qed.

Lemma proj_sound Γ p u pars s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  red1a_sound Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  intros e T ht.
  pose proof (instances := projection_instance_agreement ht).
  eapply (ComputationalSoundness.proj_step_comparison_injective wfΣ hInj);
    [exact e|exact instances|exact ht|].
  eapply (ComputationalSoundness.projected_field_retyping wfΣ hInj); eassumption.
Qed.

(** *** Congruences without a typing premise on the right-hand side *)

Lemma prod_l_sound Γ na sA sB A A' B :
  red1a_sound Γ A A' -> red1a_sound Γ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros ih T ht.
  pose proof (hj := annotated_prod_decl ht). pose proof (hB := inversion_Prod_codom ht).
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Prod;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj
    |exact (ih _ (unlift_TypUniv hj))|now apply cumul_Refl].
Qed.

Lemma prod_r_sound Γ na sA sB A B B' :
  red1a_sound (Γ ,, vass na sA A) B B' ->
  red1a_sound Γ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros ih T ht.
  pose proof (hj := annotated_prod_decl ht). pose proof (hB := inversion_Prod_codom ht).
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Prod;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj
    |apply cumul_Refl; exact (unlift_TypUniv hj)|exact (ih _ hB)].
Qed.

Lemma lam_l_sound Γ na sA sB A A' B t :
  red1a_sound Γ A A' ->
  red1a_sound Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros ih T ht.
  destruct (ComputationalSoundness.annotated_lambda_parts ht) as [hj [hB hb]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Lambda;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj
    |exact (ih _ (unlift_TypUniv hj))|now apply cumul_Refl|now apply cumul_Refl].
Qed.

Lemma lam_r_sound Γ na sA sB A B t t' :
  red1a_sound (Γ ,, vass na sA A) t t' ->
  red1a_sound Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros ih T ht.
  destruct (ComputationalSoundness.annotated_lambda_parts ht) as [hj [hB hb]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Lambda;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj
    |apply cumul_Refl; exact (unlift_TypUniv hj)|now apply cumul_Refl|exact (ih _ hb)].
Qed.

(** The three let congruences share one shape: [cumul_LetIn] with the
    reduced component compared by the induction hypothesis. *)
Lemma let_sound_gen Γ na sA a a' A A' t t' B :
  (forall T, typing Σ Γ a T -> cumulSpec0 typing Σ Γ Conv a a' T) ->
  (forall T, typing Σ Γ A T -> cumulSpec0 typing Σ Γ Conv A A' T) ->
  (forall T, typing Σ (Γ ,, vdef na sA a A) t T ->
     cumulSpec0 typing Σ (Γ ,, vdef na sA a A) Conv t t' T) ->
  red1a_sound Γ (tLetIn na sA a A t B) (tLetIn na sA a' A' t' B).
Proof.
  intros ha hA ht0 T ht.
  destruct (annotated_let_body ht) as [hj hb].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hb) as [sB hB].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_LetIn;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))|exact hj
    |exact (ha _ (unlift_TermTyp hj))|exact (hA _ (unlift_TypUniv hj))
    |apply cumul_Refl; exact hB|exact (ht0 _ hb)].
Qed.

Lemma let_d_sound Γ na sA a a' A t B :
  red1a_sound Γ a a' -> red1a_sound Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intro ih. apply let_sound_gen; [exact ih|intros; now apply cumul_Refl|intros; now apply cumul_Refl].
Qed.

Lemma let_ty_sound Γ na sA a A A' t B :
  red1a_sound Γ A A' -> red1a_sound Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intro ih. apply let_sound_gen; [intros; now apply cumul_Refl|exact ih|intros; now apply cumul_Refl].
Qed.

Lemma let_b_sound Γ na sA a A t t' B :
  red1a_sound (Γ ,, vdef na sA a A) t t' ->
  red1a_sound Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intro ih. apply let_sound_gen; [intros; now apply cumul_Refl|intros; now apply cumul_Refl|exact ih].
Qed.

Lemma app_l_sound Γ na sA sB A B f f' a :
  red1a_sound Γ f f' -> red1a_sound Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a).
Proof.
  intros ih T ht. apply (ComputationalSoundness.app_head_comparison_sound wfΣ ht).
  exact (ih _ (annotated_app_head ht)).
Qed.

Lemma app_r_sound Γ na sA sB A B f a a' :
  red1a_sound Γ a a' -> red1a_sound Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a').
Proof.
  intros ih T ht. apply (ComputationalSoundness.app_argument_comparison_sound wfΣ ht).
  exact (ih _ (annotated_app_argument ht)).
Qed.

Lemma proj_c_sound Γ p u pars s c c' :
  red1a_sound Γ c c' -> red1a_sound Γ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros ih T ht. exact (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ ht ih).
Qed.

Lemma case_scr_sound Γ ci p c c' brs :
  red1a_sound Γ c c' -> red1a_sound Γ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros ih T ht. exact (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ ht ih).
Qed.

(** *** Argument lists of saturated nodes

    One element of a typed telescope walk is reduced; the walk compares it
    by the induction hypothesis and every other element by reflexivity.  The
    types of the walk are those of the LEFT arguments, as [cumul_ctx_inst]
    prescribes, so no retyping of the tail is needed. *)
Lemma ctx_inst_OnOne2_cumul {Γ args args' Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound Γ a a') args args' ->
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args args' Δ.
Proof.
  intro hi. induction hi as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih]
    in args' |- *; intro o.
  - depelim o.
  - depelim o.
    + destruct p as [_ ih0]. eapply cumul_ctx_inst_ass; [exact (ih0 _ hi)|].
      exact (cumul_ctx_inst_refl hinst).
    + eapply cumul_ctx_inst_ass; [now apply cumul_Refl|exact (ih _ o)].
  - eapply cumul_ctx_inst_def. exact (ih _ o).
Qed.

Lemma ind_arg_sound Γ ind u args args' :
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound Γ a a') args args' ->
  red1a_sound Γ (tInd ind u args) (tInd ind u args').
Proof.
  intros o T ht.
  destruct (inversion_tInd ht) as [md [id [hw [hd [cu hi]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Ind;
    [exact hw|exact hd|exact cu|exact cu|apply cmp_universe_instance_refl; intro z; reflexivity
    |exact (ctx_inst_OnOne2_cumul hi o)].
Qed.

Lemma construct_arg_sound Γ ind k u args args' :
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound Γ a a') args args' ->
  red1a_sound Γ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o T ht.
  destruct (inversion_tConstruct ht) as [md [id [cd [hw [hd [cu hi]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Construct;
    [exact hw|exact hd|exact cu|exact cu|apply cmp_universe_instance_refl; intro z; reflexivity
    |exact (ctx_inst_OnOne2_cumul hi o)].
Qed.

(** *** Case branches *)

Lemma update_nth_length {A} (l : list A) i y y' :
  nth_error l i = Some y -> #|firstn i l ++ y' :: skipn (S i) l| = #|l|.
Proof.
  induction l as [|a l ih] in i |- *; destruct i; cbn; try discriminate; [reflexivity|].
  intro e. now rw (ih _ e).
Qed.

Lemma All2i_update {A B} {R : nat -> A -> B -> Type} n l1 l2 i x y y' :
  All2i R n l1 l2 -> nth_error l1 i = Some x -> nth_error l2 i = Some y ->
  (R (n + i)%nat x y -> R (n + i)%nat x y') ->
  All2i R n l1 (firstn i l2 ++ y' :: skipn (S i) l2).
Proof.
  intro h. induction h as [|n a b l1 l2 r h ih] in i |- *; destruct i; cbn;
    intros e1 e2 hr; try discriminate.
  - inversion e1; inversion e2; subst. constructor; [|exact h].
    rw -(PeanoNat.Nat.add_0_r n). exact (hr ltac:(rw PeanoNat.Nat.add_0_r; exact r)).
  - constructor; [exact r|]. apply (ih _ e1 e2).
    now rw PeanoNat.Nat.add_succ_comm.
Qed.

Lemma Forall2_update {A B} {R : A -> B -> Prop} l1 l2 i x y y' :
  Forall2 R l1 l2 -> nth_error l1 i = Some x -> nth_error l2 i = Some y ->
  (R x y -> R x y') -> Forall2 R l1 (firstn i l2 ++ y' :: skipn (S i) l2).
Proof.
  intro h. induction h as [|a b l1 l2 r h ih] in i |- *; destruct i; cbn;
    intros e1 e2 hr; try discriminate.
  - inversion e1; inversion e2; subst. constructor; [exact (hr r)|exact h].
  - constructor; [exact r|exact (ih _ e1 e2 hr)].
Qed.

Lemma All2i_update_All3 {A B C} {R : nat -> A -> B -> Type} {Q : B -> B -> C -> Type}
    n l1 l2 i x y y' :
  All2i R n l1 l2 -> nth_error l1 i = Some x -> nth_error l2 i = Some y ->
  (forall k a b, R k a b -> ∑ c, Q b b c) ->
  (R (n + i)%nat x y -> ∑ c, Q y y' c) ->
  ∑ cs, All3 Q l2 (firstn i l2 ++ y' :: skipn (S i) l2) cs.
Proof.
  intro h. induction h as [|n a b l1 l2 r h ih] in i |- *; destruct i; cbn;
    intros e1 e2 hrefl hr; try discriminate.
  - inversion e1; inversion e2; subst.
    destruct (hr ltac:(rw PeanoNat.Nat.add_0_r; exact r)) as [c hc].
    assert (tl : ∑ cs, All3 Q l2 l2 cs).
    { clear -h hrefl. induction h as [|n' a' b' l1' l2' r' h' ih'];
        [exists []; constructor|].
      destruct ih' as [cs hcs]. destruct (hrefl _ _ _ r') as [c' hc'].
      exists (c' :: cs). now constructor. }
    destruct tl as [cs hcs]. exists (c :: cs). now constructor.
  - destruct (hrefl _ _ _ r) as [c hc].
    destruct (ih i e1 e2 hrefl) as [cs hcs].
    { intro r'. apply hr. now rw -PeanoNat.Nat.add_succ_comm. }
    exists (c :: cs). now constructor.
Qed.

Lemma declared_inductive_unique {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' -> md = md' /\ id = id'.
Proof.
  intros h1 h2.
  unshelve eapply declared_inductive_to_gen in h1; tea.
  unshelve eapply declared_inductive_to_gen in h2; tea.
  destruct (declared_inductive_inj h1 h2) as [-> ->]. now split.
Qed.

Lemma case_br_sound Γ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  red1a_sound (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
    br.(bbody) b' ->
  red1a_sound Γ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd ih T ht.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique hd hd0) as [-> ->].
  set (br' := {| bcontext := br.(bcontext); bbody := b' |}).
  set (ptm := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p).
  pose proof (hsort := case_type_sorting hd hp hs hc).
  destruct hb as [wfb hbt].
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl ptm
    (firstn i brs ++ br' :: skipn (S i) brs)).
  { constructor.
    - exact (Forall2_update _ _ _ _ _ br' wfb hcd hbr (fun h => h)).
    - eapply (All2i_update _ _ _ _ _ _ br' hbt hcd hbr).
      intros [he [hw [hbody hty]]]. split; [exact he|]. split; [exact hw|]. split; [|exact hty].
      exact (cumul_typing wfΣ _ _ _ _ _ (ih _ hbody)).2. }
  assert (hbrs : ∑ typs, cumul_branches (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    Γ p brs (firstn i brs ++ br' :: skipn (S i) brs) typs).
  { eapply (All2i_update_All3 _ _ _ _ _ _ br' hbt hcd hbr).
    - intros k cd b [he [hw [hbody hty]]].
      eexists. split; [reflexivity|].
      apply cumul_Refl. rw case_branch_type_fst (case_branch_context_eq he) in hbody.
      exact hbody.
    - intros [he [hw [hbody hty]]].
      eexists. split; [reflexivity|].
      cbn [br' bbody]. rw -(case_branch_context_eq he). exact (ih _ hbody). }
  destruct hbrs as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Case with (typs := typs);
    [exact hd|apply compare_sort_refl|exact hp|exact hs|split; [exact wfb|exact hbt]|exact hsort
    |exact hp|exact hs|exact hb'|exact (ComputationalSoundness.case_predicate_comparison_refl hs hp)
    |now apply cumul_Refl|exact hbrs|].
  eapply type_Case; [exact hd|exact hp|exact hc|exact hs|exact hb'|exact hsort].
Qed.

End OriginTyped.
