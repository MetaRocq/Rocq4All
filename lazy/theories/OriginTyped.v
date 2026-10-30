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
  PCUICTelescopeWf PCUICGlobalEnv PCUICWfUniverses PCUICCtxInst PCUICEquality
  PCUICGuardSpecification PCUICRed1Guard.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICIrrelevantIota PCUICCaseInstantiation
  PCUICSubstitution PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICWeakeningTyp PCUICClosedTyp
  PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICComputationalNormalSound.
(* Not imported: [EngineSpec.wf_sort] (a constructor of [whnf_s]) would
   shadow [PCUICTyping.wf_sort]. *)
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch TemplateCaseTyping TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalApplicationCompleteness.
From MetaRocq.LazyLegacy Require Import TemplateAnnotationSearchFuel
  TemplateMetadataCompletenessFuel.
From MetaRocq.SafeChecker Require PCUICConversionCongruence TemplateCaseCompleteness
  TemplateCaseTyping TemplateConversionFoundations TemplateMetadataCompleteness
  TemplateAnnotationSearch.
From MetaRocq.LazyLegacy Require TemplateCaseCompletenessFuel TemplateConversionFoundationsFuel
  TemplateMetadataCompletenessFuel TemplateAnnotationSearchFuel.
Import PCUICConversionCongruence TemplateCaseCompleteness TemplateCaseCompletenessFuel
  TemplateCaseTyping TemplateConversionFoundations.TemplateConversionCase
  TemplateMetadataCompleteness TemplateMetadataCompletenessFuel TemplateAnnotationSearch
  TemplateAnnotationSearchFuel.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Abbreviation red1a := EngineSpec.red1a.
Local Open Scope type_scope.

(** ** A recursor for [red1a] with induction hypotheses under [OnOne2]

    The generated [red1a_rect] gives no hypothesis for the reduced element of
    an [OnOne2] list (the argument lists of [tInd]/[tConstruct], the case
    parameters and indices, the definitions of a (co)fixpoint block).  This
    one does: each list congruence receives the [OnOne2] of the step paired
    with the motive. *)

Section Red1aRect.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).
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

(** ** The static checks of a (co)fixpoint block under a step in a type

    [wf_fixpoint] reads, for each definition, the inductive of the [rarg]-th
    assumption of its type ([check_one_fix]: [decompose_prod_assum], then
    [smash_context]); [wf_cofixpoint] the inductive of the conclusion
    ([check_one_cofix]).  Both are stable under a [red1a] step of a type.

    For [check_one_fix] the smashing is replaced by [arg_head], which walks
    the type with an environment recording, for each binder in scope, the
    inductive head of the let body it stands for (if any): a let-bound
    variable is replaced by its body in the smashed context, and only the
    head of the assumption's type is read. *)

Section FixpointChecks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).
Local Open Scope nat_scope.

Definition henv := nat -> option kername.
Definition hcons (x : option kername) (e : henv) : henv :=
  fun n => match n with 0 => x | S n => e n end.
Definition hshift (j : nat) (e : henv) : henv := fun n => e (j + n).
Definition hins (n : nat) (x : option kername) (e : henv) : henv :=
  fun j => if Nat.ltb j n then e j else if Nat.eqb j n then x else e (j - 1).
Definition hnone : henv := fun _ => None.

Definition term_head (e : henv) (t : term) : option kername :=
  match t with
  | tInd (mkInd m _) _ _ => Some m
  | tRel n => e n
  | _ => None
  end.

Fixpoint arg_head (e : henv) (k : nat) (t : term) : option kername :=
  match t with
  | tProd _ _ _ A B => match k with 0 => term_head e A | S k => arg_head (hcons None e) k B end
  | tLetIn _ _ b _ t _ => arg_head (hcons (term_head e b) e) k t
  | _ => None
  end.

Lemma term_head_ext e e' t : (forall n, e n = e' n) -> term_head e t = term_head e' t.
Proof. intro h. destruct t; cbn; auto. Qed.

Lemma arg_head_ext e e' k t : (forall n, e n = e' n) -> arg_head e k t = arg_head e' k t.
Proof.
  induction t in e, e', k |- *; intro h; cbn; auto.
  - destruct k; [now apply term_head_ext|]. apply IHt2. intros []; cbn; auto.
  - apply IHt3. intros []; cbn; auto. now apply term_head_ext.
Qed.

Definition hle (e e' : henv) : Prop := forall n m, e n = Some m -> e' n = Some m.

Lemma term_head_mono e e' t m : hle e e' -> term_head e t = Some m -> term_head e' t = Some m.
Proof. intro h. destruct t; cbn; auto. Qed.

Lemma arg_head_mono e e' k t m : hle e e' -> arg_head e k t = Some m -> arg_head e' k t = Some m.
Proof.
  induction t in e, e', k |- *; intro h; cbn; try discriminate.
  - destruct k; [now apply term_head_mono|]. apply IHt2. intros [] m'; cbn; auto.
  - apply IHt3. intros [] m'; cbn; auto. now apply term_head_mono.
Qed.

Lemma term_head_lift e j t : term_head e (lift j 0 t) = term_head (hshift j e) t.
Proof.
  destruct t; cbn; try reflexivity; try (destruct ind; reflexivity).
Qed.

Lemma term_head_subst e b n t :
  term_head e (subst [b] n t) = term_head (hins n (term_head (hshift n e) b) e) t.
Proof.
  destruct t; cbn; try reflexivity; try (destruct ind; reflexivity).
  - unfold hins. destruct (Nat.leb_spec n n0).
    + destruct (n0 - n) eqn:ed.
      * cbn. rw term_head_lift.
        assert (n0 = n) as -> by lia. now rw PeanoNat.Nat.ltb_irrefl PeanoNat.Nat.eqb_refl.
      * cbn. try rw nth_error_nil. cbn.
        destruct (Nat.ltb_spec n0 n); try lia; destruct (Nat.eqb_spec n0 n); try lia;
          try (f_equal; lia).
    + cbn. destruct (Nat.ltb_spec n0 n); [reflexivity|lia].
Qed.

Lemma hins_hcons_eq n y e b j :
  hins (S n) (term_head (hshift (S n) (hcons y e)) b) (hcons y e) j =
  hcons y (hins n (term_head (hshift n e) b) e) j.
Proof.
  destruct j as [|j]; [reflexivity|].
  change (hcons y (hins n (term_head (hshift n e) b) e) (S j))
    with (hins n (term_head (hshift n e) b) e j).
  unfold hins. change (Nat.ltb (S j) (S n)) with (Nat.ltb j n).
  change (Nat.eqb (S j) (S n)) with (Nat.eqb j n).
  destruct (Nat.ltb_spec j n); [reflexivity|]. destruct (Nat.eqb_spec j n).
  - apply term_head_ext. intro i. reflexivity.
  - destruct j as [|j]; [lia|].
    replace (S (S j) - 1) with (S j) by lia. replace (S j - 1) with j by lia. reflexivity.
Qed.

(** Only one direction holds: a substituted variable in head position may
    become a binder spine, which a variable never reads as. *)
Lemma arg_head_subst e b n k t m :
  arg_head (hins n (term_head (hshift n e) b) e) k t = Some m ->
  arg_head e k (subst [b] n t) = Some m.
Proof.
  induction t in e, n, k |- *; cbn; try discriminate.
  - destruct k; [rw term_head_subst; exact (fun h => h)|].
    intro h. apply IHt2. erewrite arg_head_ext; [exact h|].
    intro j. apply hins_hcons_eq.
  - intro h. apply IHt3. erewrite arg_head_ext; [exact h|].
    intro j. rw term_head_subst. apply hins_hcons_eq.
Qed.

(** The environment agrees with the context: an inductive head recorded for
    a variable is the head of the let body it is bound to. *)
Definition henv_ok (Γ : context) (e : henv) : Prop :=
  forall n m, e n = Some m ->
    exists decl body, nth_error Γ n = Some decl /\ decl.(decl_body) = Some body /\
      term_head (hshift (S n) e) body = Some m.

Lemma henv_ok_vass Γ e na s A : henv_ok Γ e -> henv_ok (Γ ,, vass na s A) (hcons None e).
Proof.
  intros h [|n] m; cbn; [discriminate|]. intro en.
  destruct (h n m en) as [decl [body [e1 [e2 e3]]]]. exists decl, body. repeat split; auto;
    try (rw -e3; apply term_head_ext; intro i; reflexivity).
Qed.

Lemma henv_ok_vdef Γ e na s a A : henv_ok Γ e -> henv_ok (Γ ,, vdef na s a A) (hcons (term_head e a) e).
Proof.
  intros h [|n] m; cbn.
  - intro ea. eexists _, a. repeat split; auto;
      try (rw -ea; apply term_head_ext; intro i; reflexivity).
  - intro en. destruct (h n m en) as [decl [body [e1 [e2 e3]]]]. exists decl, body. repeat split; auto;
      try (rw -e3; apply term_head_ext; intro i; reflexivity).
Qed.

Lemma mkApps_fix_shape mfix idx (args : list app_annot) :
  (forall na sA sB A B, mkApps (tFix mfix idx) args <> tProd na sA sB A B) /\
  (forall na sA a A t B, mkApps (tFix mfix idx) args <> tLetIn na sA a A t B) /\
  (forall i u l, mkApps (tFix mfix idx) args <> tInd i u l) /\
  (forall n, mkApps (tFix mfix idx) args <> tRel n).
Proof.
  destruct args as [|a args] using rev_ind; [repeat split; intros; discriminate|].
  rw mkApps_app. repeat split; intros; discriminate.
Qed.

Ltac fix_shape_absurd :=
  match goal with H : mkApps (tFix ?mf ?ix) ?ar = _ |- _ =>
    let h1 := fresh in let h2 := fresh in let h3 := fresh in let h4 := fresh in
    destruct (mkApps_fix_shape mf ix ar) as [h1 [h2 [h3 h4]]];
    exfalso; first [exact (h1 _ _ _ _ _ H)|exact (h2 _ _ _ _ _ _ H)|exact (h3 _ _ _ H)|exact (h4 _ H)]
  end.

Lemma term_head_red1a {Γ t u e m} : red1a Σ Γ t u -> henv_ok Γ e ->
  term_head e t = Some m -> term_head e u = Some m.
Proof.
  intros r ok. destruct t; cbn; try discriminate.
  - intro en. destruct (ok _ _ en) as [decl [body [e1 [e2 e3]]]].
    inversion r; subst; try fix_shape_absurd.
    match goal with H : nth_error Γ _ = Some _, H' : decl_body _ = Some _ |- _ =>
      rw H in e1; noconf e1; rw H' in e2; noconf e2 end.
    now rw term_head_lift.
  - intro em. inversion r; subst; try fix_shape_absurd. exact em.
Qed.

Lemma arg_head_red1a {Γ t u} : red1a Σ Γ t u -> forall e k m, henv_ok Γ e ->
  arg_head e k t = Some m -> arg_head e k u = Some m.
Proof.
  induction 1; intros env kk mm ok; cbn; try discriminate; auto.
  - intro h. apply arg_head_subst. erewrite arg_head_ext; [exact h|].
    intros [|j]; unfold hins, hcons; cbn.
    + apply term_head_ext. intro i. reflexivity.
    + destruct (Nat.ltb_spec (S j) 0); [lia|]. replace (S j - 1) with j by lia. reflexivity.
  - destruct (mkApps_fix_shape mfix idx args) as [h1 [h2 _]].
    destruct (mkApps (tFix mfix idx) args) eqn:ea; cbn; try discriminate.
    + now destruct (h1 _ _ _ _ _ eq_refl).
    + now destruct (h2 _ _ _ _ _ _ eq_refl).
  - destruct kk; [|auto]. intro h. eapply term_head_red1a; eassumption.
  - destruct kk; [auto|]. apply IHX. now apply henv_ok_vass.
  - apply arg_head_mono. intros [|n] m'; cbn; [|auto]. intro h. eapply term_head_red1a; eassumption.
  - apply IHX. now apply henv_ok_vdef.
Qed.

(** [check_one_fix] is [arg_head] in the empty environment: [ahr] reads a
    context outermost first as [arg_head] reads a binder spine, and the
    smashed context's assumptions are read the same way. *)
Fixpoint ahr (e : henv) (k : nat) (l : context) : option kername :=
  match l with
  | [] => None
  | d :: l =>
    match d.(decl_body) with
    | None => match k with 0 => term_head e d.(decl_type) | S k => ahr (hcons None e) k l end
    | Some b => ahr (hcons (term_head e b) e) k l
    end
  end.

Lemma ahr_ext e e' k l : (forall n, e n = e' n) -> ahr e k l = ahr e' k l.
Proof.
  induction l as [|[na [b|] ty s] l ih] in e, e', k |- *; intro h; cbn; auto.
  - apply ih. intros []; cbn; auto. now apply term_head_ext.
  - destruct k; [now apply term_head_ext|]. apply ih. intros []; cbn; auto.
Qed.

Lemma arg_head_ahr e k t :
  arg_head e k t = ahr e k (List.rev (decompose_prod_assum [] t).1).
Proof.
  induction t in e, k |- *; cbn; try reflexivity.
  - rw (decompose_prod_assum_ctx [_] t2).
    destruct (decompose_prod_assum [] t2) as [c u] eqn:ed. cbn.
    rw /app_context List.rev_app_distr /=.
    destruct k; [reflexivity|]. rw IHt2; try rw ed; reflexivity.
  - rw (decompose_prod_assum_ctx [_] t3).
    destruct (decompose_prod_assum [] t3) as [c u] eqn:ed. cbn.
    rw /app_context List.rev_app_distr /=.
    rw IHt3; try rw ed; reflexivity.
Qed.

Lemma ahr_subst_context e b n k Γ :
  ahr e k (List.rev (subst_context [b] n Γ)) =
  ahr (hins n (term_head (hshift n e) b) e) k (List.rev Γ).
Proof.
  revert e n k. induction Γ as [|d Γ ih] using rev_ind; intros e n k; [reflexivity|].
  change (Γ ++ [d]) with ([d] ,,, Γ).
  rw subst_context_app /app_context List.rev_app_distr /= List.rev_app_distr /=.
  destruct d as [na [b0|] ty s]; cbn.
  - rw ih. apply ahr_ext. intro j. rw term_head_subst. apply hins_hcons_eq.
  - destruct k; [apply term_head_subst|].
    rw ih. apply ahr_ext. intro j. apply hins_hcons_eq.
Qed.

Definition smashed_arg_head (k : nat) (ctx : context) : option kername :=
  match nth_error (List.rev (smash_context [] ctx)) k with
  | Some d => term_head hnone d.(decl_type)
  | None => None
  end.

Lemma smashed_arg_head_ahr N k ctx : #|ctx| <= N ->
  smashed_arg_head k ctx = ahr hnone k (List.rev ctx).
Proof.
  induction N as [|N ihN] in k, ctx |- *; intro hl.
  - destruct ctx; [destruct k; reflexivity|cbn in hl; lia].
  - destruct ctx as [|d ctx] using rev_ind; [destruct k; reflexivity|].
    clear IHctx. rw length_app /= in hl.
    rw List.rev_app_distr /=.
    destruct d as [na [b|] ty s]; cbn.
    + unfold smashed_arg_head. rw smash_context_app_def.
      fold (smashed_arg_head k (subst_context [b] 0 ctx)).
      rw ihN; [rw subst_context_length; lia|].
      rw ahr_subst_context. apply ahr_ext. intros [|j]; unfold hins, hcons; cbn.
      * apply term_head_ext. intro i. reflexivity.
      * destruct (Nat.ltb_spec (S j) 0); [lia|]. replace (S j - 1) with j by lia. reflexivity.
    + unfold smashed_arg_head. rw smash_context_app_ass List.rev_app_distr /=.
      destruct k as [|k]; [reflexivity|].
      change (smashed_arg_head k ctx = ahr (hcons None hnone) k (List.rev ctx)).
      rw ihN; [lia|].
      apply ahr_ext. intros []; reflexivity.
Qed.

Lemma check_one_fix_arg_head d :
  check_one_fix d = arg_head hnone d.(rarg) d.(dtype).
Proof.
  destruct d as [na ty bo k s]. unfold check_one_fix. cbn.
  rw arg_head_ahr. destruct (decompose_prod_assum [] ty) as [ctx concl]. cbn.
  rw -(smashed_arg_head_ahr #|ctx| k ctx (le_n _)). unfold smashed_arg_head.
  destruct nth_error as [argd|]; [|reflexivity].
  destruct (decl_type argd); cbn; try reflexivity; destruct ind; reflexivity.
Qed.

Lemma check_one_fix_red1a {Γ d d' m} :
  red1a Σ Γ d.(dtype) d'.(dtype) -> d.(rarg) = d'.(rarg) ->
  check_one_fix d = Some m -> check_one_fix d' = Some m.
Proof.
  intros r e. rw !check_one_fix_arg_head -e.
  apply (arg_head_red1a r). intros n m' h. discriminate h.
Qed.

(** The conclusion's inductive, for [check_one_cofix]. *)
Definition concl_ind (t : term) : option kername :=
  match (decompose_prod_assum [] t).2 with
  | tInd (mkInd m _) _ _ => Some m
  | _ => None
  end.

Lemma concl_ind_prod na sA sB A B : concl_ind (tProd na sA sB A B) = concl_ind B.
Proof.
  unfold concl_ind. cbn. rw (decompose_prod_assum_ctx [_] B).
  now destruct (decompose_prod_assum [] B).
Qed.

Lemma concl_ind_let na sA a A t B : concl_ind (tLetIn na sA a A t B) = concl_ind t.
Proof.
  unfold concl_ind. cbn. rw (decompose_prod_assum_ctx [_] t).
  now destruct (decompose_prod_assum [] t).
Qed.

Lemma concl_ind_subst s n t m : concl_ind t = Some m -> concl_ind (subst s n t) = Some m.
Proof.
  induction t in n |- *; cbn [subst]; try (unfold concl_ind; cbn; discriminate).
  - rw !concl_ind_prod. apply IHt2.
  - rw !concl_ind_let. apply IHt3.
  - unfold concl_ind; cbn. exact (fun h => h).
Qed.

Lemma concl_ind_red1a {Γ t u m} : red1a Σ Γ t u -> concl_ind t = Some m -> concl_ind u = Some m.
Proof.
  induction 1; try rw !concl_ind_prod; try rw !concl_ind_let; auto;
    try (unfold concl_ind; cbn; discriminate).
  - apply concl_ind_subst.
  - destruct (mkApps_fix_shape mfix idx args) as [h1 [h2 [h3 _]]].
    unfold concl_ind. destruct (mkApps (tFix mfix idx) args) eqn:ea; cbn; try discriminate.
    + now destruct (h1 _ _ _ _ _ eq_refl).
    + now destruct (h2 _ _ _ _ _ _ eq_refl).
    + now destruct (h3 _ _ _ eq_refl).
Qed.

Lemma check_one_cofix_concl_ind d : check_one_cofix d = concl_ind d.(dtype).
Proof.
  destruct d as [na ty bo k s]. unfold check_one_cofix, concl_ind. cbn.
  destruct (decompose_prod_assum [] ty) as [ctx concl]. cbn.
  destruct concl; cbn; try reflexivity; destruct ind; reflexivity.
Qed.

Lemma check_one_cofix_red1a {Γ d d' m} :
  red1a Σ Γ d.(dtype) d'.(dtype) -> check_one_cofix d = Some m -> check_one_cofix d' = Some m.
Proof. intro r. rw !check_one_cofix_concl_ind. exact (concl_ind_red1a r). Qed.

End FixpointChecks.

(** ** The typed origin lemma *)

Section OriginTyped.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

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
    { clear - gcc h hrefl. induction h as [|n' a' b' l1' l2' r' h' ih'];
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

(** *** Case return

    The branches' types read the motive, so a step in the return moves every
    branch type; [case_branch_type_conv] carries each branch body across.

    The helpers [case_branch_type_conv], [cumul_app_spine_sort],
    [it_mkLambda_or_LetIn_conv_prod] and [all2i_declared] come from
    [safechecker/theories/PCUICConversionCongruence.v]. *)


Lemma case_ret_sound Γ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  red1a_sound (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  red1a_sound Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 ih T ht.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique hd hd0) as [-> ->].
  set (p' := set_preturn p ret').
  set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p).
  pose proof (hsort := case_type_sorting hd hp hs hc).
  pose proof (hwalk := case_predicate_ctx_inst (typing_wf_local hc) hd hs hc).
  pose proof (hs0 := hs).
  destruct hs0 as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta indices_eq sort_eq].
  subst ps.
  pose proof (cret := ih _ hp).
  pose proof (hp' := (cumul_typing wfΣ _ _ _ _ _ cret).2).
  change (typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p') p'.(preturn)
    (tSort p'.(psort))) in hp'.
  pose proof (ws := typing_wf_sort wfΣ hp).
  pose proof (hss := type_Sort Σ (Γ ,,, predctx) p.(psort) wf_pctx ws).
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort)
    mdecl idecl p'.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p')).
  { econstructor; first [exact eq_refl|eassumption]. }
  (* the motive moves, and so does every branch type *)
  pose proof (hb0 := hb). destruct hb as [wfb hbt].
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort)
    mdecl idecl (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p') brs).
  { constructor; [exact wfb|].
    pose proof (hdecl := all2i_declared (n := 0) hd (fun i cd e => e) hbt).
    eapply All2i_impl; [exact hdecl|].
    intros k cd br [hcd [he [hw [hbody hty]]]].
    pose proof (cty := case_branch_type_conv (p := p) (p' := p') wfΣ eq_refl eq_refl eq_refl eq_refl
      hcd conv_pctx he ws wf_pctx hp hp' cret hw hty).
    split; [exact he|]. split; [exact hw|].
    pose proof (hty' := (cumul_typing wfΣ _ _ _ _ _ cty).2).
    split; [|exact hty'].
    eapply type_Cumul; [exact hbody|exact hty'|exact cty]. }
  (* the node's type moves the same way *)
  assert (ccase : cumulSpec0 typing Σ Γ Conv
    (case_type predctx p p.(pindices) c)
    (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p') p' p'.(pindices) c)
    (tSort p.(psort))).
  { unfold case_type.
    eapply (cumul_app_spine_sort wfΣ);
      [exact wf_pctx|exact ws|exact hwalk
      |exact (type_annotated_lambda_prod (wfΣ := wfΣ) hp hss)
      |exact (type_annotated_lambda_prod (wfΣ := wfΣ) hp' hss)
      |exact (it_mkLambda_or_LetIn_conv_prod wfΣ wf_pctx ws cret)]. }
  pose proof (hsort' := (cumul_typing wfΣ _ _ _ _ _ ccase).2).
  assert (hendpoint : typing Σ Γ (tCase ci p' c brs) (case_type predctx p p.(pindices) c)).
  { eapply type_Cumul; [|exact hsort|apply cumul_Sym; exact ccase].
    eapply type_Case; [exact hd|exact hp'|exact hc|exact hs'|exact hb'|exact hsort']. }
  assert (cpred : cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) p.(psort)).
  { unfold cumul_predicate. repeat split.
    - rw -indices_eq. exact (cumul_ctx_inst_refl ind_inst).
    - apply cmp_universe_instance_refl. intro z. reflexivity.
    - reflexivity.
    - rw -(case_predicate_context_eq conv_pctx). exact cret. }
  destruct (ComputationalSoundness.case_branches_comparison_refl hb0) as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Case with (typs := typs);
    [exact hd|apply compare_sort_refl|exact hp|exact hs|exact hb0|exact hsort
    |exact hp'|exact hs'|exact hb'|exact cpred|now apply cumul_Refl|exact hbrs|exact hendpoint].
Qed.

(** *** Case indices

    The indices are read by the scrutinee's type and by the result type
    only: the predicate context, the motive and the branch types do not
    mention them.  The right-hand node's side conditions are those of the
    left with the new argument walk, which the [tInd] congruence's typing
    boundary supplies; the comparison is then [case_comparison_step]. *)

Lemma ctx_inst_OnOne2_cumul_typed {Γ args args' Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound Γ a a') args args' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' Δ.
Proof.
  intro hi. induction hi as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih]
    in args' |- *; intro o.
  - depelim o.
  - depelim o.
    + destruct p as [_ ih0]. pose proof (cc := ih0 _ hi).
      eapply cumul_ctx_inst_ass; [exact (cc, (hi, (cumul_typing wfΣ _ _ _ _ _ cc).2))|].
      exact (cumul_ctx_inst_refl_typed hinst).
    + eapply cumul_ctx_inst_ass; [exact (cumul_Refl typing Σ _ Conv _ _ hi, (hi, hi))|exact (ih _ o)].
  - eapply cumul_ctx_inst_def. exact (ih _ o).
Qed.

Lemma case_ind_sound Γ ci p indices' c brs :
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound Γ a a') p.(pindices) indices' ->
  red1a_sound Γ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o T ht.
  set (p' := {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |}).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (hw := typing_wf_local hc).
  pose proof (hs0 := hs).
  destruct hs0 as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta indices_eq sort_eq].
  (* the new argument walk, from the [tInd] congruence *)
  pose proof (o' := OnOne2_app _ p.(pparams) _ _ o).
  pose proof (cw := ctx_inst_OnOne2_cumul_typed ind_inst o').
  assert (cind : cumulSpec0 typing Σ Γ Conv
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices'))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind;
      [exact hw|exact hd|exact cons|exact cons|apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (ctx_inst_OnOne2_cumul ind_inst o')]. }
  pose proof (hind' := (cumul_typing wfΣ _ _ _ _ _ cind).2).
  destruct (inversion_tInd hind') as [md' [id' [_ [hd' [_ ind_inst']]]]].
  destruct (declared_inductive_unique hd hd') as [<- <-].
  pose proof (hc' := type_Cumul _ _ _ _ _ _ hc hind' cind).
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps
    md id p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { econstructor; first [exact eq_refl|exact ind_inst'|eassumption]. }
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { destruct hb as [wfb hbt]. constructor; [exact wfb|].
    eapply All2i_impl; [exact hbt|]. intros k cd br x. exact x. }
  assert (cpred : cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) ps).
  { unfold cumul_predicate. repeat split.
    - exact (ctx_inst_OnOne2_cumul ind_inst o').
    - apply cmp_universe_instance_refl. intro z. reflexivity.
    - reflexivity.
    - rw -(case_predicate_context_eq conv_pctx). now apply cumul_Refl. }
  assert (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
  { apply cmp_universe_instance_refl. intro z. reflexivity. }
  destruct (case_predicate_conv_subslet wfΣ hw hd hs hs' hc hc' einst cw (cumul_Refl typing Σ _ Conv _ _ hc))
    as [sind [sind' [hτ [hτ' hsubp]]]].
  destruct (ComputationalSoundness.case_branches_comparison_refl hb) as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  refine (case_comparison_step (wfΣ := wfΣ) (p := p) (p' := p') (c' := c) (brs' := brs) (ps' := ps)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hp hs hb hc hp hs' hb' hc' (compare_sort_refl _ _ ps) cpred
    (cumul_Refl typing Σ _ Conv _ _ hc) hbrs hτ hτ' hsubp hp _ _
    (cumul_Refl typing Σ _ Conv _ _ hp) (compare_sort_refl _ _ ps)).
  - exact (cumul_ctx_pb_refl (typing_wf_local hp)).
  - exact (cumul_ctx_pb_refl (typing_wf_local hp)).
Qed.

(** *** (Co)fixpoint bodies

    [cumul_Fix] carries the RIGHT block's guard, [fix_guard Σ Γ mfix'], and
    the typing of its obligations.  The guard is an abstract predicate
    ([PCUICCumulativitySpec.GuardChecker]) and [GuardCheckerCorrect]
    ([PCUICGuardSpecification.v]) has no axiom saying that it is stable under
    reduction.  So no proof of the (co)fixpoint congruences can do without a
    stability hypothesis; it is stated here for [red1a], and it is the ONLY
    hypothesis of the theorem besides [wf Σ] and [Property1 Σ]. *)
Definition guard_red1a_stable : Type :=
  forall Γ mfix mfix' idx,
    (red1a Σ Γ (tFix mfix idx) (tFix mfix' idx) -> fix_guard Σ Γ mfix ->
      fix_guard Σ Γ mfix' ×
      (All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix'))) ×
    (red1a Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx) -> cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix').

Lemma OnOne2_mapi_rec_eq {A B} (f : nat -> A -> B) (R : A -> A -> Type) l l' n :
  OnOne2 R l l' -> (forall x y, R x y -> forall k, f k x = f k y) ->
  mapi_rec f l n = mapi_rec f l' n.
Proof.
  intro o. induction o as [hd hd' tl r|hd tl tl' o ih] in n |- *; intro he; cbn.
  - now rw (he _ _ r n).
  - now rw ih.
Qed.

Lemma OnOne2_map_eq {A B} (f : A -> B) (R : A -> A -> Type) l l' :
  OnOne2 R l l' -> (forall x y, R x y -> f x = f y) -> map f l = map f l'.
Proof.
  intro o. induction o as [hd hd' tl r|hd tl tl' o ih]; intro he; cbn.
  - now rw (he _ _ r).
  - now rw ih.
Qed.

Lemma OnOne2_forallb {A} (f : A -> bool) (R : A -> A -> Type) l l' :
  OnOne2 R l l' -> (forall x y, R x y -> f x -> f y) -> forallb f l -> forallb f l'.
Proof.
  intro o. induction o as [hd hd' tl r|hd tl tl' o ih]; intros he; cbn;
    move/andP => [h1 h2]; apply/andP; split; auto.
  exact (he _ _ r h1).
Qed.

Lemma OnOne2_All_All {A} {P : A -> Type} {R : A -> A -> Type} l l' :
  All P l -> OnOne2 R l l' -> (forall x y, P x -> R x y -> P y) -> All P l'.
Proof.
  intros ha o. induction o as [hd hd' tl r|hd tl tl' o ih] in ha |- *; intro he;
    depelim ha; constructor; auto.
  exact (he _ _ p r).
Qed.

Lemma OnOne2_All_All2 {A} {P : A -> Type} {R Q : A -> A -> Type} l l' :
  All P l -> OnOne2 R l l' -> (forall x, P x -> Q x x) -> (forall x y, P x -> R x y -> Q x y) ->
  All2 Q l l'.
Proof.
  intros ha o hr he. induction o as [hd hd' tl r|hd tl tl' o ih] in ha |- *; depelim ha.
  - constructor; [exact (he _ _ p r)|].
    clear - gcc ha hr. induction ha; constructor; auto.
  - constructor; [exact (hr _ p)|exact (ih ha)].
Qed.

Lemma All_pair {A} {P Q : A -> Type} l : All P l -> All Q l -> All (fun x => P x × Q x) l.
Proof. induction 1; intro h; depelim h; constructor; auto. Qed.

Lemma isLambda_red1a {Γ b b'} : red1a Σ Γ b b' -> isLambda b -> isLambda b'.
Proof.
  intros r hl. destruct b; try discriminate.
  inversion r; subst; try reflexivity.
  match goal with H : mkApps (tFix _ _) ?args = tLambda _ _ _ _ _ _ |- _ =>
    destruct args using rev_ind; [discriminate|rw mkApps_app in H; discriminate] end.
Qed.

Abbreviation body_step Γ mfix := (fun d d' =>
  red1a Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
  red1a_sound (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
  ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))).

Lemma body_step_fix_context {Γ mfix mfix'} :
  OnOne2 (body_step Γ mfix) mfix mfix' -> fix_context mfix' = fix_context mfix.
Proof.
  intro o. unfold fix_context, mapi. f_equal. symmetry.
  eapply OnOne2_mapi_rec_eq; [exact o|].
  intros [na s ty b k] [na' s' ty' b' k'] [_ [_ e]] i. cbn in e. noconf e. reflexivity.
Qed.

(** The block's typing, moved along a body step: the types are the same,
    the fixpoint context is the same, and the reduced body is typed at its
    declared type by the induction hypothesis. *)
Lemma body_step_typing {Γ mfix mfix'} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  OnOne2 (body_step Γ mfix) mfix mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ×
  cumul_mfixpoint (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix'.
Proof.
  intros htys hbods o.
  rw (body_step_fix_context o).
  split; [|split].
  - eapply OnOne2_All_All; [exact htys|exact o|].
    intros [na s ty b k] [na' s' ty' b' k'] h [_ [_ e]]. cbn in e. noconf e. exact h.
  - eapply OnOne2_All_All; [exact hbods|exact o|].
    intros [na s ty b k] [na' s' ty' b' k'] h [_ [ih e]]. cbn in e, ih. noconf e.
    destruct h as [hb hs]. split; [|exact hs].
    exact (cumul_typing wfΣ _ _ _ _ _ (ih _ hb)).2.
  - unfold cumul_mfixpoint.
    eapply OnOne2_All_All2; [exact (All_pair _ htys hbods)|exact o| |].
    + intros [na s ty b k] [ht [hb _]]. cbn in *.
      repeat split; try reflexivity.
      all: apply cumul_Refl; first [exact (unlift_TypUniv ht)|exact hb].
    + intros [na s ty b k] [na' s' ty' b' k'] [ht [hb _]] [_ [ih e]]. cbn in e, ih |- *. noconf e.
      repeat split; try reflexivity.
      all: first [exact (ih _ hb)|apply cumul_Refl; exact (unlift_TypUniv ht)].
Qed.

Lemma fix_body_sound (hguard : guard_red1a_stable) Γ mfix mfix' idx :
  OnOne2 (body_step Γ mfix) mfix mfix' ->
  red1a_sound Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o T ht.
  pose proof (r := EngineSpec.ra_fix_body Σ Γ mfix mfix' idx
    (OnOne2_impl o (fun d d' h => (h.1, h.2.2)))).
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods [hwf hob]]]]]]].
  destruct ((hguard Γ mfix mfix' idx).1 r hg) as [hg' hobf].
  destruct (body_step_typing htys hbods o) as [htys' [hbods' hcm]].
  assert (hwf' : wf_fixpoint Σ mfix').
  { move: hwf. rw /wf_fixpoint /wf_fixpoint_gen.
    move/andP => [hl hrest]. apply/andP; split.
    - eapply OnOne2_forallb; [exact o| |exact hl].
      intros d d' [rb _]. exact (isLambda_red1a rb).
    - erewrite <- (OnOne2_map_eq check_one_fix); [exact hrest|exact o|].
      intros [na s ty b k] [na' s' ty' b' k'] [_ [_ e]]. cbn in e. noconf e. reflexivity. }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Fix;
    [exact hnth|exact hw|exact hg|exact hg'
    |exact htys|exact hbods|exact htys'|exact hbods'|exact hwf|exact hwf'|exact hcm
    |exact hob|exact (hobf hob)].
Qed.

Lemma cofix_body_sound (hguard : guard_red1a_stable) Γ mfix mfix' idx :
  OnOne2 (body_step Γ mfix) mfix mfix' ->
  red1a_sound Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o T ht.
  pose proof (r := EngineSpec.ra_cofix_body Σ Γ mfix mfix' idx
    (OnOne2_impl o (fun d d' h => (h.1, h.2.2)))).
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (body_step_typing htys hbods o) as [htys' [hbods' hcm]].
  assert (hwf' : wf_cofixpoint Σ mfix').
  { move: hwf. rw /wf_cofixpoint /wf_cofixpoint_gen.
    assert (em : map check_one_cofix mfix = map check_one_cofix mfix').
    { eapply OnOne2_map_eq; [exact o|].
      intros [na s ty b k] [na' s' ty' b' k'] [_ [_ e]]. cbn in e. noconf e. reflexivity. }
    rw em. exact (fun h => h). }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_CoFix;
    [exact hnth|exact hw|exact hg|exact ((hguard Γ mfix mfix' idx).2 r hg)
    |exact htys|exact hbods|exact htys'|exact hbods'|exact hwf|exact hwf'|exact hcm].
Qed.

(** *** (Co)fixpoint types

    A step in a declared type moves the block's context: every body is
    carried to the new context ([alpha_fix_context_cc] and
    [context_cumulativity_typing]), and the body whose own type moved is
    retyped by the weakened induction hypothesis. *)

Lemma wf_local_fix_context_types_gen {Γ} ds : forall Δ,
  wf_local Σ (Γ ,,, Δ) -> All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  wf_local Σ (Γ ,,, Δ ,,, fix_context_gen #|Δ| ds).
Proof.
  induction ds as [|d ds ih]; intros Δ hw hall; [exact hw|].
  depelim hall. rw alpha_app_context_fix_context_gen_cons.
  apply (ih (Δ ,, vass d.(dname) d.(dsort) (lift0 #|Δ| d.(dtype)))); [|exact hall].
  apply localenv_cons_abs; [exact hw|].
  destruct o as [hu [s0 [hty [es hr]]]].
  exact (hu, (s0; (weakening Σ Γ Δ _ _ wfΣ hw hty, conj es hr))).
Qed.

Lemma wf_local_fix_context_types {Γ mfix} :
  wf_local Σ Γ -> All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof.
  intros hw hall. exact (wf_local_fix_context_types_gen mfix [] hw hall).
Qed.

Lemma All2_All_right' {A} {Q : A -> A -> Type} {P : A -> Type} l l' :
  All2 Q l l' -> (forall x y, Q x y -> P y) -> All P l'.
Proof. induction 1; intro h; constructor; eauto. Qed.

Abbreviation type_step Γ := (fun d d' : def sort term =>
  red1a Σ Γ d.(dtype) d'.(dtype) × red1a_sound Γ d.(dtype) d'.(dtype) ×
  ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))).

Lemma type_step_typing {Γ mfix mfix'} :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  OnOne2 (type_step Γ) mfix mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ×
  cumul_mfixpoint (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix'.
Proof.
  intros hw htys hbods o.
  pose proof (hlen := OnOne2_length o).
  assert (hn : #|fix_context mfix'| = #|fix_context mfix|) by now rw !fix_context_length.
  (* the new types *)
  assert (htys' : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix').
  { eapply OnOne2_All_All; [exact htys|exact o|].
    intros [na ty bo k s] [na' ty' bo' k' s'] h [_ [ih e]]. cbn in e, ih |- *. noconf e.
    destruct h as [hu [s0 [hty [es hr]]]]. cbn in es. subst s0.
    exact (hu, (s; ((cumul_typing wfΣ _ _ _ _ _ (ih _ hty)).2, conj eq_refl hr))). }
  pose proof (hw' := wf_local_fix_context_types hw htys').
  pose proof (hcl := wf_local_closed_context hw).
  (* the two block contexts, right to left *)
  assert (rel : All2 (fun d' d =>
      (cumulSpec0 typing Σ Γ Conv d'.(dtype) d.(dtype) (tSort d'.(dsort)))
      × (Σ ;;; Γ |- d.(dtype) : tSort d'.(dsort))
      × eq_binder_annot d'.(dname) d.(dname)
      × compare_sort Σ Conv d'.(dsort) d.(dsort)) mfix' mfix).
  { apply All2_sym.
    eapply OnOne2_All_All2; [exact htys|exact o| |].
    - intros [na ty bo k s] h. cbn. pose proof (hty := unlift_TypUniv h). cbn in hty.
      repeat split; try reflexivity; try exact hty; now apply cumul_Refl.
    - intros [na ty bo k s] [na' ty' bo' k' s'] h [_ [ih e]]. cbn in e, ih |- *. noconf e.
      pose proof (hty := unlift_TypUniv h). cbn in hty. pose proof (c := ih _ hty).
      repeat split; try reflexivity; try exact hty; now apply cumul_Sym. }
  pose proof (cc := alpha_fix_context_cc (wfΣ := wfΣ) hw' rel).
  split; [exact htys'|split].
  - eapply All2_All_right'.
    + eapply (@OnOne2_All_All2 _ _ _ (fun d d' => on_def_body (lift_typing1 (typing Σ))
          (fix_context mfix') Γ d')); [exact (All_pair _ htys hbods)|exact o| |].
      * intros [na ty bo k s] [ht [hb [s1 [hs1 [_ hr1]]]]]. cbn in *.
        split; [|exists s1; split; [|split; [exact I|exact hr1]]].
        -- rw hn. exact (context_cumulativity_typing (wfΣ := wfΣ) cc hw' hb).
        -- rw hn. exact (context_cumulativity_typing (wfΣ := wfΣ) cc hw' hs1).
      * intros [na ty bo k s] [na' ty' bo' k' s'] [ht [hb _]] [_ [ih e]].
        cbn in e, ih |- *. noconf e.
        destruct ht as [hu [s0 [hty [es hr]]]]. cbn in es, hty, hr. subst s0.
        pose proof (c := ih _ hty).
        pose proof (hty' := (cumul_typing wfΣ _ _ _ _ _ c).2).
        pose proof (moved := context_cumulativity_typing (wfΣ := wfΣ) cc hw' hb).
        pose proof (clift := weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := fix_context mfix') hw' hcl c).
        pose proof (hsort' := weakening Σ Γ (fix_context mfix') _ _ wfΣ hw' hty').
        cbn in clift, hsort'.
        split; [|exists s; split; [exact hsort'|split; [exact I|exact hr]]].
        rw -hn in moved. eapply type_Cumul; [exact moved|exact hsort'|exact clift].
    + intros x y h. exact h.
  - unfold cumul_mfixpoint.
    eapply OnOne2_All_All2; [exact (All_pair _ htys hbods)|exact o| |].
    + intros [na ty bo k s] [ht [hb _]]. cbn in *.
      repeat split; try reflexivity.
      all: apply cumul_Refl; first [exact (unlift_TypUniv ht)|exact hb].
    + intros [na ty bo k s] [na' ty' bo' k' s'] [ht [hb _]] [_ [ih e]]. cbn in e, ih |- *. noconf e.
      repeat split; try reflexivity.
      all: first [exact (ih _ (unlift_TypUniv ht))|apply cumul_Refl; exact hb].
Qed.

Lemma OnOne2_map_option_out {A B} (f : A -> option B) (R : A -> A -> Type) l l' r :
  OnOne2 R l l' -> (forall x y m, R x y -> f x = Some m -> f y = Some m) ->
  map_option_out (map f l) = Some r -> map_option_out (map f l') = Some r.
Proof.
  intro o. induction o as [hd hd' tl h|hd tl tl' o ih] in r |- *; intro hf; cbn.
  - destruct (f hd) eqn:e; [|discriminate]. rw (hf _ _ _ h e). exact (fun x => x).
  - destruct (f hd); [|discriminate].
    destruct (map_option_out (map f tl)) eqn:e; [|discriminate].
    intro er. rw (ih _ hf eq_refl). exact er.
Qed.

Lemma fix_ty_sound (hguard : guard_red1a_stable) Γ mfix mfix' idx :
  OnOne2 (type_step Γ) mfix mfix' ->
  red1a_sound Γ (tFix mfix idx) (tFix mfix' idx).
Proof.
  intros o T ht.
  pose proof (r := EngineSpec.ra_fix_ty Σ Γ mfix mfix' idx
    (OnOne2_impl o (fun d d' h => (h.1, h.2.2)))).
  destruct (inversion_tFix ht) as [decl [hw [hg [hnth [htys [hbods [hwf hob]]]]]]].
  destruct ((hguard Γ mfix mfix' idx).1 r hg) as [hg' hobf].
  destruct (type_step_typing hw htys hbods o) as [htys' [hbods' hcm]].
  assert (hwf' : wf_fixpoint Σ mfix').
  { move: hwf. rw /wf_fixpoint /wf_fixpoint_gen.
    move/andP => [hl hrest]. apply/andP; split.
    - eapply OnOne2_forallb; [exact o| |exact hl].
      intros [na ty bo k s] [na' ty' bo' k' s'] [_ [_ e]]. cbn in e. noconf e. exact (fun h => h).
    - destruct (map_option_out (map check_one_fix mfix)) as [l|] eqn:em; [|discriminate].
      erewrite (OnOne2_map_option_out check_one_fix _ mfix mfix' l o); [exact hrest| |exact em].
      intros [na ty bo k s] [na' ty' bo' k' s'] m [rt [_ e]]. cbn in e, rt. noconf e.
      apply (check_one_fix_red1a Σ (Γ := Γ)); [exact rt|reflexivity]. }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Fix;
    [exact hnth|exact hw|exact hg|exact hg'
    |exact htys|exact hbods|exact htys'|exact hbods'|exact hwf|exact hwf'|exact hcm
    |exact hob|exact (hobf hob)].
Qed.

Lemma cofix_ty_sound (hguard : guard_red1a_stable) Γ mfix mfix' idx :
  OnOne2 (type_step Γ) mfix mfix' ->
  red1a_sound Γ (tCoFix mfix idx) (tCoFix mfix' idx).
Proof.
  intros o T ht.
  pose proof (r := EngineSpec.ra_cofix_ty Σ Γ mfix mfix' idx
    (OnOne2_impl o (fun d d' h => (h.1, h.2.2)))).
  destruct (inversion_tCoFix ht) as [decl [hw [hg [hnth [htys [hbods hwf]]]]]].
  destruct (type_step_typing hw htys hbods o) as [htys' [hbods' hcm]].
  assert (hwf' : wf_cofixpoint Σ mfix').
  { move: hwf. rw /wf_cofixpoint /wf_cofixpoint_gen.
    destruct (map_option_out (map check_one_cofix mfix)) as [l|] eqn:em; [|discriminate].
    erewrite (OnOne2_map_option_out check_one_cofix _ mfix mfix' l o); [exact (fun h => h)| |exact em].
    intros [na ty bo k s] [na' ty' bo' k' s'] m [rt [_ e]]. cbn in e, rt. noconf e.
    apply (check_one_cofix_red1a Σ (Γ := Γ)); exact rt. }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_CoFix;
    [exact hnth|exact hw|exact hg|exact ((hguard Γ mfix mfix' idx).2 r hg)
    |exact htys|exact hbods|exact htys'|exact hbods'|exact hwf|exact hwf'|exact hcm].
Qed.

(** ** Assembly

    The congruence not proved yet ([ra_case_par]) (see [## WP-C2 notes] in
    [LAZY_PORT_PLAN.md]), stated exactly as the recursor hands them over. *)
Abbreviation RPs := (fun Γ x y => red1a Σ Γ x y × red1a_sound Γ x y).

Definition red1a_open_cases : Type :=
  forall Γ ci p params' c brs,
     OnOne2 (RPs Γ) p.(pparams) params' ->
     red1a_sound Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).

Lemma fixdef_step_type_step {Γ mfix mfix'} :
  OnOne2 (fixdef_step RPs Γ) mfix mfix' -> OnOne2 (type_step Γ) mfix mfix'.
Proof. intro o. eapply OnOne2_impl; [exact o|]. intros d d' [[r ih] e]. exact (r, (ih, e)). Qed.

Lemma fixbody_step_body_step {Γ mfix mfix'} :
  OnOne2 (fixbody_step RPs Γ mfix) mfix mfix' -> OnOne2 (body_step Γ mfix) mfix mfix'.
Proof. intro o. eapply OnOne2_impl; [exact o|]. intros d d' [[r ih] e]. exact (r, (ih, e)). Qed.

(** Every [red1a] step but those of [red1a_open_cases] is a conversion at
    every type of its source. *)
Theorem red1a_cumul_open (hguard : guard_red1a_stable) (hopen : red1a_open_cases)
    Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht r. revert A ht.
  change (red1a_sound Γ t u).
  revert Γ t u r.
  apply (red1a_rect_nested Σ red1a_sound).
  - exact beta_sound.
  - exact zeta_sound.
  - exact rel_sound.
  - exact delta_sound.
  - exact iota_sound.
  - exact fix_sound.
  - exact cofix_proj_sound.
  - exact proj_sound.
  - intros; now apply prod_l_sound.
  - intros; now apply prod_r_sound.
  - intros; now apply lam_l_sound.
  - intros; now apply lam_r_sound.
  - intros; now apply let_d_sound.
  - intros; now apply let_ty_sound.
  - intros; now apply let_b_sound.
  - intros; now apply app_l_sound.
  - intros; now apply app_r_sound.
  - intros; now apply ind_arg_sound.
  - intros; now apply construct_arg_sound.
  - exact hopen.
  - intros; now apply case_ind_sound.
  - intros; eapply case_ret_sound; eassumption.
  - intros; now apply case_scr_sound.
  - intros; eapply case_br_sound; eassumption.
  - intros; now apply proj_c_sound.
  - intros; apply (fix_ty_sound hguard). now apply fixdef_step_type_step.
  - intros; apply (fix_body_sound hguard). now apply fixbody_step_body_step.
  - intros; apply (cofix_ty_sound hguard). now apply fixdef_step_type_step.
  - intros; apply (cofix_body_sound hguard). now apply fixbody_step_body_step.
Qed.

End OriginTyped.

(** ** The guard hypothesis, discharged

    [red1a] embeds into [PCUICRed1Guard.red1_guard] (the two relations have
    the same rules), and [PCUICRed1Guard.GuardRed1Stable] says that the guard
    and the typing of its obligations are preserved by a [red1_guard] step of
    a (co)fixpoint block in a well-formed environment. *)
Section GuardStability.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma red1a_red1_guard Γ t u : red1a Σ Γ t u -> red1_guard Σ Γ t u.
Proof.
  intro r. revert Γ t u r.
  apply (red1a_rect_nested Σ (red1_guard Σ)); intros.
  - apply rg_beta.
  - apply rg_zeta.
  - eapply rg_rel; eassumption.
  - eapply rg_delta; eassumption.
  - eapply rg_iota; eassumption.
  - eapply rg_fix; eassumption.
  - eapply rg_cofix_proj; eassumption.
  - eapply rg_proj; eassumption.
  - now apply rg_prod_l.
  - now apply rg_prod_r.
  - now apply rg_lam_l.
  - now apply rg_lam_r.
  - now apply rg_let_d.
  - now apply rg_let_ty.
  - now apply rg_let_b.
  - now apply rg_app_l.
  - now apply rg_app_r.
  - apply rg_ind_arg. eapply OnOne2_impl; [eassumption|]. intros ? ? [_ h]; exact h.
  - apply rg_construct_arg. eapply OnOne2_impl; [eassumption|]. intros ? ? [_ h]; exact h.
  - apply rg_case_par. eapply OnOne2_impl; [eassumption|]. intros ? ? [_ h]; exact h.
  - apply rg_case_ind. eapply OnOne2_impl; [eassumption|]. intros ? ? [_ h]; exact h.
  - eapply rg_case_ret; eassumption.
  - now apply rg_case_scr.
  - eapply rg_case_br; eassumption.
  - now apply rg_proj_c.
  - apply rg_fix_ty. eapply OnOne2_impl; [eassumption|]. intros ? ? [[_ h] e]; exact (h, e).
  - apply rg_fix_body. eapply OnOne2_impl; [eassumption|]. intros ? ? [[_ h] e]; exact (h, e).
  - apply rg_cofix_ty. eapply OnOne2_impl; [eassumption|]. intros ? ? [[_ h] e]; exact (h, e).
  - apply rg_cofix_body. eapply OnOne2_impl; [eassumption|]. intros ? ? [[_ h] e]; exact (h, e).
Qed.

Lemma guard_red1a_stable_holds : guard_red1a_stable (Σ := Σ).
Proof.
  intros Γ mfix mfix' idx. split; intros r hg.
  - exact ((guard_red1_stability Σ wfΣ Γ mfix mfix' idx).1 (red1a_red1_guard _ _ _ r) hg).
  - exact ((guard_red1_stability Σ wfΣ Γ mfix mfix' idx).2 (red1a_red1_guard _ _ _ r) hg).
Qed.

End GuardStability.


(** ** The parameters of a case ([ra_case_par])

    The right node's typing is rebuilt from the declaration: its predicate
    and branch contexts by the safechecker's recovery lemmas
    ([reconstructed_predicate_head], [recovered_predicate_context_wf],
    [recovered_constructor_context_wf]), its branch types by
    [branch_type_conversion_same_sort] below, and the comparison is then
    [case_comparison_step].

    [motive_spine_conversion_same_sort] and [branch_type_conversion_same_sort]
    are normalization-free restatements of
    [TemplateCaseCompleteness.reconstructed_motive_spine_conversion] and
    [TemplateCaseCompleteness.reconstructed_branch_type_conversion]: the
    originals take [DeepNormalizationIn] (and [Property1]) only to compare
    the two predicates' sorts ([reconstructed_domain_sort]); a parameter step
    leaves the sort unchanged, so the comparison is reflexivity
    ([esort]).  The proofs are otherwise the originals, verbatim. *)

Lemma motive_spine_conversion_same_sort {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ)
    {Γ ci md id p p' c c'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p) (shape' : wf_predicate md id p')
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (ht : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
    (ht' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)))
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hc' : typing Σ Γ c' (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (subjects : cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (contexts : conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)))
    (esort : p'.(psort) = p.(psort)) :
  cumulSpec0 typing Σ Γ Conv
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)
    (case_type (case_predicate_context ci.(ci_ind) md id p') p' p'.(pindices) c') (tSort p.(psort)).
Proof.
  pose proof (hwΓ := typing_wf_local hc).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s' head'].
  pose proof (walk := typed_inductive_arguments wfΣ declared head).
  pose proof (walk' := typed_inductive_arguments wfΣ declared head').
  pose proof (hw := typing_wf_local ht).
  pose proof (hw' := typing_wf_local ht').
  destruct (reconstructed_predicate_spine_substitutions wfΣ hwΓ declared shape shape'
    instance instance' hw hw' cache cache' walk walk' hc hc' instances arguments subjects)
    as [σ [σ' [sub [sub' substitutions]]]].
  pose proof (rightAtLeft := context_cumulativity_typing (wfΣ := wfΣ)
    (conv_ctx_cumul_ctx contexts) hw ht').
  unfold case_type, case_motive.
  exact (annotated_motive_spine_conversion wfΣ hwΓ ht ht'
    (predicate_ctx_inst (wfΣ := wfΣ) hwΓ declared shape instance hw cache walk hc)
    (predicate_ctx_inst (wfΣ := wfΣ) hwΓ declared shape' instance' hw' cache' walk' hc')
    sub sub' substitutions contexts returns ltac:(rw esort; apply compare_sort_refl)).
Qed.


Section BranchTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem branch_type_conversion_same_sort {Γ ci md id p params' ret' ps' i cd br}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)))
    (esort : ps' = p.(psort)) :
  let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
    preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
  let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
  let ptm' := case_motive (case_predicate_context ci.(ci_ind) md id p') p' in
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
  typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cd).1)
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2 (tSort p.(psort)) ->
  cumulSpec0 typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).1) Conv
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2
    (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).2 (tSort p.(psort)).
Proof.
  intros p' ptm ptm' hret' sorted.
  pose proof (oldParameters := cumul_ctx_inst_left parameters).
  assert (shape' : wf_predicate md id p').
  { destruct shape as [count names]. split; [|exact names]. cbn.
    pose proof (length := All2_length (cumul_ctx_inst_All2 parameters)). cbn in count. lia. }
  pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch wfΣ
    hwΓ declared shape instance oldParameters cache cached (typing_wf_local hret) sorted).
  cbn zeta in oldConstructor. rw (case_branch_context_eq cached) in oldConstructor.
  destruct (reconstructed_branch_constructor wfΣ hwΓ declared instance cached parameters oldConstructor)
    as [[newConstructor constructors] [branchContexts heads]].
  pose (Δ := inst_case_branch_context p' br).
  pose (n := #|cd.(cstr_args)|).
  pose (indices := fun pars => map (subst (List.rev pars) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  pose (ctor := fun pars => tConstruct ci.(ci_ind) i p.(puinst)
    (map (lift0 n) pars ++ to_extended_list cd.(cstr_args))).
  pose proof (hwΔ := typing_wf_local newConstructor).
  change (wf_local Σ (Γ ,,, Δ)) in hwΔ.
  assert (size : #|Δ| = n).
  { unfold Δ. rw inst_case_branch_context_length.
    pose proof (length := All2_length cached). now rw cstr_branch_context_length in length. }
  destruct (cumul_typing wfΣ _ Conv _ _ _ heads) as [oldHead newHead].
  destruct (property1_ind_injective hInj (Γ ,,, Δ) ci.(ci_ind) p.(puinst) p.(puinst)
    _ _ _ _ _ oldHead newHead heads)
    as [md0 [id0 [declared0 [cu0 [cu0' [instances fullArguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typedArguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) (Γ ,,, Δ)
    (map (lift0 n) p.(pparams) ++ indices p.(pparams))
    (map (lift0 n) params' ++ indices params') (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact fullArguments|]. intros a a' A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  pose (lp := {| puinst := p.(puinst); pparams := map (lift0 n) p.(pparams);
    pcontext := p.(pcontext); preturn := lift n #|case_predicate_context ci.(ci_ind) md id p| p.(preturn);
    psort := p.(psort); pindices := indices p.(pparams) |}).
  pose (lp' := {| puinst := p.(puinst); pparams := map (lift0 n) params';
    pcontext := p.(pcontext); preturn := lift n #|case_predicate_context ci.(ci_ind) md id p'| ret';
    psort := ps'; pindices := indices params' |}).
  assert (leftShape : wf_predicate md id lp).
  { destruct shape as [count names]. split; [now cbn; rw length_map|exact names]. }
  assert (rightShape : wf_predicate md id lp').
  { destruct shape' as [count names]. split; [now cbn; rw length_map|exact names]. }
  assert (leftContext : case_predicate_context ci.(ci_ind) md id lp =
    lift_context n 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ n (proj1 declared) shape). }
  assert (rightContext : case_predicate_context ci.(ci_ind) md id lp' =
    lift_context n 0 (case_predicate_context ci.(ci_ind) md id p')).
  { symmetry. exact (lift_recovered_predicate_context wfΣ n (proj1 declared) shape'). }
  assert (leftReturn : typing Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp)
    lp.(preturn) (tSort p.(psort))).
  { rw leftContext. unfold lp; cbn. rw -size. exact (weakening_typing (wfΣ := wfΣ) hwΔ hret). }
  assert (rightReturn : typing Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp')
    lp'.(preturn) (tSort ps')).
  { rw rightContext. unfold lp'; cbn. rw -size. exact (weakening_typing (wfΣ := wfΣ) hwΔ hret'). }
  assert (sizes : #|case_predicate_context ci.(ci_ind) md id p| =
    #|case_predicate_context ci.(ci_ind) md id p'|).
  { rw (case_predicate_context_length shape) (case_predicate_context_length shape'). reflexivity. }
  assert (liftedReturns : cumulSpec0 typing Σ
    ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp) Conv lp.(preturn) lp'.(preturn)
    (tSort p.(psort))).
  { rw leftContext. unfold lp, lp'; cbn. rw -size -sizes.
    exact (weakening_cumulSpec0 (wfΣ := wfΣ) hwΔ
      (wf_local_closed_context (typing_wf_local hret)) returns). }
  pose proof (predicateContexts := predicate_context_conversion_from_spines wfΣ (proj1 declared)
    leftShape rightShape instance instance (typing_wf_local leftReturn) (typing_wf_local rightReturn)
    cache cache instances typedArguments).
  pose proof (comparison := motive_spine_conversion_same_sort wfΣ
    (proj1 declared) leftShape rightShape instance instance cache cache leftReturn rightReturn
    (cumul_typing wfΣ _ Conv _ _ _ constructors).1 newConstructor instances typedArguments
    constructors predicateContexts liftedReturns esort).
  unfold case_type, case_motive in comparison.
  rw leftContext rightContext in comparison.
  unfold lp, lp' in comparison. cbn in comparison.
  rw case_branch_type_fst (case_branch_context_eq (p := p') cached).
  change (cumulSpec0 typing Σ (Γ ,,, Δ) Conv
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2
    (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).2 (tSort p.(psort))).
  unfold case_branch_type, case_branch_type_gen, ptm, ptm', case_motive. cbn.
  rw !lift_it_mkLambda_or_LetIn !Nat.add_0_r. cbn. exact comparison.
Qed.

End BranchTypes.

Section CasePar.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The parameter walk, split off the argument walk of the scrutinee's type
    (the argument of [TemplateConversionFoundations.TemplateConversionCase.template_case_parameters],
    without the side conditions). *)
Lemma params_walk_of_args {Γ ci md id u pars indices} :
  declared_inductive Σ ci.(ci_ind) md id ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ (pars ++ indices) (List.rev (ind_telescope md id u)) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))).
Proof.
  intros declared count walk.
  assert (size : context_assumptions (List.rev (subst_instance u md.(ind_params))) = #|pars|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1). exact (eq_sym count). }
  unfold ind_telescope in walk.
  rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameters rest]. clear rest.
  rw size firstn_app firstn_all Nat.sub_diag /= app_nil_r in parameters.
  exact parameters.
Qed.

Lemma case_par_sound Γ ci p params' c brs :
  OnOne2 (fun a a' => red1a Σ Γ a a' × red1a_sound (Σ := Σ) Γ a a') p.(pparams) params' ->
  red1a_sound (Σ := Σ) Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o T ht.
  set (p' := set_pparams p params').
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (hw := typing_wf_local hc).
  pose proof (hs0 := hs).
  destruct hs0 as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta indices_eq sort_eq].
  subst ps.
  (* the argument walks, left and right *)
  pose proof (pwalk := template_case_parameters wfΣ hd hs).
  pose proof (cpar := ctx_inst_OnOne2_cumul_typed wfΣ pwalk o).
  pose proof (o' := OnOne2_app_r _ _ _ p.(pindices) o).
  pose proof (cw := ctx_inst_OnOne2_cumul_typed wfΣ ind_inst o').
  assert (cind : cumulSpec0 typing Σ Γ Conv
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (params' ++ p.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind;
      [exact hw|exact hd|exact cons|exact cons|apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (ctx_inst_OnOne2_cumul ind_inst o')]. }
  pose proof (hind' := (cumul_typing wfΣ _ _ _ _ _ cind).2).
  destruct (inversion_tInd hind') as [md' [id' [_ [hd' [_ ind_inst']]]]].
  destruct (declared_inductive_unique wfΣ hd hd') as [<- <-].
  pose proof (hc' := type_Cumul _ _ _ _ _ _ hc hind' cind).
  assert (count' : #|params'| = md.(ind_npars)).
  { rw -(OnOne2_length o). rw eq_npars. exact (eq_sym (proj1 wf_pred)) || (destruct wf_pred; lia). }
  pose proof (pwalk' := params_walk_of_args hd count' ind_inst').
  (* the right predicate context *)
  assert (reference : wf_local Σ (Γ ,,, inst_case_context p.(pparams) p.(puinst)
      (ind_predicate_context ci.(ci_ind) md id))).
  { pose proof (h := wf_pctx). rw (case_predicate_context_eq conv_pctx) in h.
    exact (wf_local_alpha_app (wfΣ := wfΣ) (inst_case_context_alpha _ _ _ _ conv_pctx) h). }
  pose proof (head := reconstructed_predicate_head wfΣ hw hd cons cpar reference).
  pose proof (hwR0 := recovered_predicate_context_wf wfΣ hw hd cons pwalk' head).
  pose proof (wf_pctx' := recovered_cached_predicate_context_wf wfΣ hwR0 conv_pctx).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p')) in wf_pctx'.
  assert (wf_pred' : wf_predicate md id p').
  { destruct wf_pred as [n names]. split; [|exact names]. cbn. rw -(OnOne2_length o). exact n. }
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p.(psort)
    md id p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { econstructor; first [exact eq_refl|exact ind_inst'|exact wf_pctx'|exact wf_pred'|eassumption]. }
  assert (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
  { apply cmp_universe_instance_refl. intro z. reflexivity. }
  pose proof (contexts := reconstructed_predicate_context_conversion wfΣ hd hs hs' einst cw).
  pose proof (back := conv_ctx_sym (wfΣ := wfΣ) wf_pctx wf_pctx' contexts).
  pose proof (hp' := context_cumulativity_typing (wfΣ := wfΣ) (conv_ctx_cumul_ctx back) wf_pctx' hp).
  change (typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn)
    (tSort p'.(psort))) in hp'.
  (* the branches, each carried to its new context and type *)
  pose proof (hb0 := hb). destruct hb0 as [wfb hbt].
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p.(psort) md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { constructor; [exact wfb|].
    pose proof (hdecl := all2i_declared (n := 0) hd (fun i cd e => e) hbt).
    eapply All2i_impl; [exact hdecl|].
    intros k cd br [hcd [he [hwb [hbody hty]]]].
    pose proof (ctype := branch_type_conversion_same_sort wfΣ hInj
      (params' := params') (ret' := p.(preturn)) (ps' := p.(psort))
      hw hcd wf_pred cons conv_pctx he cpar hp (cumul_Refl _ _ _ _ _ _ hp) eq_refl hp' hty).
    pose proof (hwb' := recovered_constructor_context_wf wfΣ (p := p') hw hcd cons pwalk' he).
    pose proof (bconv := reconstructed_branch_context_conversion wfΣ (p := p) (p' := p')
      (br := br) (br' := br) hw hcd cons cons einst pwalk pwalk' cw he he).
    pose proof (hsort' := (cumul_typing wfΣ _ _ _ _ _ ctype).2).
    pose proof (moved := context_cumulativity_typing (wfΣ := wfΣ)
      (conv_ctx_cumul_ctx (conv_ctx_sym (wfΣ := wfΣ) hwb hwb' bconv)) hwb' hbody).
    split; [exact he|]. split; [exact hwb'|]. split; [|exact hsort'].
    eapply type_Cumul; [exact moved|exact hsort'|exact ctype]. }
  assert (cpred : cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) p.(psort)).
  { unfold cumul_predicate. repeat split.
    - exact (ctx_inst_OnOne2_cumul ind_inst o').
    - exact einst.
    - reflexivity.
    - rw -(case_predicate_context_eq conv_pctx). now apply cumul_Refl. }
  destruct (case_predicate_conv_subslet wfΣ hw hd hs hs' hc hc' einst cw (cumul_Refl typing Σ _ Conv _ _ hc))
    as [sind [sind' [hτ [hτ' hsubp]]]].
  destruct (ComputationalSoundness.case_branches_comparison_refl hb) as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  refine (case_comparison_step (wfΣ := wfΣ) (p := p) (p' := p') (c' := c) (brs' := brs)
    (ps' := p.(psort)) (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hp hs hb hc hp' hs' hb' hc' (compare_sort_refl _ _ _) cpred
    (cumul_Refl typing Σ _ Conv _ _ hc) hbrs hτ hτ' hsubp hp' _ _
    (cumul_Refl typing Σ _ Conv _ _ hp) (compare_sort_refl _ _ _)).
  - exact (conv_ctx_cumul_ctx back).
  - exact (conv_ctx_cumul_ctx contexts).
Qed.

End CasePar.

(** ** The typed origin lemma, modulo the parameter congruence of a case *)
Theorem red1a_cumul_but_case_par {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hopen : red1a_open_cases (Σ := Σ)) Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof. exact (red1a_cumul_open wfΣ hInj (guard_red1a_stable_holds Σ wfΣ) hopen Γ t u A). Qed.

(** ** The typed origin lemma (WP-C2) *)
Theorem red1a_cumul {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  exact (red1a_cumul_but_case_par wfΣ hInj (case_par_sound wfΣ hInj) Γ t u A).
Qed.
