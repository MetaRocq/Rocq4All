(* Distributed under the terms of the MIT license. *)
(** * [NeutralAtProdStatement], PROVED: two neutrals at a PRODUCT type.

    [NeutralAtProdStatement] of Conversion/PCUICAlgoConvComplete.v, section 5,
    is the fourth shape of the neutral injection: at a product type the
    algorithm has no neutral rule, only [cd_eta_fun], so two neutrals of
    function type have to be eta expanded and the two applications compared at
    the codomain.  That file parks the statement, on the ground that the
    recursion terminates on "the number of products in a normal form of the
    type", a measure this branch cannot express for want of confluence.

    That ground is WITHDRAWN, and the measure that works is the one section 0
    of the same file already writes down for [AlgoReflStatement], taken on the
    TYPE rather than on the term: the lexicographic pair

        (the ordinal height of [Acc (cored Σ Γ) A],  size A).

    It is well founded from [normΣ : NormalizationIn Σ] alone, with no
    confluence and no canonical normal form:

      - reducing the type strictly decreases the first component, since a
        [whred1] step is a [red1] step ([whred1_red1]) hence a [cored] step;
      - passing to a strict subterm leaves the first component no larger,
        since [red1] is a congruence, so a reduction out of the subterm lifts
        to a reduction out of the whole of the same length, and it strictly
        decreases the size;
      - moving under a binder is harmless for the same congruence reason
        ([prod_red_r]).

    ** How the two components are expressed in Rocq

    An ordinal height of an [Acc] is not available, and a lexicographic
    product of [cored] with [lt] cannot express "the height did not grow"
    either, since two [Acc] proofs are not comparable.  What IS expressible is
    the same thing through a CONGRUENCE MAP.  The recursion carries

      - a base context [Γ] and a base term [T] with [Acc (cored Σ Γ) T],
      - a map [g : term -> term] which takes every [red1] of the current
        context [Δ] to a [red1] of [Γ] ([g] is always a nest of [tProd]s
        around its argument), together with [g A = T].

    Then "the height did not grow" is the SYNTACTIC equation [g A' = T], and
    "the height dropped" is [cored Σ Γ (g A') T], which [cored_map] gets from
    the congruence property of [g].  The induction is therefore an [Acc]
    induction on [T] with a strong [nat] induction on [size A] nested inside
    it: the subterm step keeps [T] fixed and shrinks the size, the reduction
    step moves [T] down and lets the size do anything.  That is exactly the
    lexicographic pair, with the first component represented by the term [T]
    it is the height of.

    ** What it costs

    Nothing that is not already a named statement of this development:

      - [hShape], [WhnfTypeShapeStatement], which section 5 already takes;
      - [hSort], [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v, to
        kill the irrelevance branch of [conv_check_tProd_inv];
      - [hO3A], (O3) at the checking layer, which Conversion/PCUICAlgoConvSym.v
        already takes;
      - (O14) at the ALGORITHMIC layer, [NeTypeEqAlgoStatement] below.  (O14)
        as stated in PCUICAlgoConv.v lands in the DECLARATIVE [≤S], and
        [conv_check_tProd_inv] reads the ALGORITHMIC [≤A]; the two do not
        compose without (O8), which is the theorem this is a case of.  The
        algorithmic form is derived from the declarative one plus [hO8Ty],
        (O8) restricted to types, in [ne_type_eq_algo_of] below, so it is not
        a new species of debt;
      - reflexivity of the checking layer at a VARIABLE,
        [ReflAtVarStatement] below.  This is the statement of [refl_at_tRel]
        of PCUICAlgoConvComplete.v, which that file PROVES, but proves from
        [NeutralAtProdStatement] itself, so it cannot be used here; it is also
        an immediate consequence of [AlgoReflStatement], that file's
        reflexivity hypothesis, and [refl_at_var_of_algo_refl] below records
        that.  It is what [cn_App] needs of the argument [tRel 0], and it is
        the ONE input of this proof that the measure above cannot supply: the
        type it is wanted at is the DOMAIN of the head's inferred product,
        lifted over the new binder, and a lifted domain in an extended context
        is not a state of this recursion.  See the note at [hReflVar].

    Nothing here is [admit]ted and no new axiom is declared. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICSize PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICGlobalEnv PCUICValidity
     PCUICWfUniverses PCUICSN PCUICNormal
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape
     PCUICWhnfTypeShape PCUICAlgoConvRename PCUICAlgoConvComplete
     PCUICSigmaCalculus PCUICWeakeningTyp PCUICSortRelevance.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Strong induction on a natural number, into [Type].  The inner induction of
    the recursion below; [lt_wf_rect] of the standard library is the same
    thing, written out here so that nothing has to be imported for it. *)
Lemma nat_strong_rect (P : nat -> Type) :
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros H.
  assert (aux : forall n m, m <= n -> P m).
  { induction n as [|n IH]; intros m hm.
    - apply H. intros k hk. exfalso. lia.
    - apply H. intros k hk. apply IH. lia. }
  intro n. exact (aux n n (Nat.le_refl n)).
Qed.

(** Three facts about reading a list one element longer.  Written out rather
    than assembled from [nth_error_app_ge] and [nth_error_app_lt] so that no
    side condition arrives in an order that depends on the rewrite. *)
Lemma nth_error_snoc_eq {A} (l : list A) (x : A) :
  nth_error (l ++ [x]) #|l| = Some x.
Proof. induction l as [|y l ih]; [reflexivity|exact ih]. Qed.

Lemma nth_error_snoc_gt {A} (l : list A) (x : A) n :
  #|l| < n -> nth_error (l ++ [x]) n = None.
Proof.
  revert n. induction l as [|y l ih]; intros n h.
  - destruct n as [|n]; [cbn in h; lia|now destruct n].
  - destruct n as [|n]; [cbn in h; lia|]. apply ih. cbn in h. lia.
Qed.

Lemma nth_error_snoc_lt {A} (l : list A) (x : A) n y :
  nth_error l n = Some y -> nth_error (l ++ [x]) n = Some y.
Proof.
  revert n. induction l as [|z l ih]; intros n h.
  - destruct n; discriminate.
  - destruct n as [|n]; [exact h|]. now apply ih.
Qed.

Section EtaNeutral.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** (O2). *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** Weak head normalisation, as [cc_red] consumes it.  [whnf_of] of
    Conversion/PCUICAlgoConvSym.v; restated, exactly as
    PCUICAlgoConvComplete.v restates it. *)
Context (hWhnfOf : forall Γ A t,
            Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u).

(** Validity. *)
Context (hValid : forall Γ t T, Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s).

(** (O3) at the checking layer, [AlgoImpliesSpecStatement] of PCUICAlgoConv.v,
    proved in Conversion/PCUICAlgoConvSound.v modulo (O14).  Taken here in the
    same shape Conversion/PCUICAlgoConvSym.v takes it. *)
Context (hO3A : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).

(** A sort is never of type [sProp]; [no_sort_at_sProp] of
    Conversion/PCUICSortRelevance.v.  It is what kills the proof irrelevance
    branch of [conv_check_tProd_inv], exactly as it does at [cn_App] of (O5). *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** The four shapes of a weak head normal TYPE,
    [WhnfTypeShapeStatement] of PCUICAlgoConvComplete.v, proved there as
    [whnf_type_shape_of] from three narrower statements. *)
Context (hShape : @WhnfTypeShapeStatement cf Σ).

(** (O14) at the ALGORITHMIC layer: two types of the same neutral term are
    comparable, algorithmically.  [NeTypeEqStatement] of PCUICAlgoConv.v is
    this statement with [≤S] in place of [≤A]; [ne_type_eq_algo_of] below
    derives this one from that one and [hO8Ty], (O8) at types. *)
Definition NeTypeEqAlgoStatement : Type :=
  forall Γ t A B,
    whne Σ Γ t -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
    ∑ s, Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s.

Definition ne_type_eq_algo_of
  (hNeTypeEq : @NeTypeEqStatement cf)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s) : NeTypeEqAlgoStatement.
Proof.
  intros Γ t A B w hA hB.
  destruct (hNeTypeEq Σ Γ t A B wfΣ w hA hB) as (s & h).
  exists s. exact (hO8Ty Γ Cumul A B s (typing_wf_local hA) h).
Defined.

Context (hNeTypeEqA : NeTypeEqAlgoStatement).

(** Reflexivity of the checking layer at a VARIABLE.

    This is the statement of [refl_at_tRel] of PCUICAlgoConvComplete.v.  That
    file PROVES it, but under [NeutralAtProdStatement], which is the statement
    proved here, so the lemma itself is not available: the circle is real and
    not an artefact of how the file is arranged.  [AlgoReflStatement], that
    file's reflexivity hypothesis, gives it in one step
    ([refl_at_var_of_algo_refl] below), so taking it here adds no debt that
    the section of PCUICAlgoConvComplete.v does not already carry.

    Why the recursion cannot supply it.  [cn_App] compares the argument
    [tRel 0] at the DOMAIN of the head's inferred product type, in the context
    extended by the new binder, so what is wanted is the statement at the type
    [lift0 1 A'] in [Δ ,, vass na A1].  The measure descends from a type to
    the strict subterms of its weak head normal form IN THE CONTEXT THOSE
    SUBTERMS LIVE IN, and [lift0 1 A'] is not such a subterm: it is a LIFTED
    domain, in the extended context.  Supplying it from the recursion would
    mean generalising every state of the recursion over an arbitrary renaming
    ([ren_change] of Conversion/PCUICAlgoConvRename.v), so that the state
    [(Δ, A1)] could be used at [(Δ ,, vass na A1, lift0 1 A1)]; that is a
    strictly larger construction and it is not attempted here.

    Refutation attempted: [Γ], [n] and [A] all occur in the premise
    [Σ ;;; Γ |- tRel n : A], so the shape that refuted the seven statements of
    TO_REVIEW.md sections 47, 56, 58, 81, 83 and 84, a variable universally
    quantified occurring in the conclusion alone, does not apply.  Nor is the
    conclusion this file's goal restricted to a case: it is at the CHECKING
    layer, at an ARBITRARY type, with no [~W] premise, and its subject is a
    variable. *)
Definition ReflAtVarStatement : Type :=
  forall Γ n A,
    whne Σ Γ (tRel n) -> Σ ;;; Γ |- tRel n : A ->
    Σ ;;; Γ ⊢ tRel n ≤A[Conv] tRel n : A.

Definition refl_at_var_of_algo_refl
  (hRefl : forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A)
  : ReflAtVarStatement
  := fun Γ n A _ h => hRefl Γ (tRel n) A h.

Context (hReflVar : ReflAtVarStatement).

(* ========================================================================== *)
(** * 1. The two components of the measure                                    *)
(* ========================================================================== *)

(** [cored] is built by EXTENDING a sequence at its far end, so prepending a
    step is an induction and not a constructor. *)
Lemma cored_prepend {Γ t v u} :
  red1 Σ Γ t v -> cored Σ Γ u v -> cored Σ Γ u t.
Proof using Type.
  intros r h. revert t r. induction h as [x y r'|x y z h ih r']; intros t r.
  - eapply cored_trans; [|exact r']. econstructor. exact r.
  - eapply cored_trans; [|exact r']. exact (ih t r).
Qed.

(** A typed reduction sequence either stands still or is a [cored] step. *)
Lemma red_typed_cored {Γ T t u} :
  red_typed typing Σ Γ T t u -> (u = t) + cored Σ Γ u t.
Proof using Type.
  induction 1 as [t ht|t v u ht r _ ih].
  - now left.
  - right. destruct ih as [->|hc].
    + now constructor; apply whred1_red1.
    + exact (cored_prepend (whred1_red1 r) hc).
Qed.

(** A congruence map transports [cored].  This is the whole of "passing to a
    subterm, or under a binder, does not raise the height". *)
Lemma cored_map {Γ Δ} {g : term -> term} :
  (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
  forall x y, cored Σ Δ y x -> cored Σ Γ (g y) (g x).
Proof using Type.
  intros hg x y h. induction h as [a b r|a b c h ih r].
  - now constructor; apply hg.
  - eapply cored_trans; [exact ih|now apply hg].
Qed.

(* ========================================================================== *)
(** * 2. Typing read off the judgements                                       *)
(* ========================================================================== *)

(** A typed reduction sequence at a sort is a [Conv] comparison.  The same
    induction as [red_typed_cumulSpec0] of Conversion/PCUICAlgoConvProps.v,
    which states it at [Cumul]; the [Conv] orientation is what [cumul_Sym]
    consumes to run the retyping BACKWARDS along the reduction. *)
Lemma red_typed_cumulSpec0_conv {Γ s A B} :
  red_typed typing Σ Γ (tSort s) A B -> Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
Proof using wfΣ hO2.
  induction 1 as [t ht|t v u ht r _ ih].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [| |exact ih].
    + exact (wf_local_closed_context (typing_wf_local ht)).
    + eapply cumul_Sym, cumul_Sym. exact (hO2 Σ Γ t v (tSort s) wfΣ ht r).
Qed.

(** Both sides of a comparison AT A SORT are types at that sort.  Free: the
    type index of a [cc_red] does not reduce when it is a sort, and the two
    [red_typed] sequences carry a typing of their source. *)
Lemma conv_check_sort_sides {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using Type.
  intro h. depelim h.
  apply red_typed_tSort in r as ->.
  split; [exact (red_typed_source _ _ _ _ _ _ r0)
         |exact (red_typed_source _ _ _ _ _ _ r1)].
Qed.

(** The left subject of a CHECKING comparison is typed at the index.  One
    [cc_red], then the retyping backwards along the type's reduction. *)
Lemma conv_check_subject_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- t : A.
Proof using wfΣ hO2.
  intro h. depelim h.
  eapply type_Cumul.
  - exact (red_typed_source _ _ _ _ _ _ r0).
  - exact t0.
  - apply cumul_Sym. exact (red_typed_cumulSpec0_conv r).
Qed.

(** The left subject of a NEUTRAL comparison is typed at the type the
    comparison infers.  This is what (O14) has to be applied to, and it is not
    available anywhere on this branch; the seven rules of [conv_ne] each carry
    exactly the premises of the matching rule of [typing], which is what makes
    the induction go through with nothing new.  [cn_App], [cn_Case] and
    [cn_Proj] read their head's typing off the [~W] premise, and the
    [red_typed] sequence inside that premise is what the retyping moves it
    along. *)
Lemma conv_ne_subject_typed :
  forall Γ pb t u M, Σ ;;; Γ ⊢ t ~N[pb] u ▹ M -> Σ ;;; Γ |- t : M.
Proof using wfΣ hO2.
  fix aux 6. intros Γ pb t u M h. destruct h as
    [ n A ht
    | c decl ui ui' wfΓ hd hci hci' hcmp
    | f f' a a' na A B s hprod hhead harg hnef hnef'
    | ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hret hside hbrty hret' hside' hbrty' hp hc1 hc2 hbrs
    | p c c' ui mdecl idecl cdecl pdecl args hdecl hlen hc
    | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv
    | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv ].
  - (* cn_Rel: the rule's own typing premise *) exact ht.
  - (* cn_Const *) now eapply type_Const.
  - (* cn_App *)
    depelim hhead.
    eapply type_App; [exact hprod| |exact (conv_check_subject_typed harg)].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Case *)
    depelim hc1.
    eapply type_Case; [exact hdecl|exact hret| |exact hside|exact hbrty].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Proj *)
    depelim hc.
    eapply type_Proj; [exact hdecl| |exact hlen].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Fix *)
    eapply type_Fix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
  - (* cn_CoFix *)
    eapply type_CoFix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
Qed.

Lemma conv_ne_whnf_subject_typed {Γ pb t u M} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ M -> Σ ;;; Γ |- t : M.
Proof using wfΣ hO2.
  intro h. depelim h.
  eapply (retype_along_red hO2); [eassumption|].
  eapply conv_ne_subject_typed; eassumption.
Qed.

(* ========================================================================== *)
(** * 3. Neutrality of an application whose argument is neutral               *)
(* ========================================================================== *)

(** [whne_tApp] is blocked when the head is a FIXPOINT application: such an
    application can be a redex, and the rule refuses it.  With a NEUTRAL
    argument it is not a redex either way, and the four stuck-fixpoint rules
    say so: the new argument either lands past the recursive position, which
    keeps [whne_tFix_short] or [whne_tFix_undef], or lands ON it, and then it
    is itself neutral, which is [whne_tFix_stuck]. *)
Lemma whne_tApp_ne {Γ f a} : whne Σ Γ f -> whne Σ Γ a -> whne Σ Γ (tApp f a).
Proof using Type.
  intros hf ha.
  assert (spine : forall mfix idx args,
             tApp (mkApps (tFix mfix idx) args) a
             = mkApps (tFix mfix idx) (args ++ [a])).
  { intros mfix idx args. now rewrite mkApps_app. }
  destruct hf as [ i e | i e | id | nn l | c ui decl hd hb | c ui hno
                 | f' a' hf' e | mfix idx args e | mfix idx args narg fn e1 e2
                 | mfix idx args narg fn a0 e1 e2 hne0
                 | mfix idx args narg fn a0 Targ e1 e2 hnf0 hty hirr
                 | ci p c brs hc | p c hc ].
  - apply whne_tApp; [now apply whne_tRel|reflexivity].
  - apply whne_tApp; [now apply whne_tRel_free|reflexivity].
  - apply whne_tApp; [apply whne_tVar|reflexivity].
  - apply whne_tApp; [apply whne_tEvar|reflexivity].
  - apply whne_tApp; [now eapply whne_tConst|reflexivity].
  - apply whne_tApp; [now eapply whne_tConst_free|reflexivity].
  - apply whne_tApp; [now apply whne_tApp|].
    unfold isFixApp. rewrite head_tapp. exact e.
  - rewrite spine. now eapply whne_tFix_undef.
  - rewrite spine.
    destruct (Nat.eq_dec narg #|args|) as [->|hnarg].
    + eapply whne_tFix_stuck; [exact e1|apply nth_error_snoc_eq|exact ha].
    + eapply whne_tFix_short; [exact e1|].
      apply nth_error_snoc_gt.
      apply nth_error_None in e2. lia.
  - rewrite spine.
    eapply whne_tFix_stuck;
      [exact e1|now apply nth_error_snoc_lt|exact hne0].
  - rewrite spine.
    eapply whne_tFix_irrel;
      [exact e1|now apply nth_error_snoc_lt|exact hnf0|exact hty|exact hirr].
  - apply whne_tApp; [now apply whne_tCase|reflexivity].
  - apply whne_tApp; [now apply whne_tProj|reflexivity].
Qed.

(** Neutrality, and weak head normality, under one weakening. *)
Lemma whne_lift1 {Γ na A t} :
  wf_local Σ (Γ ,, vass na A) -> whne Σ Γ t -> whne Σ (Γ ,, vass na A) (lift0 1 t).
Proof using wfΣ.
  intros wf h.
  assert (wΓ : wf_local Σ Γ) by (depelim wf; assumption).
  rewrite lift_rename.
  eapply (whne_rename (Γ := Γ ,,, []) (Δ := Γ ,,, [vass na A] ,,, lift_context 1 0 []));
    [|exact h].
  exact (weakening_ren_change (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wΓ wf).
Qed.

(* ========================================================================== *)
(** * 4. The recursion                                                        *)
(* ========================================================================== *)

(** Two neutrals with a neutral comparison are comparable at ANY well typed
    type, by recursion on the type.  [neutral_conv_check] of
    PCUICAlgoConvComplete.v is this statement, assumed there; this is it
    proved.

    [Γ], [T] and [g] are the measure: [T] stands for the first component of
    the pair, [size A] for the second, and [g] is what makes "the first
    component did not grow" the equation [g A = T]. *)
Theorem neutral_conv_check_rec :
  forall (Γ : context) (T : term), Acc (cored Σ Γ) T ->
  forall (n : nat) (Δ : context) (g : term -> term),
    (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
    forall A : term, g A = T -> size A <= n ->
    forall pb t u M,
      whne Σ Δ t -> whne Σ Δ u ->
      Σ ;;; Δ |- t : A -> Σ ;;; Δ |- u : A ->
      Σ ;;; Δ ⊢ t ~W[Conv] u ▹ M ->
      Σ ;;; Δ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hrel hO2 hWhnfOf hValid hO3A hSort hShape hNeTypeEqA hReflVar.
  intros Γ T hacc.
  induction hacc as [T _ IHacc].
  intro n. induction n as [n IHn] using nat_strong_rect.
  intros Δ g hg A hgA hsize pb t u M wt wu ht hu hne.
  (* the type, normalised *)
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Δ |- t : B) by exact (retype_along_red hO2 rA _ ht).
  assert (huB : Σ ;;; Δ |- u : B) by exact (retype_along_red hO2 rA _ hu).
  assert (hB : Σ ;;; Δ |- B : tSort s) by exact (red_typed_target _ _ _ _ _ _ rA).
  assert (hgoal : Σ ;;; Δ ⊢ t ≤D[pb] u : B).
  { destruct (hShape _ _ _ wB hB) as [[(s0 & ->)|(na & A1 & B1 & ->)]
                                     |[(i & univ & args & ->)|wneB]].
    - (* a SORT: [cd_ne_type] *)
      eapply cd_ne_type; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a PRODUCT: ETA, the case this file is for *)
      pose proof (hj := inversion_Prod_binder hB na A1 B1 eq_refl).
      assert (wfΔ : wf_local Σ Δ) by exact (typing_wf_local ht).
      assert (wfΔ' : wf_local Σ (Δ ,, vass na A1))
        by exact (localenv_cons_abs wfΔ hj).
      destruct (inversion_Prod_codom hB) as (s2 & hB1).
      (* the eta expansions, and their typings at the codomain *)
      assert (hPw : Σ ;;; Δ ,, vass na A1
                      |- tProd na (lift0 1 A1) (lift 1 1 B1) : tSort s)
        by exact (weakening Σ Δ [vass na A1] _ _ wfΣ wfΔ' hB).
      assert (hrel0 : Σ ;;; Δ ,, vass na A1 |- tRel 0 : lift0 1 A1)
        by exact (type_Rel Σ _ 0 (vass na A1) wfΔ' eq_refl).
      assert (happt : Σ ;;; Δ ,, vass na A1 |- tApp (lift0 1 t) (tRel 0) : B1).
      { pose proof (h := type_App Σ (Δ ,, vass na A1) (lift0 1 t) na
                           (lift0 1 A1) (lift 1 1 B1) s (tRel 0) hPw
                           (weakening Σ Δ [vass na A1] _ _ wfΣ wfΔ' htB) hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      assert (happu : Σ ;;; Δ ,, vass na A1 |- tApp (lift0 1 u) (tRel 0) : B1).
      { pose proof (h := type_App Σ (Δ ,, vass na A1) (lift0 1 u) na
                           (lift0 1 A1) (lift 1 1 B1) s (tRel 0) hPw
                           (weakening Σ Δ [vass na A1] _ _ wfΣ wfΔ' huB) hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      (* the head's inferred type is a PRODUCT, and its domain takes [tRel 0] *)
      assert (htM : Σ ;;; Δ |- t : M) by exact (conv_ne_whnf_subject_typed hne).
      assert (wM : whnf Σ Δ M) by (depelim hne; assumption).
      destruct (hNeTypeEqA _ _ _ _ wt htB htM) as (sBM & hBM).
      destruct (conv_check_tProd_inv hBM) as (M' & rM & wM' & disj).
      assert (eM : M' = M) by exact (red_typed_at_whnf (hrel := hrel) wM rM).
      subst M'.
      assert (hMprod : ∑ na' A' B',
                 (M = tProd na' A' B')
                 × (Σ ;;; Δ ,, vass na A1 |- tRel 0 : lift0 1 A')).
      { destruct disj as [[eq|(na' & A' & B' & s1 & s2' & eq & ean & cA & cB & _)]
                         |hirr].
        - exists na, A1, B1. split; [exact eq|exact hrel0].
        - exists na', A', B'. split; [exact eq|].
          destruct (conv_check_sort_sides cA) as (hA1s & hA's).
          eapply type_Cumul.
          + exact hrel0.
          + exact (weakening Σ Δ [vass na A1] A' (tSort s1) wfΣ wfΔ' hA's).
          + eapply cumul_Sym, cumul_Sym, hO3A.
            exact (weakening_conv_check_0 (Γ' := [vass na A1]) wfΔ' cA).
        - exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp;
            [exact hSort|exact hirr]. }
      destruct hMprod as (na' & A' & B' & -> & hrel0').
      (* the neutral comparison, weakened, at that product *)
      pose proof (hnew := weakening_conv_ne_whnf_0 (Γ' := [vass na A1]) wfΔ' hne).
      destruct (conv_ne_whnf_type_typed hne) as (sM & hMs).
      assert (hMw : Σ ;;; Δ ,, vass na A1
                      |- tProd na' (lift0 1 A') (lift 1 1 B') : tSort sM)
        by exact (weakening Σ Δ [vass na A1] _ _ wfΣ wfΔ' hMs).
      (* the two applications are neutral *)
      assert (wrel0 : whne Σ (Δ ,, vass na A1) (tRel 0))
        by (apply whne_tRel; reflexivity).
      assert (wappt : whne Σ (Δ ,, vass na A1) (tApp (lift0 1 t) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      assert (wappu : whne Σ (Δ ,, vass na A1) (tApp (lift0 1 u) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      (* [cn_App], with the argument compared at the head's own domain *)
      pose proof (hnapp := cn_App typing Σ (Δ ,, vass na A1) Conv
                             (lift0 1 t) (lift0 1 u) (tRel 0) (tRel 0)
                             na' (lift0 1 A') (lift 1 1 B') sM hMw hnew
                             (hReflVar _ 0 _ wrel0 hrel0') wappt wappu).
      assert (happM : Σ ;;; Δ ,, vass na A1
                        |- tApp (lift0 1 t) (tRel 0) : (lift 1 1 B') {0 := tRel 0})
        by exact (type_App Σ (Δ ,, vass na A1) (lift0 1 t) na' (lift0 1 A')
                    (lift 1 1 B') sM (tRel 0) hMw
                    (weakening Σ Δ [vass na A1] _ _ wfΣ wfΔ' htM) hrel0').
      destruct (hValid _ _ _ happM) as (sR & hR).
      destruct (hWhnfOf _ _ _ hR) as (R & rR & wR).
      pose proof (hnwapp := cnw_red typing Σ (Δ ,, vass na A1) Conv
                              _ _ _ _ _ hnapp hR rR wR).
      (* RECURSE at the codomain, in the extended context *)
      assert (heta : Σ ;;; Δ ,, vass na A1
                       ⊢ tApp (lift0 1 t) (tRel 0)
                       ≤A[Conv] tApp (lift0 1 u) (tRel 0) : B1).
      { assert (hg' : forall x y, red1 Σ (Δ ,, vass na A1) x y ->
                                  red1 Σ Γ (g (tProd na A1 x)) (g (tProd na A1 y)))
          by (intros x y r; apply hg; now apply prod_red_r).
        assert (hszB1 : size B1 < size (tProd na A1 B1)) by (cbn; lia).
        destruct (red_typed_cored rA) as [eAB|hcored].
        - (* the type was already normal: the SIZE drops, [T] stands still *)
          refine (IHn (size B1) _ (Δ ,, vass na A1) _ hg' B1 _ (Nat.le_refl _)
                    Conv _ _ R wappt wappu happt happu hnwapp).
          + rewrite eAB in hszB1. lia.
          + rewrite <- hgA. now rewrite eAB.
        - (* the type reduced: [T] drops, the size may do anything *)
          refine (IHacc (g (tProd na A1 B1)) _ (size B1) (Δ ,, vass na A1) _ hg'
                    B1 eq_refl (Nat.le_refl _)
                    Conv _ _ R wappt wappu happt happu hnwapp).
          rewrite <- hgA. exact (cored_map hg _ _ hcored). }
      eapply cd_eta_fun;
        [exact hj|exact htB|exact huB|now apply whnf_ne|now apply whnf_ne
        |exact heta].
    - (* an applied INDUCTIVE: [cd_ne_ind] *)
      eapply cd_ne_ind; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a NEUTRAL type: [cd_ne] *)
      eapply cd_ne; [exact htB|exact huB|exact wneB|exact wt|exact wu|exact hne]. }
  eapply cc_red;
    [exact hA|exact rA|exact wB
    |apply red_typed_refl; exact htB|now apply whnf_ne
    |apply red_typed_refl; exact huB|now apply whnf_ne|exact hgoal].
Qed.

(* ========================================================================== *)
(** * 5. What the recursion gives                                             *)
(* ========================================================================== *)

(** [neutral_conv_check] of PCUICAlgoConvComplete.v, PROVED. *)
Theorem neutral_conv_check_proved {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hSort hShape hNeTypeEqA
  hReflVar.
  intros wt wu ht hu hne.
  destruct (hValid _ _ _ ht) as (s & hA).
  refine (neutral_conv_check_rec Γ A (normΣ Γ A (iswelltyped hA))
            (size A) Γ (fun x => x) _ A eq_refl (Nat.le_refl _)
            pb t u M wt wu ht hu hne).
  intros x y r. exact r.
Qed.

(** A weak head normal form does not step, so a CHECKING comparison whose type
    and whose two subjects are already weak head normal forms is a comparison
    at the WHNF layer.  The same reading of [cc_red] as [algo_refl_whnf] of
    PCUICAlgoConvComplete.v. *)
Lemma conv_check_whnf_layer {Γ pb t u A} :
  whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using wfΣ hrel.
  intros wA wt wu h. depelim h.
  rewrite (red_typed_at_whnf (hrel := hrel) wA r) in r0, r1, c.
  rewrite (red_typed_at_whnf (hrel := hrel) wt r0) in c.
  rewrite (red_typed_at_whnf (hrel := hrel) wu r1) in c.
  exact c.
Qed.

(** [NeutralAtProdStatement] of PCUICAlgoConvComplete.v, section 5, PROVED. *)
Theorem neutral_at_prod : @NeutralAtProdStatement cf Σ.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hSort hShape hNeTypeEqA
  hReflVar.
  intros Γ pb t u na A0 B0 M wt wu ht hu hne.
  apply conv_check_whnf_layer;
    [apply whnf_tProd|now apply whnf_ne|now apply whnf_ne|].
  exact (neutral_conv_check_proved wt wu ht hu hne).
Qed.

(** The reflexivity corollary: [refl_at_prod_neutral] of
    PCUICAlgoConvComplete.v, which that file derives from
    [NeutralAtProdStatement], now with nothing parked behind it.  This is the
    branch of [AlgoReflStatement] that section 0 of that file lists as the
    residue at a product type with a neutral subject. *)
Corollary refl_at_prod_neutral_proved {Γ t na A0 B0 M} :
  whne Σ Γ t -> Σ ;;; Γ |- t : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ t ~W[Conv] t ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : tProd na A0 B0.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hSort hShape hNeTypeEqA
  hReflVar.
  intros w ht h. exact (neutral_at_prod Γ Conv t t na A0 B0 M w w ht ht h).
Qed.

End EtaNeutral.
