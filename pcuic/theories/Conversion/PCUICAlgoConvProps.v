(* Distributed under the terms of the MIT license. *)

(** * Structural properties of the algorithmic conversion of PCUICAlgoConv.v

    The statements are the ones left open in [PCUICAlgoConv.v]'s
    [OpenStatements] section, in the order the completeness proof will want
    them.  Each section below either proves the statement or records, at the
    exact rule where the induction breaks, what is missing. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICAlgoConv.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * (O6)  [Conv] is contained in [Cumul]                                    *)
(*                                                                            *)
(*  Proved, as a strictly more general statement: a derivation at [pb] is a    *)
(*  derivation at every [pb'] above it, [pb_le] below.  The generalisation is  *)
(*  what makes the induction go through at [cd_Prod] and [cc_red], whose       *)
(*  recursive premise sits at the conclusion's own [pb].                       *)
(* ========================================================================== *)

Section ConvImpliesCumul.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** [pb_le pb pb'] says [pb'] is at least as permissive as [pb]. *)
  Definition pb_le (pb pb' : conv_pb) : Prop :=
    match pb with Conv => True | Cumul => pb' = Cumul end.

  Lemma pb_le_refl pb : pb_le pb pb.
  Proof using Type. now destruct pb. Qed.

  Lemma compare_sort_pb_le {pb pb' s s'} :
    pb_le pb pb' -> compare_sort Σ pb s s' -> compare_sort Σ pb' s s'.
  Proof using Type.
    destruct pb; cbn.
    - intros _ h. now apply compare_sort_subrel.
    - now intros ->.
  Qed.

  Lemma cmp_global_instance_pb_le {pb pb' gr napp u u'} :
    pb_le pb pb' ->
    cmp_global_instance Σ (compare_universe Σ) pb gr napp u u' ->
    cmp_global_instance Σ (compare_universe Σ) pb' gr napp u u'.
  Proof using Type.
    destruct pb; cbn.
    - intros _. eapply cmp_global_instance_impl_same_napp; [reflexivity|].
      intros x y. apply compare_universe_subrel.
    - now intros ->.
  Qed.

  (** The mutual statement.  At the two neutral layers [pb] is inert (design
      note, section 5), so no side condition is needed there at all. *)
  Lemma conv_pb_le_all Γ pb :
    (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
       forall pb', pb_le pb pb' -> Σ ;;; Γ ⊢ t ≤A[pb'] u : A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
       forall pb', pb_le pb pb' -> Σ ;;; Γ ⊢ t ≤D[pb'] u : A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
       forall pb', Σ ;;; Γ ⊢ t ~N[pb'] u ▹ A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
       forall pb', Σ ;;; Γ ⊢ t ~W[pb'] u ▹ A).
  Proof using Type.
    apply (conv_mutrect cf typing Σ
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @conv_check cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @conv_whnf cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @conv_ne cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @conv_ne_whnf cf typing Σ Γ pb' t u A));
      cbn; intros.
    - (* cc_red *) eapply cc_red; eauto.
    - (* cd_Refl *) now eapply cd_Refl.
    - (* cd_ne *) eapply cd_ne; eauto.
    - (* cd_PI *) now eapply cd_PI.
    - (* cd_eta_fun *) now eapply cd_eta_fun.
    - (* cd_eta_record *) eapply cd_eta_record; eassumption.
    - (* cd_Sort *) eapply cd_Sort; eauto using compare_sort_pb_le.
    - (* cd_Prod *) eapply cd_Prod; eauto.
    - (* cd_Ind *)
      eapply cd_Ind; try eassumption.
      unfold cumul_Ind_univ in *. now eapply cmp_global_instance_pb_le.
    - (* cd_Construct *)
      eapply cd_Construct; try eassumption.
      unfold cumul_Construct_univ in *. now eapply cmp_global_instance_pb_le.
    - (* cn_Rel *) now eapply cn_Rel.
    - (* cn_Const *) now eapply cn_Const.
    - (* cn_App *) eapply cn_App; eauto.
    - (* cn_Case *) eapply cn_Case; eauto.
    - (* cn_Proj *) eapply cn_Proj; eauto.
    - (* cn_Fix *) now eapply cn_Fix.
    - (* cn_CoFix *) now eapply cn_CoFix.
    - (* cnw_red *) eapply cnw_red; eauto.
  Qed.

  (** (O6) itself. *)
  Lemma conv_check_conv_cumul Γ t u A :
    Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ t ≤A[Cumul] u : A.
  Proof using Type. intro h. exact ((conv_pb_le_all Γ Conv).1 _ _ _ h Cumul I). Qed.

  Lemma conv_whnf_conv_cumul Γ t u A :
    Σ ;;; Γ ⊢ t ≤D[Conv] u : A -> Σ ;;; Γ ⊢ t ≤D[Cumul] u : A.
  Proof using Type. intro h. exact ((conv_pb_le_all Γ Conv).2.1 _ _ _ h Cumul I). Qed.

End ConvImpliesCumul.

(** (O6) at the statement type of [PCUICAlgoConv.ConvImpliesCumulStatement]. *)
Lemma conv_implies_cumul {cf} : @ConvImpliesCumulStatement cf.
Proof. intros Σ Γ t u A. apply conv_check_conv_cumul. Qed.

(* ========================================================================== *)
(** * (O13)  Absorbing a reduction prefix into a [conv_check] derivation      *)
(*                                                                            *)
(*  Proved, CONDITIONALLY ON (O2).  The residual is exactly one thing and it   *)
(*  is not subject reduction: [cc_red] reduces the type [A] to a whnf [B] and  *)
(*  runs the two term reductions at the index [B], while the prefix to be      *)
(*  absorbed is indexed at [A].  Re-indexing a [red_typed] from [A] to [B] is  *)
(*  [type_Cumul] at each of its typing witnesses, whose conversion premise is  *)
(*  [Σ ;;; Γ ⊢ A ≤s[Cumul] B : tSort s].  That is (O2) iterated along the      *)
(*  type reduction, and nothing else: the typing of [B] at [tSort s] and the   *)
(*  typing of every intermediate term are already carried by the two           *)
(*  [red_typed] sequences.  The note at (O13) in PCUICAlgoConv.v guesses (O1)  *)
(*  (subject reduction); (O1) is in fact neither sufficient nor needed here,   *)
(*  since what has to move is the TYPE of a fixed term, not the term.          *)
(* ========================================================================== *)

Section RedAbsorption.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** Re-indexing a typed reduction sequence along a retyping function. *)
  Lemma red_typed_retype {Γ A B t u} :
    (forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B) ->
    red_typed typing Σ Γ A t u -> red_typed typing Σ Γ B t u.
  Proof using Type.
    intros f h. induction h as [t ht|t v u ht r _ ih].
    - constructor. now apply f.
    - econstructor; [now apply f|eassumption|exact ih].
  Qed.

  (** (O2) iterated: a typed reduction sequence at a sort is a declarative
      cumulativity.  [cumul_Trans]'s [is_closed_context] side condition comes
      from the typing witness the sequence carries at each step. *)
  Lemma red_typed_cumulSpec0 (hO2 : @Red1CumulSpecStatement cf) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Cumul] B : tSort s.
  Proof using wfΣ.
    induction 1 as [t ht|t v u ht r _ ih].
    - now apply cumul_Refl.
    - eapply cumul_Trans; [|  |exact ih].
      + exact (wf_local_closed_context (typing_wf_local ht)).
      + eapply cumul_Sym, cumul_Sym. exact (hO2 Σ Γ t v (tSort s) wfΣ ht r).
  Qed.

  (** Retyping along the type reduction of a [cc_red]. *)
  Lemma retype_along_red (hO2 : @Red1CumulSpecStatement cf) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
    forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
  Proof using wfΣ.
    intros r w hw.
    eapply type_Cumul; [exact hw| |].
    - exact (red_typed_target _ _ _ _ _ _ r).
    - exact (red_typed_cumulSpec0 hO2 r).
  Qed.

  (** (O13), on the left. *)
  Lemma conv_check_red_l (hO2 : @Red1CumulSpecStatement cf) {Γ pb t v u A} :
    red_typed typing Σ Γ A t v ->
    Σ ;;; Γ ⊢ v ≤A[pb] u : A ->
    Σ ;;; Γ ⊢ t ≤A[pb] u : A.
  Proof using wfΣ.
    intros hred h. destruct h as [v u A B v' u' s hA hAB wB hv wv hu wu hd].
    eapply cc_red with (B := B) (t' := v') (u' := u') (s := s); try eassumption.
    eapply red_typed_trans; [|exact hv].
    eapply red_typed_retype; [|exact hred].
    now eapply retype_along_red.
  Qed.

  (** (O13), on the right; same proof mirrored. *)
  Lemma conv_check_red_r (hO2 : @Red1CumulSpecStatement cf) {Γ pb t u v A} :
    red_typed typing Σ Γ A u v ->
    Σ ;;; Γ ⊢ t ≤A[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤A[pb] u : A.
  Proof using wfΣ.
    intros hred h. destruct h as [t v A B t' v' s hA hAB wB ht wt hv wv hd].
    eapply cc_red with (B := B) (t' := t') (u' := v') (s := s); try eassumption.
    eapply red_typed_trans; [|exact hv].
    eapply red_typed_retype; [|exact hred].
    now eapply retype_along_red.
  Qed.

End RedAbsorption.

(** (O13) at the statement type of [PCUICAlgoConv.ConvCheckRedLStatement],
    conditionally on (O2). *)
Lemma conv_check_red_l_statement {cf} :
  @Red1CumulSpecStatement cf -> @ConvCheckRedLStatement cf.
Proof.
  intros hO2 Σ Γ pb t v u A wfΣ hred h.
  exact (@conv_check_red_l cf Σ wfΣ hO2 Γ pb t v u A hred h).
Qed.

(* ========================================================================== *)
(** * Inversion lemmas used by the analysis of (O4), (O5) and (O12)           *)
(* ========================================================================== *)

Lemma mkApps_tSort_inv f args S : mkApps f args = tSort S -> (args = []) * (f = tSort S).
Proof.
  induction args using rev_ind; [now split|].
  rewrite mkApps_app. cbn. discriminate.
Qed.

Derive Signature for red_typed.
Derive Signature for conv_check.
Derive Signature for conv_whnf.
Derive Signature for conv_ne.
Derive Signature for conv_ne_whnf.

Section Inversions.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** Sorts are weak head normal and do not reduce. *)
  Lemma red1_tSort {Γ s t} : red1 Σ Γ (tSort s) t -> False.
  Proof using Type.
    intro h; depelim h.
    symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  Qed.

  Lemma red_typed_tSort {Γ T s t} : red_typed typing Σ Γ T (tSort s) t -> t = tSort s.
  Proof using Type.
    intro h; depelim h; [reflexivity|now apply red1_tSort in r].
  Qed.

  (** No neutral comparison has a sort on the left: [conv_ne] has no rule
      whose subject is a [tSort]. *)
  Lemma conv_ne_tSort {Γ pb s u A} : Σ ;;; Γ ⊢ tSort s ~N[pb] u ▹ A -> False.
  Proof using Type. intro h; depelim h. Qed.

  Lemma conv_ne_whnf_tSort {Γ pb s u A} : Σ ;;; Γ ⊢ tSort s ~W[pb] u ▹ A -> False.
  Proof using Type. intro h; depelim h. eapply conv_ne_tSort; eassumption. Qed.

  (** The type index of a sort comparison is PINNED: [cd_Sort] can only
      conclude at [tSort (Sort.super s')], syntactically.  The two escape
      hatches are [cd_Refl] (the two sorts are literally the same) and
      [cd_PI] (the type is irrelevant). *)
  Lemma conv_whnf_tSort_inv {Γ pb s s' S} :
    Σ ;;; Γ ⊢ tSort s ≤D[pb] tSort s' : tSort S ->
    ((S = Sort.super s') + (s = s')) + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h; depelim h.
    - (* cd_Refl *) left; now right.
    - (* cd_ne *) exfalso. eapply conv_ne_whnf_tSort; eassumption.
    - (* cd_PI *) now right.
    - (* cd_eta_record *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort *) left; now left.
    - (* cd_Ind *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Construct *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  Qed.

  (** The same at the checking layer: neither the type nor the two sorts
      reduce, so [cc_red] is transparent here. *)
  Lemma conv_check_tSort_inv {Γ pb s s' S} :
    Σ ;;; Γ ⊢ tSort s ≤A[pb] tSort s' : tSort S ->
    ((S = Sort.super s') + (s = s')) + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h. depelim h.
    apply red_typed_tSort in r as ->.
    apply red_typed_tSort in r0 as ->.
    apply red_typed_tSort in r1 as ->.
    exact (conv_whnf_tSort_inv c).
  Qed.

  (** Every [conv_check] derivation exhibits a weak head normal form of its
      type and of its left-hand term; this is just [cc_red] read off. *)
  Lemma conv_check_whnf_l {Γ pb t u A} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
    ∑ s B t', ((red_typed typing Σ Γ (tSort s) A B) × whnf B ×
               (red_typed typing Σ Γ B t t') × whnf t').
  Proof using Type.
    intro h. destruct h as [t u A B t' u' s hA hAB wB ht wt hu wu hd].
    exists s, B, t'. now repeat split.
  Qed.

  (** [cn_Rel] reads the inferred type off the CONTEXT.  This is the lemma
      that makes (O12) fail; see the section on (O12) below. *)
  Lemma conv_ne_tRel_inv {Γ pb n u A} :
    Σ ;;; Γ ⊢ tRel n ~N[pb] u ▹ A ->
    ∑ decl, (nth_error Γ n = Some decl) × (u = tRel n)
            × (A = lift0 (S n) decl.(decl_type)).
  Proof using Type. intro h; depelim h. exists decl. now repeat split. Qed.

  (** [cn_App] and [cn_Proj] infer a type that mentions the LEFT-hand side:
      [B {0 := a}] and [subst0 (c :: List.rev args) ...].  These two lemmas
      are the formal content of the prediction that symmetry at the neutral
      layers cannot be stated at a fixed type: swapping the two sides
      substitutes [a'] for [a], resp. [c'] for [c], in the inferred type. *)
  Lemma conv_ne_tApp_inv {Γ pb t a u A} :
    Σ ;;; Γ ⊢ tApp t a ~N[pb] u ▹ A ->
    ∑ t' a' na A0 B,
      ((u = tApp t' a') × (A = B {0 := a})
       × (Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A0 B)
       × (Σ ;;; Γ ⊢ a ≤A[Conv] a' : A0)).
  Proof using Type.
    intro h; depelim h. exists t', a', na, A0, B. now repeat split.
  Qed.

  Lemma conv_ne_tProj_inv {Γ pb p c u A} :
    Σ ;;; Γ ⊢ tProj p c ~N[pb] u ▹ A ->
    ∑ c' univ pdecl args,
      ((u = tProj p c')
       × (A = subst0 (c :: List.rev args) pdecl.(proj_type)@[univ])).
  Proof using Type.
    intro h; depelim h. exists c', u0, pdecl, args. now split.
  Qed.

End Inversions.

(* ========================================================================== *)
(** * (O4)  Admissibility of type conversion: NOT PROVED, AND NOT PROVABLE    *)
(*          AS STATED                                                         *)
(*                                                                            *)
(*  The obstruction is [cd_Sort], and it is not a gap in the proof but a       *)
(*  defect in the rule.  [cd_Sort] concludes at                                *)
(*                                                                            *)
(*      Σ ;;; Γ ⊢ tSort s ≤↓[pb] tSort s' : tSort (Sort.super s')              *)
(*                                                                            *)
(*  with the type index SYNTACTICALLY [tSort (Sort.super s')], while its       *)
(*  premise [compare_sort Σ pb s s'] is a SEMANTIC comparison: [eq_sort] is    *)
(*  [forall v, satisfies v φ -> val v u = val v u'].  So two sorts may be      *)
(*  [Conv]-comparable without being syntactically equal, and then their        *)
(*  [Sort.super]s are two syntactically distinct, convertible types, and a     *)
(*  sort comparison exists at one of them and at no other.                     *)
(*  [conv_check_tSort_inv] above is the proof that no other rule can rescue    *)
(*  the situation: at a sort type the only alternatives are [cd_Refl] (the     *)
(*  two sorts are literally equal) and [cd_PI] (the type is irrelevant, which  *)
(*  a sort's type is not).  [cc_red] cannot help either, since sorts do not    *)
(*  reduce ([red1_tSort]).                                                     *)
(*                                                                            *)
(*  The lemma below turns that into a checked statement: assuming (O4), the    *)
(*  type index of a sort comparison can only ever move to a SYNTACTICALLY      *)
(*  equal type.  Instantiating it in any global environment whose constraints  *)
(*  identify two distinct universes refutes (O4).                              *)
(*                                                                            *)
(*  Even with [cd_Sort] repaired (it should take its conclusion type from a    *)
(*  premise, e.g. [typing Σ Γ (tSort s') T], the way [cd_Construct] takes its  *)
(*  [A]), (O4) still needs, rule by rule:                                      *)
(*    - [cd_ne]: the inferred type of a neutral is exposed by [cnw_red]; to    *)
(*      re-expose it at a convertible type one needs confluence of [red1] and  *)
(*      uniqueness of weak head normal forms;                                  *)
(*    - [cd_eta_fun]: a whnf convertible to [tProd na A B] must itself be a    *)
(*      product with convertible domain and codomain, i.e. INJECTIVITY OF Pi;  *)
(*    - [cd_eta_record], [cd_Ind]: the same for applied inductive types;       *)
(*    - [cd_PI], [cd_Ind], [cd_Construct], [cd_eta_*]: their typing premises   *)
(*      have to be re-typed at the new type index by [type_Cumul], whose       *)
(*      conversion premise is DECLARATIVE, so (O3) is needed to turn the       *)
(*      algorithmic hypothesis [A ≤A[Cumul] B] into a [cumulSpec0] one.        *)
(*  Injectivity of Pi is exactly what logrel-mltt gets from the logical        *)
(*  relation (Definition/Typed/Consequences/Injectivity.agda), and its         *)
(*  Definition/Conversion/Conversion.agda, which is this statement, is proved  *)
(*  after the fundamental theorem for that reason.  So the prediction that     *)
(*  (O4) is the one blocked on the logical relation is confirmed, with the     *)
(*  addition that as literally stated it is false.                             *)
(* ========================================================================== *)

Section TypeConversionDefect.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  Lemma algo_type_conversion_forces_syntactic_type
    (hO4 : @AlgoTypeConversionStatement cf) {Γ s s' S S' s0} :
    wf Σ ->
    Σ ;;; Γ ⊢ tSort s ≤A[Conv] tSort s' : tSort S ->
    Σ ;;; Γ |- tSort S' : tSort s0 ->
    Σ ;;; Γ ⊢ tSort S ≤A[Cumul] tSort S' : tSort s0 ->
    (is_irrelevant typing Σ Γ (tSort S) -> False) ->
    (is_irrelevant typing Σ Γ (tSort S') -> False) ->
    (S' = S) + (s = s').
  Proof using Type.
    intros wfΣ h hty hcum hirr hirr'.
    pose proof (hO4 Σ Γ Conv (tSort s) (tSort s') (tSort S) (tSort S') s0 wfΣ h hty hcum) as h'.
    destruct (conv_check_tSort_inv h) as [[e|e]|hi]; [|now right|now destruct (hirr hi)].
    destruct (conv_check_tSort_inv h') as [[e'|e']|hi']; [|now right|now destruct (hirr' hi')].
    left. now subst.
  Qed.

End TypeConversionDefect.

(* ========================================================================== *)
(** * (O5)  Symmetry: NOT PROVED.  Two independent obstructions               *)
(*                                                                            *)
(*  ** (a) The checking layers, [ConvCheckSymStatement], are FALSE as stated.  *)
(*                                                                            *)
(*  [cd_Sort] again.  Its conclusion type mentions the RIGHT-hand sort, so     *)
(*  swapping the two sides moves the type from [tSort (Sort.super s')] to      *)
(*  [tSort (Sort.super s)], and those are distinct terms whenever [s] and      *)
(*  [s'] are convertible without being equal.  The design note's claim that    *)
(*  'at the two CHECKING layers the type is given, so symmetry can be stated   *)
(*  at the same [A]' is therefore not right: [cd_Sort] is a checking-layer     *)
(*  rule whose type index is a function of the side being compared, exactly    *)
(*  like [cn_App]'s and [cn_Proj]'s.  The mirror typing premises added to      *)
(*  [cd_Ind], [cd_Construct] and [cd_Prod] do their job (those three cases DO  *)
(*  go through, see the case analysis below); [cd_Sort] is a fourth rule that  *)
(*  needed the same treatment and did not get it.                             *)
(*                                                                            *)
(*  Beyond [cd_Sort], reading the rules one by one (this cannot be machine     *)
(*  checked here, since [cd_Sort] stops the induction from being run at all):  *)
(*    - [cc_red], [cd_Refl], [cd_PI], [cd_eta_fun], [cd_eta_record]: fine,     *)
(*      the premises are symmetric or come in mirrored pairs;                  *)
(*    - [cd_Ind], [cd_Construct]: fine, using [cmp_global_instance_sym] and    *)
(*      the mirror typing premises, plus the length equation the [All3]        *)
(*      premise supplies, to move [#|args|] to [#|args'|] in                   *)
(*      [cumul_Ind_univ];                                                      *)
(*    - [cd_Prod]: needs (O12), as the design note says, and (O12) does not    *)
(*      hold in the shape stated; see below;                                   *)
(*    - [cd_ne]: needs the neutral layer's symmetry AT THE SAME TYPE, which    *)
(*      is precisely what the existential form gives up.  Closing [cd_ne]      *)
(*      from the existential form is (O4), i.e. the item above.  So the        *)
(*      checking layers are NOT independent of the neutral layers even though  *)
(*      their type index is given.                                            *)
(*                                                                            *)
(*  ** (b) The neutral layers really do need the existential form; but the     *)
(*  equality in it must be DECLARATIVE, not algorithmic.                       *)
(*                                                                            *)
(*  The prediction that the neutral layers force an existential is confirmed:  *)
(*  [conv_ne_tRel_inv] and the shapes of [cn_App], [cn_Proj], [cn_Case] pin    *)
(*  the inferred type to a term mentioning the left-hand side, so no           *)
(*  same-type statement is even well formed there.  But                        *)
(*  [ConvNeSymStatement] states the residual equality as                       *)
(*  [Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s], an ALGORITHMIC conversion, and that    *)
(*  makes the statement imply weak normalisation: already for [cn_Rel], where  *)
(*  the two types coincide, the conclusion asks for [A ≤A[Conv] A : tSort s],  *)
(*  and [cc_red] can only produce that by exhibiting a weak head normal form   *)
(*  of [A].  [conv_ne_sym_needs_whnf] below is that implication, checked.      *)
(*  Reflexivity of [conv_check] is not free: [conv_check_refl] in              *)
(*  PCUICAlgoConv.v carries [whnf A] and [whnf t] hypotheses for this reason.  *)
(*  logrel-mltt's [sym~↑] returns the DECLARATIVE [Γ ⊢ A ≡ B]; the analogue    *)
(*  here is [Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s], for which [cumul_Refl] closes  *)
(*  [cn_Rel], [cn_Const], [cn_Fix] and [cn_CoFix] outright.  Restating         *)
(*  [ConvNeSymStatement] with [≤S] is a prerequisite to attempting (O5) at     *)
(*  all, and is a change to PCUICAlgoConv.v, which this file may not make.     *)
(* ========================================================================== *)

Section SymmetryDefect.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** (a): symmetry forces the two [Sort.super]s to be syntactically equal. *)
  Lemma conv_check_sym_forces_super
    (hO5 : @ConvCheckSymStatement cf) {Γ s s' S} :
    wf Σ ->
    Σ ;;; Γ ⊢ tSort s ≤A[Conv] tSort s' : tSort S ->
    (is_irrelevant typing Σ Γ (tSort S) -> False) ->
    (Sort.super s = Sort.super s') + (s = s').
  Proof using Type.
    intros wfΣ h hirr.
    pose proof (hO5 Σ Γ (tSort s) (tSort s') (tSort S) wfΣ h) as h'.
    destruct (conv_check_tSort_inv h) as [[e|e]|hi]; [|now right|now destruct (hirr hi)].
    destruct (conv_check_tSort_inv h') as [[e'|e']|hi']; [|now right|now destruct (hirr hi')].
    left. now subst.
  Qed.

  (** (b): stated with the algorithmic equality, the neutral half of (O5)
      implies that the type of every variable weak head normalises. *)
  Lemma conv_ne_sym_needs_whnf
    (hO5 : @ConvNeSymStatement cf) {Γ n decl} :
    wf Σ -> wf_local Σ Γ -> nth_error Γ n = Some decl ->
    ∑ s A', (red_typed typing Σ Γ (tSort s) (lift0 (S n) decl.(decl_type)) A')
            × whnf A'.
  Proof using Type.
    intros wfΣ wfΓ hn.
    pose proof (cn_Rel typing Σ Γ Conv n decl wfΓ hn) as hrel.
    destruct (hO5 Σ Γ (tRel n) (tRel n) _ wfΣ hrel) as [B [s0 [_ hconv]]].
    destruct (conv_check_whnf_l hconv) as [s1 [B0 [A' (hB & wB & hA & wA)]]].
    apply red_typed_tSort in hB as ->.
    exists s0, A'. now split.
  Qed.

End SymmetryDefect.

(* ========================================================================== *)
(** * (O12)  Stability under context conversion: NOT PROVED                   *)
(*                                                                            *)
(*  Three obstructions, in increasing order of seriousness.                    *)
(*                                                                            *)
(*  1. The typing premises.  Every rule carries typing derivations, and        *)
(*     moving those to the second context is                                   *)
(*     [PCUICContextConversionTyp.context_cumulativity_typing], which takes    *)
(*     the DECORATED relation [cumul_ctx_pb] at [cumul_typed], i.e. a          *)
(*     [cumulSpec0] conversion plus a typing of the right-hand side.  So the   *)
(*     answer to 'does (O12) need the decorated relation as the typing        *)
(*     analogue did?' is yes, but for a different reason than there: not       *)
(*     [type_Rel] and uniqueness of sorts, but simply because the hypothesis   *)
(*     has to be strong enough to feed that lemma.  A relation carrying only   *)
(*     [conv_check] derivations, as [ContextConversionStatement] has it, is    *)
(*     not: turning a [conv_check] into a [cumulSpec0] is (O3).                *)
(*                                                                            *)
(*  2. The reduction premises.  [cc_red] and [cnw_red] carry [red_typed]       *)
(*     sequences, and [red1] is context sensitive through [red_rel], which     *)
(*     unfolds the BODY stored at a variable.  Under a context relation whose  *)
(*     [vdef] declarations have merely convertible bodies, a [red_rel] step at *)
(*     one context is not a step at the other, and realigning the two          *)
(*     reduction sequences is confluence.  So the context relation must, in    *)
(*     addition, preserve [decl_body] on the nose.  That costs the intended    *)
(*     client nothing: symmetry at [cd_Prod] extends by a [vass].              *)
(*                                                                            *)
(*  3. [cn_Rel], which is fatal, and which the decoration does not answer.     *)
(*     [conv_ne_tRel_inv] above says the inferred type of a variable IS the    *)
(*     one stored in the context: [lift0 (S n) decl.(decl_type)].  Move to a   *)
(*     context whose n-th declaration has a convertible but different type and *)
(*     the inferred type changes with it, while [conv_ne] has no rule that     *)
(*     converts an inferred type.  So the neutral half of (O12) can only be    *)
(*     stated existentially, exactly as (O5)'s is, and then [cn_App] needs a   *)
(*     whnf convertible to [tProd na A B] to be a product, i.e. injectivity of *)
(*     Pi again.                                                               *)
(*                                                                            *)
(*     The repair is at the rule, not at the proof: [cn_Rel] should take its   *)
(*     type from a typing premise, [typing Σ Γ (tRel n) A], the way            *)
(*     logrel-mltt's [var-refl] does, rather than reading [nth_error Γ n].     *)
(*     A typing premise is closed under conversion of the type via             *)
(*     [type_Cumul], so the [cn_Rel] case would then close by                  *)
(*     [context_cumulativity_typing] alone.  With that one change, and the two *)
(*     restrictions above, (O12) becomes an ordinary induction.                *)
(*                                                                            *)
(*  Note that the [conv_check]-only statement is not thereby refuted: at       *)
(*  [tRel] the checking layer can fall back on [cd_Refl], whose typing         *)
(*  premise does convert.  What is refuted is that the four-judgement mutual   *)
(*  induction can be carried out, which is the only route to it.               *)
(* ========================================================================== *)
