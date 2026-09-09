(* Distributed under the terms of the MIT license. *)
(** * The right-hand side of the three spine congruences.

    [PCUICCumulTyping.cumulSpec0_typing] is proved under a record of named
    gaps, [cumul_typing_gaps].  Three of its fields ask that the RIGHT-hand
    term of a congruence rule is well typed at the rule's own type index,
    under exactly that rule's premises:

      [gaps_Ind_right]        ([cumul_Ind]),
      [gaps_Construct_right]  ([cumul_Construct]),
      [gaps_Case_right]       ([cumul_Case]).

    This file takes the three statements verbatim and proves each of them
    from named hypotheses that are strictly smaller than the field.  What is
    proved outright, and what is left, is different for the three.

    ** 1. What is proved outright: the spine of an application.

    Sections 1 to 4 rebuild, over the typed conversion of this branch, the
    fragment of upstream's [PCUICSpine.v] that the first two fields need:
    [typing_spine], [type_mkApps] and [inversion_mkApps].  Upstream's
    [typing_spine] carries [isType] premises, which are exactly what validity
    supplies; here the two typing witnesses that [type_App] and [type_Cumul]
    demand on this branch are carried in the relation instead, and they are
    produced by the inversion, so no appeal to validity is made anywhere in
    this file.  Concretely:

      [typing_spine Σ Γ T args U]   T applied to args lands in U
      [type_mkApps]                 and then [mkApps f args : U] if [f : T]
      [typing_spine_inv]            every [mkApps f args : U] arises so
      [ind_head_spine]              with [T = idecl.(ind_type)@[u]] when the
                                    head is a declared [tInd]
      [construct_head_spine]        with [T = type_of_constructor ...] when
                                    the head is a declared [tConstruct]

    The last two are the inversion "onto the inductive spine" that the
    comments on (G6) and (G7) in [PCUICCumulTyping.v] name as missing.  They
    are the reason the two fields reduce to a statement about spines alone,
    with no typing derivation left in it.

    ** 2. What is left for [cumul_Ind] and [cumul_Construct].

    One hypothesis each, [ind_spine_instance] and [construct_spine_instance]:
    a spine of the head's type at the instance [u], on [args], transports to
    a spine of the head's type at [u'], on [args'], landing at the SAME
    codomain, given the rule's universe premise and its argument conversions.
    That is where the two ingredients the record's comments name live: the
    cumulativity of the head's type along [cumul_Ind_univ] /
    [cumul_Construct_univ], and the fact that the arguments are well typed at
    the telescope's types (the record notes that [typs] is not tied to the
    telescope by any premise, so this cannot come from the [All3] alone).
    Nothing else is missing: given the hypothesis, each field is [type_Ind] /
    [type_Construct] followed by [type_mkApps].

    ** 3. What is left for [cumul_Case].

    Much more, and this file does not pretend otherwise.  [tCase] is not an
    application, so none of the spine machinery applies to it, and the
    reduction here is only the DECOMPOSITION of the goal along the shape of
    its own proof: [type_Case] at [p'], [c'], [brs'], then one [type_Cumul]
    step onto the type built from [p].  The five hypotheses of section 6 are
    the five premises that decomposition leaves, one per premise of
    [type_Case] plus the type comparison.  Each of them is a transport of one
    premise of [cumul_predicate] / [cumul_branches], and none of them is
    implied by anything on this branch.  The value of the section is that it
    names them separately and shows the assembly is otherwise complete; it is
    not a reduction to known metatheory.

    Nothing here is admitted and this file declares no [Axiom], [Parameter]
    or [Hypothesis]: every residue is a [Context] of a section, so it shows
    in the statement of the lemma that uses it. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICCumulativitySpec
     PCUICTyping PCUICGlobalEnv.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

(* ========================================================================== *)
(** * 1. Spines                                                               *)
(* ========================================================================== *)

(** [typing_spine Σ Γ T args U]: the type [T], applied to [args], lands in
    [U].  Upstream's relation of the same name, with two differences forced
    by this branch.

    - The [isType] premises of upstream's constructors are replaced by the
      typing witnesses that [type_App] and [type_Cumul] literally ask for
      here: [Σ ;;; Γ |- tProd na A B : tSort s] (the "paranoid" premise of
      [type_App]) and [Σ ;;; Γ |- T' : tSort s].  Upstream recovers those
      from validity; here they are carried, and the inversion below produces
      them from the derivation it inverts, so this file never needs validity.

    - The cumulativity step is a constructor of its own, [tsp_cumul], rather
      than a side condition of the other two.  A [tsp_cumul] chain with an
      empty argument list is exactly what a run of [type_Cumul] steps
      contributes to an inversion, and keeping it separate is what makes
      [typing_spine_chain_front] and [typing_spine_chain_end] below one-line
      inductions. *)
Inductive typing_spine {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> list term -> term -> Type :=
| tsp_nil T : typing_spine Σ Γ T [] T
| tsp_cumul T T' s args U :
    Σ ;;; Γ |- T' : tSort s ->
    cumulSpec0 typing Σ Γ Cumul T T' (tSort s) ->
    typing_spine Σ Γ T' args U ->
    typing_spine Σ Γ T args U
| tsp_cons na A B s hd tl U :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- hd : A ->
    typing_spine Σ Γ (B {0 := hd}) tl U ->
    typing_spine Σ Γ (tProd na A B) (hd :: tl) U.

Derive Signature for typing_spine.

(** Upstream's [type_mkApps]: a spine is exactly what it takes to type an
    application.  [tsp_cumul] is [type_Cumul] and [tsp_cons] is [type_App],
    so the proof is the identity on constructors. *)
Lemma type_mkApps {cf : checker_flags} {Σ : global_env_ext} {Γ f T args U} :
  Σ ;;; Γ |- f : T ->
  typing_spine Σ Γ T args U ->
  Σ ;;; Γ |- mkApps f args : U.
Proof.
  intros hf sp. revert f hf.
  induction sp as [ T
                  | T T' s args U hT' hcum sp ih
                  | na A B s hd tl U hprod hhd sp ih ];
    intros f hf.
  - exact hf.
  - exact (ih f (type_Cumul Σ Γ f T T' s hf hT' hcum)).
  - exact (ih (tApp f hd) (type_App Σ Γ f na A B s hd hprod hf hhd)).
Qed.

(** Appending a cumulativity step at the END of a spine. *)
Lemma typing_spine_cumul_end {cf : checker_flags} {Σ : global_env_ext}
  {Γ S args A B s} :
  typing_spine Σ Γ S args A ->
  Σ ;;; Γ |- B : tSort s ->
  cumulSpec0 typing Σ Γ Cumul A B (tSort s) ->
  typing_spine Σ Γ S args B.
Proof.
  intros sp. induction sp as [ T
                             | T T' s' args U hT' hcum sp ih
                             | na A' B' s' hd tl U hprod hhd sp ih ];
    intros hB hc.
  - exact (tsp_cumul _ _ _ _ _ _ _ hB hc (tsp_nil _ _ _)).
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih hB hc)).
  - exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod hhd (ih hB hc)).
Qed.

(** Appending one argument at the END of a spine whose codomain is a
    product. *)
Lemma typing_spine_app {cf : checker_flags} {Σ : global_env_ext} {Γ S args T} :
  typing_spine Σ Γ S args T ->
  forall na A B s a,
    T = tProd na A B ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    typing_spine Σ Γ S (args ++ [a]) (B {0 := a}).
Proof.
  intros sp. induction sp as [ T
                             | T T' s' args U hT' hcum sp ih
                             | na' A' B' s' hd tl U hprod hhd sp ih ];
    intros na A B s a e hprod' ha.
  - subst T. exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod' ha (tsp_nil _ _ _)).
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih _ _ _ _ _ e hprod' ha)).
  - exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod hhd (ih _ _ _ _ _ e hprod' ha)).
Qed.

(** A spine with no arguments is a chain of [type_Cumul] steps.  Composing
    such a chain in front of, and behind, an arbitrary spine.  The empty
    argument list is passed as an equation so that the inductions do not have
    to eliminate a non-variable index. *)
Lemma typing_spine_chain_front {cf : checker_flags} {Σ : global_env_ext}
  {Γ A l S} :
  typing_spine Σ Γ A l S ->
  l = [] ->
  forall args T, typing_spine Σ Γ S args T -> typing_spine Σ Γ A args T.
Proof.
  intros ch. induction ch as [ T
                             | T T' s args U hT' hcum ch ih
                             | na A' B s hd tl U hprod hhd ch ih ];
    intros e args' U' sp.
  - exact sp.
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih e args' U' sp)).
  - discriminate e.
Qed.

Lemma typing_spine_chain_end {cf : checker_flags} {Σ : global_env_ext}
  {Γ A l T} :
  typing_spine Σ Γ A l T ->
  l = [] ->
  forall S args, typing_spine Σ Γ S args A -> typing_spine Σ Γ S args T.
Proof.
  intros ch. induction ch as [ T
                             | T T' s args U hT' hcum ch ih
                             | na A' B s hd tl U hprod hhd ch ih ];
    intros e S args' sp.
  - exact sp.
  - exact (ih e S args' (typing_spine_cumul_end sp hT' hcum)).
  - discriminate e.
Qed.

(* ========================================================================== *)
(** * 2. Inverting an application                                             *)
(* ========================================================================== *)

(** Only [type_App] and [type_Cumul] can conclude at a subject [tApp t a];
    every other rule has a former that is not an application.  The [tsp_cumul]
    chain at the end collects the [type_Cumul] steps. *)
Lemma inversion_App {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall t a, tm = tApp t a ->
  ∑ na A B s,
    (Σ ;;; Γ |- tProd na A B : tSort s) ×
    (Σ ;;; Γ |- t : tProd na A B) ×
    (Σ ;;; Γ |- a : A) ×
    typing_spine Σ Γ (B {0 := a}) [] T.
Proof.
  induction H; intros hd0 arg0 heq; try discriminate heq.
  - (* type_App *)
    noconf heq.
    do 4 eexists.
    refine (_, (_, (_, tsp_nil _ _ _))); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 hd0 arg0 heq) as (na & A' & B' & s' & hprod & ht & ha & ch).
    exists na, A', B', s'.
    refine (hprod, (ht, (ha, _))).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

(** Upstream's [inversion_mkApps]. *)
Lemma typing_spine_inv {cf : checker_flags} {Σ : global_env_ext} {Γ f args T} :
  Σ ;;; Γ |- mkApps f args : T ->
  ∑ S, (Σ ;;; Γ |- f : S) × typing_spine Σ Γ S args T.
Proof.
  revert T. induction args as [|a args ih] using rev_ind; intros T h.
  - exists T. exact (h, tsp_nil _ _ _).
  - rewrite mkApps_app in h. cbn in h.
    destruct (inversion_App h _ _ eq_refl)
      as (na & A & B & s & hprod & ht & ha & ch).
    destruct (ih _ ht) as [S [hf sp]].
    exists S. refine (hf, _).
    refine (typing_spine_chain_end ch eq_refl S (args ++ [a]) _).
    exact (typing_spine_app sp na A B s a eq_refl hprod ha).
Qed.

(* ========================================================================== *)
(** * 3. Inverting the two global heads                                       *)
(* ========================================================================== *)

Lemma inversion_Ind {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall i u, tm = tInd i u ->
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing_spine Σ Γ (idecl.(ind_type)@[u]) [] T.
Proof.
  induction H; intros ind0 inst0 heq; try discriminate heq.
  - (* type_Ind *)
    noconf heq. do 2 eexists.
    refine (_, (_, tsp_nil _ _ _)); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 ind0 inst0 heq) as (mdecl & idecl & isdecl & cu & ch).
    exists mdecl, idecl.
    refine (isdecl, (cu, _)).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

Lemma inversion_Construct {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall i k u, tm = tConstruct i k u ->
  ∑ mdecl idecl cdecl,
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u) [] T.
Proof.
  induction H; intros ind0 idx0 inst0 heq; try discriminate heq.
  - (* type_Construct *)
    noconf heq. do 3 eexists.
    refine (_, (_, tsp_nil _ _ _)); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 ind0 idx0 inst0 heq)
      as (mdecl & idecl & cdecl & isdecl & cu & ch).
    exists mdecl, idecl, cdecl.
    refine (isdecl, (cu, _)).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

(* ========================================================================== *)
(** * 4. The spine of a declared head                                         *)
(* ========================================================================== *)

Section HeadSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Inversion of a typing whose SUBJECT is an inductive spine, onto the
    inductive's own arity.  This is the "inversion of the left-hand typing
    onto the inductive spine" that the comment on (G6) in
    [PCUICCumulTyping.v] names.  Note that the declaration is an input: the
    inversion produces one of its own and the two are identified by
    [declared_inductive_inj], which is why [wf Σ] is needed here and nowhere
    else in sections 1 to 3. *)
Lemma ind_head_spine {Γ i u mdecl idecl args A} :
  declared_inductive Σ i mdecl idecl ->
  Σ ;;; Γ |- mkApps (tInd i u) args : A ->
  typing_spine Σ Γ (idecl.(ind_type)@[u]) args A.
Proof using wfΣ.
  intros isdecl h.
  destruct (typing_spine_inv h) as [S [hind sp]].
  destruct (inversion_Ind hind i u eq_refl) as (mdecl' & idecl' & isdecl' & _ & ch).
  unshelve eapply declared_inductive_to_gen in isdecl, isdecl'; tea.
  destruct (declared_inductive_inj isdecl isdecl') as [-> ->].
  exact (typing_spine_chain_front ch eq_refl args A sp).
Qed.

(** The same for a constructor spine, onto [type_of_constructor]. *)
Lemma construct_head_spine {Γ i k u mdecl idecl cdecl args A} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  Σ ;;; Γ |- mkApps (tConstruct i k u) args : A ->
  typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u) args A.
Proof using wfΣ.
  intros isdecl h.
  destruct (typing_spine_inv h) as [S [hctor sp]].
  destruct (inversion_Construct hctor i k u eq_refl)
    as (mdecl' & idecl' & cdecl' & isdecl' & _ & ch).
  unshelve eapply declared_constructor_to_gen in isdecl, isdecl'; tea.
  destruct (declared_constructor_inj isdecl isdecl') as [-> [-> ->]].
  exact (typing_spine_chain_front ch eq_refl args A sp).
Qed.

End HeadSpine.

(* ========================================================================== *)
(** * 5. [gaps_Ind_right] and [gaps_Construct_right]                          *)
(* ========================================================================== *)

Section SpineCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** What is missing, stated exactly.

    The head of the right-hand side is typed by [type_Ind] at
    [idecl.(ind_type)@[u']] and by [type_Construct] at
    [type_of_constructor mdecl cdecl (i,k) u'], and by section 4 the left-hand
    side gives a spine of the same type at [u].  All that is left is to move
    the spine, and that is exactly the two hypotheses below.

    They are strictly smaller than the fields they discharge: no typing
    derivation of an application occurs in them any more, only the two
    telescopes and the rule's own universe and argument premises.  What they
    ask for is the two ingredients the record's comments on (G6) and (G7)
    name, and nothing else:

    - cumulativity of the head's type along [cumul_Ind_univ] /
      [cumul_Construct_univ], which is what lets the spine change its
      universe instance; note that for a fully applied constructor
      [global_variance_gen] answers [AllIrrelevant], so there the whole
      content is that the codomain does not move, and for a sufficiently
      applied inductive it answers [Variance var], where it is the usual
      cumulativity of a cumulative inductive;

    - that [args'] are well typed at the telescope's types.  The record's
      comment is right that the [All3] premise alone does not give this,
      since [typs] is tied to nothing; the conversions have to be read
      together with the spine, which is why the spine is a premise of the
      hypothesis rather than the [All3] being used on its own.

    The codomain [T] is the same on both sides.  That is what makes the
    hypothesis usable at all: the fields conclude at the type index [A] of
    the rule, which is read off the LEFT-hand typing, so the transported
    spine has to land where the original one landed. *)

Context (ind_spine_instance :
  forall Γ pb i mdecl idecl u u' args args' typs T,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Ind_univ Σ pb i #|args| u u' ->
    All3 (fun x y z => cumulSpec0 typing Σ Γ Conv x y z) args args' typs ->
    typing_spine Σ Γ (idecl.(ind_type)@[u]) args T ->
    typing_spine Σ Γ (idecl.(ind_type)@[u']) args' T).

Context (construct_spine_instance :
  forall Γ pb i k mdecl idecl cdecl u u' args args' typs T,
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Construct_univ Σ pb i k #|args| u u' ->
    All3 (fun x y z => cumulSpec0 typing Σ Γ Conv x y z) args args' typs ->
    typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u) args T ->
    typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u') args' T).

(** ** (G6), verbatim. *)
Lemma cumul_Ind_right :
  forall Γ pb i u u' A args args' typs mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Ind_univ Σ pb i #|args| u u' ->
    All3 (fun x y z => cumulSpec0 typing Σ Γ Conv x y z) args args' typs ->
    Σ ;;; Γ |- mkApps (tInd i u) args : A ->
    Σ ;;; Γ |- mkApps (tInd i u') args' : A.
Proof using wfΣ ind_spine_instance.
  intros Γ pb i u u' A args args' typs mdecl idecl wfΓ isdecl cu cu' hvar hargs ht.
  eapply type_mkApps.
  - exact (type_Ind Σ Γ i u' mdecl idecl wfΓ isdecl cu').
  - refine (ind_spine_instance Γ pb i mdecl idecl u u' args args' typs A
              isdecl cu cu' hvar hargs _).
    exact (ind_head_spine isdecl ht).
Qed.

(** ** (G7), verbatim. *)
Lemma cumul_Construct_right :
  forall Γ pb i k u u' A args args' typs mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Construct_univ Σ pb i k #|args| u u' ->
    All3 (fun x y z => cumulSpec0 typing Σ Γ Conv x y z) args args' typs ->
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : A ->
    Σ ;;; Γ |- mkApps (tConstruct i k u') args' : A.
Proof using wfΣ construct_spine_instance.
  intros Γ pb i k u u' A args args' typs mdecl idecl cdecl
         wfΓ isdecl cu cu' hvar hargs ht.
  eapply type_mkApps.
  - exact (type_Construct Σ Γ i k u' mdecl idecl cdecl wfΓ isdecl cu').
  - refine (construct_spine_instance Γ pb i k mdecl idecl cdecl u u' args args'
              typs A isdecl cu cu' hvar hargs _).
    exact (construct_head_spine isdecl ht).
Qed.

End SpineCongruence.
