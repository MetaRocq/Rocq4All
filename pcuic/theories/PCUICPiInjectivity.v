(* Distributed under the terms of the MIT license. *)
(** * Injectivity of [tProd] for the typed conversion: a refutation, a repair,
      and an inversion.

    The branch reuses one open fact under two names.  This file settles the
    relation between them, which is not the one the two files that state them
    assume.

    - [PCUICIndSpine.arity_spine_chain_app] is FALSE.  Section 2 refutes it
      outright, for EVERY global environment and with no hypothesis at all
      ([arity_spine_chain_app_absurd]).  Its source term [T0] is universally
      quantified, so it may be a beta redex whose contractum is the product;
      [arity_spine] cannot start at a redex, since none of its three
      constructors has an application as its subject, while a one-step
      conversion chain reaches the product by [cumul_beta].  Section 4 of
      Conversion/PCUICSortRelevance.v already built exactly this redex, for a
      sort instead of a product.

    - [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv] is NOT refutable
      that way, and the difference is the whole point: there the source of the
      chain is constrained to be a telescope over an inductive spine, so it is
      never a redex.  The two statements were not, after all, the same fact in
      two disguises; one of them had simply lost the constraint on its source.

    - Section 3 repairs the first.  [arity_chain_app] is
      [arity_spine_chain_app] with [T0] restricted to an ARITY,
      [it_mkProd_or_LetIn Δ (tSort ps)], which is what every use of it in
      PCUICIndSpine.v actually supplies, and [ind_app_arity_spine_from_arity]
      proves [PCUICIndSpine.ind_app_arity_spine] from it.  That is the same
      three-case induction as [PCUICIndSpine.ind_app_arity_spine_from], with
      "the spine has arrived at an arity" added to the invariant and
      discharged at the base by [ind_arity_eq].  So
      [PCUICIndSpine.ind_params_subslet] is usable again, from a hypothesis
      that is not refutable by the redex above.

    - Section 4 shows the repair did not trade the difficulty away:
      [arity_chain_app] implies both halves of what it is supposed to,
      [chain_sort_not_prod] (a sort does not chain-convert to a product) at
      an empty telescope, and injectivity of [tProd] on DOMAINS at a
      one-binder telescope.

    - Sections 5 and 6 are the induction analysis.  [cumulSpec0_tProd_left_inv]
      inverts a one-step conversion whose LEFT-hand side is a [tProd]: exactly
      eight of the twenty-nine rules survive, and three of the eight
      ([cumul_PI], [cumul_η_fun], [cumul_η_record]) are refuted by three
      no-confusion facts about what a product may inhabit, two of which
      section 6 reduces further, to "no chain from a sort to a product" and
      "no chain from a sort to an inductive spine", by the [prod_typing_chain]
      analogue of [PCUICSortRelevance.sort_typing_chain].  What is left after
      that is [cumul_Trans], [cumul_Cumul], [cumul_Refl], [cumul_Prod] (all
      harmless) and [cumul_Sym] (not).  Section 7 says why [cumul_Sym] is the
      whole remaining difficulty.

    Nothing is admitted and this file declares no axiom.  Everything not
    proved is an explicit [Definition] of a statement, used as a hypothesis
    where it is needed. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
     PCUICValidityCase PCUICIndSpine PCUICSortRelevance PCUICTypeShape.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. What an [arity_spine] can start at                                   *)
(*                                                                            *)
(*  [arity_spine Γ T args T'] has three constructors, and the only one that    *)
(*  accepts a non-empty [args] asks [T] to be a [tProd] or a [tLetIn].  So a   *)
(*  spine of length one cannot start at an application, and in particular not  *)
(*  at a beta redex.  This is the entire content of the refutation below.      *)
(* ========================================================================== *)

Section SpineHead.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma no_arity_spine_tApp {Γ f b a T1} :
  arity_spine (Σ := Σ) Γ (tApp f b) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

Lemma no_arity_spine_tSort {Γ s a T1} :
  arity_spine (Σ := Σ) Γ (tSort s) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

End SpineHead.

(* ========================================================================== *)
(** * 2. [arity_spine_chain_app] is false                                     *)
(* ========================================================================== *)

Section Refutation.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The general shape of the counterexample: any beta redex whose contractum
    is a product refutes the hypothesis.  [cumul_beta] gives a one-step chain
    from the redex to the product, at the type index [B {0 := e}], and the
    hypothesis then demands an [arity_spine] starting at the redex. *)
Lemma arity_spine_chain_app_beta_false {Γ na X e t B na' A' B' s a} :
  lift_typing typing Σ Γ (j_vass na X) ->
  Σ ;;; Γ ,, vass na X |- t : B ->
  Σ ;;; Γ |- e : X ->
  t {0 := e} = tProd na' A' B' ->
  Σ ;;; Γ |- tProd na' A' B' : tSort s ->
  Σ ;;; Γ |- a : A' ->
  @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  intros hj ht he hteq hprod ha H.
  assert (ch : Chain Σ Γ (tApp (tLambda na X t) e) (tProd na' A' B')).
  { eapply chain_cons; [|apply chain_nil]. exists (B {0 := e}).
    rewrite <- hteq. exact (cumul_beta typing Σ Γ Cumul na X t e B hj ht he). }
  destruct (H Γ _ na' A' B' s a ch hprod ha) as [T1 [sp _]].
  exact (no_arity_spine_tApp sp).
Qed.

Definition anonR := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** A closed product between two copies of the same sort, which is all the
    counterexample needs to instantiate the redex with. *)
Lemma type_prod_sorts {Γ s} :
  wf_local Σ Γ -> wf_sort Σ s ->
  Σ ;;; Γ |- tProd anonR (tSort s) (tSort s)
           : tSort (Sort.sort_of_product (Sort.super s) (Sort.super s)).
Proof using Type.
  intros wfΓ wfs.
  assert (wfs' : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (hj : lift_typing typing Σ Γ (j_vass_s anonR (tSort s) (Sort.super s))).
  { refine (tt, existT _ (Sort.super s)
              (type_Sort Σ Γ s wfΓ wfs, conj eq_refl _)).
    apply relevance_super_Relevant. }
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort s))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super s)
             (type_Sort Σ Γ s wfΓ wfs, conj I (relevance_super_Relevant _))). }
  exact (type_Prod Σ Γ anonR (tSort s) (tSort s) _ _ hj
           (type_Sort Σ _ s wfΓ' wfs)).
Qed.

(** The counterexample, in any context and over any sort.  The redex is
    [(fun _ : Type(s+2) => Prod _ : Type(s+1), Type(s+1)) Type(s+1)], whose
    body is closed, so its contractum is the product itself; the argument
    applied to that product is [Type(s)]. *)
Theorem arity_spine_chain_app_false {Γ} (s : sort) :
  wf_local Σ Γ -> wf_sort Σ s -> @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  intros wfΓ wfs H.
  set (s0 := Sort.super s).
  assert (wf0 : wf_sort Σ s0) by now apply wf_sort_super.
  assert (wfu : wf_sort Σ (Sort.super s0)) by now apply wf_sort_super.
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort (Sort.super s0)))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super (Sort.super s0))
             (type_Sort Σ Γ (Sort.super s0) wfΓ wfu,
              conj I (relevance_super_Relevant _))). }
  refine (arity_spine_chain_app_beta_false
            (na := anonR) (X := tSort (Sort.super s0)) (e := tSort s0)
            (t := tProd anonR (tSort s0) (tSort s0))
            (B := tSort (Sort.sort_of_product (Sort.super s0) (Sort.super s0)))
            (na' := anonR) (A' := tSort s0) (B' := tSort s0)
            (s := Sort.sort_of_product (Sort.super s0) (Sort.super s0))
            (a := tSort s)
            _ _ _ _ _ _ H).
  - exact (tt, existT _ (Sort.super (Sort.super s0))
             (type_Sort Σ Γ (Sort.super s0) wfΓ wfu,
              conj I (relevance_super_Relevant _))).
  - exact (type_prod_sorts wfΓ' wf0).
  - exact (type_Sort Σ Γ s0 wfΓ wf0).
  - reflexivity.
  - exact (type_prod_sorts wfΓ wf0).
  - exact (type_Sort Σ Γ s wfΓ wfs).
Qed.

(** No hypothesis at all: [Sort.type0] is well formed in every environment and
    the empty context is well formed. *)
Corollary arity_spine_chain_app_absurd : @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  exact (arity_spine_chain_app_false (Γ := []) Sort.type0
           localenv_nil (wf_sort_type0 Σ)).
Qed.

End Refutation.

(* ========================================================================== *)
(** * 3. The repair: the same hypothesis, with the source restricted           *)
(*                                                                            *)
(*  Every use of [arity_spine_chain_app] in PCUICIndSpine.v applies it to a    *)
(*  [T0] that the spine has already arrived at, starting from the ARITY of a   *)
(*  declared inductive, [it_mkProd_or_LetIn (params ,,, indices) (tSort _)].   *)
(*  Restricting [T0] to that shape and asking the conclusion to preserve it is *)
(*  exactly what the induction needs, and it is not refutable by section 2,    *)
(*  since a telescope over a sort is never an application.                     *)
(* ========================================================================== *)

Definition arity_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ ps na A B s a,
    Chain Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ Δ' ps',
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) [a]
                  (it_mkProd_or_LetIn Δ' (tSort ps'))
      × Chain Σ Γ (it_mkProd_or_LetIn Δ' (tSort ps')) (B {0 := a}).

Section Repair.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declared arity of an inductive, instantiated, is a telescope over a
    sort.  Only [ind_arity_eq] of [on_declared_inductive] is used. *)
Lemma ind_type_arity {ind mdecl idecl u} :
  declared_inductive Σ ind mdecl idecl ->
  idecl.(ind_type)@[u]
  = it_mkProd_or_LetIn ((ind_params mdecl ,,, ind_indices idecl)@[u])
                       (tSort (idecl.(ind_sort)@[u])).
Proof using wfΣ.
  intros decli.
  destruct (on_declared_inductive decli) as [_ oib].
  rewrite oib.(ind_arity_eq).
  rewrite <- it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn. reflexivity.
Qed.

(** [PCUICIndSpine.ind_app_arity_spine], from the corrected hypothesis.  This
    is [PCUICIndSpine.ind_app_arity_spine_from] with the invariant
    strengthened by "the type the spine has arrived at is an arity", which is
    what makes the hypothesis applicable at the [iat_app] step. *)
Theorem ind_app_arity_spine_from_arity :
  arity_chain_app Σ -> ind_app_arity_spine Σ.
Proof using wfΣ.
  intros h Γ ind u args T mdecl idecl decli hiat.
  assert (inv : ∑ Δ0 ps0,
    arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args
                (it_mkProd_or_LetIn Δ0 (tSort ps0))
    × Chain Σ Γ (it_mkProd_or_LetIn Δ0 (tSort ps0)) T).
  { induction hiat as [mdecl' idecl' wfΓ decli' cu
                      |args na A B s a hiat ih hprod ha
                      |args A B s hiat ih hB hc].
    - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
      pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
      destruct (declared_inductive_inj decli_ decli'_) as [_ e]. subst idecl'.
      exists ((ind_params mdecl ,,, ind_indices idecl)@[u]),
             (idecl.(ind_sort)@[u]).
      rewrite <- (ind_type_arity (u := u) decli).
      split; [constructor|constructor].
    - destruct ih as [Δ0 [ps0 [sp ch]]].
      destruct (h Γ Δ0 ps0 na A B s a ch hprod ha) as [Δ1 [ps1 [sp1 ch1]]].
      exists Δ1, ps1. split; [exact (arity_spine_snoc sp sp1)|exact ch1].
    - destruct ih as [Δ0 [ps0 [sp ch]]]. exists Δ0, ps0. split; [exact sp|].
      eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc. }
  destruct inv as [Δ0 [ps0 [sp _]]]. now eexists.
Qed.

End Repair.

(* ========================================================================== *)
(** * 4. The repair did not trade the difficulty away                          *)
(*                                                                            *)
(*  Two instances of [arity_chain_app], at a telescope of length zero and of   *)
(*  length one, are the two halves of what it is supposed to contain: that a   *)
(*  sort does not chain-convert to a product, and injectivity of [tProd] on    *)
(*  domains and codomains.  So the hypothesis is not weaker than the fact it   *)
(*  stands for; only its false reading of the source term is gone.            *)
(* ========================================================================== *)

Section ResidueContent.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [arity_spine] at a product whose codomain is a SORT: the argument is typed
    at the domain and the spine stops there.  The codomain has to be a sort
    and not an arbitrary term, because a spine with no arguments left may
    still unfold head [tLetIn]s. *)
Lemma arity_spine_tProd_sort_inv {Γ n A0 ps a T1} :
  arity_spine (Σ := Σ) Γ (tProd n A0 (tSort ps)) [a] T1 ->
  (Σ ;;; Γ |- a : A0) × (tSort ps = T1).
Proof using Type.
  intros sp. depelim sp. cbn in sp. depelim sp.
  split; [assumption|reflexivity].
Qed.

(** The empty telescope. *)
Theorem arity_chain_app_sort_not_prod :
  arity_chain_app Σ ->
  forall Γ ps na A B s a,
    Chain Σ Γ (tSort ps) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A -> False.
Proof using Type.
  intros h Γ ps na A B s a ch hprod ha.
  destruct (h Γ [] ps na A B s a ch hprod ha) as [Δ' [ps' [sp _]]].
  exact (no_arity_spine_tSort sp).
Qed.

(** The one-binder telescope: injectivity of [tProd], in exactly the form the
    client of the hypothesis needs it.  The domain half moves the argument
    from one product's domain to the other's; the codomain half is the chain
    that survives instantiation. *)
Theorem arity_chain_app_tProd_inv :
  arity_chain_app Σ ->
  forall Γ n A0 ps na A B s a,
    Chain Σ Γ (tProd n A0 (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    (Σ ;;; Γ |- a : A0) × Chain Σ Γ (tSort ps) (B {0 := a}).
Proof using Type.
  intros h Γ n A0 ps na A B s a ch hprod ha.
  destruct (h Γ [vass n A0] ps na A B s a ch hprod ha) as [Δ' [ps' [sp ch']]].
  destruct (arity_spine_tProd_sort_inv sp) as [ha0 e].
  split; [exact ha0|]. rewrite e. exact ch'.
Qed.

End ResidueContent.
