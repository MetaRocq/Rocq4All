(* Distributed under the terms of the MIT license. *)
(** * [chain_tProd_inj]: injectivity of [tProd] along a conversion chain

    [PCUICTelescopeChain.chain_tProd_inj] is one of the three facts that
    [telescope_chain_app] reduces to, and through it validity's residue
    [IndParamsStatement] (sections 128 to 130 of TO_REVIEW.md).  This file
    proves it, from the algorithmic layer.

    ** The route, and why it is available

    Every [cstep] carries a SORT index (section 126), so (O8) restricted to two
    TYPES compared at a sort, [SpecImpliesAlgoTypeStatement], applies to a chain
    step; the algorithmic relation is syntax directed, so its own injectivity of
    [tProd] is free, and Conversion/PCUICAlgoConvProps.v proves it under no
    hypothesis at all; and (O3) brings the result back to the specification.
    Until section 129 that route was circular, (O8) resting on
    [ValidityProjStatement] and so on [IndParamsStatement].

    ** What it costs

    Nothing new.  [gaps], [no_sort_at_sProp] and [relevance_exclusive] are in
    the root set; (O3) at the two layers is DISCHARGED, by
    [algo_impl_spec_check_of] and [algo_impl_spec_whnf_of] of
    Conversion/PCUICSoundnessOf.v, and is taken here by name only because this
    file sits beside that one rather than under it; and
    [SpecImpliesAlgoTypeStatement] is already assumed by
    Conversion/PCUICAlgoConvSubst.v and Conversion/PCUICAlgoConvSym.v.  So the
    first of the three facts [telescope_chain_app] reduces to is closed, and
    the account of validity's residue is now: (O8) at a sort index, plus
    [chain_rigid_not_tProd] and [letin_sort_inv].  Section 133 of
    TO_REVIEW.md.

    ** The invariant, and why it is "reduces to a product" and not "is one"

    The obvious induction carries "the current term IS a [tProd]" along the
    chain.  It does not work: one step relates [X] to [Y], and what the
    inversion gives is that Y's weak head NORMAL FORM is a product, while the
    next step starts at [Y].  Moving the chain from [Y] to its normal form
    would need a step prepended, and the chain would grow rather than shrink.

    So the invariant is that the current term WEAK HEAD REDUCES to a product,
    which is exactly what the inversion produces and what the next step's
    inversion consumes: [cc_red], the only rule of the checking layer, reduces
    both sides to weak head normal form itself, and [whnf_unique] identifies
    the normal form it chose with the one the invariant carries.  The chain is
    then traversed as it stands.

    ** The two conclusions are CHAINS

    Each step relates its domains at a sort of its own and [cumul_Trans]
    composes only at a fixed index, so what accumulates is a [Chain] and not a
    conversion.  The domains are related at [Conv], so the domain chain can be
    accumulated in EITHER direction; it is built in the direction the consumer
    wants, from the outer product's domain to the telescope's, since what that
    consumer does is retype the argument.  The codomains live in the context
    extended by the CURRENT domain, so composing them moves one context
    conversion per step, which is what the domain relation at that step is
    for. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICValidity PCUICValidityFull PCUICCumulTyping
     PCUICContextConversionTyp PCUICTelescopeChain.
From MetaRocq.PCUIC Require Import PCUICSortRelevance PCUICNormal PCUICAlgoConv
     PCUICAlgoConvProps PCUICOpenStatements PCUICIndSpine PCUICValidityProj.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Section ChainProdInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The specification side. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O8) restricted to two TYPES compared at a sort, which is what a [cstep]
    is.  The unrestricted (O8) is not needed. *)
Context (hO8Ty : @SpecImpliesAlgoTypeStatement cf Σ).

(** (O3) at the checking layer, PROVED as
    [Conversion/PCUICSoundnessOf.algo_impl_spec_check_of]; taken by name here
    because that file is downstream of the (O2) gaps and this one needs only
    the statement. *)
Context (hO3 : @AlgoImpliesSpecCheckStatement cf Σ).

(** (O3) at the whnf layer, the other projection of the same induction.  It is
    used once, to type the product the inversion produces: [red_typed] carries
    the typing of each step's SOURCE, so the typing of the normal form has to
    come from the comparison rather than from the reduction. *)
Context (hO3D : @AlgoImpliesSpecWhnfStatement cf Σ).

(** A sort is not at [sProp]: this kills [cd_PI], the one escape the inversion
    at a sort index leaves. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** [whnf_unique] asks for it. *)
Context (hRelExcl : relevance_exclusive Σ).

(** The binder judgement of a well typed product, in SUBJECT position: the same
    two-case induction as [PCUICValidity.inversion_Prod_dom] and
    [inversion_LetIn_decl], reading off what [wf_local] asks for. *)
Lemma inversion_Prod_decl {Γ} {na : aname} {A B T} :
  Σ ;;; Γ |- tProd na A B : T -> lift_typing typing Σ Γ (j_vass na A).
Proof using All.
  intros H. depind H.
  - clear X IHtyping. exact (lift_sorting_forget_univ l).
  - eauto.
Qed.

(** A term together with a weak head normal form of it that is a product. *)
Definition reduces_to_prod (Γ : context) (t : term)
  (na : aname) (A B : term) : Type :=
  whred (Σ := Σ) Γ t (tProd na A B).

Lemma reduces_to_prod_refl {Γ na A B} : reduces_to_prod Γ (tProd na A B) na A B.
Proof using Type. apply whred_refl. Qed.

(** Chains compose, and travel along a context conversion. *)
Lemma chain_app {Γ X Y Z} : Chain Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Proof using Type.
  induction 1 as [X|X X' Y st ch ih]; intro h; [exact h|].
  exact (chain_cons st (ih h)).
Qed.

Lemma chain_ctx {Γ Γ' X Y} :
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> Chain Σ Γ X Y -> Chain Σ Γ' X Y.
Proof using wfΣ.
  intros h w ch. induction ch as [X|X X' Y [s1 st] ch ih].
  - apply chain_nil.
  - eapply chain_cons; [|exact ih]. exists s1.
    exact (context_cumulativity_cumulSpec0 h w st).
Qed.

(** ONE step of the chain.  This is where the algorithmic layer is used, and
    the only place: [hO8Ty] turns the step into a checking comparison, whose
    single rule [cc_red] has already reduced both sides to weak head normal
    form; [whnf_unique] says the left one it chose is the product the invariant
    carries, and [conv_whnf_tProd_inv] reads the right one off.  [cd_PI] is the
    one escape and [hSort] closes it. *)
Lemma step_prod {Γ X Y} {na0 : aname} {A0 D0 s1} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Y na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1
    × wf_local Σ (Γ ,, vass na1 A1)
    × cumul_ctx Σ (Γ ,, vass na0 A0) (Γ ,, vass na1 A1).
Proof using All.
  intros wfG wfext hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = tProd na0 A0 D0).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tProd]. }
  subst t'.
  destruct (conv_whnf_tProd_inv c)
    as [[e|(na1 & A1 & D1 & t1 & t2 & e & eann & hdom & hcod & hcmp)]|hirr].
  - (* the step does not move the product *)
    subst u'. exists na0, A0, D0. repeat split.
    + exact (red_typed_whred r1).
    + apply chain_nil.
    + apply chain_nil.
    + exact wfext.
    + exact (cumul_ctx_pb_refl wfext).
  - (* the step moves it, and (O3) brings the two comparisons back to the
       specification, where they are single chain steps *)
    subst u'. exists na1, A1, D1.
    pose proof (hdomS := hO3 Γ Conv A0 A1 (tSort t1) hdom).
    pose proof (hcodS := hO3 (Γ ,, vass na0 A0) Cumul D0 D1 (tSort t2) hcod).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A0 A1 (tSort t1) hdomS)
      as [hA0t hA1t].
    (* [red_typed] carries the typing of each step's SOURCE, so the normal
       form is typed from the COMPARISON, not from the reduction *)
    pose proof (hprodS := hO3D Γ Cumul (tProd na0 A0 D0) (tProd na1 A1 D1)
                            (tSort s1) c).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ _ (tSort s1) hprodS)
      as [_ hP1].
    assert (wf1 : wf_local Σ (Γ ,, vass na1 A1))
      by (constructor; [exact wfG|exact (inversion_Prod_decl hP1)]).
    repeat split.
    + exact (red_typed_whred r1).
    + eapply chain_cons; [|apply chain_nil]. exists t1.
      exact (cumul_Sym typing Σ Γ Cumul A0 A1 (tSort t1) hdomS).
    + eapply chain_cons; [|apply chain_nil]. exists t2. exact hcodS.
    + exact wf1.
    + constructor; [exact (cumul_ctx_pb_refl wfG)|].
      eapply all_decls_alpha_vass; [exact eann|].
      split; [|exact hA1t].
      exact (cumul_Sym typing Σ Γ Cumul A1 A0 (tSort t1)
               (cumul_Sym typing Σ Γ Conv A0 A1 (tSort t1) hdomS)).
  - (* [cd_PI], at a sort index *)
    exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The chain, traversed as it stands. *)
Lemma chain_prod_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  forall (na0 : aname) A0 D0,
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Z na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1.
Proof using All.
  induction ch as [X|X Y Z [s1 stc] ch ih];
    intros na0 A0 D0 wfG wfext hred.
  - exists na0, A0, D0. split; [exact hred|]. split; apply chain_nil.
  - destruct (step_prod wfG wfext hred stc)
      as (na1 & A1 & D1 & hredY & chA & chD & wf1 & hcc).
    destruct (ih na1 A1 D1 wfG wf1 hredY)
      as (na2 & A2 & D2 & hredZ & chA' & chD').
    exists na2, A2, D2. split; [exact hredZ|]. split.
    + exact (chain_app chA' chA).
    + exact (chain_app chD (chain_ctx hcc wfext chD')).
Qed.

(* ========================================================================== *)
(** * The second fact: no rigid codomain chain-converts to a product          *)
(*                                                                            *)
(*  The same argument as [chain_tProd_inj], read at the other two heads, and   *)
(*  simpler: no relations are accumulated, only the SHAPE is propagated, so    *)
(*  (O3) is not used at all.                                                   *)
(*                                                                            *)
(*  One ingredient had to be generalised first, and it is why this looked      *)
(*  harder than it is: [conv_whnf_tSort_inv] of                                *)
(*  Conversion/PCUICAlgoConvProps.v pins a sort on BOTH sides, so it           *)
(*  PRESUPPOSES what the propagation needs.  Its right-hand side is left open  *)
(*  below, by the same [depelim], and then a sort behaves exactly as a product *)
(*  does.  The applied-inductive case needed nothing:                          *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side.        *)
(* ========================================================================== *)

(** [conv_whnf_tSort_inv] of Conversion/PCUICAlgoConvProps.v pins a sort on
    BOTH sides, so it presupposes what the propagation below needs.  This is
    the same case analysis with the right-hand side left open. *)
Lemma conv_whnf_tSort_right {Γ pb s u S} :
  Σ ;;; Γ ⊢ tSort s ≤D[pb] u : tSort S ->
  (∑ s', u = tSort s') + is_irrelevant typing Σ Γ (tSort S).
Proof using Type.
  intro h. depelim h.
  - exfalso. eapply whne_tSort_False; eassumption.
  - exfalso. eapply conv_ne_whnf_tSort; eassumption.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - now right.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - left. now eexists.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
Qed.

(** A rigid codomain is weak head normal. *)
Lemma rigid_whnf {Γ R} : rigid_concl R -> whnf Σ Γ R.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]]; [apply whnf_tSort|apply whnf_tInd].
Qed.

(** One step: a rigid weak head normal form stays rigid.  The same argument as
    [step_prod], at the other two heads. *)
Lemma step_rigid {Γ X Y R s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X R -> rigid_concl R ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ R', whred (Σ := Σ) Γ Y R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros wfG hred hrig hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = R).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|exact (rigid_whnf hrig)]. }
  subst t'.
  destruct hrig as [[ps ->]|[ind [u0 [l ->]]]].
  - destruct (conv_whnf_tSort_right c) as [[s' ->]|hirr].
    + exists (tSort s'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_sort s')].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  - destruct (conv_whnf_mkApps_tInd_inv c)
      as [[e|(univ' & args' & mdecl & idecl & sp & e & _)]|hirr].
    + subst u'. exists (mkApps (tInd ind u0) l). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + subst u'. exists (mkApps (tInd ind univ') args'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_rigid_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall R, whred (Σ := Σ) Γ X R -> rigid_concl R ->
  ∑ R', whred (Σ := Σ) Γ Z R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG R hred hrig.
  - exists R. split; [exact hred|exact hrig].
  - destruct (step_rigid wfG hred hrig stc) as (R1 & hred1 & hrig1).
    exact (ih wfG R1 hred1 hrig1).
Qed.

(** [chain_rigid_not_tProd] of PCUICTelescopeChain.v. *)
Theorem chain_rigid_not_tProd_of : @chain_rigid_not_tProd cf Σ.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros Γ C na A B rc ch.
  depelim ch.
  - (* the empty chain: the rigid codomain IS the product *)
    exact (rigid_concl_not_tProd rc na A B eq_refl).
  - (* [wf_local] is not a premise of the statement and does not have to be:
       the first step types its left side at a sort. *)
    destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul C Y (tSort s1) stc)).
    pose proof (wfG := typing_wf_local hX).
    destruct (step_rigid wfG (whred_refl Γ C) rc stc) as (R1 & hred1 & hrig1).
    destruct (chain_rigid_gen ch wfG R1 hred1 hrig1) as (R' & hredZ & hrigZ).
    assert (e : R' = tProd na A B).
    { eapply whnf_unique;
        [exact hredZ|exact (rigid_whnf hrigZ)|apply whred_refl|apply whnf_tProd]. }
    subst R'.
    exact (rigid_concl_not_tProd hrigZ na A B eq_refl).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** [chain_tProd_inj] of PCUICTelescopeChain.v. *)
Theorem chain_tProd_inj_of : @chain_tProd_inj cf Σ.
Proof using All.
  intros Γ na0 A0 D0 na A B s0 s hX hZ ch.
  pose proof (wfG := typing_wf_local hX).
  destruct (inversion_Prod_codom hX) as [sD hD0].
  pose proof (wfext := typing_wf_local hD0).
  destruct (chain_prod_gen ch na0 A0 D0 wfG wfext reduces_to_prod_refl)
    as (na1 & A1 & D1 & hredZ & chA & chD).
  (* the right end is already a weak head normal form, so the normal form the
     induction arrived at is it *)
  assert (e : tProd na1 A1 D1 = tProd na A B).
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tProd|apply whred_refl|apply whnf_tProd]. }
  noconf e.
  split; [exact chA|exact chD].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * What is left                                                            *)
(*                                                                            *)
(*  Two of the three facts PCUICTelescopeChain.v reduces [telescope_chain_app] *)
(*  to are proved above, so the whole of validity's residue now sits behind    *)
(*  [letin_sort_inv] and the hypotheses of this section.  The two theorems     *)
(*  below say exactly that, so that the remaining debt is visible in one type. *)
(* ========================================================================== *)

Theorem telescope_chain_app_of_letin (hLet : @letin_sort_inv cf Σ) :
  telescope_chain_app Σ.
Proof using All.
  exact (telescope_chain_app_of gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

(** [PCUICValidityProj.IndParamsStatement], validity's residue, from
    [letin_sort_inv] and this section's hypotheses.  Through
    [PCUICValidityFull.validity_proj_of_ind_params] this is also (G5), through
    Conversion/PCUICAlgoConvSym.v it is [cd_eta_record]'s parameter subslet,
    and through PCUICConstructSpine.v it is (G2a). *)
Theorem ind_params_of_letin (hLet : @letin_sort_inv cf Σ) :
  @IndParamsStatement cf Σ.
Proof using All.
  exact (ind_params_of_conversion_facts gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

End ChainProdInj.
