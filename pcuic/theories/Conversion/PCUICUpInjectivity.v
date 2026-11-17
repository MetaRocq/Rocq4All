(* Distributed under the terms of the MIT license. *)
(** * Consequences of the injectivity of the universe lift
    (TO_REVIEW note 189)

    Under [UpInjectivity] (and well-formedness, normalization and type
    constructor injectivity, but NOT the comparison injectivity
    assumption, hence without completeness of normal forms):

    - [chain_up_bound] (no injectivity): the two ends of a chain, lifted
      to some common sort, convert there;
    - [chain_up_join]: they convert at ANY common upper sort;
    - [chain_conv_same_sort]: a chain between two types of one sort
      collapses to a conversion at that sort (the chain form of the
      assumption, equivalent to it);
    - [upA_pair_conv], [args_chain_raise_conv]: the raised forms of two
      argument lists linked by an [args_chain] convert entry by entry;
    - [ind_nodes_chain_up]: two typed nodes of a movable block with
      variance, with instances agreeing by variance and arguments linked
      by [ind_args_chain], are linked by a chain.  This is the step that
      [PCUICCovariantPush.ind_args_chain_eqb] followed by
      [ind_nodes_chain_of_eqb] obtains through normal forms. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPushCore.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.

From MetaRocq.PCUIC.Conversion Require Import PCUICErasedArgsChain PCUICUpNodesChain
  PCUICUpInjectivityStatement.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Import TypingCertificates.
Local Open Scope type_scope.

Section UpInj.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ t u A).
Local Notation "s ≤ s'" := (leq_sort (global_ext_constraints Σ) s s') (at level 70).

Lemma eq_sort_leq {s t} : eq_sort Σ s t -> s ≤ t.
Proof. intro e. exact (compare_sort_subrel _ Cumul _ _ e). Qed.

Lemma sort_upper {s a b} : s ≤ a -> s ≤ b -> wf_sort Σ a -> wf_sort Σ b ->
  ∑ W, wf_sort Σ W × a ≤ W × b ≤ W.
Proof.
  intros la lb wa wb.
  destruct a as [| |a], b as [| |b].
  all: try solve [destruct s; cbn in la, lb; contradiction].
  - exists sSProp. split; [exact wa|split; reflexivity].
  - exists sProp. split; [exact wa|split; reflexivity].
  - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wa wb)|].
    split; [apply leq_sort_sup_l|apply leq_sort_sup_r].
Qed.

(** The same type lifted from two of its sorts. *)
Lemma up_source_conv {Γ X Y s t W} :
  conv Γ X Y (tSort s) -> Σ ;;; Γ |- Y : tSort t ->
  wf_sort Σ W -> s ≤ W -> t ≤ W ->
  conv Γ (tUp s W X) (tUp t W Y) (tSort W).
Proof.
  intros c hY wW l l'.
  destruct (conv_typing wfΣ _ _ _ _ c) as [hX hYs].
  pose proof (sort_of_type_compare wfΣ hNorm hInj hYs hY) as e.
  exact (conv_Up typing Σ Γ X Y s W t W (typing_wf_sort wfΣ hX) wW (typing_wf_sort wfΣ hY) wW
    e ltac:(reflexivity) l l' c).
Qed.

(** A conversion of two lifts at one target is kept at a larger target. *)
Lemma up_raise_conv {Γ X Y s t W W'} :
  conv Γ (tUp s W X) (tUp t W Y) (tSort W) -> wf_sort Σ W' -> W ≤ W' ->
  conv Γ (tUp s W' X) (tUp t W' Y) (tSort W').
Proof.
  intros c wW' l.
  destruct (conv_typing wfΣ _ _ _ _ c) as [hX hY].
  destruct (inversion_tUp hX) as (hX0 & wW & lX).
  destruct (inversion_tUp hY) as (hY0 & _ & lY).
  pose proof (typing_closed_context hX0) as hcl.
  pose proof (conv_Up typing Σ Γ _ _ W W' W W' wW wW' wW wW'
    ltac:(reflexivity) ltac:(reflexivity) l l c) as cU.
  eapply conv_Trans; [exact hcl| |].
  - apply conv_Sym. exact (conv_up_up typing Σ Γ _ _ _ _ hX0 wW wW' lX l).
  - eapply conv_Trans; [exact hcl|exact cU|].
    exact (conv_up_up typing Σ Γ _ _ _ _ hY0 wW wW' lY l).
Qed.

(** Along a chain, the two ends lifted to some common sort convert there.
    No injectivity is used. *)
Lemma chain_up_bound {Γ X Z} (ch : Chain Σ Γ X Z) : forall sX sZ,
  Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Z : tSort sZ ->
  ∑ W, wf_sort Σ W × sX ≤ W × sZ ≤ W × conv Γ (tUp sX W X) (tUp sZ W Z) (tSort W).
Proof.
  induction ch as [X|X Y Z [r st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH];
    intros sX sZ hX hZ.
  - pose proof (sort_of_type_compare wfΣ hNorm hInj hZ hX) as e.
    exists sX. split; [exact (typing_wf_sort wfΣ hX)|]. split; [reflexivity|].
    split; [exact (eq_sort_leq e)|].
    exact (up_source_conv (conv_Refl typing Σ Γ _ _ hX) hZ (typing_wf_sort wfΣ hX)
      ltac:(reflexivity) (eq_sort_leq e)).
  - destruct (conv_typing wfΣ _ _ _ _ st) as [hXr hY].
    destruct (IH r sZ hY hZ) as (W & wW & lr & lZ & c).
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX hXr) as e.
    assert (lX : sX ≤ W) by (etransitivity; [exact (eq_sort_leq e)|exact lr]).
    exists W. split; [exact wW|]. split; [exact lX|]. split; [exact lZ|].
    eapply conv_Trans; [exact (typing_closed_context hX)| |exact c].
    exact (up_source_conv (conversion_retype wfΣ st hX) hY wW lX lr).
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    destruct (IH s' sZ hU hZ) as (W & wW & lr & lZ & c).
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX h) as e.
    assert (ls : s ≤ W) by (etransitivity; [exact l|exact lr]).
    assert (lX : sX ≤ W) by (etransitivity; [exact (eq_sort_leq e)|exact ls]).
    exists W. split; [exact wW|]. split; [exact lX|]. split; [exact lZ|].
    eapply conv_Trans; [exact (typing_closed_context hX)| |].
    + exact (up_source_conv (conv_Refl typing Σ Γ _ _ hX) h wW lX ls).
    + eapply conv_Trans; [exact (typing_closed_context hX)| |exact c].
      apply conv_Sym. exact (conv_up_up typing Σ Γ _ _ _ _ h w wW l lr).
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    destruct (IH s sZ h hZ) as (W0 & wW0 & ls0 & lZ0 & c0).
    destruct (sort_upper ls0 l wW0 w) as (W & wW & l0 & l').
    pose proof (up_raise_conv c0 wW l0) as c.
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX hU) as e.
    assert (ls : s ≤ W) by (etransitivity; [exact ls0|exact l0]).
    assert (lX : sX ≤ W) by (etransitivity; [exact (eq_sort_leq e)|exact l']).
    exists W. split; [exact wW|]. split; [exact lX|].
    split; [etransitivity; [exact lZ0|exact l0]|].
    eapply conv_Trans; [exact (typing_closed_context hX)| |].
    + exact (up_source_conv (conv_Refl typing Σ Γ _ _ hX) hU wW lX l').
    + eapply conv_Trans; [exact (typing_closed_context hX)| |exact c].
      exact (conv_up_up typing Σ Γ _ _ _ _ h w wW l l').
Qed.

(** The chain form implies the lift form: the two statements are
    equivalent ([chain_conv_same_sort] below is the converse). *)
Lemma up_injectivity_of_chain_collapse :
  (forall Γ X Z s, Chain Σ Γ X Z -> Σ ;;; Γ |- X : tSort s -> Σ ;;; Γ |- Z : tSort s ->
     conv Γ X Z (tSort s)) ->
  UpInjectivity Σ.
Proof.
  intros H Γ A B s s' hA hB w l c.
  apply (H Γ A B s); [|exact hA|exact hB].
  apply (chain_raise hA w l).
  apply (chain_cons (existT _ s' c)).
  apply (chain_lower hB w l).
  apply chain_nil.
Qed.

Context (hUp : UpInjectivity Σ).

(** Under injectivity of lifts, the two ends of a chain lifted to ANY common
    sort convert there. *)
Lemma chain_up_join {Γ X Z sX sZ J} :
  Chain Σ Γ X Z -> Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Z : tSort sZ ->
  wf_sort Σ J -> sX ≤ J -> sZ ≤ J ->
  conv Γ (tUp sX J X) (tUp sZ J Z) (tSort J).
Proof.
  intros ch hX hZ wJ lX lZ.
  destruct (chain_up_bound ch sX sZ hX hZ) as (W0 & wW0 & lX0 & lZ0 & c0).
  destruct (sort_upper lX0 lX wW0 wJ) as (W & wW & l0 & lJ).
  pose proof (up_raise_conv c0 wW l0) as c.
  pose proof (typing_closed_context hX) as hcl.
  apply (hUp Γ _ _ J W (type_Up _ _ _ _ _ hX wJ lX) (type_Up _ _ _ _ _ hZ wJ lZ) wW lJ).
  eapply conv_Trans; [exact hcl| |].
  - exact (conv_up_up typing Σ Γ _ _ _ _ hX wJ wW lX lJ).
  - eapply conv_Trans; [exact hcl|exact c|].
    apply conv_Sym. exact (conv_up_up typing Σ Γ _ _ _ _ hZ wJ wW lZ lJ).
Qed.

(** The chain form of injectivity of lifts: a chain between two types of one
    sort collapses to a conversion at that sort. *)
Theorem chain_conv_same_sort {Γ X Z s} :
  Chain Σ Γ X Z -> Σ ;;; Γ |- X : tSort s -> Σ ;;; Γ |- Z : tSort s ->
  conv Γ X Z (tSort s).
Proof.
  intros ch hX hZ.
  pose proof (typing_wf_sort wfΣ hX) as ws.
  pose proof (chain_up_join ch hX hZ ws ltac:(reflexivity) ltac:(reflexivity)) as c.
  pose proof (typing_closed_context hX) as hcl.
  eapply conv_Trans; [exact hcl| |].
  - apply conv_Sym. exact (conv_up_refl typing Σ Γ _ _ _ hX ws ltac:(reflexivity)).
  - eapply conv_Trans; [exact hcl|exact c|].
    exact (conv_up_refl typing Σ Γ _ _ _ hZ ws ltac:(reflexivity)).
Qed.


(** Two arity lifts of two functions whose applications to the bound
    variable are linked by a chain. *)
Lemma upA_pair_conv {Γ na A1 A1' sb sb' DJ DJ' k k' K a a' T T'} :
  Σ ;;; Γ |- tUpA (tProd na A1 sb DJ (tSort k)) K a : T ->
  Σ ;;; Γ |- tUpA (tProd na A1' sb' DJ' (tSort k')) K a' : T' ->
  Chain Σ Γ DJ DJ' ->
  (wf_local Σ (Γ ,, vass na A1 DJ) -> forall sT sT',
   Σ ;;; Γ ,, vass na A1 DJ |- tProd na A1 sb (lift0 1 DJ) (tSort k) : tSort sT ->
   Σ ;;; Γ ,, vass na A1 DJ |- tProd na A1' sb' (lift0 1 DJ') (tSort k') : tSort sT' ->
   Σ ;;; Γ ,, vass na A1 DJ |- lift0 1 a : tProd na A1 sb (lift0 1 DJ) (tSort k) ->
   Σ ;;; Γ ,, vass na A1 DJ |- lift0 1 a' : tProd na A1' sb' (lift0 1 DJ') (tSort k') ->
   Σ ;;; Γ ,, vass na A1 DJ |- tRel 0 : lift0 1 DJ ->
   Σ ;;; Γ ,, vass na A1 DJ |- tRel 0 : lift0 1 DJ' ->
   Σ ;;; Γ ,, vass na A1 DJ |-
     tApp na A1 sb (lift0 1 DJ) (tSort k) (lift0 1 a) (tRel 0) : tSort k ->
   Σ ;;; Γ ,, vass na A1 DJ |-
     tApp na A1' sb' (lift0 1 DJ') (tSort k') (lift0 1 a') (tRel 0) : tSort k' ->
   Chain Σ (Γ ,, vass na A1 DJ)
    (tApp na A1 sb (lift0 1 DJ) (tSort k) (lift0 1 a) (tRel 0))
    (tApp na A1' sb' (lift0 1 DJ') (tSort k') (lift0 1 a') (tRel 0))) ->
  conv Γ (tUpA (tProd na A1 sb DJ (tSort k)) K a)
    (tUpA (tProd na A1' sb' DJ' (tSort k')) K a') T.
Proof.
  intros hx hy chD chApp0.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hx)
    as (na1 & sA1 & sB1 & X1 & B1 & s1 & sT & sU & e & hg & hT & hc & ws & le & hU).
  injection e as <- <- <- <- <-. cbn in hc. injection hc as <-.
  pose proof (h2 := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT eq_refl
                      (PCUICTyping.typing_tUpA_relevant hx) ws le hU).
  cbn [PCUICAst.arity_up PCUICAst.arity_up_sort] in h2, hU.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hy)
    as (na1 & sA1 & sB1 & X1 & B1 & s1 & sT' & sU' & e & hg' & hT' & hc & _ & le' & hU').
  injection e as <- <- <- <- <-. cbn in hc. injection hc as <-.
  pose proof (h2' := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg' hT' eq_refl
                      (PCUICTyping.typing_tUpA_relevant hy) ws le' hU').
  cbn [PCUICAst.arity_up PCUICAst.arity_up_sort] in h2', hU'.
  destruct (PCUICAlphaAdmissible.inversion_tProd hU) as [hjA hB].
  destruct (PCUICAlphaAdmissible.inversion_tProd hT') as [hjA' hBk'].
  pose proof (hyQ := chain_retype wfΣ
    (prod_dom_chain_of wfΣ hNorm hInj ws (chain_sym chD) _ _ hjA' (vass_s_sorted hjA)) h2').
  pose proof (wfΓ1 := typing_wf_local hB).
  pose proof (hRel := type_Rel Σ _ 0 (vass na A1 DJ) wfΓ1 eq_refl). cbn in hRel.
  pose proof (hcl1 := typing_closed_context hRel).
  pose proof (hRel' := chain_retype wfΣ
     (chain_weakening_0 wfΣ (Γ' := [vass na A1 DJ]) wfΓ1 chD) hRel).
  cbn in hRel'.
  pose proof (wT := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hT). cbn in wT.
  pose proof (wT' := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hT'). cbn in wT'.
  pose proof (wU := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hU). cbn in wU.
  destruct (PCUICAlphaAdmissible.inversion_tProd wT) as [jL sJk].
  destruct (PCUICAlphaAdmissible.inversion_tProd wT') as [jL' sJk'].
  destruct (PCUICAlphaAdmissible.inversion_tProd wU) as [_ sJ].
  eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
  eapply conv_η_fun; [exact hjA|exact hB|exact h2|exact hyQ|].
  pose proof (wx := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 h2). cbn in wx.
  pose proof (wy := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hyQ). cbn in wy.
  pose proof (wa := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hg). cbn in wa.
  pose proof (wg := weakening Σ Γ [vass na A1 DJ] _ _ wfΣ wfΓ1 hg'). cbn in wg.
  pose proof (happ1 := type_App _ _ _ _ _ _ _ _ _ jL sJk wa hRel). cbn in happ1.
  pose proof (happ2 := type_App _ _ _ _ _ _ _ _ _ jL' sJk' wg hRel'). cbn in happ2.
  pose proof (bL := conv_upA_beta typing Σ _ na A1 (Sort.super K) _ (tSort K) na A1 sb _ (tSort k) k K
                      _ (tRel 0) jL sJ hRel eq_refl wx (type_Up _ _ _ _ _ happ1 ws le)).
  pose proof (bR := conv_upA_beta typing Σ _ na A1 (Sort.super K) _ (tSort K) na A1' sb' _ (tSort k') k' K
                      _ (tRel 0) jL sJ hRel eq_refl wy (type_Up _ _ _ _ _ happ2 ws le')).
  cbn in bL, bR |- *.
  pose proof (chApp := chApp0 wfΓ1 _ _ wT wT' wa wg hRel hRel' happ1 happ2).
  pose proof (cM := chain_up_join chApp happ1 happ2 ws le le').
  eapply conv_Trans; [exact hcl1|exact bL|].
  eapply conv_Trans; [exact hcl1|exact cM|].
  apply conv_Sym. exact bR.
Qed.


Local Notation convAll Γ :=
  (fun x y : term => forall T, Σ ;;; Γ |- x : T -> convSpec0 typing Σ Γ x y T).
Local Notation typedIn Γ := (fun y : term => ∑ T, Σ ;;; Γ |- y : T).

(** The walk: the raised forms of two argument lists linked by an
    [args_chain] convert entry by entry. The chain is also given over the
    lifted lists in every extension of the context by one variable, which
    is what an arity entry is compared under. *)
Lemma args_chain_raise_conv {Γ u u' uJ} (tel : context) :
  forall pre s s' sJ sJ' args args',
  movable_tel pre tel = true ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  All (typedIn Γ) (raise_args_from u uJ sJ tel args) ->
  All (typedIn Γ) (raise_args_from u' uJ sJ' tel args') ->
  All2 (convAll Γ) sJ sJ' ->
  args_chain Σ Γ u u' s s' tel args args' ->
  (forall nb so X, wf_local Σ (Γ ,, vass nb so X) -> ∑ s1 s1',
     ctx_inst (typing Σ) (Γ ,, vass nb so X) (map (lift0 1) args)
       (subst_telescope s1 0 (subst_instance u tel)) ×
     args_chain Σ (Γ ,, vass nb so X) u u' s1 s1' tel
       (map (lift0 1) args) (map (lift0 1) args')) ->
  All2 (convAll Γ) (raise_args_from u uJ sJ tel args)
    (raise_args_from u' uJ sJ' tel args').
Proof.
  induction tel as [|d tel0 ih]; intros pre s s' sJ sJ' args args' hm hc hall hall' hinv ach hlift.
  - depelim ach. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    destruct args as [|a args]; [depelim ach|].
    destruct args' as [|a' args']; [depelim ach|].
    depelim ach.
    match goal with h : entry_chain _ _ _ _ _ _ _ _ _ |- _ => rename h into hent end.
    match goal with h : args_chain _ _ _ _ (_ :: _) _ _ _ _ |- _ => rename h into acht end.
    cbn [decl_type] in hent.
    rewrite subst_instance_cons subst_telescope_cons in hc.
    cbn in hc. depelim hc.
    match goal with h : _ ;;; _ |- a : _ |- _ =>
      assert (hi : Σ ;;; Γ |- a : subst s 0 ty@[u]) by exact h; clear h end.
    rewrite -(subst_app_telescope [a] s 0) in hc.
    destruct (annotated_typing_boundary hi) as [Su hTu].
    cbn [raise_args_from decl_type] in hall, hall' |- *.
    depelim hall.
    match goal with h : ∑ T, _ |- _ => destruct h as [Tx hx0] end.
    depelim hall'.
    match goal with h : ∑ T, _ |- _ => destruct h as [Ty hy] end.
    assert (hhead : forall T, Σ ;;; Γ |- raise_arg u uJ sJ ty a : T ->
      convSpec0 typing Σ Γ (raise_arg u uJ sJ ty a) (raise_arg u' uJ sJ' ty a') T).
    2:{ constructor; [exact hhead|].
        refine (ih _ _ _ _ _ _ _ hm hc hall hall' (All2_cons hhead hinv) acht _).
        intros nb so X wfX. destruct (hlift nb so X wfX) as (s1 & s1' & hc1 & ach1).
        cbn [map] in hc1, ach1. depelim ach1.
        rewrite subst_instance_cons subst_telescope_cons in hc1. depelim hc1.
        rewrite -(subst_app_telescope [_] s1 0) in hc1.
        eexists _, _. split; [exact hc1|].
        match goal with h : args_chain _ _ _ _ (_ :: _) _ _ _ _ |- _ => exact h end. }
    clear ih hall hall' hc hm acht hx0.
    intros T hx.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n [sa [sb [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      rewrite !(raise_arg_sort _ _ _ _ _ _ ec) in hx, hy |- *.
      destruct (inversion_tUp hx) as (ha & wJ & le1).
      destruct (inversion_tUp hy) as (ha' & _ & le2).
      unfold entry_chain in hent. rewrite ec in hent.
      eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
      exact (chain_up_join (hent _ ha) ha ha' wJ le1 le2).
    + pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      rewrite !(raise_arg_rel _ _ _ _ _ _ ec) in hx |- *.
      unfold entry_chain in hent. rewrite ec in hent.
      exact (hent _ hx).
    + destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      rewrite !(raise_arg_arity _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in hx, hy |- *.
      clear hent.
      destruct (PCUICAlphaAdmissible.inversion_tUpA hx)
        as (na1 & sA1 & sB1 & X1 & B1 & s1 & sT & sU & e0 & hg & hT & hc0 & ws & le & hU).
      injection e0 as <- <- <- <- <-.
      destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hjA _].
      pose proof (vass_s_sorted hjA) as hDJ.
      assert (hb : forall S0, Σ ;;; Γ |- subst sJ 0 (up_core D)@[uJ] : tSort S0 ->
        convSpec0 typing Σ Γ (subst sJ 0 (up_core D)@[uJ]) (subst sJ' 0 (up_core D)@[uJ]) (tSort S0)).
      { intros S0 h0. rewrite cD in h0 |- *. exact (subst_rel_conv hinv j _ h0). }
      pose proof (cDJ := tower_inst_conv wfΣ uJ uJ ltac:(intro; reflexivity)
        ltac:(intros ? w; exact w) D Γ sJ sJ' 0 _ hb hDJ).
      refine (upA_pair_conv hx hy (chain_cons (existT _ _ cDJ) (chain_nil _ _ _)) _).
      intros wfΓ1 sT1 sT1' wT wT' wa wa' hRel hRel' happ1 happ2.
      destruct (hlift _ _ _ wfΓ1) as (σ1 & σ1' & hc1 & ach1).
      cbn [map] in hc1, ach1. depelim ach1.
      match goal with h : entry_chain _ _ _ _ _ _ _ _ _ |- _ => rename h into hent1 end.
      cbn [decl_type] in hent1.
      assert (hi1 : Σ ;;; Γ ,, vass na0 (subst_instance_sort uJ sA) (subst0 sJ D@[uJ]) |-
                lift0 1 a : subst σ1 0 ty@[u]).
      { rewrite subst_instance_cons subst_telescope_cons in hc1. depelim hc1. assumption. }
      destruct (annotated_typing_boundary hi1) as [S1 hTu1].
      pose proof (along_lower ty _ _ _ _ _ _ hTu1 hi1) as wa1.
      rewrite ec subst_inst_prod in wa1.
      destruct (annotated_typing_boundary wa1) as [P1 hP1].
      destruct (PCUICAlphaAdmissible.inversion_tProd hP1) as [jD1 sC1].
      pose proof (typing_unique wfΣ _ _ _ _ wa wa1) as chP.
      destruct (chain_product_collapse wfΣ hNorm hInj wT chP) as [chXD chB].
      pose proof (chain_retype wfΣ chXD hRel) as hRel1.
      pose proof (type_App _ _ _ _ _ _ _ _ _ jD1 sC1 wa1 hRel1) as happ.
      pose proof (chain_retype wfΣ (chain_sym (chB _ hRel)) happ) as happK.
      change ((tSort (subst_instance_sort u l)) {0 := tRel 0})
        with (tSort (subst_instance_sort u l)) in happK.
      unfold entry_chain in hent1. rewrite ec cD cC in hent1.
      pose proof (hent1 (tRel 0) _ happK) as ch1.
      destruct (chain_target_sorted wfΣ ch1 _ happK) as [S' hsp].
      destruct (PCUICAlphaAdmissible.inversion_tApp hsp) as (jD1' & sC1' & wa1' & hRel1').
      pose proof (typing_unique wfΣ _ _ _ _ wa' wa1') as chP'.
      destruct (chain_product_collapse wfΣ hNorm hInj wT' chP') as [_ chB'].
      pose proof (type_App _ _ _ _ _ _ _ _ _ jD1' sC1' wa1' hRel1') as happ'.
      pose proof (chain_retype wfΣ (chain_sym (chB' _ hRel')) happ') as happK'.
      change ((tSort (subst_instance_sort u' l)) {0 := tRel 0})
        with (tSort (subst_instance_sort u' l)) in happK'.
      pose proof (cL := app_annotations_conv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ happ1 happK).
      pose proof (cR := app_annotations_conv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ happK' happ2).
      exact (chain_cons (existT _ _ cL) (chain_trans ch1 (chain_cons (existT _ _ cR) (chain_nil _ _ _)))).
    + rewrite !(raise_arg_atom _ _ _ _ _ hfo) in hx |- *.
      unfold entry_chain in hent. rewrite -(ea_up_core ty) in hfo.
      destruct (up_core ty) eqn:ec; try exact (hent _ hx).
      all: try solve [exfalso; eapply hns; rewrite -(ea_up_core ty) ec; reflexivity].
      all: cbn in hfo; discriminate hfo.
Qed.


(** Two typed nodes of a movable block with variance, whose instances agree
    by variance and whose arguments are linked by [ind_args_chain] (here
    and in every extension of the context by one variable), are linked by
    a chain. No comparison of normal forms is used. *)
Theorem ind_nodes_chain_up {Γ i mdecl idecl v u u' args args' s s'} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  Σ ;;; Γ |- tInd i u' args' : tSort s' ->
  ind_args_chain Σ Γ mdecl idecl u u' args args' ->
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     ind_args_chain Σ (Γ ,, vass na so X) mdecl idecl u u'
       (map (lift0 1) args) (map (lift0 1) args')) ->
  Chain Σ Γ (tInd i u args) (tInd i u' args').
Proof.
  intros hd hv cmp tL tR ach hlift.
  destruct (ind_var_movable _ _ _ _ hv) as [hmov hvar].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tL) as tL0.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tR) as tR0.
  pose proof (typing_wf_local tL) as wfΓ.
  pose proof (typing_wf_sort wfΣ tL0) as wL. pose proof (typing_wf_sort wfΣ tR0) as wR.
  assert (upper : ∑ U, wf_sort Σ U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u idecl.(ind_sort)) U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u' idecl.(ind_sort)) U).
  { change (wf_sort Σ (subst_instance_sort u idecl.(ind_sort))) in wL.
    change (wf_sort Σ (subst_instance_sort u' idecl.(ind_sort))) in wR.
    destruct (ind_sort idecl) as [| |l]; cbn [subst_instance_sort] in *.
    - exists sSProp. split; [exact wL|split; reflexivity].
    - exists sProp. split; [exact wL|split; reflexivity].
    - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wL wR)|].
      split; [apply leq_sort_sup_l|apply leq_sort_sup_r]. }
  destruct upper as [U [wU [lU lU']]].
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & hu & ca).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md0 & id0 & _ & hd1 & hu' & ca').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md0 id0.
  pose proof (cmp_variance_length _ _ _ _ cmp) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca) as haJ.
  pose proof (raise_args_ind_to wfΣ hNorm hInj Γ i u' uJ _ mdecl idecl wfΓ hd hmov hleq' huJ ca') as haJ'.
  cbn zeta in haJ, haJ'.
  assert (cv : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] U (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] U (tInd i u' args')) (tSort U)).
  { eapply (conv_Ind_irr_upper wfΣ hNorm hInj Γ i u u' args _ mdecl idecl v U); try eassumption.
    eapply conv_ctx_inst_of_pairs_plain; [exact haJ|].
    pose proof (ctx_inst_all_typed haJ) as hall.
    pose proof (ctx_inst_all_typed haJ') as hall'.
    unfold ind_args_chain in ach.
    unfold raise_args, ind_telescope in hall, hall', ca |- *.
    rewrite !rev_subst_instance in ca.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca.
    refine (args_chain_raise_conv _ _ _ _ _ _ _ _ (ind_movable_tel _ _ _ hmov) ca hall hall'
      All2_nil ach _).
    intros nb so X wfX. exists [], []. split; [|exact (hlift nb so X wfX)].
    pose proof (PCUICCovariantPushCore.weaken_tInd wfΣ wfX tL) as tLw.
    destruct (PCUICAlphaAdmissible.inversion_tInd tLw) as (md0 & id0 & _ & hd2 & _ & caw).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md0 id0.
    unfold ind_telescope in caw. rewrite !rev_subst_instance in caw.
    rewrite subst_telescope_empty. exact caw. }
  apply (chain_raise tL0 wU lU).
  apply (chain_cons (existT _ U cv)).
  apply (chain_lower tR0 wU lU').
  apply chain_nil.
Qed.

End UpInj.
End AbstractPositivity.
