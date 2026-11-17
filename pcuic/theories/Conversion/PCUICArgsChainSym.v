(* Distributed under the terms of the MIT license. *)
(** * Symmetry of the argument chain (TO_REVIEW note 189.7)

    [args_chain] links two argument lists of a movable telescope entry by
    entry: a chain at a sort entry, a chain of the applications at an
    arity entry, a conversion at every type of the left argument
    elsewhere.  The relation is symmetric as soon as the LEFT list is
    typed against the telescope: the walk keeps, for each sort entry
    already crossed, the chain between the two arguments ([sort_links]),
    which is what retypes the argument of an arity entry from the right
    domain to the left one.  No injectivity of the lift and no comparison
    injectivity is used. *)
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


Definition sort_links (Γ : context) (pre s s' : list term) : Type :=
  forall j lA, nth_error pre j = Some (tSort lA) ->
    Chain Σ Γ (subst0 s (tRel j)) (subst0 s' (tRel j)).

Lemma subst0_cons_rel_S a s j : subst0 (a :: s) (tRel (S j)) = subst0 s (tRel j).
Proof. cbn. rewrite !Nat.sub_0_r. reflexivity. Qed.

Lemma sort_links_nil Γ : sort_links Γ [] [] [].
Proof. intros j lA e. destruct j; discriminate e. Qed.

Lemma sort_links_cons {Γ pre s s' e a a'} :
  sort_links Γ pre s s' ->
  (forall lA, e = tSort lA -> Chain Σ Γ a a') ->
  sort_links Γ (e :: pre) (a :: s) (a' :: s').
Proof.
  intros hl ha [|j] lA hn.
  - cbn in hn. injection hn as hn. change (Chain Σ Γ (lift0 0 a) (lift0 0 a')). rewrite !lift0_id. exact (ha _ hn).
  - cbn in hn. rewrite !subst0_cons_rel_S. exact (hl _ _ hn).
Qed.

Lemma args_chain_sym {Γ u u'} (tel : context) : forall pre s s' args args',
  movable_tel pre tel = true ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  sort_links Γ pre s s' ->
  args_chain Σ Γ u u' s s' tel args args' ->
  args_chain Σ Γ u' u s' s tel args' args.
Proof.
  induction tel as [|d tel0 ih]; intros pre s s' args args' hm hc hinv ach.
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
    pose proof (hcl := typing_closed_context hi).
    assert (hgen : (forall T, Σ ;;; Γ |- a : T -> conv Γ a a' T) ->
                   forall T, Σ ;;; Γ |- a' : T -> conv Γ a' a T).
    { intros h T hT. eapply PCUICAlphaAdmissible.conv_retarget; [|exact hT].
      apply conv_Sym. exact (h _ hi). }
    assert (hboth : entry_chain Σ Γ u' u s' s ty a' a ×
                    (forall lA, ea ty = tSort lA -> Chain Σ Γ a a')).
    2:{ destruct hboth as [hrev hsort]. constructor; [exact hrev|].
        exact (ih _ _ _ _ _ hm hc (sort_links_cons hinv hsort) acht). }
    clear ih hc hm acht.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n [sa [sb [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    +
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as ha.
      rewrite ec in ha. cbn in ha.
      unfold entry_chain in hent |- *. rewrite ec in hent |- *.
      split.
      * intros S _. exact (chain_sym (hent _ ha)).
      * intros _ _. exact (hent _ ha).
    + pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      unfold entry_chain in hent |- *. rewrite ec in hent |- *.
      split; [exact (hgen hent)|]. intros lA' e'. rewrite e in e'. discriminate e'.
    + destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      split; [|intros lA' e'; rewrite e in e'; discriminate e'].
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as wa.
      rewrite ec subst_inst_prod in wa.
      destruct (annotated_typing_boundary wa) as [Pu hPu].
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      unfold entry_chain in hent |- *. rewrite ec cD cC in hent |- *.
      intros x S hS.
      destruct (PCUICAlphaAdmissible.inversion_tApp hS) as (jD' & sC' & wa' & hx').
      pose proof (c1 := along_chain_to D _ _ _ _ _ (vass_s_sorted jD')).
      pose proof (c3 := along_chain_from D _ _ _ _ _ (vass_s_sorted hjDu)).
      rewrite cD in c1, c3. cbn [subst_instance subst_instance_constr] in c1, c3.
      pose proof (c2 := chain_sym (hinv _ _ hj)).
      pose proof (hx := chain_retype wfΣ (chain_trans c1 (chain_trans c2 c3)) hx').
      pose proof (happ := type_App _ _ _ _ _ _ _ _ _ hjDu hCu wa hx).
      destruct (annotated_typing_boundary happ) as [S1 hS1].
      change ((subst s 1 C@[u]) {0 := x}) with (subst [x] 0 (subst s 1 C@[u])) in happ, hS1.
      rewrite -(subst_app_simpl [x] s 0) in happ, hS1. cbn [app] in happ, hS1.
      pose proof (happK := along_lower C _ _ _ _ _ _ hS1 happ).
      rewrite cC in happK. cbn in happK.
      exact (chain_sym (hent x _ happK)).
    + unfold entry_chain in hent |- *. rewrite -(ea_up_core ty) in hfo.
      split; [|intros lA' e'; exfalso; exact (hns _ e')].
      destruct (up_core ty) eqn:ec; try exact (hgen hent).
      all: try solve [exfalso; eapply hns; rewrite -(ea_up_core ty) ec; reflexivity].
      all: cbn in hfo; discriminate hfo.
Qed.

(** The block form: the argument chain of two nodes of a movable block
    is symmetric as soon as the LEFT node is typed. *)
Lemma ind_args_chain_sym {Γ i mdecl idecl v u u' args args' s} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  ind_args_chain Σ Γ mdecl idecl u u' args args' ->
  ind_args_chain Σ Γ mdecl idecl u' u args' args.
Proof.
  intros hd hv tL ach.
  destruct (ind_var_movable _ _ _ _ hv) as [hmov _].
  destruct (PCUICAlphaAdmissible.inversion_tInd tL) as (md0 & id0 & _ & hd0 & _ & ca).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  unfold ind_telescope in ca. rewrite !rev_subst_instance in ca.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ca.
  unfold ind_args_chain in ach |- *.
  exact (args_chain_sym _ _ _ _ _ _ (ind_movable_tel _ _ _ hmov) ca (sort_links_nil Γ) ach).
Qed.

End UpInj.
End AbstractPositivity.
