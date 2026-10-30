(* Distributed under the terms of the MIT license. *)
(** * Neutral certificates with equal forms record convertible types

    A neutral certificate records a type: the type its head infers, read
    along the walk, then possibly retyped by reduction certificates.  Two
    neutral certificates in one context whose forms compare equal record
    types that convert at some sort.  The comparisons of the components come
    from the soundness of the comparison of forms; no injectivity of
    neutrals is used. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp PCUICOnFreeVars PCUICLiftSubst PCUICSigmaCalculus
  PCUICAlphaAdmissible PCUICCtxInst PCUICEquality PCUICContextSubst
  PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary PCUICSubslet
  PCUICAnnotatedProjection PCUICProjectionConversion PCUICAnnotatedSmash.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningEnvTyp PCUICWeakeningTyp
  PCUICUnivInstanceCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalSyntax PCUICNormalCertificate
  PCUICNeutralRepresentative PCUICSortClassAgreement.

Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NeutralRecordedType.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hNarrow : ConversionNarrowing Σ).

(** The type a structural rule records, linked to the type the certificate
    finally stands at: equal, or convertible at a sort after reduction
    certificates. *)
Definition recorded_link Γ X T : Type :=
  (X = T) + (∑ S, cumulSpec0 typing Σ Γ Conv X T (tSort S)).

Lemma recorded_link_red {Γ X T T' s} :
  recorded_link Γ X T -> certified_derivation Σ (nj_red_type Γ T T' s) ->
  recorded_link Γ X T'.
Proof.
  intros l h. destruct (red_type_conv (wfΣ := wfΣ) h) as [_ c]. right.
  destruct l as [<-|[S c0]]; [exact (_; c)|].
  exact (cumul_trans_at_sorts wfΣ hNorm hInj c0 c).
Qed.

Lemma recorded_link_conv {Γ X Y T T' S} :
  recorded_link Γ X T -> recorded_link Γ Y T' ->
  cumulSpec0 typing Σ Γ Conv X Y (tSort S) ->
  ∑ S', cumulSpec0 typing Σ Γ Conv T T' (tSort S').
Proof.
  intros lX lY c.
  assert (cXT' : ∑ S', cumulSpec0 typing Σ Γ Conv X T' (tSort S')).
  { destruct lY as [<-|[S1 c1]]; [exact (_; c)|].
    exact (cumul_trans_at_sorts wfΣ hNorm hInj c c1). }
  destruct cXT' as [S2 c2].
  destruct lX as [<-|[S1 c1]]; [exact (_; c2)|].
  exact (cumul_trans_at_sorts wfΣ hNorm hInj (cumul_Sym typing Σ Γ Conv _ _ _ c1) c2).
Qed.

(** A link read in the right context of a bridge holds in its left context. *)
Lemma recorded_link_bridge {Γ Δ X T} :
  normal_ctx_bridge Σ Γ Δ -> recorded_link Δ X T -> recorded_link Γ X T.
Proof.
  intros hb [e|[S c]]; [left; exact e|right].
  exact (S; normal_ctx_bridge_cumul wfΣ hb c).
Qed.

(** A variable's declared types on the two sides of a bridge convert, once
    lifted to the left context. *)
Lemma normal_ctx_bridge_lookup_type {Γ Δ i d d'} :
  normal_ctx_bridge Σ Γ Δ -> nth_error Γ i = Some d -> nth_error Δ i = Some d' ->
  ∑ s0, cumulSpec0 typing Σ Γ Conv (lift0 (S i) d.(decl_type))
    (lift0 (S i) d'.(decl_type)) (tSort s0).
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] lookup lookupΔ.
  destruct (All2_fold_nth converted lookup) as [d'' [lookup'' [_ decls]]].
  destruct (All2_nth_error_Some _ _ data lookupΔ) as [d3 [lookup3 [types _]]].
  rw lookup'' in lookup3. noconf lookup3. rw types.
  assert (c : ∑ s0, cumulSpec0 typing Σ (skipn (S i) Γ) Conv
    d.(decl_type) d''.(decl_type) (tSort s0)).
  { depelim decls; cbn; eexists; exact (fst eqt). }
  destruct c as [s0 c]. exists s0.
  pose proof (nth_error_Some_length lookup) as hlen.
  assert (hsplit : skipn (S i) Γ ,,, firstn (S i) Γ = Γ).
  { unfold app_context. exact (firstn_skipn _ _). }
  assert (hfl : #|firstn (S i) Γ| = S i) by (apply firstn_length_le; lia).
  assert (hw : wf_local Σ (skipn (S i) Γ ,,, firstn (S i) Γ)) by (rw hsplit; exact wfΓ).
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := firstn (S i) Γ)
    hw (wf_local_closed_context (All_local_env_skipn (S i) wfΓ)) c) as w.
  rw hsplit hfl in w. exact w.
Qed.

(** ** Inversions keeping the recorded type *)

Lemma neutral_rel_recorded {Γ t i T s} :
  deep_neutral Σ Γ t (nfRel i) T s ->
  ∑ decl s0, (t = tRel i) × (nth_error Γ i = Some decl)
    × typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s0)
    × recorded_link Γ (lift0 (S i) decl.(decl_type)) T.
Proof.
  intro h. dependent induction h; try congruence.
  - injection H as ->. do 2 eexists.
    split; [reflexivity|split; [eassumption|split; [eassumption|left; reflexivity]]].
  - match goal with IH : sigT _ |- _ => destruct IH as (decl & s0 & et & hn & hs & l) end.
    exists decl, s0.
    split; [exact et|split; [exact hn|split; [exact hs|]]].
    eapply recorded_link_red; eassumption.
Qed.

Lemma neutral_const_recorded {Γ t c nu T s} :
  deep_neutral Σ Γ t (nfConst c nu) T s ->
  ∑ u decl, (t = tConst c u) × (nu = normal_instance u)
    × declared_constant Σ c decl
    × typing Σ Γ (tConst c u) decl.(cst_type)@[u]
    × recorded_link Γ decl.(cst_type)@[u] T.
Proof.
  intro h. dependent induction h; try congruence.
  - injection H as -> ->. do 2 eexists.
    split; [reflexivity|split; [reflexivity|split; [eassumption|split; [eassumption|left; reflexivity]]]].
  - match goal with IH : sigT _ |- _ => destruct IH as (u & decl & et & eu & hd & ht & l) end.
    exists u, decl.
    do 4 (split; [assumption|]).
    eapply recorded_link_red; eassumption.
Qed.

Lemma neutral_app_recorded {Γ t r sa sb nf nA nB narg T s} :
  deep_neutral Σ Γ t (nfApp r sa sb nf nA nB narg) T s ->
  ∑ na sA sB A B f a na' A' B' S nAa narg' nA',
    t = tApp na sA sB A B f a ×
    recorded_link Γ (B'{0 := a}) T ×
    eq_binder_annot na' na × compare_sort Σ Conv sa sA ×
    cumulSpec0 typing Σ Γ Conv A' A (tSort sa) ×
    deep_neutral Σ Γ f nf (tProd na' sa sb A' B') S ×
    na'.(binder_relevance) = r ×
    deep_type Σ Γ A' nA sa ×
    deep_type Σ (Γ ,, vass na' sa A') B' nB sb ×
    deep_normal Σ Γ a narg A nAa sA ×
    deep_normal Σ Γ a narg' A' nA' sa.
Proof.
  intro h. dependent induction h; try congruence.
  - injection H as er esa esb enf enA enB enarg. subst.
    match goal with H : certified_derivation Σ (nj_type _ (tProd _ _ _ _ _) _ _) |- _ =>
      destruct (deep_type_prod_inv H) as [-> [-> [er [hP [hA' hB']]]]] end.
    do 14 eexists.
    split; [reflexivity|]. split; [left; reflexivity|].
    repeat match goal with |- _ × _ => split end;
      try eassumption; try reflexivity.
  - match goal with IH : sigT _ |- _ => destruct IH
      as [na [sA [sB [A0 [B0 [f [a [na' [A1 [B1 [S [nAa [narg' [nA' [et [hT rest]]]]]]]]]]]]]]]] end.
    exists na, sA, sB, A0, B0, f, a, na', A1, B1, S, nAa, narg', nA'.
    split; [exact et|]. split; [|exact rest].
    eapply recorded_link_red; eassumption.
Qed.

Lemma neutral_proj_recorded {Γ t p nu np s1 nc T s} :
  deep_neutral Σ Γ t (nfProj p nu np s1 nc) T s ->
  ∑ u params c md id cd pd u' args src,
    t = tProj p u params s1 c ×
    declared_projection Σ p md id cd pd ×
    #|args| = md.(ind_npars) ×
    deep_neutral Σ Γ c nc (tInd p.(proj_ind) u' args) src ×
    typing Σ Γ (tInd p.(proj_ind) u' args) (tSort src) ×
    typing Σ Γ c (tInd p.(proj_ind) u' args) ×
    recorded_link Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u']) T.
Proof.
  intro h. dependent induction h; try congruence.
  - injection H as ep enu enp es enc. subst.
    match goal with H : certified_derivation Σ (nj_type _ (tInd _ _ _) _ src) |- _ =>
      pose proof (deep_type_has_type Σ _ _ _ _ H) as hI end.
    match goal with H : certified_derivation Σ (nj_type _ (tInd _ u params) _ sr) |- _ =>
      pose proof (deep_type_has_type Σ _ _ _ _ H) as hIs end.
    match goal with H : typing Σ Γ (tProj _ _ _ _ _) _ |- _ =>
      destruct (annotated_projection_inversion H)
        as (md0 & id0 & cd0 & pd0 & _ & _ & hcs & _) end.
    assert (hIr : typing Σ Γ (tInd p.(proj_ind) u' args) (tSort sr)).
    { eapply (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hIs)); [|exact hI].
      apply normal_sort_eqb_sym. assumption. }
    assert (hcT : typing Σ Γ c (tInd p.(proj_ind) u' args)).
    { eapply type_Cumul; [exact hcs|exact hIr|].
      apply cumul_of_conv, cumul_Sym. assumption. }
    do 10 eexists.
    split; [reflexivity|].
    repeat match goal with |- _ × _ => split end;
      try eassumption; try reflexivity.
    left; reflexivity.
  - match goal with IH : sigT _ |- _ => destruct IH
      as (u & params & c & md & id & cd & pd & u' & args & src & et & hd & hl & hc & hI & hcT & l) end.
    exists u, params, c, md, id, cd, pd, u', args, src.
    repeat (split; [eassumption|]).
    eapply recorded_link_red; eassumption.
Qed.

(** ** The atomic and application cases *)

Lemma recorded_rel_types {Γ Δ t u i j T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfRel i) T s -> deep_neutral Σ Δ u (nfRel j) T' s' ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb ht hu e. cbn [normal_form_eqb] in e. apply Nat.eqb_eq in e. subst j.
  destruct (neutral_rel_recorded ht) as (decl & s0 & _ & hn & hs & l).
  destruct (neutral_rel_recorded hu) as (decl' & s1 & _ & hn' & _ & l').
  destruct (normal_ctx_bridge_lookup_type hb hn hn') as [S0 c].
  exact (recorded_link_conv l (recorded_link_bridge hb l') c).
Qed.

Lemma recorded_const_types {Γ Δ t u c c' nu nv T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfConst c nu) T s -> deep_neutral Σ Δ u (nfConst c' nv) T' s' ->
  normal_form_eqb Σ (nfConst c nu) (nfConst c' nv) = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb ht hu e. cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [ec ei]. apply eqb_eq in ec. subst c'.
  destruct (neutral_const_recorded ht) as (u0 & decl & _ & -> & hd & hc & l).
  destruct (neutral_const_recorded hu) as (v0 & decl' & _ & -> & hd' & hc' & l').
  apply normal_instance_eqb_spec in ei.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_constant_to_gen in hdg, hdg'; tea.
  pose proof (declared_constant_inj decl decl' hdg hdg') as <-.
  destruct (conv_boundary_Const_consistent hc) as [d0 [hd0 cu]].
  destruct (conv_boundary_Const_consistent hc') as [d1 [hd1 cv]].
  pose proof hd0 as hd0g. pose proof hd1 as hd1g.
  unshelve eapply declared_constant_to_gen in hd0g, hd1g; tea.
  pose proof (declared_constant_inj decl d0 hdg hd0g) as <-.
  pose proof (declared_constant_inj decl d1 hdg hd1g) as <-.
  destruct (on_declared_constant wfΣ hd) as ((_ & s0 & hs & _) & _).
  pose proof (subst_instance_conv_decl (wfΣ := wfΣ) (Γ := Γ) (ss := []) (c := c)
    (decl := ConstantDecl decl) hdg hs cu cv ei (typing_wf_local hc) (emptyslet _ _)) as h.
  rw !subst_empty in h. cbn in h.
  exact (recorded_link_conv l (recorded_link_bridge hb l') h).
Qed.

(** An application records its head's codomain instantiated at the argument.
    Equal forms compare the two heads' domains and codomains, and the two
    arguments, so the two instantiated codomains convert. *)
Lemma recorded_app_types {Γ Δ t u r r' sa sa' sb sb' nf mf nDom mDom nCod mCod nArg mArg T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfApp r sa sb nf nDom nCod nArg) T s ->
  deep_neutral Σ Δ u (nfApp r' sa' sb' mf mDom mCod mArg) T' s' ->
  normal_form_eqb Σ (nfApp r sa sb nf nDom nCod nArg)
    (nfApp r' sa' sb' mf mDom mCod mArg) = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb hl hr e.
  destruct (neutral_app_recorded hl) as (na & sA & sB & A & B & f & a & na' & A' & B' & S
    & nAa & narg' & nA' & -> & lT & ena & csA & cA & hf & er & hA' & hB' & ha & ha').
  destruct (neutral_app_recorded hr) as (nb & sC & sD & C & D & g & b & nb' & C' & D' & S2
    & nCa & marg' & nC' & -> & lT' & enb & csC & cC & hg & er' & hC' & hD' & hb0 & hb').
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArg].
  apply andb_true_iff in e0 as [e0 eCod].
  apply andb_true_iff in e0 as [e0 eDom].
  apply andb_true_iff in e0 as [e0 _].
  apply andb_true_iff in e0 as [e0 eSB].
  apply andb_true_iff in e0 as [eRel eSA].
  apply eqb_eq in eRel. subst r'.
  assert (en : eq_binder_annot na' nb').
  { unfold eq_binder_annot. rw er er'. reflexivity. }
  pose proof (fst (normal_derivation_comparison_sound wfΣ hNarrow _ hA')) as hDomain.
  pose proof (fst (normal_derivation_comparison_sound wfΣ hNarrow _ hB')) as hCodomain.
  pose proof (normal_derivation_comparison_sound wfΣ hNarrow _ ha) as hArgument.
  cbn [normal_comparison_property] in hArgument.
  pose proof (deep_type_has_type Σ _ _ _ _ hA') as hA'T.
  pose proof (typing_wf_local hA'T) as hwΓ.
  pose proof hb as hm.
  pose proof (typing_wf_sort wfΣ hA'T) as wsa.
  pose proof (normal_ctx_bridge_typing wfΣ hb (deep_type_has_type Σ _ _ _ _ hC')) as hC'Γ.
  pose proof (typing_retype_sort_eqb wfΣ wsa eSA hC'Γ) as hC'S.
  pose proof (hDomain Γ Δ A' C' mDom sa sa' hm hA' hC' eDom _ hA'T hC'S) as cAC'.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hD')) as hwR.
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR en cAC' eSA) as hmCod.
  pose proof (deep_type_has_type Σ _ _ _ _ hB') as hB'T.
  pose proof (typing_wf_sort wfΣ hB'T) as wsb.
  pose proof (normal_ctx_bridge_typing wfΣ hmCod
    (deep_type_has_type Σ _ _ _ _ hD')) as hD'Γ.
  pose proof (typing_retype_sort_eqb wfΣ wsb eSB hD'Γ) as hD'S.
  pose proof (hCodomain (Γ ,, vass na' sa A') (Δ ,, vass nb' sa' C')
    B' D' mCod sb sb' hmCod hB' hD' eCod _ hB'T hD'S) as cBD'.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ ha') as haT.
  pose proof (normal_ctx_bridge_typing wfΣ hb (normal_derivation_typing Σ (wfΣ := wfΣ) _ hb')) as hbC'.
  assert (hbA' : typing Σ Γ b A').
  { eapply type_Cumul; [exact hbC'|exact hA'T|].
    apply cumul_of_conv, cumul_Sym. exact cAC'. }
  pose proof (hArgument Γ Δ a b A C mArg nAa nCa sA sC A' hm ha hb0 eArg haT hbA')
    as cab.
  pose proof (substitution_cumulSpec0 (Γ' := [vass na' sa A']) (Δ := []) (s := [a])
    (subslet_ass_tip haT) hwL cBD') as hBs. cbn in hBs.
  pose proof (conv_subst0 hD'S haT hbA' cab) as hDs.
  apply (recorded_link_conv lT (recorded_link_bridge hb lT') (S := sb)).
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact hBs|exact hDs].
Qed.

(** The arguments of a typed inductive type walk its telescope. *)
Lemma ind_typing_args {Γ ind u args T md id} :
  declared_inductive Σ ind md id -> typing Σ Γ (tInd ind u args) T ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  intros hd ht. depind ht.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as hd1. pose proof d as hd2.
      unshelve eapply declared_inductive_to_gen in hd1; tea.
      unshelve eapply declared_inductive_to_gen in hd2; tea.
      exact (declared_inductive_inj hd1 hd2). }
    destruct he as [-> ->]. assumption.
  - eauto.
Qed.

(** A projection records its field type, instantiated at the scrutinee's
    inferred inductive type.  Equal forms give scrutinees with convertible
    recorded inductive types, so injectivity of inductive types compares the
    instances and parameters, and the scrutinees themselves compare by
    soundness of the comparison of forms. *)
Lemma recorded_proj_types {Γ Δ t u p p' nu nu' np np' s1 s2 nc mc T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  (forall c d A B sc sd, deep_neutral Σ Γ c nc A sc -> deep_neutral Σ Δ d mc B sd ->
     normal_form_eqb Σ nc mc = true ->
     ∑ S, cumulSpec0 typing Σ Γ Conv A B (tSort S)) ->
  deep_neutral Σ Γ t (nfProj p nu np s1 nc) T s ->
  deep_neutral Σ Δ u (nfProj p' nu' np' s2 mc) T' s' ->
  normal_form_eqb Σ (nfProj p nu np s1 nc) (nfProj p' nu' np' s2 mc) = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb IH hl hr e.
  destruct (neutral_proj_recorded hl) as (u0 & params & c & md & id & cd & pd & u1
    & args & src & -> & hd & hlen & hc & hI & hcT & lT).
  destruct (neutral_proj_recorded hr) as (v0 & params' & d & md' & id' & cd' & pd'
    & v1 & args' & srd & -> & hd' & hlen' & hdn & hI' & hdV & lT').
  pose proof (normal_ctx_bridge_typing wfΣ hb hI') as hI'Γ. clear hI'. rename hI'Γ into hI'.
  pose proof (normal_ctx_bridge_typing wfΣ hb hdV) as hdVΓ. clear hdV. rename hdVΓ into hdV.
  pose proof (recorded_link_bridge hb lT') as lT'Γ. clear lT'. rename lT'Γ into lT'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eC].
  apply andb_true_iff in e0 as [e0 _].
  apply andb_true_iff in e0 as [e0 _].
  apply andb_true_iff in e0 as [eP _].
  apply eqb_eq in eP. subst p'.
  destruct (annotated_projection_unique (wfΣ := wfΣ) hd hd') as [<- [<- [<- <-]]].
  destruct (IH _ _ _ _ _ _ hc hdn eC) as [S cI].
  pose proof (hInj Γ Conv _ _ _ _ _ (dn_whnf_ind Σ Γ _ _ _) (dn_whnf_ind Σ Γ _ _ _)
    hI hI' cI) as ag.
  depelim ag.
  all: try solve [exfalso; match goal with w : _ |- _ =>
    let hv := fresh in
    first [pose proof (scl_whne_not_value_former _ _ w) as hv
          |pose proof (scl_whne_not_value_former wfΣ _ _ w) as hv
          |pose proof (scl_whne_not_value_former wfΣ hNorm hInj _ _ w) as hv];
    discriminate hv end].
  rename d0 into hdi, c0 into cu, c1 into cv, c2 into hcmp.
  assert (he : mdecl = md /\ idecl = id).
  { pose proof hdi as hd1. pose proof (proj1 (proj1 hd)) as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    destruct (declared_inductive_inj hd1 hd2); split; congruence. }
  destruct he as [-> ->].
  match goal with
  | H : cumul_ctx_inst _ _ _ _ _ |- _ => rename H into hargs end.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ hps).
  apply length_zero_iff_nil in hnoidx.
  assert (htel : forall w, ind_telescope md id w = subst_instance w md.(ind_params)).
  { intro w. unfold ind_telescope. rw hnoidx. reflexivity. }
  rw htel in hargs.
  pose proof (ind_typing_args (proj1 (proj1 hd)) hI) as hiL. rw htel in hiL.
  pose proof (ind_typing_args (proj1 (proj1 hd)) hI') as hiV. rw htel in hiV.
  pose proof (typing_wf_local hcT) as wfΓ.
  pose proof (conv_boundary_cstr_telescope wfΓ (proj1 hd)
    (annotated_scrutinee_instance (proj1 (proj1 hd)) hcT)) as hwpars.
  assert (hwP : wf_local Σ (Γ ,,, subst_instance u1 md.(ind_params))).
  { unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    exact (All_local_env_app_inv hwpars).1. }
  assert (hargsT : cumul_ctx_inst (@typed_cumul cf gc Σ) Γ args args'
    (List.rev (subst_instance u1 md.(ind_params)))).
  { eapply cumul_ctx_inst_impl; [exact hargs|].
    intros t0 w0 A0 hc0. exact (hc0, cumul_typing wfΣ _ _ _ _ _ hc0). }
  destruct (cumul_ctx_inst_subslet hwP hargsT) as [hiR [ss [ss' [hcs [hcs' hsub2]]]]].
  assert (hpars : conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
    (subst_instance u1 (smash_context [] md.(ind_params)))).
  { rw annotated_smash_instance.
    exact (annotated_conv_subslet_smash hcs hcs'
      (conv_subslet_of_conv_subslet2_diag hsub2 eq_refl)). }
  (* the scrutinees, through their representatives *)
  pose proof (normal_derivation_comparison_sound wfΣ hNarrow _ hc) as Hn.
  cbn [normal_comparison_property] in Hn.
  destruct (Hn Γ Δ c d _ _ _ _ mc hb hc hdn eC)
    as (c' & d' & _ & cc & cd0 & cmid).
  assert (hdT : typing Σ Γ d (tInd p.(proj_ind) u1 args)).
  { eapply type_Cumul; [exact hdV|exact (cumul_typing wfΣ _ _ _ _ _ cI).1|].
    apply cumul_of_conv, cumul_Sym. exact cI. }
  pose proof (cc _ hcT) as c1.
  pose proof (cmid _ (cumul_typing wfΣ _ _ _ _ _ c1).2) as c2.
  pose proof (cd0 _ hdT) as c3.
  assert (cScrut : cumulSpec0 typing Σ Γ Conv c d (tInd p.(proj_ind) u1 args)).
  { eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)|exact c1|].
    eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)|exact c2|].
    now apply cumul_Sym. }
  pose proof (projection_scrutinee_right hd hiR hargs hcT hdT) as hdT'.
  pose proof (projection_type_conversion hd hcT hdT' hlen hlen' hiL hiR hargs
    hpars cScrut) as conv1.
  pose proof (declared_projection_instance_conv (wfΣ := wfΣ) hd cu cv hcmp hdT' hdV
    hlen' hiR hiV) as conv2.
  apply (recorded_link_conv lT lT'
    (S := subst_instance_sort u1 pd.(proj_sort))).
  eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)|exact conv1|exact conv2].
Qed.

(** ** Codomains instantiated at compared arguments *)

(** Two products whose component forms compare, instantiated at two arguments
    whose forms compare, give convertible codomain instances. *)
Lemma codomain_instances_conv {Γ Δ na' nb' sa sa' sb sb' A' B' C' D' nDom mDom
    nCod mCod a b Aa Cb sA sC narg marg nAa nCa narg' nA' marg' nC'} :
  normal_ctx_bridge Σ Γ Δ ->
  na'.(binder_relevance) = nb'.(binder_relevance) ->
  normal_sort_eqb Σ sa sa' = true -> normal_sort_eqb Σ sb sb' = true ->
  normal_form_eqb Σ nDom mDom = true -> normal_form_eqb Σ nCod mCod = true ->
  normal_form_eqb Σ narg marg = true ->
  deep_type Σ Γ A' nDom sa -> deep_type Σ (Γ ,, vass na' sa A') B' nCod sb ->
  deep_type Σ Δ C' mDom sa' -> deep_type Σ (Δ ,, vass nb' sa' C') D' mCod sb' ->
  deep_normal Σ Γ a narg Aa nAa sA -> deep_normal Σ Δ b marg Cb nCa sC ->
  deep_normal Σ Γ a narg' A' nA' sa -> deep_normal Σ Δ b marg' C' nC' sa' ->
  cumulSpec0 typing Σ Γ Conv (B'{0 := a}) (D'{0 := b}) (tSort sb).
Proof.
  intros hbr er eSA eSB eDom eCod eArg hA' hB' hC' hD' ha hb ha' hb'.
  assert (en : eq_binder_annot na' nb') by exact er.
  pose proof (fst (normal_derivation_comparison_sound wfΣ hNarrow _ hA')) as hDomain.
  pose proof (fst (normal_derivation_comparison_sound wfΣ hNarrow _ hB')) as hCodomain.
  pose proof (normal_derivation_comparison_sound wfΣ hNarrow _ ha) as hArgument.
  cbn [normal_comparison_property] in hArgument.
  pose proof (deep_type_has_type Σ _ _ _ _ hA') as hA'T.
  pose proof (typing_wf_local hA'T) as hwΓ.
  pose proof hbr as hm.
  pose proof (typing_wf_sort wfΣ hA'T) as wsa.
  pose proof (normal_ctx_bridge_typing wfΣ hbr (deep_type_has_type Σ _ _ _ _ hC')) as hC'Γ.
  pose proof (typing_retype_sort_eqb wfΣ wsa eSA hC'Γ) as hC'S.
  pose proof (hDomain Γ Δ A' C' mDom sa sa' hm hA' hC' eDom _ hA'T hC'S) as cAC'.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hD')) as hwR.
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR en cAC' eSA) as hmCod.
  pose proof (deep_type_has_type Σ _ _ _ _ hB') as hB'T.
  pose proof (typing_wf_sort wfΣ hB'T) as wsb.
  pose proof (normal_ctx_bridge_typing wfΣ hmCod
    (deep_type_has_type Σ _ _ _ _ hD')) as hD'Γ.
  pose proof (typing_retype_sort_eqb wfΣ wsb eSB hD'Γ) as hD'S.
  pose proof (hCodomain (Γ ,, vass na' sa A') (Δ ,, vass nb' sa' C')
    B' D' mCod sb sb' hmCod hB' hD' eCod _ hB'T hD'S) as cBD'.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ ha') as haT.
  pose proof (normal_ctx_bridge_typing wfΣ hbr (normal_derivation_typing Σ (wfΣ := wfΣ) _ hb')) as hbC'.
  assert (hbA' : typing Σ Γ b A').
  { eapply type_Cumul; [exact hbC'|exact hA'T|].
    apply cumul_of_conv, cumul_Sym. exact cAC'. }
  pose proof (hArgument Γ Δ a b Aa Cb marg nAa nCa sA sC A' hm ha hb eArg haT hbA')
    as cab.
  pose proof (substitution_cumulSpec0 (Γ' := [vass na' sa A']) (Δ := []) (s := [a])
    (subslet_ass_tip haT) hwL cBD') as hBs. cbn in hBs.
  pose proof (conv_subst0 hD'S haT hbA' cab) as hDs.
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact hBs|exact hDs].
Qed.

(** ** Spines and fixed points *)

(** Two spines whose forms compare, started at convertible types, end at
    convertible types: each step instantiates the codomains of the products it
    reaches at compared arguments. *)
Lemma recorded_spine_types {Γ Δ h T args n A} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_spine Σ Γ h T args n A ->
  forall h' T' args' m B, deep_spine Σ Δ h' T' args' m B ->
  normal_form_eqb Σ n m = true ->
  (∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S)) ->
  ∑ S, cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hb hl. revert hb. dependent induction hl; intros hb h2 T2 args2 m B hr eqf cT.
  - depelim hr; cbn [normal_form_eqb] in eqf; try discriminate. exact cT.
  - depelim hr; cbn [normal_form_eqb] in eqf; try discriminate.
    apply andb_true_iff in eqf as [qA qTail].
    cbn [normal_form_eqb] in qA.
    apply andb_true_iff in qA as [q0 qArg].
    apply andb_true_iff in q0 as [q0 qCod].
    apply andb_true_iff in q0 as [q0 qDom].
    apply andb_true_iff in q0 as [q0 qSB].
    apply andb_true_iff in q0 as [qRel qSA].
    apply eqb_eq in qRel. subst.
    match goal with
    | HL : certified_derivation Σ (nj_type _ (tProd ?na _ _ _ _) (nfProd _ _ _ _ _) _),
      HR : certified_derivation Σ (nj_type _ (tProd ?nb _ _ _ _) (nfProd _ _ _ _ _) _) |- _ =>
      tryif unify na nb then fail else
      destruct (deep_type_prod_inv HL) as [-> [-> [erL [_ [hA' hB']]]]];
      destruct (deep_type_prod_inv HR) as [-> [-> [erR [_ [hC' hD']]]]]
    end.
    match goal with
    | IH : forall Δ, normal_ctx_bridge _ _ Δ -> forall _ _ _ _ _, _ |- _ =>
      eapply (IH _ hb); [eassumption|eassumption|] end.
    eexists. eapply (codomain_instances_conv hb); cycle 1;
      [exact qSA|exact qSB|exact qDom|exact qCod|exact qArg|eassumption..|congruence].
Qed.

(** The recorded type of a neutral fixed point, linked to the certificate's
    type. *)
Lemma neutral_fix_recorded {Γ t idx nds nargs T s} :
  deep_neutral Σ Γ t (nfFix idx nds nargs) T s ->
  ∑ mfix decl args A,
    t = mkApps (tFix mfix idx) args ×
    nth_error mfix idx = Some decl ×
    wf_local Σ Γ ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A ×
    recorded_link Γ A T.
Proof.
  intro h. dependent induction h; try congruence.
  - injection H as -> -> ->.
    do 4 eexists. split; [reflexivity|].
    split; [eassumption|]. split; [eapply typing_wf_local; eassumption|].
    repeat (split; [eassumption|]). left. reflexivity.
  - match goal with IH : sigT _ |- _ => destruct IH
      as (mfix & decl & args & A0 & et & hn & hw & hmf & hsp & l) end.
    exists mfix, decl, args, A0.
    repeat (split; [eassumption|]).
    eapply recorded_link_red; eassumption.
Qed.

Lemma recorded_fix_types {Γ Δ t u idx idx' nds mds nargs margs T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfFix idx nds nargs) T s ->
  deep_neutral Σ Δ u (nfFix idx' mds margs) T' s' ->
  normal_form_eqb Σ (nfFix idx nds nargs) (nfFix idx' mds margs) = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb hl hr e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst idx'.
  destruct (neutral_fix_recorded hl) as (mfix & decl & args & A & _ & hn & hwΓ & hmf & hsp & l).
  destruct (neutral_fix_recorded hr) as (mfix' & decl' & args' & B & _ & hn' & _ & hmf' & hsp' & l').
  pose proof (normal_derivation_comparison_sound wfΣ hNarrow _ hmf) as hdefsS.
  pose proof (htypes := deep_mfix_types_comparison wfΣ Γ Δ _ _
    mfix mfix' nds mds hb hmf hmf' eDefs hdefsS).
  destruct (All2_nth_error_Some _ _ htypes hn) as [d' [hn2 [cD _]]].
  rw hn' in hn2. noconf hn2.
  destruct (recorded_spine_types hb hsp _ _ _ _ _ hsp' eArgs (_; cD)) as [S cAB].
  exact (recorded_link_conv l (recorded_link_bridge hb l') cAB).
Qed.

(** ** Cases *)

Ltac comparison_of_premise wfΣ hNarrow :=
  first
  [ match goal with H : certified_derivation _ _ |- _ =>
      exact (normal_derivation_comparison_sound wfΣ hNarrow _ H) end
  | match goal with H : certified_derivation _ _ |- _ =>
      exact (fst (normal_derivation_comparison_sound wfΣ hNarrow _ H)) end ].

(** The recorded result type of a neutral case, linked to the certificate's
    type, with the comparison of result types its form supports. *)
Lemma neutral_case_recorded {Γ t ind npar r pso ni nparams nctx nret nbs nc nts T s} :
  deep_neutral Σ Γ t (nfCase ind npar r pso ni nparams nctx nret nbs nc nts) T s ->
  ∑ ci p c brs md id,
    t = tCase ci p c brs × wf_local Σ Γ ×
    declared_inductive Σ ci.(ci_ind) md id ×
    recorded_link Γ (case_result_type ci md id p p.(pindices) c) T ×
    CaseNeutralTypesAt Σ (nfCase ind npar r pso ni nparams nctx nret nbs nc nts).
Proof.
  intro h. dependent induction h; try congruence.
  - injection H; intros; subst.
    do 6 eexists. split; [reflexivity|].
    split; [match goal with H : typing _ _ _ _ |- _ => exact (typing_wf_local H) end|].
    split; [eassumption|]. split; [left; reflexivity|].
    eapply deep_neutral_case_context_comparison_types;
      first [eassumption|comparison_of_premise wfΣ hNarrow].
  - injection H; intros; subst.
    do 6 eexists. split; [reflexivity|].
    split; [exact (typing_wf_local (ic_case_typing d))|].
    split; [exact (ic_declared d)|]. split; [left; reflexivity|].
    eapply deep_neutral_case_irrel_context_comparison_types;
      first [exact wfΣ|comparison_of_premise wfΣ hNarrow].
  - injection H; intros; subst.
    do 6 eexists. split; [reflexivity|].
    split; [match goal with H : typing _ _ _ _ |- _ => exact (typing_wf_local H) end|].
    split; [eassumption|]. split; [left; reflexivity|].
    eapply deep_neutral_case_empty_context_comparison_types;
      first [eassumption|comparison_of_premise wfΣ hNarrow].
  - match goal with IH : sigT _ |- _ => destruct IH
      as (ci & p & c & brs & md & id & et & hw & hd & l & cnt) end.
    exists ci, p, c, brs, md, id.
    repeat (split; [eassumption|]). split; [|exact cnt].
    eapply recorded_link_red; eassumption.
Qed.

Lemma recorded_case_types {Γ Δ t u ind npar r pso ni nparams nctx nret nbs nc nts m T T' s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfCase ind npar r pso ni nparams nctx nret nbs nc nts) T s ->
  deep_neutral Σ Δ u m T' s' ->
  normal_form_eqb Σ (nfCase ind npar r pso ni nparams nctx nret nbs nc nts) m = true ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  intros hb hl hr e.
  destruct (neutral_case_recorded hl) as (ci & p & c & brs & md & id & -> & hwΓ & hd & l & cnt).
  destruct (cnt Γ Δ _ u _ _ _ _ m hb hl hr e) as
    [_ (ci1 & p1 & c1 & brs1 & p2 & c2 & brs2 & md2 & id2 & S & e1 & e2 & hd2 & cv)].
  injection e1 as <- <- <- <-. subst u.
  destruct (nfCase_eqb_shape e) as (i' & np' & r' & so' & u' & a' & ctx' & pr' & bs' & c' & ts' & ->).
  destruct (neutral_case_recorded hr) as (ci3 & p3 & c3 & brs3 & md3 & id3 & e3 & _ & hd3 & l' & _).
  injection e3 as <- <- <- <-.
  pose proof hd as hdg. pose proof hd2 as hd2g. pose proof hd3 as hd3g.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hd2g; tea.
  unshelve eapply declared_inductive_to_gen in hd3g; tea.
  destruct (declared_inductive_inj hdg hd2g) as [<- <-].
  destruct (declared_inductive_inj hdg hd3g) as [<- <-].
  exact (recorded_link_conv l (recorded_link_bridge hb l') cv).
Qed.

(** ** Neutral certificates with equal forms record convertible types *)

Theorem neutral_recorded_types :
  forall n Γ Δ t u m T T' s s',
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n T s -> deep_neutral Σ Δ u m T' s' ->
    normal_form_eqb Σ n m = true ->
    ∑ S, cumulSpec0 typing Σ Γ Conv T T' (tSort S).
Proof.
  induction n; intros Γ Δ t u m T T' s0 s0' hb hl hr e.
  all: try solve [exfalso; pose proof (normal_derivation_neutral_nf Σ _ hl) as hn;
    cbn in hn; discriminate hn].
  all: destruct m; try solve [cbn in e; discriminate e].
  all: first
    [ exact (recorded_rel_types hb hl hr e)
    | exact (recorded_const_types hb hl hr e)
    | exact (recorded_app_types hb hl hr e)
    | exact (recorded_case_types hb hl hr e)
    | exact (recorded_fix_types hb hl hr e)
    | eapply (recorded_proj_types hb); [|exact hl|exact hr|exact e];
      intros c d A B sc sd hc hd ec;
      match goal with IH : forall Γ Δ t u m T T' s s', _ |- _ =>
        exact (IH _ _ _ _ _ _ _ _ _ hb hc hd ec) end ].
Qed.

End NeutralRecordedType.
