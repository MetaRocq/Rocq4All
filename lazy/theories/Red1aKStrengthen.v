(* Distributed under the terms of the MIT license. *)
(** * Red1aKStrengthen.v — strengthening of typed conversion at a sort (plan §2.12, K2)

    [cumulSpec0_strengthen_sort]: a conversion at a sort between two terms
    typed in [Γ ,,, Γ'] that holds between their lifts in
    [Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ'] holds in [Γ ,,, Γ'].  A corollary of
    the kernel certificate's own normalisation metatheory (the assumptions
    [DeepNormalizationIn], [DeclarativeComparisonInjectivity] the Sound
    layer already consumes): both sides have certificates
    ([deep_type_normalization_in]); the certificates move along the
    weakening ([certified_derivation_rename], [nren_weaken], [nren_app]) with
    their forms renamed; the comparison of forms decides conversion in both
    contexts ([certified_normal_comparison_iff_from_injectivity]) and is
    invariant under the injective renaming ([rename_nf_eqb]).

    Plan §2.13, K2': [red1a_k_unrename], a [red1a_k] step of a renamed typed
    term is the renaming of a step, for any [ren_b] renaming whose singleton
    guard moves back ([guard_unren]).  Two such renamings: the weakening
    ([guard_unren_weaken], by [cumulSpec0_strengthen_sort]) and the retyping
    along a context conversion ([guard_unren_retype]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICSigmaCalculus PCUICGlobalEnv PCUICWfUniverses PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICWeakeningConv PCUICNormalForms PCUICNormalRenaming
  PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence PCUICNormalInjectivity.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Strengthen.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** The middle weakening is a certificate renaming. *)
Lemma nren_lift {Γ Δ Γ'} : wf_local Σ (Γ ,,, Γ') -> wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') ->
  nren (Σ := Σ) (Γ ,,, Γ') (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift_renaming #|Δ| #|Γ'|).
Proof.
  intros w w'.
  apply All_local_env_app_inv in w' as [wΔ _].
  pose proof (nren_app (Σ := Σ) Γ' (nren_weaken (Σ := Σ) wΔ) w) as h.
  rewrite rename_context_lift_context in h.
  eapply nren_ext; [|exact h]. intros i. rewrite shiftn_lift_renaming. f_equal. lia.
Qed.

Lemma cumulSpec0_strengthen_sort {Γ Δ Γ' l r s} :
  typing Σ (Γ ,,, Γ') l (tSort s) -> typing Σ (Γ ,,, Γ') r (tSort s) ->
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') ->
  cumulSpec0 typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') Conv (lift #|Δ| #|Γ'| l) (lift #|Δ| #|Γ'| r) (tSort s) ->
  cumulSpec0 typing Σ (Γ ,,, Γ') Conv l r (tSort s).
Proof.
  intros hl hr wbig hc.
  pose proof (type_Sort Σ _ s (typing_wf_local hl) (typing_wf_sort wfΣ hl)) as hs.
  destruct (deep_type_normalization_in (Σ := Σ) hl hs) as [nA [nl cl]].
  destruct (deep_type_normalization_in (Σ := Σ) hr hs) as [mA [nr cr]].
  pose proof (nren_lift (Δ := Δ) (typing_wf_local hl) wbig) as hn.
  pose proof (certified_derivation_rename cl _ _ hn) as cl'.
  pose proof (certified_derivation_rename cr _ _ hn) as cr'.
  cbn [nj_rename_goal nj_rename rename] in cl', cr'.
  rewrite <- !lift_rename in cl', cr'.
  apply (certified_normal_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison cl cr).
  apply (certified_normal_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison cl' cr') in hc.
  rewrite rename_nf_eqb in hc; [exact hc|].
  intros i j. unfold lift_renaming. destruct (Nat.leb_spec #|Γ'| i), (Nat.leb_spec #|Γ'| j); lia.
Qed.

End Strengthen.

(** * The singleton guard backwards along a renaming (plan §2.13, K2')

    [guard_unren Γ Δ f]: whenever a typed match of [Γ] (under any
    extension [Ξ]) is renamed into [Δ] and the image's singleton guard
    holds, so does the preimage's.  The extension is part of the
    definition (the congruences of [red1a_k] go under binders, and the
    guard of a match below a binder is read in the extended contexts);
    the image's case data is any record for the renamed node (the record
    of [Red1aK] is the computational one, [PCUICDeepNormal], whose fields
    are determined by the node up to proof-relevant evidence). *)

From MetaRocq.PCUIC Require Import PCUICCases PCUICOnOne PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICComputationalNormalSound
  PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginTyped Red1aRename Red1aStrengthen Red1aK.
Import PCUICDeepNormal.

Section GuardUnren.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ).

Definition guard_unren (Γ Δ : context) (f : nat -> nat) : Type :=
  forall Ξ ci p c brs p' c' brs' (d : irrelevant_case_data Σ (Γ ,,, Ξ) ci p c brs)
    (d' : irrelevant_case_data Σ (Δ ,,, rename_context f Ξ) ci p' c' brs') T,
  typing Σ (Γ ,,, Ξ) (tCase ci p c brs) T ->
  tCase ci p' c' brs' = rename (shiftn #|Ξ| f) (tCase ci p c brs) ->
  rk_guard Σ d' -> rk_guard Σ d.

Lemma rename_context_app f Ξ Ξ2 :
  rename_context f (Ξ ,,, Ξ2) = rename_context f Ξ ,,, rename_context (shiftn #|Ξ| f) Ξ2.
Proof.
  induction Ξ2 as [|d Ξ2 ih]; [reflexivity|].
  change (Ξ ,,, (d :: Ξ2)) with (d :: (Ξ ,,, Ξ2)).
  rewrite !rename_context_snoc0, ih. unfold snoc, app_context. cbn [List.app]. f_equal.
  unfold rename_decl. apply map_decl_ext. intros t. apply rename_ext. intros i.
  rewrite shiftn_add, length_app. reflexivity.
Qed.

Lemma guard_unren_ext {Γ Δ f g} : guard_unren Γ Δ f -> (forall i, f i = g i) -> guard_unren Γ Δ g.
Proof.
  intros h e Ξ ci p c brs p' c' brs' d d' T ht E hg.
  revert d' hg. rewrite <- (rename_context_ext f g e Ξ Ξ eq_refl). intros d' hg.
  eapply (h Ξ ci p c brs p' c' brs' d d' T ht); [|exact hg].
  rewrite E. apply rename_ext. intros i. symmetry. apply shiftn_ext. exact e.
Qed.

Lemma guard_unren_app {Γ Δ f} Ξ : guard_unren Γ Δ f ->
  guard_unren (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof.
  intros h Ξ2 ci p c brs p' c' brs' d d' T ht E hg.
  revert d ht. rewrite <- app_context_assoc. intros d ht.
  revert d' hg. rewrite <- app_context_assoc, <- rename_context_app. intros d' hg.
  eapply (h (Ξ ,,, Ξ2) ci p c brs p' c' brs' d d' T ht); [|exact hg].
  rewrite E. apply rename_ext. intros i. rewrite shiftn_add, app_context_length. f_equal.
Qed.

Lemma guard_unren_ctx {Γ Δ f} Ξ Ξ' g : guard_unren Γ Δ f -> Ξ' = rename_context f Ξ ->
  (forall i, shiftn #|Ξ| f i = g i) -> guard_unren (Γ ,,, Ξ) (Δ ,,, Ξ') g.
Proof. intros h -> e. exact (guard_unren_ext (guard_unren_app Ξ h) e). Qed.

Lemma guard_unren_snoc {Γ Δ f} d : guard_unren Γ Δ f ->
  guard_unren (Γ ,, d) (Δ ,, map_decl (rename f) d) (shiftn 1 f).
Proof.
  intros h. apply (guard_unren_ctx [d] [map_decl (rename f) d] _ h); [|reflexivity].
  symmetry. rewrite (rename_context_snoc0 f [] d). cbn. unfold rename_decl, snoc. f_equal. apply map_decl_ext.
  intros t. apply rename_ext. intros i. exact (shiftn0 f i).
Qed.

(** Two case records for a typed match and its renaming: same declarations,
    and (field-less) the guard's two sides of the image are the renamed
    sides of the preimage, in the bare contexts. *)
Lemma icd_unren_parts {Γ Δ g ci p c brs p' c' brs'} (d : irrelevant_case_data Σ Γ ci p c brs)
  (d' : irrelevant_case_data Σ Δ ci p' c' brs') T :
  typing Σ Γ (tCase ci p c brs) T ->
  tCase ci p' c' brs' = rename g (tCase ci p c brs) ->
  d'.(ic_cdecl).(cstr_args) = [] ->
  (d.(ic_cdecl).(cstr_args) = []) × (ic_context d = Γ) × (ic_context d' = Δ) ×
  (ic_left d' = rename g (ic_left d)) × (ic_right d' = rename g (ic_right d)) × (p'.(psort) = p.(psort)).
Proof.
  intros ht E hnil.
  destruct (declared_inductive_unique wfΣ (ic_declared d) (ic_declared d')) as [emd eid].
  assert (ecd : ic_cdecl d = ic_cdecl d').
  { pose proof (ic_one_constructor d) as h0. pose proof (ic_one_constructor d') as h1.
    rewrite <- eid, h0 in h1. injection h1 as h1. exact h1. }
  assert (hnil0 : d.(ic_cdecl).(cstr_args) = []) by (rewrite ecd; exact hnil).
  pose proof (ic_fields_nil _ d hnil0) as hf0. pose proof (ic_fields_nil _ d' hnil) as hf'.
  pose proof (ic_bcontext_nil _ d hnil0) as hbn0.
  refine (hnil0, (ic_context_nil _ d hnil0, (ic_context_nil _ d' hnil, _))).
  cbn in E. injection E as -> -> ->.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  unfold ic_left, ic_right in *.
  destruct d as [md0 id0 cd0 br0 hd0 hr0 he0 hoc0 hob0 hcon0 hbc0].
  destruct d' as [md1 id1 cd1 br1 hd1 hr1 he1 hoc1 hob1 hcon1 hbc1].
  cbn [ic_mdecl ic_idecl ic_cdecl ic_branch] in *. subst md1 id1 cd1.
  destruct (declared_inductive_unique wfΣ hd hd0) as [<- <-].
  subst brs. cbn in hob1. injection hob1 as <-.
  assert (hcd : nth_error (ind_ctors id) 0 = Some cd0) by (rewrite hoc0; reflexivity).
  assert (hdc : declared_constructor Σ (ci.(ci_ind), 0) md id cd0) by (split; assumption).
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct hb as [wfb _].
  pose proof (wf_branches_nth wfb hcd (eq_refl : nth_error [br0] 0 = Some br0)) as wfbr.
  split; [|split; [|reflexivity]].
  - symmetry. etransitivity; [|exact (rename_case_comparison_left (wfΣ := wfΣ) g ci md id p br0 cd0 (pindices p) c hdc wfp wfbr)].
    apply rename_ext. intros i. rewrite hf0. exact (eq_sym (shiftn0 g i)).
  - etransitivity; [exact (f_equal snd (rename_case_branch_result (wfΣ := wfΣ) g ci md id p br0 cd0 hdc wfp wfbr))|].
    cbn. apply rename_ext. intros i. rewrite hbn0. exact (shiftn0 g i).
Qed.

End GuardUnren.

Section GuardImages.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** The two sides of a typed singleton's guard are typed at the predicate's
    sort in the guard's context. *)
Lemma icd_sides_typing {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ (ic_context d) (ic_left d) (tSort p.(psort)) × typing Σ (ic_context d) (ic_right d) (tSort p.(psort)).
Proof.
  intros ht.
  pose proof (ComputationalCertification.certification_case_data_typing_from_source wfΣ d ht) as h.
  exact (h.2.2.2.2.1, h.2.2.2.2.2).
Qed.

(** Weakening image: the guard is strengthened by [cumulSpec0_strengthen_sort]. *)
Lemma guard_unren_weaken Γ Γ' Δ : wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') ->
  guard_unren (Σ := Σ) (Γ ,,, Γ') (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') (lift_renaming #|Δ| #|Γ'|).
Proof.
  intros w Ξ ci p c brs p' c' brs' d d' T ht E [hn hg].
  destruct (icd_unren_parts wfΣ d d' T ht E hn) as (hn0 & ec & ec' & el & er & es).
  split; [exact hn0|].
  destruct (icd_sides_typing d ht) as [hl hr].
  rewrite ec' in hg. rewrite el, er, es in hg. rewrite ec in hl, hr |- *.
  rewrite rename_context_lift_context in hg.
  set (l := ic_left d) in *. set (r := ic_right d) in *. clearbody l r.
  rewrite <- (app_context_assoc Γ Γ' Ξ) in hl, hr |- *.
  apply All_local_env_app_inv in w as [wΔ _].
  apply (cumulSpec0_strengthen_sort wfΣ hNorm hInj hComparison (Δ := Δ) hl hr).
  - exact (weakening_wf_local (wfΣ := wfΣ) (typing_wf_local hl) wΔ).
  - rewrite lift_context_app, Nat.add_0_r, app_context_assoc, !lift_rename.
    rewrite !(rename_ext (shiftn #|Ξ| (lift_renaming #|Δ| #|Γ'|)) (lift_renaming #|Δ| (#|Ξ| + #|Γ'|))
      (shiftn_lift_renaming #|Δ| #|Ξ| #|Γ'|)) in hg.
    assert (el2 : (#|Ξ| + #|Γ'|)%nat = #|Γ' ,,, Ξ|) by (rewrite app_context_length; lia). rewrite el2 in hg. exact hg.
Qed.

(** Retype image: the guard moves back along the context conversion. *)
Lemma rename_shiftn_id n t : rename (shiftn n (fun i => i)) t = t.
Proof.
  rewrite (rename_ext _ (fun i => i)); [|intros i; exact (shiftn_id n i)].
  exact (rename_ren_id t).
Qed.

Lemma rename_context_id_fun Ξ : rename_context (fun i => i) Ξ = Ξ.
Proof.
  induction Ξ as [|d Ξ ih]; [reflexivity|].
  rewrite rename_context_snoc0, ih. unfold rename_decl, snoc. f_equal.
  destruct d as [na [b|] ty s]; unfold map_decl; cbn; rewrite !rename_shiftn_id; reflexivity.
Qed.

Lemma guard_unren_retype Γ Γ' : cumul_ctx_pb Conv Σ Γ' Γ -> wf_local Σ Γ' ->
  guard_unren (Σ := Σ) Γ Γ' (fun i => i).
Proof.
  intros h w Ξ ci p c brs p' c' brs' d d' T ht E [hn hg].
  revert d' hn hg. rewrite rename_context_id_fun. intros d' hn hg.
  destruct (icd_unren_parts wfΣ d d' T ht E hn) as (hn0 & ec & ec' & el & er & es).
  split; [exact hn0|].
  rewrite ec', el, er, es, !rename_shiftn_id in hg. rewrite ec.
  pose proof (typing_wf_local ht) as wΓΞ.
  pose proof (fst (All_local_env_app_inv wΓΞ)) as wΓ.
  destruct (context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx h) w wΓΞ) as [wΓ'Ξ _].
  pose proof (conv_ctx_sym (wfΣ := wfΣ) w wΓ h) as hs.
  destruct (context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx hs) wΓ wΓ'Ξ) as [_ hc].
  exact (context_cumulativity_cumulSpec0 (wfΣ := wfΣ) hc wΓΞ hg).
Qed.

End GuardImages.

(** * [red1a_k] backwards along a renaming

    [red1a_k_unrename]: generic over a [ren_b] renaming whose guard moves
    back ([guard_unren]).  [rk_red1a] and the four block congruences (whose
    steps are [red1a] steps) are [Red1aStrengthen.red1a_unrename]; [rk_sing]
    unrenames the case record ([icd_unren]) and transports the guard
    ([guard_unren]); the quotient rules invert the renamed spine
    ([uk_quot_lift], [uk_quot_ind]; no guard); the remaining congruences are
    [Red1aStrengthen]'s [u_*], with the guard carried under binders
    ([guard_unren_snoc], [guard_unren_app]). *)
Section Unrename.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ).

Definition Punr_k (Δ : context) (tx u : term) : Type :=
  forall Γ T f t, typing Σ Γ t T -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f -> tx = rename f t ->
  ∑ u0, (u = rename f u0) × red1a_k Σ Γ t u0.

Abbreviation RPk := (fun Γ x y => red1a_k Σ Γ x y × Punr_k Γ x y).

Lemma uk_red1a Δ t u : EngineSpec.red1a Σ Δ t u -> Punr_k Δ t u.
Proof.
  intros r Γ T f t0 ht hf hg E.
  destruct (red1a_unrename wfΣ r Γ T f t0 ht hf E) as [u0 [-> r0]].
  exists u0. split; [reflexivity|apply rk_red1a; exact r0].
Qed.

(** The case record of a renamed typed match is the renaming of one of the
    match: same declarations, the branch unrenamed. *)
Lemma icd_unren {Γ Δ f ci p c brs T}
  (d : irrelevant_case_data Σ Δ ci (rename_predicate f p) (rename f c) (map (rename_branch f) brs)) :
  typing Σ Γ (tCase ci p c brs) T ->
  ∑ d0 : irrelevant_case_data Σ Γ ci p c brs,
    (ic_cdecl d = ic_cdecl d0) × (ic_branch d = rename_branch f (ic_branch d0)).
Proof.
  intros ht.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct d as [md1 id1 cd1 br1 hd1 hr1 he1 hoc1 hob1 hcon1 hbc1].
  destruct (declared_inductive_unique wfΣ hd hd1) as [<- <-].
  destruct brs as [|br0 [|br2 brs]]; cbn in hob1; try discriminate hob1.
  injection hob1 as <-.
  cbn [ic_cdecl ic_branch]. destruct hcon1 as [n1 _ i1 x1 e1 r1 f1 y1 _].
  unshelve eexists {| ic_mdecl := md; ic_idecl := id; ic_cdecl := cd1; ic_branch := br0;
    ic_declared := hd; ic_relevance := hr1; ic_elimination := he1; ic_one_constructor := hoc1;
    ic_one_branch := eq_refl;
    ic_constraints := {| ncc_npars := n1; ncc_predicate := wfp; ncc_instance := i1; ncc_context := x1;
      ncc_elimination := e1; ncc_relevance := r1; ncc_not_cofinite := f1; ncc_no_eta := y1;
      ncc_sort := eq_refl |} |}.
  - exact hbc1.
  - cbn. split; reflexivity.
Qed.

Lemma uk_sing Δ ci p c brs (d : irrelevant_case_data Σ Δ ci p c brs) :
  rk_guard Σ d -> Punr_k Δ (tCase ci p c brs) (ic_reduct d).
Proof.
  intros hk Γ T f t0 ht hf hg E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase ?ci1 (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename ci1 into ci0; rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (icd_unren d ht) as [d0 [ecd ebr]].
  pose proof (fst hk) as hnil.
  assert (hnil0 : d0.(ic_cdecl).(cstr_args) = []) by (rewrite <- ecd; exact hnil).
  assert (E : tCase ci (rename_predicate f p0) (rename f c0) (map (rename_branch f) brs0)
    = rename (shiftn #|@nil context_decl| f) (tCase ci p0 c0 brs0)).
  { rewrite (rename_ext (shiftn 0 f) f); [reflexivity|exact (shiftn0 f)]. }
  pose proof (hg [] ci p0 c0 brs0 _ _ _ d0 d T ht E hk) as hk0.
  exists (ic_reduct d0). split.
  - rewrite (ic_reduct_nil _ d hnil), (ic_reduct_nil _ d0 hnil0). etransitivity; [exact (f_equal bbody ebr)|]. cbn.
    apply rename_ext. intros i. rewrite (ic_bcontext_nil _ d0 hnil0). exact (shiftn0 f i).
  - apply rk_sing. exact hk0.
Qed.

(** The quotient rules (plan §2.14 U7): the renamed spine inverts to a spine
    of the same constants ([rename_mkApps_inv]), the sorts are untouched by
    the renaming, and the reduct's node is read off the closed declared type
    ([quot_function_domain_rename], upstream). *)
Lemma quot_function_domain_none ty u n1 n2 n3 m1 m2 m3 :
  quot_function_domain ty u n1 n2 n3 = None -> quot_function_domain ty u m1 m2 m3 = None.
Proof.
  unfold quot_function_domain.
  destruct (ty@[u]) as [| | | | ? ? ? ? B1| | | | | | | | | | |]; try reflexivity.
  destruct B1 as [| | | | ? ? ? ? B2| | | | | | | | | | |]; try reflexivity.
  destruct B2 as [| | | | ? ? ? ? B3| | | | | | | | | | |]; try reflexivity.
  destruct B3 as [| | | | ? ? ? ? B4| | | | | | | | | | |]; try reflexivity.
  discriminate.
Qed.

Lemma quot_function_domain_unren {c decl} f u n1 n2 n3 D :
  declared_constant Σ c decl ->
  quot_function_domain decl.(cst_type) u (map_annot_shift rename shiftn f n1)
    (map_annot_shift rename shiftn f n2) (map_annot_shift rename shiftn f n3) = Some D ->
  ∑ D0, (quot_function_domain decl.(cst_type) u n1 n2 n3 = Some D0) × (D = rename f D0).
Proof.
  intros hd h. destruct (quot_function_domain decl.(cst_type) u n1 n2 n3) as [D0|] eqn:e.
  - exists D0. split; [reflexivity|].
    rewrite (quot_function_domain_rename f (declared_constant_closed_type (wfΣ := wfΣ) hd) e) in h.
    injection h as <-. reflexivity.
  - rewrite (quot_function_domain_none _ _ _ _ _ _ _ _ e) in h. discriminate.
Qed.

(** A renamed spine of [k] nodes with a constant head. *)
Lemma rename_const_spine_inv f t c u (nodes : list app_annot) :
  mkApps (tConst c u) nodes = rename f t ->
  ∑ nodes0, (t = mkApps (tConst c u) nodes0) × (nodes = map (map_annot_shift rename shiftn f) nodes0).
Proof.
  intros E. symmetry in E. destruct (rename_mkApps_inv f _ _ _ E) as (h0 & args0 & -> & Eh & <-).
  destruct h0; cbn in Eh; try discriminate Eh. injection Eh as <- <-.
  exists args0. split; reflexivity.
Qed.

Lemma uk_quot_lift Δ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n6.(aa_sdom) Relevant -> Sort.is_propositional mk3.(aa_scod) = false ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Punr_k Δ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros hd hk dmk hmk hspine hrel hm3 hdom Γ T f t0 ht hf hg E.
  destruct (rename_const_spine_inv f t0 lift u _ E) as (nodes0 & -> & En).
  destruct nodes0 as [|n1' [|n2' [|n3' [|n4' [|n5' [|n6' [|]]]]]]]; cbn in En; try discriminate En.
  injection En as -> -> -> -> -> ->.
  cbn [map_annot_shift aa_arg aa_sdom] in hspine, hrel.
  destruct (rename_const_spine_inv f _ mk u' _ (eq_sym hspine)) as (mks0 & hspine0 & Em).
  destruct mks0 as [|mk1' [|mk2' [|mk3' [|]]]]; cbn in Em; try discriminate Em.
  injection Em as -> -> ->. cbn [map_annot_shift aa_scod aa_arg] in hm3 |- *.
  destruct (quot_function_domain_unren f u n1' n2' n3' _ hd hdom) as (D0 & hdom0 & ED).
  destruct D0; cbn in ED; try discriminate ED. injection ED as -> -> -> -> ->.
  eexists (tApp _ _ _ D0_1 D0_2 n4'.(aa_arg) mk3'.(aa_arg)). split; [reflexivity|].
  exact (rk_quot_lift Σ Γ lift u decl mk u' decl' n1' n2' n3' n4' n5' n6' mk1' mk2' mk3' _ _ _ D0_1 D0_2
    hd hk dmk hmk hspine0 hrel hm3 hdom0).
Qed.

Lemma uk_quot_ind Δ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  isSortRel n5.(aa_sdom) Relevant ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Punr_k Δ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros hd hk dmk hmk hspine hrel hdom Γ T f t0 ht hf hg E.
  destruct (rename_const_spine_inv f t0 ind u _ E) as (nodes0 & -> & En).
  destruct nodes0 as [|n1' [|n2' [|n3' [|n4' [|n5' [|]]]]]]; cbn in En; try discriminate En.
  injection En as -> -> -> -> ->.
  cbn [map_annot_shift aa_arg aa_sdom] in hspine, hrel.
  destruct (rename_const_spine_inv f _ mk u' _ (eq_sym hspine)) as (mks0 & hspine0 & Em).
  destruct mks0 as [|mk1' [|mk2' [|mk3' [|]]]]; cbn in Em; try discriminate Em.
  injection Em as -> -> ->. cbn [map_annot_shift aa_arg].
  destruct (quot_function_domain_unren f u n1' n2' n3' _ hd hdom) as (D0 & hdom0 & ED).
  destruct D0; cbn in ED; try discriminate ED. injection ED as -> -> -> -> ->.
  eexists (tApp _ _ _ D0_1 D0_2 n4'.(aa_arg) mk3'.(aa_arg)). split; [reflexivity|].
  exact (rk_quot_ind Σ Γ ind u decl mk u' decl' n1' n2' n3' n4' n5' mk1' mk2' mk3' _ _ _ D0_1 D0_2
    hd hk dmk hmk hspine0 hrel hdom0).
Qed.

(** Peel one constructor off an equation [c = rename f t] (as [Red1aStrengthen]). *)
Ltac inv_ren1 :=
  match goal with
  | H : ?c = rename ?f ?t |- _ =>
      is_var t; tryif is_var c then fail else
      (destruct t; cbn in H; try discriminate H; inversion H; subst; clear H)
  end.
Ltac inv_ren := repeat inv_ren1.

Ltac fink r rule := eexists; split; [|eapply rule; exact r]; cbn; reflexivity.

Lemma uk_prod_l Δ na sA sB A A' B :
  Punr_k Δ A A' -> Punr_k Δ (tProd na sA sB A B) (tProd na sA sB A' B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (annotated_prod_decl ht)) hf hg eq_refl) as [? [-> r]].
  fink r rk_prod_l.
Qed.

Lemma uk_prod_r Δ na sA sB A B B' :
  Punr_k (Δ ,, vass na sA A) B B' -> Punr_k Δ (tProd na sA sB A B) (tProd na sA sB A B').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (inversion_Prod_codom ht)|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]
    |exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rk_prod_r.
Qed.

Lemma uk_lam_l Δ na sA sB A A' B t :
  Punr_k Δ A A' -> Punr_k Δ (tLambda na sA sB A B t) (tLambda na sA sB A' B t).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (ComputationalSoundness.annotated_lambda_parts ht))) hf hg eq_refl) as [? [-> r]].
  fink r rk_lam_l.
Qed.

Lemma uk_lam_r Δ na sA sB A B t t' :
  Punr_k (Δ ,, vass na sA A) t t' -> Punr_k Δ (tLambda na sA sB A B t) (tLambda na sA sB A B t').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (snd (ComputationalSoundness.annotated_lambda_parts ht)))
    |apply (ren_b_snoc (f := f)); [exact hf|reflexivity]|exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rk_lam_r.
Qed.

Lemma uk_let_d Δ na sA a a' A t B :
  Punr_k Δ a a' -> Punr_k Δ (tLetIn na sA a A t B) (tLetIn na sA a' A t B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TermTyp (fst (annotated_let_body ht))) hf hg eq_refl) as [? [-> r]].
  fink r rk_let_d.
Qed.

Lemma uk_let_ty Δ na sA a A A' t B :
  Punr_k Δ A A' -> Punr_k Δ (tLetIn na sA a A t B) (tLetIn na sA a A' t B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (unlift_TypUniv (fst (annotated_let_body ht))) hf hg eq_refl) as [? [-> r]].
  fink r rk_let_ty.
Qed.

Lemma uk_let_b Δ na sA a A t t' B :
  Punr_k (Δ ,, vdef na sA a A) t t' -> Punr_k Δ (tLetIn na sA a A t B) (tLetIn na sA a A t' B).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  edestruct ih as [? [-> r]]; [exact (snd (annotated_let_body ht))|apply (ren_b_snoc (f := f)); [exact hf|reflexivity]
    |exact (guard_unren_snoc _ hg)|reflexivity|].
  fink r rk_let_b.
Qed.

Lemma uk_app_l Δ na sA sB A B f0 f0' a :
  Punr_k Δ f0 f0' -> Punr_k Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0' a).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_head ht) hf hg eq_refl) as [? [-> r]].
  fink r rk_app_l.
Qed.

Lemma uk_app_r Δ na sA sB A B f0 a a' :
  Punr_k Δ a a' -> Punr_k Δ (tApp na sA sB A B f0 a) (tApp na sA sB A B f0 a').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ih _ _ _ _ (annotated_app_argument ht) hf hg eq_refl) as [? [-> r]].
  fink r rk_app_r.
Qed.

Lemma uk_proj_c Δ p u pars s c c' :
  Punr_k Δ c c' -> Punr_k Δ (tProj p u pars s c) (tProj p u pars s c').
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (ih _ _ _ _ hc hf hg eq_refl) as [? [-> r]].
  fink r rk_proj_c.
Qed.

Lemma uk_case_scr Δ ci p c c' brs :
  Punr_k Δ c c' -> Punr_k Δ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  intros ih Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (ih _ _ _ _ hc hf hg eq_refl) as [? [-> r]].
  fink r rk_case_scr.
Qed.

Lemma OnOne2_unren_k {Γ Δ f l0 l'} : All (fun x => ∑ T, typing Σ Γ x T) l0 ->
  OnOne2 (RPk Δ) (map (rename f) l0) l' -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  ∑ l0', (l' = map (rename f) l0') × OnOne2 (red1a_k Σ Γ) l0 l0'.
Proof.
  intros ha o hf hg. remember (map (rename f) l0) as l eqn:E.
  induction o as [x x' tl [_ ih]|x tl tl' o IH] in l0, ha, E |- *.
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha as [|? ? [T hx] _]; subst.
    destruct (ih _ _ _ _ hx hf hg eq_refl) as [u0 [-> r]].
    exists (u0 :: l0). split; [reflexivity|constructor; exact r].
  - destruct l0 as [|x0 l0]; cbn in E; [discriminate|]. injection E as -> ->.
    inversion ha; subst. destruct (IH l0 X0 eq_refl) as [l0' [-> o']].
    exists (x0 :: l0'). split; [reflexivity|constructor; exact o'].
Qed.

Lemma uk_ind_arg Δ ind u args args' :
  OnOne2 (RPk Δ) args args' -> Punr_k Δ (tInd ind u args) (tInd ind u args').
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tInd ht) as [md [id [_ [_ [_ hi]]]]].
  destruct (OnOne2_unren_k (ctx_inst_typed hi) o hf hg) as [l0' [-> o']].
  fink o' rk_ind_arg.
Qed.

Lemma uk_construct_arg Δ ind k u args args' :
  OnOne2 (RPk Δ) args args' -> Punr_k Δ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (inversion_tConstruct ht) as [md [id [cd [_ [_ [_ hi]]]]]].
  destruct (OnOne2_unren_k (ctx_inst_typed hi) o hf hg) as [l0' [-> o']].
  fink o' rk_construct_arg.
Qed.

Lemma uk_case_par Δ ci p params' c brs :
  OnOne2 (RPk Δ) p.(pparams) params' ->
  Punr_k Δ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (template_case_parameters wfΣ hd hs) as pw.
  destruct (OnOne2_unren_k (ctx_inst_typed pw) o hf hg) as [l0' [-> o']].
  fink o' rk_case_par.
Qed.

Lemma uk_case_ind Δ ci p indices' c brs :
  OnOne2 (RPk Δ) p.(pindices) indices' ->
  Punr_k Δ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o Γ T f t0 ht hf hg E. inv_ren.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct hs as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
  pose proof (snd (All_app (ctx_inst_typed ind_inst))) as hi.
  destruct (OnOne2_unren_k hi o hf hg) as [l0' [-> o']].
  fink o' rk_case_ind.
Qed.

Lemma uk_case_ret Δ ci mdecl idecl p ret' c brs :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Punr_k (Δ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
  Punr_k Δ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs).
Proof.
  intros hd0 ih Γ T f t0 ht hf hg E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (ren_b_ctx (case_predicate_context ci.(ci_ind) mdecl idecl p0) hf) as hf'.
  pose proof (guard_unren_app (case_predicate_context ci.(ci_ind) mdecl idecl p0) hg) as hg'.
  rewrite (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) (f := f) hd0 wfp) in hf', hg'.
  rewrite (case_predicate_context_length (ci := ci) wfp) in hf', hg'.
  destruct (ih _ _ _ _ hp hf' hg' eq_refl) as [ret0 [-> r]].
  exists (tCase ci (set_preturn p0 ret0) c0 brs0). split; [reflexivity|].
  exact (rk_case_ret Σ Γ ci mdecl idecl p0 ret0 c0 brs0 hd0 r).
Qed.

Lemma uk_case_br Δ ci mdecl idecl p c brs i br cdecl b' :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  nth_error brs i = Some br ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  Punr_k (Δ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody) b' ->
  Punr_k Δ (tCase ci p c brs)
    (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs)).
Proof.
  intros hd0 hbr hcd ih Γ T f t0 ht hf hg E.
  destruct t0; cbn in E; try discriminate E.
  match type of E with _ = tCase _ (map_predicate_shift _ _ _ _ ?p1) (rename _ ?c1) (map _ ?brs1) =>
    rename p1 into p0; rename c1 into c0; rename brs1 into brs0 end.
  injection E as <- -> -> ->.
  destruct (nth_error_map_inv _ _ _ _ hbr) as (br0 & hbr0 & ->).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (declared_inductive_unique wfΣ hd hd0) as [-> ->].
  destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _].
  destruct hb as [wfb hbt].
  destruct (All2i_nth_error hbt hcd hbr0) as [he [hw [hbody hty]]].
  rewrite case_branch_type_fst in hbody.
  pose proof (wf_branches_nth wfb hcd hbr0) as wfbr.
  assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
  set (X := case_branch_context ci.(ci_ind) mdecl p0 (forget_types br0.(bcontext)) cdecl) in hbody.
  pose proof (ren_b_ctx X hf) as hf'.
  pose proof (guard_unren_app X hg) as hg'.
  assert (eX : rename_context f X =
    case_branch_context ci.(ci_ind) mdecl (rename_predicate f p0) (forget_types br0.(bcontext)) cdecl).
  { subst X. rewrite (rename_case_branch_context_gen _ _ _ _ _ _ (declared_inductive_closed_params hd0)).
    - now rewrite (rename_closed_constructor_body mdecl cdecl f (declared_constructor_closed declc)).
    - unfold forget_types. rewrite length_map. exact (wf_branch_length wfbr).
    - rewrite (wf_predicate_length_pars wfp). exact (declared_minductive_ind_npars (proj1 hd0)). }
  assert (lX : #|X| = #|br0.(bcontext)|) by (subst X; exact (case_branch_context_length wfbr)).
  rewrite eX, lX in hf', hg'.
  destruct (ih _ _ _ _ hbody hf' hg' eq_refl) as [b0' [-> r]].
  exists (tCase ci p0 c0 (firstn i brs0 ++ {| bcontext := br0.(bcontext); bbody := b0' |} :: skipn (S i) brs0)).
  split.
  - cbn [rename]. f_equal. rewrite List.map_app. cbn [List.map]. rewrite List.firstn_map, List.skipn_map. reflexivity.
  - exact (rk_case_br Σ Γ ci mdecl idecl p0 c0 brs0 i br0 cdecl b0' hd0 hbr0 hcd r).
Qed.

Fixpoint red1a_k_unren_all Δ t u (r : red1a_k Σ Δ t u) {struct r} : Punr_k Δ t u.
Proof.
  pose (onone := fix aux Ξ l l' (o : OnOne2 (red1a_k Σ Ξ) l l') {struct o}
      : OnOne2 (RPk Ξ) l l' :=
    match o in OnOne2 _ l l' return OnOne2 (RPk Ξ) l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_k_unren_all _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Ξ tl tl' o')
    end).
  destruct r.
  - exact (uk_red1a _ _ _ r).
  - exact (uk_sing _ _ _ _ _ d r).
  - eapply uk_quot_lift; eassumption.
  - eapply uk_quot_ind; eassumption.
  - exact (uk_prod_l _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_prod_r _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_lam_l _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_lam_r _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_let_d _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_let_ty _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_let_b _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_app_l _ _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_app_r _ _ _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_ind_arg _ _ _ _ _ (onone _ _ _ o)).
  - exact (uk_construct_arg _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (uk_case_par _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (uk_case_ind _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (uk_case_ret _ _ _ _ _ _ _ _ d (red1a_k_unren_all _ _ _ r)).
  - exact (uk_case_scr _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - eapply uk_case_br; [eassumption|eassumption|eassumption|exact (red1a_k_unren_all _ _ _ r)].
  - exact (uk_proj_c _ _ _ _ _ _ _ (red1a_k_unren_all _ _ _ r)).
  - exact (uk_red1a _ _ _ (EngineSpec.ra_fix_ty Σ _ _ _ _ o)).
  - exact (uk_red1a _ _ _ (EngineSpec.ra_fix_body Σ _ _ _ _ o)).
  - exact (uk_red1a _ _ _ (EngineSpec.ra_cofix_ty Σ _ _ _ _ o)).
  - exact (uk_red1a _ _ _ (EngineSpec.ra_cofix_body Σ _ _ _ _ o)).
Qed.

Theorem red1a_k_unrename {Γ Δ f t u T} : ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f -> typing Σ Γ t T ->
  red1a_k Σ Δ (rename f t) u -> ∑ u0, (u = rename f u0) × red1a_k Σ Γ t u0.
Proof. intros hf hg ht r. exact (red1a_k_unren_all _ _ _ r Γ T f t ht hf hg eq_refl). Qed.

End Unrename.
