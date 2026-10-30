(* Distributed under the terms of the MIT license. *)
(** * Comparison soundness for computational normalization

    Equal computational normal forms of well-typed terms at a common assigned
    type imply declarative conversion. The results assume [wf Σ], [Property1],
    typings of the source terms, and sorting of their assigned types.

    The proof compares components by recursion on normal forms and transports
    their typings through annotated nodes. [comp_residuals] records the
    reduction premises used by these component comparisons. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases
  PCUICWfUniverses PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICConversionBoundary PCUICClosedTyp PCUICTelescopeWf
  PCUICSigmaCalculus PCUICCtxInst PCUICSubslet PCUICSubstitution
  PCUICContextSubst PCUICAnnotatedProjection PCUICProjectionConversion
  PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine PCUICAlphaAdmissible
  PCUICAppCodomainUpcast.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICWeakeningEnvTyp PCUICRenameTyp
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity PCUICQuotReductRetyping PCUICComputationalNormalSound
  PCUICNeutralRepresentative.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalComparison.
Import ComputationalSoundness.

Section Comparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hSorts : SortClassAgreement Σ).
(** Narrowing is used only at the fixed-type rules: proof irrelevance and
    the two eta rules. *)
Context (hNarrow : ConversionNarrowing Σ).
Let hQuot : QuotReductRetyping Σ := quot_reduct_retyping wfΣ hInj hHeads hSorts.
(** Neither residual premise of the reduction layer is assumed here.  The
    irrelevant iota guard is discharged by the same induction that proves
    comparison soundness, since the two types it compares are normalized by the
    node that performs the step; the typing of a projected field is
    [projected_field_retyping], which speaks of no normalization at all. *)

(** ** The properties, indexed by the form

    They differ from their certificate counterparts in exactly one way: what
    the certificate reads off a derivation, the typing of each side and of each
    side's type, is a hypothesis here.  The contexts are related by the
    certificate development's bridge, which is relation-independent: comparing
    two products compares their codomains in two DIFFERENT extended
    contexts. *)
Definition CompTypeComparisonAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_form_eqb Σ n m = true ->
    comp_residuals hA -> comp_residuals hB ->
    forall X, typing Σ Γ A X -> typing Σ Γ B X ->
    cumulSpec0 typing Σ Γ Conv A B X.

(** The residual walk, discharged from the environment's two properties.  It
    is what every consumer below passes while the threading is being carried
    out: a derivation's residuals are its own data, and until a node hands them
    back they come from the named premises instead. *)

(** Residuals travel along an equation between judgements, which is how an
    inversion can state a sub-derivation at the shape its consumer wants
    (the single declared constructor read as the declaration's constructor
    list, say) and still hand out that derivation's residuals. *)
Lemma comp_residuals_transport {j j'} (e : j = j') (h : normal_derivation Σ j) :
  comp_residuals h ->
  comp_residuals (eq_rect j (fun k => normal_derivation Σ k) h j' e).
Proof. destruct e. exact (fun r => r). Qed.

(** A type's sorting, as a consumer can supply it.  A node records a sort for
    the type it normalizes, and a typing gives a sort of its own: the two agree
    up to the sort comparison and no further, since a branch's recorded sort is
    compared to the predicate's and a declaration's is the declared one.  What
    every consumer does have is a typing at SOME sort comparable to the
    recorded one, which is also all any node needs: the one node that reads a
    recorded sort is proof irrelevance, and it needs only that the sort is
    propositional, which the comparison preserves. *)
Definition comp_sorted_at (Γ : context) (A : term) (s : sort) : Type :=
  ∑ s0, typing Σ Γ A (tSort s0) × normal_sort_eqb Σ s0 s = true.

Lemma comp_sorted_at_here {Γ A s} :
  typing Σ Γ A (tSort s) -> comp_sorted_at Γ A s.
Proof. intro h. exists s. exact (h, normal_sort_eqb_refl Σ s). Qed.

Lemma comp_sorted_at_eqb {Γ A s s'} :
  comp_sorted_at Γ A s -> normal_sort_eqb Σ s s' = true ->
  comp_sorted_at Γ A s'.
Proof.
  intros [s0 [h e0]] e. exists s0.
  exact (h, normal_sort_eqb_trans Σ _ _ _ e0 e).
Qed.

Definition CompNormalComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    forall (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Δ u m B mA s'),
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    comp_residuals ht -> comp_residuals hu ->
    typing Σ Γ t T -> typing Σ Γ u T ->
    cumulSpec0 typing Σ Γ Conv t u T.

(** The weak-head layer of the normal judgement, asked exactly what the
    normal layer is: the reduction bridge below is what connects them. *)
Definition CompWhnfComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    forall (ht : deep_normal_whnf Σ Γ t n A nA s)
      (hu : deep_normal_whnf Σ Δ u m B mA s'),
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    comp_residuals ht -> comp_residuals hu ->
    typing Σ Γ t T -> typing Σ Γ u T ->
    cumulSpec0 typing Σ Γ Conv t u T.

(** A neutral node is asked less than a normal one, and this is where the
    computational relation departs from the certificate development.  A
    certificate's neutral node carries the typing of its own stored type, so its
    comparison concludes there; a computational one carries nothing, and every
    neutral rule reads what it needs off the TERM's typing by inversion, exactly
    as the reduction layer does.  So the property takes a target type for each
    side and concludes at every type both sides have in the left context, and
    a consumer passes whichever type it has.  That is also what lets a normal
    node use it: the stored type of the node and the type of the neutral under
    it agree only up to conversion, and a computational derivation does not
    prove that, so the consumer never has to mention the neutral's own type. *)
(** The representative's stored type lies below each of its types. *)
Definition comp_principal Γ t A : Type :=
  forall U, typing Σ Γ t U ->
  ∑ S r, typing Σ Γ A (tSort r) × leq_sort Σ r S
    × cumulSpec0 typing Σ Γ Cumul A U (tSort S).

Definition CompNeutralComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B s s' m T T',
    normal_ctx_bridge Σ Γ Δ ->
    forall (ht : deep_neutral Σ Γ t n A s) (hu : deep_neutral Σ Δ u m B s'),
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> typing Σ Δ u T' ->
    comp_residuals ht -> comp_residuals hu ->
    ∑ t' u', typing Σ Γ t' A × comp_principal Γ t' A
      × (forall U, typing Σ Γ t U -> cumulSpec0 typing Σ Γ Conv t t' U)
      × (forall U, typing Σ Γ u U -> cumulSpec0 typing Σ Γ Conv u u' U)
      × (forall U, typing Σ Γ t' U -> cumulSpec0 typing Σ Γ Conv t' u' U).

(** The representative form gives the comparison at every common type. *)
Lemma comp_neutral_common {Γ t u t' u'} :
  (forall U, typing Σ Γ t U -> cumulSpec0 typing Σ Γ Conv t t' U) ->
  (forall U, typing Σ Γ u U -> cumulSpec0 typing Σ Γ Conv u u' U) ->
  (forall U, typing Σ Γ t' U -> cumulSpec0 typing Σ Γ Conv t' u' U) ->
  forall X, typing Σ Γ t X -> typing Σ Γ u X ->
  cumulSpec0 typing Σ Γ Conv t u X.
Proof.
  intros Ht Hu Htu X htX huX.
  pose proof (Ht X htX) as c1.
  pose proof (cumul_typing wfΣ _ _ _ _ _ c1).2 as ht'X.
  eapply cumul_Trans; [exact (typing_closed_context htX)|exact c1|].
  eapply cumul_Trans; [exact (typing_closed_context htX)|exact (Htu X ht'X)|].
  apply cumul_Sym. exact (Hu X huX).
Qed.

(** ** What the relation says about its own forms

    The two per-judgement readings the type level needs.  The judgement TYPE of
    the computational relation is not the certificate one, so the properties are
    restated here even though the forms they speak about are shared; what is
    reused is [neutral_nf], which is a function on forms. *)
Definition comp_neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_comp_neutral_nf {j} (h : normal_derivation Σ j) :
  comp_neutral_nf_property j.
Proof. induction h; cbn [comp_neutral_nf_property neutral_nf] in *; auto. Qed.

Definition comp_sort_index_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_leqb Σ (Sort.super s) si = true
  | _ => unit
  end.

Lemma normal_derivation_comp_sort_index {j} (h : normal_derivation Σ j) :
  comp_sort_index_property j.
Proof.
  induction h; cbn [comp_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso;
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf;
      cbn [comp_neutral_nf_property neutral_nf] in hf; discriminate hf
    end).
Qed.

(** ** Inverting the relation's type judgements

    None of these produce a typing, which is the whole difference with the
    certificate inversions: a computational node stores no typing premise. *)
(** A type derivation's sort is well formed: every weak-head type rule
    records it. *)
Lemma comp_deep_type_wf_sort {Γ A n S} (h : deep_type Σ Γ A n S) :
  wf_sort Σ S.
Proof.
  unfold deep_type in h. depelim h.
  match goal with
  | h' : normal_derivation Σ (nj_type_whnf _ _ _ _) |- _ => depelim h'
  end; assumption.
Qed.

Lemma comp_deep_type_split {Γ A n S} (h : deep_type Σ Γ A n S) :
  comp_residuals h ->
  ∑ A' (hr : deep_red_type Σ Γ A A' S) (hw : deep_type_whnf Σ Γ A' n S),
    comp_residuals hr × comp_residuals hw.
Proof.
  unfold deep_type in h. depelim h. cbn [comp_residuals].
  intros [r1 r2]. exists A', h1, h2. exact (r1, r2).
Qed.

(** The form is a variable here, with its shape as an equation, so that the
    elimination substitutes the derivation itself: the residuals the parts hand
    back are a function OF that derivation, and a form given as a constructor
    application leaves a transport behind instead. *)
Lemma comp_deep_type_whnf_product_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  forall r sa sb nA nB, n = nfProd r sa sb nA nB -> comp_residuals h ->
  ∑ na A B (hA : deep_type Σ Γ A nA sa)
    (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb),
    (T = tProd na sa sb A B) ×
    (na.(binder_relevance) = r) ×
    normal_sort_leqb Σ (Sort.sort_of_product sa sb) S = true ×
    comp_residuals hA × comp_residuals hB.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros r sa sb nA' nB' en;
    cbn [comp_residuals]; try discriminate en.
  - injection en as hr hsa hsb hnA hnB.
    subst r sa sb nA' nB'.
    intros [r1 r2].
    exists na, A, B, h1, h2.
    exact (eq_refl, (eq_refl, (e0, (r1, r2)))).
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Lemma comp_deep_type_whnf_neutral_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  neutral_nf n = true -> comp_residuals h ->
  ∑ s' U (hne : deep_neutral Σ Γ T n (tSort s') U),
    normal_sort_leqb Σ s' S = true × comp_residuals hne.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros hn; cbn [neutral_nf] in hn; try discriminate hn.
  cbn [comp_residuals]. intros [_ r2].
  exists s', S0, h2. exact (e0, r2).
Qed.

(** ** The reduction bridge

    A reduction of the computational relation is sound for conversion once the
    reduct's typing is available, which is what the layer below supplies, and
    the residual premises of the eliminators are properties of the
    environment. *)
Lemma comp_deep_red_type_conv {Γ A A' S T} (h : deep_red_type Σ Γ A A' S) :
  comp_residuals h -> typing Σ Γ A T ->
  typing Σ Γ A' T × cumulSpec0 typing Σ Γ Conv A A' T.
Proof.
  unfold deep_red_type in h. depelim h.
  cbn [comp_residuals]. intros [hres _] ht.
  exact (comp_residuals_whred_sound wfΣ hInj hSorts _ hres ht).
Qed.

(** The step every type node begins with: both sides are reduced to their
    weak-head representatives, the two representatives are compared at the
    left sort, and the two reductions close the triangle.  The certificate
    development reads the typings of the representatives off the derivations;
    here they come from the reductions. *)
Lemma comp_type_reduction_step {Γ Δ A A' B n m S S'}
    (hRed : deep_red_type Σ Γ A A' S) (hA' : deep_type_whnf Σ Γ A' n S)
    (hB : deep_type Σ Δ B m S') :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ A (tSort S) ->
  typing Σ Δ B (tSort S') ->
  normal_form_eqb Σ n m = true ->
  comp_residuals hRed -> comp_residuals hB ->
  (forall Δ0 X p R (hX : deep_type_whnf Σ Δ0 X p R),
    normal_ctx_bridge Σ Γ Δ0 -> typing Σ Δ0 X (tSort R) ->
    normal_form_eqb Σ n p = true -> comp_residuals hX ->
    forall Y, typing Σ Γ A' Y -> typing Σ Γ X Y ->
    cumulSpec0 typing Σ Γ Conv A' X Y) ->
  forall Y, typing Σ Γ A Y -> typing Σ Γ B Y ->
  cumulSpec0 typing Σ Γ Conv A B Y.
Proof.
  intros hm htA htB e hresRed hresB hWhnf Y hAY hBY.
  destruct (comp_deep_type_split hB hresB)
    as [B' [hRedB [hB'whnf [hresRedB hresB'whnf]]]].
  destruct (comp_deep_red_type_conv hRedB hresRedB htB) as [htB' _].
  pose proof (normal_ctx_bridge_typing_rev wfΣ hm (typing_wf_local htB) hBY)
    as hBYΔ.
  destruct (comp_deep_red_type_conv hRedB hresRedB hBYΔ) as [_ cBB'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  destruct (comp_deep_red_type_conv hRed hresRed hAY) as [hA'Y cAA'].
  pose proof (hWhnf Δ B' m S' hB'whnf hm htB' e hresB'whnf Y hA'Y
    (cumul_typing wfΣ _ _ _ _ _ cBB'Γ).2) as cA'B'.
  eapply cumul_Trans; [exact (typing_closed_context hAY)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context hAY)|exact cA'B'|].
  now apply cumul_Sym.
Qed.

(** ** The sort node

    Both sides reduce to a sort, and the two sorts are compared by the form
    equality.  The trace to the atomic endpoint is the reduction layer's, with
    its residual premises discharged from the environment. *)
Lemma comp_type_sort_comparison {a} : CompTypeComparisonAt (nfSort a).
Proof.
  intros Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hSorts hA
    (comp_residuals_reduction_check hA hresL) hAX eq_refl) as ca.
  pose proof (normal_ctx_bridge_typing_rev wfΣ hm (typing_wf_local htB) hBX)
    as hBXΔ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm
    (deep_type_atomic_trace_sound wfΣ hInj hSorts hB
      (comp_residuals_reduction_check hB hresR) hBXΔ eq_refl)) as cb.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ca).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cb).2 as hb.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s)
    (tSort a) (tSort s) X ha hb eq_refl eq_refl e) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  now apply cumul_Sym.
Qed.

(** ** The product node

    The two representatives are products.  Their binder annotations and stored
    sorts are compared by the form equality, their domains by the domain's own
    property, and their codomains by the codomain's, in the two contexts the
    bridge relates.  Every typing the product congruence needs is read off the
    left representative's typing. *)
Lemma comp_type_product_whnf_step {Γ Δ na sA sB A B nA nB T r sa sb mA mB S'}
    (hA : deep_type Σ Γ A nA sA)
    (hB : deep_type Σ (Γ ,, vass na sA A) B nB sB)
    (hRight : deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S') :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Δ T (tSort S') ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  comp_residuals hA -> comp_residuals hB -> comp_residuals hRight ->
  CompTypeComparisonAt nA ->
  CompTypeComparisonAt nB ->
  forall U, typing Σ Γ (tProd na sA sB A B) U ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) T U.
Proof.
  intros hm htRight e hresA hresB hresRight hDom hCod U hU.
  destruct (comp_deep_type_whnf_product_inv hRight _ _ _ _ _ eq_refl hresRight)
    as [na' [A' [B' [hA' [hB' [-> [er [_ [hresA' hresB']]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  (* the left product's own parts, read off its typing *)
  pose proof (inversion_Prod_codom hU) as hBty.
  pose proof (All_local_env_tip (typing_wf_local hBty)).2 as hj.
  (* the right product's parts, read off its typing *)
  pose proof (inversion_Prod_codom htRight) as hB'ty.
  pose proof (All_local_env_tip (typing_wf_local hB'ty)).2 as hj'.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj)) as wsA.
  pose proof (typing_wf_sort wfΣ hBty) as wsB.
  pose proof (typing_retype_sort_eqb wfΣ wsA eSA
    (normal_ctx_bridge_typing wfΣ hm (conv_boundary_vass_typ hj'))) as hA'Γ.
  pose proof (hDom Γ Δ A A' mA sA sa hm hA hA' (conv_boundary_vass_typ hj)
    (conv_boundary_vass_typ hj') eA hresA hresA' (tSort sA)
    (conv_boundary_vass_typ hj) hA'Γ) as cA.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hB'ty) eRel' cA eSA) as hm'.
  pose proof (typing_retype_sort_eqb wfΣ wsB eSB
    (normal_ctx_bridge_typing wfΣ hm' hB'ty)) as hB'Γ.
  pose proof (hCod _ _ B B' mB sB sb hm' hB hB' hBty hB'ty eB
    hresB hresB' (tSort sB) hBty hB'Γ) as cB.
  pose proof (normal_ctx_bridge_typing wfΣ hm htRight) as hRightΓ.
  assert (hHead : typing Σ Γ (tProd na sA sB A B)
    (tSort (Sort.sort_of_product sA sB))).
  { eapply type_Prod; [exact hj|exact hBty]. }
  eapply (conv_retarget_head (wfΣ := wfΣ) (head_Prod Σ Γ na sA sB A B) hU).
  exact (normal_product_comparison_from_components wfΣ hj hHead hRightΓ hBty
    eRel' cA cB eSA eSB).
Qed.

Theorem comp_type_product_comparison {r sa sb nA nB} :
  CompTypeComparisonAt nA -> CompTypeComparisonAt nB ->
  CompTypeComparisonAt (nfProd r sa sb nA nB).
Proof.
  intros hDom hCod Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRed [hA'whnf [hresRed hresW]]]].
  destruct (comp_deep_type_whnf_product_inv hA'whnf _ _ _ _ _ eq_refl hresW)
    as [na [Dom [Cod [hDomN [hCodN [eA' [er [eS [hresDom hresCod]]]]]]]]].
  subst A'.
  eapply (comp_type_reduction_step hRed hA'whnf hB hm htA htB e
    hresRed hresR); [|exact hAX|exact hBX].
  intros Δ0 X0 p R hX hm0 htX ep hresX Y hY _.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate ep.
  eapply (comp_type_product_whnf_step hDomN hCodN hX hm0 htX);
    [|exact hresDom|exact hresCod|exact hresX|exact hDom|exact hCod|exact hY].
  rw er. exact ep.
Qed.

(** ** Cumulativity of types

    The structural order [normal_form_leqb] differs from the equality only at a
    sort and along a product's codomain.  Its soundness is stated like the type
    comparison, with [Cumul] in place of [Conv]. *)
Definition CompTypeCumulAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_form_leqb Σ n m = true ->
    comp_residuals hA -> comp_residuals hB ->
    forall X, typing Σ Γ A X -> typing Σ Γ B X ->
    cumulSpec0 typing Σ Γ Cumul A B X.

(** A comparison at the right endpoint's head type holds at any of its
    types, as [conv_retarget_head] does for the left endpoint. *)
Lemma comp_retarget_right {Γ pb t u H B} :
  head_type Σ Γ u H -> typing Σ Γ u B ->
  cumulSpec0 typing Σ Γ pb t u H -> cumulSpec0 typing Σ Γ pb t u B.
Proof.
  intros hh hB h.
  destruct (typing_head_chain hB) as (H0 & hH0 & ch).
  pose proof (head_type_unique wfΣ hh hH0) as <-.
  exact (conversion_along_cumul_path Γ pb t u H B
    (existT _ ch (chain_target_sortings_of wfΣ ch)) h).
Qed.

Lemma comp_type_reduction_step_cumul {Γ Δ A A' B n m S S'}
    (hRed : deep_red_type Σ Γ A A' S) (hA' : deep_type_whnf Σ Γ A' n S)
    (hB : deep_type Σ Δ B m S') :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ A (tSort S) ->
  typing Σ Δ B (tSort S') ->
  normal_form_leqb Σ n m = true ->
  comp_residuals hRed -> comp_residuals hB ->
  (forall Δ0 X p R (hX : deep_type_whnf Σ Δ0 X p R),
    normal_ctx_bridge Σ Γ Δ0 -> typing Σ Δ0 X (tSort R) ->
    normal_form_leqb Σ n p = true -> comp_residuals hX ->
    forall Y, typing Σ Γ A' Y -> typing Σ Γ X Y ->
    cumulSpec0 typing Σ Γ Cumul A' X Y) ->
  forall Y, typing Σ Γ A Y -> typing Σ Γ B Y ->
  cumulSpec0 typing Σ Γ Cumul A B Y.
Proof.
  intros hm htA htB e hresRed hresB hWhnf Y hAY hBY.
  destruct (comp_deep_type_split hB hresB)
    as [B' [hRedB [hB'whnf [hresRedB hresB'whnf]]]].
  destruct (comp_deep_red_type_conv hRedB hresRedB htB) as [htB' _].
  pose proof (normal_ctx_bridge_typing_rev wfΣ hm (typing_wf_local htB) hBY)
    as hBYΔ.
  destruct (comp_deep_red_type_conv hRedB hresRedB hBYΔ) as [_ cBB'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  destruct (comp_deep_red_type_conv hRed hresRed hAY) as [hA'Y cAA'].
  pose proof (hWhnf Δ B' m S' hB'whnf hm htB' e hresB'whnf Y hA'Y
    (cumul_typing wfΣ _ _ _ _ _ cBB'Γ).2) as cA'B'.
  eapply cumul_Trans; [exact (typing_closed_context hAY)|exact (cumul_of_conv cAA')|].
  eapply cumul_Trans; [exact (typing_closed_context hAY)|exact cA'B'|].
  now apply cumul_Sym.
Qed.

Lemma comp_type_sort_cumul {a} : CompTypeCumulAt (nfSort a).
Proof.
  intros Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  destruct m; cbn [normal_form_leqb normal_form_eqb] in e; try discriminate e.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hSorts hA
    (comp_residuals_reduction_check hA hresL) hAX eq_refl) as ca.
  pose proof (normal_ctx_bridge_typing_rev wfΣ hm (typing_wf_local htB) hBX)
    as hBXΔ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm
    (deep_type_atomic_trace_sound wfΣ hInj hSorts hB
      (comp_residuals_reduction_check hB hresR) hBXΔ eq_refl)) as cb.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ca).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cb).2 as hb.
  assert (cab : cumulSpec0 typing Σ Γ Cumul (tSort a) (tSort s) X).
  { eapply (comp_retarget_right (head_Sort Σ Γ s) hb).
    apply cumul_Sort;
      [exact (typing_wf_local ha)|exact (conv_boundary_Sort_wf ha)
      |exact (conv_boundary_Sort_wf hb)|].
    now apply normal_sort_leqb_spec. }
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact (cumul_of_conv ca)|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  now apply cumul_Sym.
Qed.

Lemma comp_type_product_whnf_cumul {Γ Δ na sA sB A B nA nB T r sa sb mA mB S'}
    (hA : deep_type Σ Γ A nA sA)
    (hB : deep_type Σ (Γ ,, vass na sA A) B nB sB)
    (hRight : deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S') :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Δ T (tSort S') ->
  normal_form_leqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  comp_residuals hA -> comp_residuals hB -> comp_residuals hRight ->
  CompTypeComparisonAt nA ->
  CompTypeCumulAt nB ->
  forall U, typing Σ Γ (tProd na sA sB A B) U -> typing Σ Γ T U ->
  cumulSpec0 typing Σ Γ Cumul (tProd na sA sB A B) T U.
Proof.
  intros hm htRight e hresA hresB hresRight hDom hCod U hU hTU.
  destruct (comp_deep_type_whnf_product_inv hRight _ _ _ _ _ eq_refl hresRight)
    as [na' [A' [B' [hA' [hB' [-> [er [_ [hresA' hresB']]]]]]]]].
  cbn [normal_form_leqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (inversion_Prod_codom hU) as hBty.
  pose proof (All_local_env_tip (typing_wf_local hBty)).2 as hj.
  pose proof (inversion_Prod_codom htRight) as hB'ty.
  pose proof (All_local_env_tip (typing_wf_local hB'ty)).2 as hj'.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj)) as wsA.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj')) as wsa.
  pose proof (typing_wf_sort wfΣ hBty) as wsB.
  pose proof (typing_wf_sort wfΣ hB'ty) as wsb.
  pose proof (typing_retype_sort_eqb wfΣ wsA eSA
    (normal_ctx_bridge_typing wfΣ hm (conv_boundary_vass_typ hj'))) as hA'Γ.
  pose proof (hDom Γ Δ A A' mA sA sa hm hA hA' (conv_boundary_vass_typ hj)
    (conv_boundary_vass_typ hj') eA hresA hresA' (tSort sA)
    (conv_boundary_vass_typ hj) hA'Γ) as cA.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hB'ty) eRel' cA eSA) as hm'.
  pose proof (normal_ctx_bridge_typing wfΣ hm' hB'ty) as hB'Γ.
  pose proof (typing_retype_sort_leqb wfΣ wsb eSB hBty) as hBsb.
  pose proof (hCod _ _ B B' mB sB sb hm' hB hB' hBty hB'ty eB
    hresB hresB' (tSort sb) hBsb hB'Γ) as cB.
  assert (cP : cumulSpec0 typing Σ Γ Cumul (tProd na sA sB A B)
    (tProd na' sa sb A' B') (tSort (Sort.sort_of_product sA sb))).
  { eapply cumul_Prod;
      [exact eRel'|now apply normal_sort_eqb_spec|exact wsa
      |now apply normal_sort_leqb_spec|exact wsb|exact hj|exact hBty
      |exact cA|exact cB]. }
  assert (eP : normal_sort_leqb Σ (Sort.sort_of_product sA sb)
    (Sort.sort_of_product sa sb) = true).
  { apply normal_sort_leqb_spec, leq_sort_product_mon; [|reflexivity].
    apply eq_leq_sort. now apply normal_sort_eqb_spec. }
  eapply (comp_retarget_right (head_Prod Σ Γ na' sa sb A' B') hTU).
  exact (conv_retype_sort_leqb (typing_wf_local hU)
    (wf_sort_product wsa wsb) (wf_sort_product wsA wsb) eP cP).
Qed.

Theorem comp_type_product_cumul {r sa sb nA nB} :
  CompTypeComparisonAt nA -> CompTypeCumulAt nB ->
  CompTypeCumulAt (nfProd r sa sb nA nB).
Proof.
  intros hDom hCod Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  destruct m; cbn [normal_form_leqb normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRed [hA'whnf [hresRed hresW]]]].
  destruct (comp_deep_type_whnf_product_inv hA'whnf _ _ _ _ _ eq_refl hresW)
    as [na [Dom [Cod [hDomN [hCodN [eA' [er [eS [hresDom hresCod]]]]]]]]].
  subst A'.
  eapply (comp_type_reduction_step_cumul hRed hA'whnf hB hm htA htB e
    hresRed hresR); [|exact hAX|exact hBX].
  intros Δ0 X0 p R hX hm0 htX ep hresX Y hY hXY.
  destruct p; cbn [normal_form_leqb normal_form_eqb] in ep; try discriminate ep.
  eapply (comp_type_product_whnf_cumul hDomN hCodN hX hm0 htX);
    [|exact hresDom|exact hresCod|exact hresX|exact hDom|exact hCod|exact hY|exact hXY].
  rw er. exact ep.
Qed.

(** Away from a sort and a product the order is the equality. *)
Lemma comp_type_cumul_of_comparison {n} :
  (forall s, n <> nfSort s) -> (forall r sa sb a b, n <> nfProd r sa sb a b) ->
  CompTypeComparisonAt n -> CompTypeCumulAt n.
Proof.
  intros hs hp hc Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  assert (e' : normal_form_eqb Σ n m = true).
  { destruct n; try (exfalso; eapply hs; reflexivity);
      try (exfalso; eapply hp; reflexivity); exact e. }
  exact (cumul_of_conv (hc Γ Δ A B m S S' hm hA hB htA htB e' hresL hresR
    X hAX hBX)).
Qed.

(** ** The term level

    The nodes below follow the same plan as the type level: an inversion that
    extracts the node's parts with no typing, the typings read off the
    hypotheses, and a relation-independent core to build the conversion. *)

(** A weak-head normal form never has the erasure form [nfProof]: the
    proof rule concludes at the
    normal judgement, not at the weak-head one.  This is what lets an inversion
    at a form other than [nfProof] discard the proof rule, and an inversion at
    [nfProof] discard the reduction rule. *)
Definition comp_proof_prop {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_normal Γ t n A nA s => forall p, n = nfProof p -> comp_residuals h ->
      ∑ (hA : deep_type Σ Γ A p sSProp),
        (nA = p) × (s = sSProp) × comp_residuals hA
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_comp_proof {j} (h : normal_derivation Σ j) :
  comp_proof_prop h.
Proof.
  induction h; cbn [comp_proof_prop comp_residuals] in *; try exact tt;
    try (intros ? ?; congruence); try assumption.
  intros q eq0. injection eq0 as eq1. subst q.
  intros r. exists h. exact (eq_refl, (eq_refl, r)).
Qed.

Definition proof_form (n : normal_form) : bool :=
  match n with nfProof _ => true | _ => false end.

Lemma comp_not_proof_eqb {n m} :
  proof_form n = false -> normal_form_eqb Σ n m = true ->
  proof_form m = false.
Proof. destruct n, m; cbn [proof_form normal_form_eqb]; congruence. Qed.

Lemma comp_nfProof_eqb_shape {p m} :
  normal_form_eqb Σ (nfProof p) m = true -> ∑ q, m = nfProof q.
Proof.
  destruct m; cbn [normal_form_eqb]; try discriminate.
  intros _. eexists. reflexivity.
Qed.

(** ** The reduction bridge at the term level

    A normal node at a form other than [nfProof] reduces its type and its term
    and then normalizes the reduct.  The term's reduction is sound at ANY type
    the term has, since the reduction layer never looks at one, so the reduct's
    typing comes from the type's reduction and the hypotheses alone. *)
Lemma comp_deep_normal_red_inv {Γ t n A nA s} (h : deep_normal Σ Γ t n A nA s) :
  proof_form n = false -> comp_residuals h ->
  ∑ t' A' (hrA : deep_red_type Σ Γ A A' s) (hrT : deep_red_term Σ Γ t t' A' s)
    (hw : deep_normal_whnf Σ Γ t' n A' nA s),
    comp_residuals hrA × comp_residuals hrT × comp_residuals hw.
Proof.
  unfold deep_normal in h. depelim h; intro hn.
  - cbn [comp_residuals]. intros [r1 [r2 r3]].
    exists t', A', h1, h2, h3. exact (r1, (r2, r3)).
  - cbn [proof_form] in hn. discriminate hn.
Qed.

Lemma comp_deep_red_term_conv {Γ t t' A s T} (h : deep_red_term Σ Γ t t' A s) :
  comp_residuals h -> typing Σ Γ t T ->
  typing Σ Γ t' T × cumulSpec0 typing Σ Γ Conv t t' T.
Proof.
  unfold deep_red_term in h. depelim h.
  cbn [comp_residuals]. intros [hres _] ht.
  exact (comp_residuals_whred_sound wfΣ hInj hSorts _ hres ht).
Qed.

(** The triangle the two reductions close.  This is the certificate
    development's [deep_normal_context_conversion_of_reducts] with the two
    reductions' soundness supplied rather than read off certificates, so the
    body is the same and mentions no relation. *)
Lemma comp_conversion_of_reducts {Γ Δ t u t' u' T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  (forall X, typing Σ Γ t X -> cumulSpec0 typing Σ Γ Conv t t' X) ->
  (forall X, typing Σ Δ u X -> cumulSpec0 typing Σ Δ Conv u u' X) ->
  (forall X, typing Σ Γ t' X -> typing Σ Γ u' X ->
    cumulSpec0 typing Σ Γ Conv t' u' X) ->
  typing Σ Γ t T -> typing Σ Γ u T ->
  cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm wfΔ cT cW cMid hT huT.
  pose proof (cT T hT) as c1.
  pose proof (normal_ctx_bridge_cumul wfΣ hm
    (cW T (normal_ctx_bridge_typing_rev wfΣ hm wfΔ huT))) as c3.
  pose proof (cMid T (cumul_typing wfΣ _ _ _ _ _ c1).2
    (cumul_typing wfΣ _ _ _ _ _ c3).2) as c2.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact c1|].
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact c2|].
  now apply cumul_Sym.
Qed.

Theorem comp_normal_of_whnf {n} :
  proof_form n = false ->
  CompWhnfComparisonAt n -> CompNormalComparisonAt n.
Proof.
  intros hn hW Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e
    hresL hresR hT huT.
  pose proof (comp_not_proof_eqb hn e) as hm'.
  destruct (comp_deep_normal_red_inv hnt hn hresL)
    as [t' [A' [hrA [hrT [hWt [resrA [resrT resWt]]]]]]].
  destruct (comp_deep_normal_red_inv hnu hm' hresR)
    as [u' [B' [hrB [hrU [hWu [resrB [resrU resWu]]]]]]].
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  destruct (comp_deep_red_type_conv hrA resrA hA0) as [hA' cAA'].
  destruct (comp_deep_red_type_conv hrB resrB hB0) as [hB' cBB'].
  assert (htA' : typing Σ Γ t A')
    by (eapply type_Cumul; [exact htA|exact hA'|exact cAA']).
  assert (huB' : typing Σ Δ u B')
    by (eapply type_Cumul; [exact huB|exact hB'|exact cBB']).
  destruct (comp_deep_red_term_conv hrT resrT htA') as [ht' _].
  destruct (comp_deep_red_term_conv hrU resrU huB') as [hu' _].
  eapply (comp_conversion_of_reducts hm (typing_wf_local huB));
    [| |intros X h1 h2|exact hT|exact huT].
  - intros X hX. exact (comp_deep_red_term_conv hrT resrT hX).2.
  - intros X hX. exact (comp_deep_red_term_conv hrU resrU hX).2.
  - exact (hW Γ Δ t' u' A' B' m nA mA s s' X
      hm hWt hWu (existT _ sA0 (hA', eA0)) (existT _ sB0 (hB', eB0))
      ht' hu' e resWt resWu h1 h2).
Qed.

(** ** The proof node

    Two proofs of two propositions with equal forms.  The propositions are
    compared by the type level, the right proof is retyped at the left
    proposition, and proof irrelevance concludes. *)
Theorem comp_normal_proof_comparison {p} :
  CompTypeComparisonAt p -> CompNormalComparisonAt (nfProof p).
Proof.
  intros hp Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e
    hresL hresR hT huT.
  destruct (comp_nfProof_eqb_shape e) as [q ->].
  destruct (normal_derivation_comp_proof hnt p eq_refl hresL)
    as [hAp [enA [es resA]]].
  destruct (normal_derivation_comp_proof hnu q eq_refl hresR)
    as [hBq [emA [es' resB]]].
  subst s s'.
  cbn [normal_form_eqb] in e.
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  assert (esA : sA0 = sSProp).
  { apply normal_sort_eqb_spec in eA0.
    destruct sA0; cbn in eA0; [reflexivity|contradiction|contradiction]. }
  subst sA0.
  pose proof (wP := typing_wf_sort wfΣ hA0).
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eA0) hA0) as hAs.
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eB0) hB0) as hBs.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  pose proof (hp Γ Δ A B q sSProp sSProp hm hAp hBq hAs hBs e
    resA resB _ hAs (normal_ctx_bridge_typing wfΣ hm hBs)) as cAB.
  assert (huA : typing Σ Γ u A).
  { eapply type_Cumul; [exact huBΓ|exact hAs|now apply cumul_Sym]. }
  assert (hirr : is_irrelevant typing Σ Γ A).
  { exists sSProp. split; [exact hAs|reflexivity]. }
  assert (cProof : cumulSpec0 typing Σ Γ Conv t u A)
    by now apply cumul_PI.
  exact (hNarrow Γ Conv t u A T cProof hT huT).
Qed.

(** ** A sort as a term *)
Lemma comp_deep_normal_whnf_sort_inv {Γ t a A nA s} :
  deep_normal_whnf Σ Γ t (nfSort a) A nA s ->
  ∑ S, (t = tSort a) × (A = tSort S) × (nA = nfSort S) ×
    normal_sort_leqb Σ (Sort.super a) S = true.
Proof.
  intro h. unfold deep_normal_whnf in h. depelim h; try discriminate.
  - match goal with H : nfSort _ = nfSort _ |- _ => injection H as eA end.
    subst a. exists S. repeat split; try reflexivity. assumption.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_sort_comparison {a} : CompWhnfComparisonAt (nfSort a).
Proof.
  intros Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hresL hresR hT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_sort_inv ht) as [S [-> [-> [-> _]]]].
  destruct (comp_deep_normal_whnf_sort_inv hu) as [S' [-> [-> [-> _]]]].
  exact (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s0)
    (tSort a) (tSort s0) T hT huT eq_refl eq_refl e).
Qed.

(** ** A product as a term

    Its comparison is the type level's, carried to the term judgement: the
    product's own sort is the type both sides are normalized at, and the node
    holds exactly the parts the type rule holds. *)
Lemma comp_deep_type_of_whnf {Γ A n S} (hw : whnf Σ Γ A)
    (h : deep_type_whnf Σ Γ A n S) :
  comp_residuals hw -> comp_residuals h ->
  ∑ (hd : deep_type Σ Γ A n S), comp_residuals hd.
Proof.
  intros rw r.
  exists (dn_type_red Σ Γ A A n S
    (dn_red_type Σ Γ A A S (dn_red_refl Σ Γ A) hw) h).
  cbn [comp_residuals]. exact ((tt, rw), r).
Qed.

Lemma comp_deep_normal_whnf_prod_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall r sa sb nD nC, n = nfProd r sa sb nD nC -> comp_residuals h ->
  ∑ na Dom Cod S
    (hD : deep_type Σ Γ Dom nD sa)
    (hC : deep_type Σ (Γ ,, vass na sa Dom) Cod nC sb),
    (t = tProd na sa sb Dom Cod) × (na.(binder_relevance) = r) ×
    (A = tSort S) × (nA = nfSort S) ×
    isSortRel sa na.(binder_relevance) ×
    normal_sort_leqb Σ (Sort.sort_of_product sa sb) S = true ×
    comp_residuals hD × comp_residuals hC.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros r sa sb nD nC en; cbn [comp_residuals];
    try discriminate en.
  2:{ intros _. exfalso.
      match goal with
      | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (normal_derivation_comp_neutral_nf hn) as hf
      end.
      cbn [comp_neutral_nf_property] in hf. rw en in hf.
      cbn [neutral_nf] in hf. discriminate hf. }
  injection en as er esa esb eD eC. subst r sa sb nD nC.
  intros [r1 [r2 r3]]. exists na, A0, B, S, h2, h3.
  exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (e, (e0, (r2, r3))))))).
Qed.

Theorem comp_whnf_product_comparison {r sa sb nD nC} :
  CompTypeComparisonAt nD -> CompTypeComparisonAt nC ->
  CompWhnfComparisonAt (nfProd r sa sb nD nC).
Proof.
  intros hDom hCod Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hresL hresR hT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_prod_inv ht _ _ _ _ _ eq_refl hresL)
    as [na [Dom [Cod [S [hD [hC
      [-> [er [-> [-> [hrel [eS [resD resC]]]]]]]]]]]]].
  destruct (comp_deep_normal_whnf_prod_inv hu _ _ _ _ _ eq_refl hresR)
    as [na' [Dom' [Cod' [S' [hD' [hC'
      [-> [er' [-> [-> [hrel' [eS' [resD' resC']]]]]]]]]]]]].
  subst r r0.
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_wf_sort wfΣ huB) as wS'.
  destruct (comp_deep_type_of_whnf (dn_whnf_prod Σ Γ na sa sb Dom Cod)
    (dn_type_prod Σ Γ na sa sb Dom Cod S nD nC wS hrel eS hD hC)
    tt (resD, resC)) as [hAt resAt].
  destruct (comp_deep_type_of_whnf
    (dn_whnf_prod Σ Δ na' domain_sort codomain_sort Dom' Cod')
    (dn_type_prod Σ Δ na' domain_sort codomain_sort Dom' Cod' S' m1 m2
      wS' hrel' eS' hD' hC')
    tt (resD', resC')) as [hBt resBt].
  exact (comp_type_product_comparison hDom hCod Γ Δ
    (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S S'
    hm hAt hBt htA huB e resAt resBt T hT huT).
Qed.

(** ** A neutral term

    The neutral property concludes at whichever type its consumer has a typing
    for, so the node passes its own stored type and never has to relate it to
    the type the neutral derivation carries. *)
Lemma comp_deep_normal_whnf_neutral_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  neutral_nf n = true -> comp_residuals h ->
  ∑ A' s' (hne : deep_neutral Σ Γ t n A' s'), comp_residuals hne.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros hn; cbn [neutral_nf] in hn; try discriminate hn.
  cbn [comp_residuals]. intros [_ [r2 _]].
  exists A', s', h2. exact r2.
Qed.

Theorem comp_whnf_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompWhnfComparisonAt n.
Proof.
  intros hn hNe Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hresL hresR hT huT.
  destruct (comp_deep_normal_whnf_neutral_inv ht hn hresL)
    as [AL [sL [hL resL]]].
  destruct (comp_deep_normal_whnf_neutral_inv hu
    (neutral_nf_eqb Σ n m hn e) hresR) as [AR [sR [hR resR]]].
  destruct (hNe Γ Δ t u AL AR sL sR m A B hm hL hR e htA huB resL resR)
    as [t' [u' [_ [_ [Ht [Hu Htu]]]]]].
  exact (comp_neutral_common Ht Hu Htu T hT huT).
Qed.

(** ** Eta for functions

    The node holds a function in weak-head normal form at a product, and what
    it normalizes is the function's ETA EXPANSION in the extended context.  The
    certificate development reads that expansion's typing off its derivation;
    here it is built from the function's own typing, which is what
    [comp_eta_expansion_typing] does. *)
Lemma comp_subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 M (le_n 0)). apply lift0_id.
Qed.

Lemma comp_eta_expansion_typing {Γ na sA sB Dom Cod f S} :
  typing Σ Γ (tProd na sA sB Dom Cod) (tSort S) ->
  typing Σ Γ f (tProd na sA sB Dom Cod) ->
  typing Σ (Γ ,, vass na sA Dom)
    (tApp na sA sB (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0)) Cod.
Proof.
  intros hPi hf.
  pose proof (inversion_Prod_codom hPi) as tCod.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ)
    (Γ' := [vass na sA Dom]) (Γ'' := [vass na sA Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ Γ [vass na sA Dom] f (tProd na sA sB Dom Cod)
    wfΣ hw hf) as hfLift.
  cbn in hfLift.
  pose proof (type_Rel Σ _ 0 (vass na sA Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (type_App Σ (Γ ,, vass na sA Dom) (lift0 1 f) na
    (lift0 1 Dom) (lift 1 1 Cod) sA sB (tRel 0)
    hjLift tCodLift hfLift hRel) as happ.
  rw comp_subst_rel0_lift_id in happ. exact happ.
Qed.

Lemma comp_deep_normal_whnf_lambda_inv {Γ f n T nT S}
    (h : deep_normal_whnf Σ Γ f n T nT S) :
  forall r sa sb nDom nCod nBody, n = nfLambda r sa sb nDom nCod nBody ->
  comp_residuals h ->
  ∑ na Dom Cod (hDom : deep_type Σ Γ Dom nDom sa)
    (hCod : deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb)
    (hBody : deep_normal Σ (Γ ,, vass na sa Dom)
      (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
      nBody Cod nCod sb),
    (T = tProd na sa sb Dom Cod) × (nT = nfProd r sa sb nDom nCod) ×
    (na.(binder_relevance) = r) × wf_sort Σ S ×
    normal_sort_leqb Σ (Sort.sort_of_product sa sb) S = true ×
    comp_residuals hDom × comp_residuals hCod × comp_residuals hBody.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros r sa sb nDom nCod nBody en;
    cbn [comp_residuals]; try discriminate en.
  - injection en as er esa esb eD eC eB.
    subst r sa sb nDom nCod nBody.
    intros [_ [r2 [r3 r4]]].
    exists na, A, B, h2, h3, h4.
    exact (eq_refl, (eq_refl, (eq_refl, (w, (e0, (r2, (r3, r4))))))).
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_lambda_comparison {r sa sb nDom nCod nBody} :
  CompTypeComparisonAt nDom -> CompTypeComparisonAt nCod ->
  CompNormalComparisonAt nBody ->
  CompWhnfComparisonAt (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hDomain hCodomain hBody
    Γ Δ f g A B m nA mA s s' T hm hl hr hA hB htA huB e hresL hresR hT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_lambda_inv hl _ _ _ _ _ _ eq_refl hresL)
    as [na [Dom [Cod [hDom [hCod [hBodyL
      [-> [-> [er [wS [eS [resDom [resCod resBody]]]]]]]]]]]]].
  destruct (comp_deep_normal_whnf_lambda_inv hr _ _ _ _ _ _ eq_refl hresR)
    as [na' [Dom' [Cod' [hDom' [hCod' [hBodyR
      [-> [-> [er' [wS' [eS' [resDom' [resCod' resBody']]]]]]]]]]]]].
  subst r r0.
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  pose proof (typing_retype_sort_eqb wfΣ wS
    (normal_sort_eqb_sym Σ _ _ eA0) hA0) as hA.
  pose proof (typing_retype_sort_eqb wfΣ wS'
    (normal_sort_eqb_sym Σ _ _ eB0) hB0) as hB.
  apply andb_true_iff in e as [ePi eBody].
  apply andb_true_iff in ePi as [e0 eCod].
  apply andb_true_iff in e0 as [e1 eDom].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (inversion_Prod_codom hA) as tCod.
  pose proof (inversion_Prod_codom hB) as tCod'.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (typing_wf_local tCod') as hwR.
  pose proof (All_local_env_tip hwL).2 as hj.
  pose proof (All_local_env_tip hwR).2 as hj'.
  pose proof (conv_boundary_vass_typ hj) as hDomS.
  assert (hDom'S : typing Σ Γ Dom' (tSort sa)).
  { eapply (typing_retype_sort_eqb wfΣ); [exact (typing_wf_sort wfΣ hDomS)|
      exact eSA|].
    exact (normal_ctx_bridge_typing wfΣ hm (conv_boundary_vass_typ hj')). }
  pose proof (hDomain Γ Δ Dom Dom' _ _ _ hm hDom hDom'
    hDomS (conv_boundary_vass_typ hj') eDom resDom resDom' _ hDomS hDom'S)
    as cDom.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR eRel' cDom eSA) as hmBody.
  assert (hCod'S : typing Σ (Γ ,, vass na sa Dom) Cod' (tSort sb)).
  { eapply (typing_retype_sort_eqb wfΣ); [exact (typing_wf_sort wfΣ tCod)|
      exact eSB|].
    exact (normal_ctx_bridge_typing wfΣ hmBody tCod'). }
  pose proof (hCodomain _ _ Cod Cod' _ _ _ hmBody hCod hCod' tCod tCod' eCod
    resCod resCod' _ tCod hCod'S) as cCod.
  pose proof (comp_eta_expansion_typing hA htA) as tBodyL.
  pose proof (comp_eta_expansion_typing hB huB) as tBodyR.
  pose proof (normal_ctx_bridge_typing wfΣ hmBody tBodyR) as tActual.
  assert (tActualL : typing Σ (Γ ,, vass na sa Dom)
    (tApp na' domain_sort codomain_sort (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod).
  { eapply type_Cumul; [exact tActual|exact tCod|now apply cumul_Sym]. }
  pose proof (hBody _ _ _ _ Cod Cod' _ _ _ _ _ Cod
    hmBody hBodyL hBodyR (comp_sorted_at_here tCod) (comp_sorted_at_here tCod')
    tBodyL tBodyR eBody resBody resBody' tBodyL tActualL) as cBody.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as tgΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm hB) as tPiΓ.
  pose proof (normal_lambda_eta_from_components wfΣ Γ na na' sa sb _ _
    Dom Dom' Cod Cod' f g s s' htA tgΓ hA tPiΓ tCod
    eRel' eSA eSB cDom cCod tActual cBody) as cFin.
  exact (hNarrow Γ Conv f g (tProd na sa sb Dom Cod) T cFin hT huT).
Qed.

(** ** The neutral level

    Three of the nine neutral nodes: a variable, a constant and an application.
    The six that are left, a projection, the three case nodes and a fixed point,
    all consume the argument, spine, context, branches or mfix levels, which are
    a level of their own and are not built yet.

    [dn_neutral_red] needs no node of its own.  It changes the type a neutral
    judgement records and leaves the term and the form alone, and the property
    concludes at a target type rather than at the recorded one, so each
    inversion below simply walks through it. *)
(** A reduction of a stored type retypes whatever the source types. *)
Lemma comp_red_retype {Γ A A' s} (h : deep_red_type Σ Γ A A' s) :
  comp_residuals h -> forall g, typing Σ Γ g A -> typing Σ Γ g A'.
Proof.
  intros hres g hg.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hg) as [s0 hA].
  destruct (comp_deep_red_type_conv h hres hA) as [hA' c].
  eapply type_Cumul; [exact hg|exact hA'|exact (cumul_of_conv c)].
Qed.

Lemma comp_principal_head {Γ t A} :
  head_type Σ Γ t A -> typing Σ Γ t A -> comp_principal Γ t A.
Proof.
  intros hh ht U hU.
  destruct (typing_head_chain hU) as [H [hh' ch]].
  pose proof (head_type_unique wfΣ hh' hh) as e. subst H.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [r hr].
  destruct (chain_collapse wfΣ hSorts ch hr) as [S [hl c]].
  exact (S; (r; (hr, (hl, c)))).
Qed.

Lemma comp_principal_red {Γ t A A' s} (h : deep_red_type Σ Γ A A' s) :
  comp_residuals h -> comp_principal Γ t A -> comp_principal Γ t A'.
Proof.
  intros hres hp U hU.
  destruct (hp U hU) as [S [r [hr [hl c]]]].
  destruct (comp_deep_red_type_conv h hres hr) as [hr' cA].
  pose proof (cumul_typing wfΣ _ _ _ _ _ c).1 as hAS.
  pose proof (conv_retype_sort_leqb (typing_wf_local hr)
    (typing_wf_sort wfΣ hAS) (typing_wf_sort wfΣ hr)
    (proj2 (normal_sort_leqb_spec _ _ _) hl)
    (cumul_Sym typing Σ Γ Conv _ _ _ cA)) as cA'.
  exists S, r. refine (hr', (hl, _)).
  exact (cumul_Trans typing Σ Γ Cumul _ _ _ _ (typing_closed_context hr)
    (cumul_of_conv cA') c).
Qed.

Definition comp_neutral_atom_property {j} (h : normal_derivation Σ j) : Type :=
  (match j return normal_derivation Σ j -> Type with
  | nj_neutral Γ t n A s => fun h =>
      comp_residuals h ->
      (forall i, n = nfRel i -> (t = tRel i) ×
        (wf_local Σ Γ -> typing Σ Γ t A × comp_principal Γ t A)) ×
      (forall c nu, n = nfConst c nu ->
        ∑ u, (t = tConst c u) × (nu = normal_instance u) ×
          (wf_local Σ Γ -> typing Σ Γ t A × comp_principal Γ t A))
  | _ => fun _ => unit
  end) h.

Lemma normal_derivation_comp_neutral_atom {j} (h : normal_derivation Σ j) :
  comp_neutral_atom_property h.
Proof.
  induction h; cbn [comp_neutral_atom_property comp_residuals] in *;
    try exact tt; intros hres.
  all: try (split; intros; congruence).
  - split; [|intros; congruence].
    intros i0 ei. injection ei as <-. split; [reflexivity|].
    intro hw. assert (ht : typing Σ Γ (tRel i) (lift0 (S i) (decl_type decl)))
      by (eapply type_Rel; eassumption).
    exact (ht, comp_principal_head (head_Rel _ _ _ _ ltac:(eassumption)) ht).
  - split; [intros ? ec; congruence|].
    intros cc nn ec. injection ec as ec1 ec2. subst cc nn.
    exists u. refine (eq_refl, (eq_refl, _)).
    intro hw. assert (ht : typing Σ Γ (tConst c u) (cst_type decl)@[u])
      by (eapply type_Const; eassumption).
    exact (ht, comp_principal_head (head_Const _ _ _ _ _ ltac:(eassumption)) ht).
  - destruct hres as [r1 r2]. destruct (IHh1 r1) as [hR hC]. split.
    + intros i ei. destruct (hR i ei) as [-> ht]. split; [reflexivity|].
      intro hw. destruct (ht hw) as [ht0 hp0].
      exact (comp_red_retype h2 r2 _ ht0, comp_principal_red h2 r2 hp0).
    + intros c nu ei. destruct (hC c nu ei) as [u0 [-> [enu ht]]].
      exists u0. refine (eq_refl, (enu, _)).
      intro hw. destruct (ht hw) as [ht0 hp0].
      exact (comp_red_retype h2 r2 _ ht0, comp_principal_red h2 r2 hp0).
Qed.

Theorem comp_neutral_rel_comparison {i} : CompNeutralComparisonAt (nfRel i).
Proof.
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply Nat.eqb_eq in e. subst index.
  destruct ((normal_derivation_comp_neutral_atom ht hresL).1 i eq_refl)
    as [et htA].
  destruct ((normal_derivation_comp_neutral_atom hu hresR).1 i eq_refl)
    as [eu huA].
  subst t u.
  exists (tRel i), (tRel i).
  refine ((htA (typing_wf_local htT)).1, ((htA (typing_wf_local htT)).2,
    (_, (_, _)))); intros U hU; now apply cumul_Refl.
Qed.

Theorem comp_neutral_const_comparison {c nu} :
  CompNeutralComparisonAt (nfConst c nu).
Proof.
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [ec ei].
  apply eqb_eq in ec. subst name.
  destruct ((normal_derivation_comp_neutral_atom ht hresL).2 c nu eq_refl)
    as [uu [-> [-> htA]]].
  destruct ((normal_derivation_comp_neutral_atom hu hresR).2 c m eq_refl)
    as [vv [-> [-> huA]]].
  apply normal_instance_eqb_spec in ei.
  destruct (conv_boundary_Const_consistent htT) as [declU [hdU cu]].
  destruct (conv_boundary_Const_consistent huT) as [declV [hdV cv]].
  assert (declV = declU) as ->.
  { pose proof hdU as hdUg. pose proof hdV as hdVg.
    unshelve eapply declared_constant_to_gen in hdUg, hdVg; tea.
    exact (declared_constant_inj declV declU hdVg hdUg). }
  assert (cConst : cumulSpec0 typing Σ Γ Conv (tConst c uu) (tConst c vv)
    declU.(cst_type)@[uu]).
  { eapply cumul_Const; [exact (typing_wf_local htT)|exact hdU|exact cu|
      exact cv|exact ei]. }
  exists (tConst c uu), (tConst c vv).
  refine ((htA (typing_wf_local htT)).1, ((htA (typing_wf_local htT)).2,
    (_, (_, _)))); intros U hU; try now apply cumul_Refl.
  exact (conv_retarget_head (wfΣ := wfΣ) (head_Const _ _ _ _ _ hdU) hU cConst).
Qed.

Lemma comp_red_prod_inv {Γ na sA sB A B v} :
  normal_derivation Σ (nj_red Γ (tProd na sA sB A B) v) ->
  v = tProd na sA sB A B.
Proof.
  assert (hnp : forall args t, (forall na sA sB A B, t <> tProd na sA sB A B) ->
    forall na sA sB A B, mkApps t args <> tProd na sA sB A B).
  { induction args as [|u us ih]; intros t ht; [exact ht|].
    cbn [mkApps]. apply ih. intros; unfold mkApp; discriminate. }
  intro h. depelim h; [reflexivity|].
  match goal with H : normal_derivation _ (nj_step _ _ _) |- _ =>
    depelim H end;
  match goal with H : tProd _ _ _ _ _ = mkApps _ _ |- _ =>
    exfalso; symmetry in H; revert H; apply hnp; intros; discriminate end.
Qed.

(** A product's type derivation records the product's own annotations. *)
Lemma comp_deep_type_prod_inv {Γ na sA sB A B r sa sb nA nB S}
    (h : deep_type Σ Γ (tProd na sA sB A B) (nfProd r sa sb nA nB) S) :
  comp_residuals h ->
  (sa = sA) × (sb = sB) × (na.(binder_relevance) = r) ×
  ∑ (hA : deep_type Σ Γ A nA sA) (hB : deep_type Σ (Γ ,, vass na sA A) B nB sB),
    comp_residuals hA × comp_residuals hB.
Proof.
  intro res.
  destruct (comp_deep_type_split h res) as [P [hr [hw [rr rw]]]].
  assert (eP : P = tProd na sA sB A B).
  { clear -hr. unfold deep_red_type in hr. depelim hr.
    match goal with H : normal_derivation _ (nj_red _ _ _) |- _ =>
      exact (comp_red_prod_inv H) end. }
  subst P.
  destruct (comp_deep_type_whnf_product_inv hw _ _ _ _ _ eq_refl rw)
    as [na0 [A0 [B0 [hA [hB [e [er [_ [rA rB]]]]]]]]].
  injection e as e1 e2 e3 e4 e5. subst.
  split; [reflexivity|split; [reflexivity|split; [first [reflexivity|assumption]|]]].
  exists hA, hB. exact (rA, rB).
Qed.

Definition comp_neutral_app_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall r sa sb nf nDom nCod nArg,
      n = nfApp r sa sb nf nDom nCod nArg -> comp_residuals h ->
      ∑ na sA sB A B f a na' A' B' S nA nB
        (hf : deep_neutral Σ Γ f nf (tProd na' sa sb A' B') S)
        (hA' : deep_type Σ Γ A' nDom sa)
        (hB' : deep_type Σ (Γ ,, vass na' sa A') B' nCod sb)
        (hA : deep_type Σ Γ A nA sA)
        (hB : deep_type Σ (Γ ,, vass na sA A) B nB sB)
        (ha : deep_normal Σ Γ a nArg A nA sA),
        (t = tApp na sA sB A B f a) × (na'.(binder_relevance) = r) ×
        (normal_form_leqb Σ (nfProd r sa sb nDom nCod)
          (nfProd na.(binder_relevance) sA sB nA nB) = true) ×
        (forall x, typing Σ Γ x (B' {0 := a}) -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x (B' {0 := a}) -> comp_principal Γ x T) ×
        (forall s0, typing Σ Γ (B' {0 := a}) (tSort s0) ->
          typing Σ Γ T (tSort s0)) ×
        comp_residuals hf × comp_residuals hA' × comp_residuals hB' ×
        comp_residuals hA × comp_residuals hB × comp_residuals ha
  | _ => unit
  end.

Lemma comp_neutral_app_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_app_inv_property h.
Proof.
  induction h; cbn [comp_neutral_app_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? ? ? ? ? en; discriminate en).
  - (* the application node *)
    intros rI saI sbI nfI nDomI nCodI nArgI en.
    injection en as er esa esb enf enD enC enA.
    subst rI saI sbI nfI nDomI nCodI nArgI.
    intros [r1 [r6 [r7 [r8 [r9 [r11 r12]]]]]].
    destruct (comp_deep_type_prod_inv h3 r7)
      as [-> [-> [er [hA' [hB' [rA' rB']]]]]].
    exists na, sA, sB, A, B, f, a, na', A', B', S, nA, nB, h2, hA', hB',
      h4, h5, h6.
    refine (eq_refl, (er, (_, (fun x hx => hx, (fun x hx => hx, (fun s0 hs => hs,
      (r6, (rA', (rB', (r8, (r9, r11))))))))))).
    exact e2.
  - (* a reduction of the stored type keeps the form *)
    intros rI saI sbI nfI nDomI nCodI nArgI en [r1 r2].
    destruct (IHh1 rI saI sbI nfI nDomI nCodI nArgI en r1)
      as [xna [xsA [xsB [xA [xB [xf [xa [xna' [xA' [xB' [xS [xnA [xnB
        [xhf [xhA' [xhB' [xhA [xhB [xha [et [er [el [rt [rp [rs rest]]]]]]]]]]]]]]]]]]]]]]]]].
    exists xna, xsA, xsB, xA, xB, xf, xa, xna', xA', xB', xS, xnA, xnB, xhf,
      xhA', xhB', xhA, xhB, xha.
    refine (et, (er, (el, (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
      (fun x hx => comp_principal_red h2 r2 (rp x hx), (_, rest)))))).
    intros s0 hs. exact (comp_deep_red_type_conv h2 r2 (rs s0 hs)).1.
Qed.

(** One side of an application node: the head's product against the node's
    own annotation, from the structural order the node records.  Everything
    happens in the node's context. *)
Lemma comp_wf_vass {Γ Δ na s A B} :
  wf_local Σ (Δ ,, vass na s B) ->
  typing Σ Γ A (tSort s) -> wf_local Σ (Γ ,, vass na s A).
Proof.
  intros hw h. apply All_local_env_tip in hw as [_ hj].
  destruct hj as [_ [s0 [_ [es hr]]]]. cbn in es, hr. subst s0.
  apply localenv_cons_abs; [exact (typing_wf_local h)|].
  exact (tt, (_; (h, conj eq_refl hr))).
Qed.

(** A node against a head product whose forms it extends: the head is read
    in [Γ], the node in a bridged [Δ], and everything is concluded in [Γ]. *)
Lemma comp_app_node_side {Γ Δ na sA sB A B na' sa sb A' B' nDom nCod nA nB r}
    (hA' : deep_type Σ Γ A' nDom sa)
    (hB' : deep_type Σ (Γ ,, vass na' sa A') B' nCod sb)
    (hA : deep_type Σ Δ A nA sA)
    (hB : deep_type Σ (Δ ,, vass na sA A) B nB sB) :
  CompTypeComparisonAt nDom -> CompTypeCumulAt nCod ->
  normal_ctx_bridge Σ Γ Δ ->
  na'.(binder_relevance) = r ->
  normal_form_leqb Σ (nfProd r sa sb nDom nCod)
    (nfProd na.(binder_relevance) sA sB nA nB) = true ->
  comp_residuals hA' -> comp_residuals hB' ->
  comp_residuals hA -> comp_residuals hB ->
  typing Σ Γ A' (tSort sa) -> typing Σ (Γ ,, vass na' sa A') B' (tSort sb) ->
  typing Σ Δ A (tSort sA) -> typing Σ (Δ ,, vass na sA A) B (tSort sB) ->
  eq_binder_annot na' na × compare_sort Σ Conv sa sA ×
  compare_sort Σ Cumul sb sB ×
  cumulSpec0 typing Σ Γ Conv A' A (tSort sa) ×
  typing Σ (Γ ,, vass na sA A) B' (tSort sb) ×
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Cumul B' B (tSort sB) ×
  normal_sort_eqb Σ sa sA = true.
Proof.
  intros hDom hCod hm er e rA' rB' rA rB hA'T hB'T hATΔ hBT.
  cbn [normal_form_leqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (typing_wf_local hA'T) as hwΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm hATΔ) as hAT.
  pose proof (typing_wf_sort wfΣ hA'T) as wsa.
  pose proof (typing_wf_sort wfΣ hAT) as wsA.
  pose proof (typing_wf_sort wfΣ hB'T) as wsb.
  pose proof (typing_wf_sort wfΣ hBT) as wsB.
  pose proof (typing_retype_sort_eqb wfΣ wsa eSA hAT) as hAsa.
  pose proof (hDom Γ Δ A' A nA sa sA hm hA' hA
    hA'T hATΔ eA rA' rA (tSort sa) hA'T hAsa) as cA.
  assert (ena : eq_binder_annot na' na).
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm
    (typing_wf_local hB'T) (typing_wf_local hBT) ena cA eSA) as hmBA.
  assert (cAs : cumulSpec0 typing Σ Γ Conv A A' (tSort sA)).
  { exact (conv_retype_sort_eqb hwΓ wsA wsa (normal_sort_eqb_sym Σ _ _ eSA)
      (cumul_Sym _ _ _ _ _ _ _ cA)). }
  pose proof (normal_ctx_bridge_vass wfΣ (normal_ctx_bridge_refl hwΓ)
    (comp_wf_vass (typing_wf_local hBT) hAT) (typing_wf_local hB'T)
    (RelationClasses.symmetry ena)
    cAs (normal_sort_eqb_sym Σ _ _ eSA)) as hmAB.
  pose proof (typing_retype_sort_leqb wfΣ wsB eSB hB'T) as hB'sB.
  pose proof (hCod _ _ B' B nB sb sB hmBA hB' hB hB'T hBT eB rB' rB
    (tSort sB) hB'sB (normal_ctx_bridge_typing wfΣ hmBA hBT)) as cB0.
  refine (ena, (_, (_, (cA, (normal_ctx_bridge_typing wfΣ hmAB hB'T,
    (normal_ctx_bridge_cumul wfΣ hmAB cB0, eSA)))))).
  - now apply normal_sort_eqb_spec.
  - now apply normal_sort_leqb_spec.
Qed.

(** The representatives of two application nodes, from those of their heads,
    as [app_node_comparison_core] builds them for certificates. *)
Lemma comp_app_node_core {Γ Δ nArg mArg
     na sA sB A B a na' sa sb A' B' nAa f1 fo S
     nb sC sD C D b nCa g1 go} :
  CompNormalComparisonAt nArg ->
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ nArg mArg = true ->
  eq_binder_annot na' na -> compare_sort Σ Conv sa sA ->
  compare_sort Σ Cumul sb sB ->
  cumulSpec0 typing Σ Γ Conv A' A (tSort sa) ->
  typing Σ (Γ ,, vass na sA A) B' (tSort sb) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Cumul B' B (tSort sB) ->
  typing Σ Γ (tProd na' sa sb A' B') (tSort S) ->
  forall (ha : deep_normal Σ Γ a nArg A nAa sA),
  comp_residuals ha ->
  typing Σ Γ A (tSort sA) -> typing Σ Γ a A ->
  eq_binder_annot na' nb -> compare_sort Σ Conv sa sC ->
  compare_sort Σ Cumul sb sD ->
  cumulSpec0 typing Σ Γ Conv A' C (tSort sa) ->
  typing Σ (Γ ,, vass nb sC C) B' (tSort sb) ->
  cumulSpec0 typing Σ (Γ ,, vass nb sC C) Cumul B' D (tSort sD) ->
  forall (hb : deep_normal Σ Δ b mArg C nCa sC),
  comp_residuals hb ->
  typing Σ Δ C (tSort sC) -> typing Σ Δ b C ->
  typing Σ Γ f1 (tProd na' sa sb A' B') ->
  (forall U, typing Σ Γ fo U -> cumulSpec0 typing Σ Γ Conv fo f1 U) ->
  (forall U, typing Σ Γ go U -> cumulSpec0 typing Σ Γ Conv go g1 U) ->
  (forall U, typing Σ Γ f1 U -> cumulSpec0 typing Σ Γ Conv f1 g1 U) ->
  typing Σ Γ (tApp na' sa sb A' B' f1 a) (B'{0 := a})
  × (forall U, typing Σ Γ (tApp na sA sB A B fo a) U ->
       cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B fo a)
         (tApp na' sa sb A' B' f1 a) U)
  × (forall U, typing Σ Γ (tApp nb sC sD C D go b) U ->
       cumulSpec0 typing Σ Γ Conv (tApp nb sC sD C D go b)
         (tApp na' sa sb A' B' g1 b) U)
  × (forall U, typing Σ Γ (tApp na' sa sb A' B' f1 a) U ->
       cumulSpec0 typing Σ Γ Conv (tApp na' sa sb A' B' f1 a)
         (tApp na' sa sb A' B' g1 b) U).
Proof.
  intros hArgument hm eArg ena csA csB cA hBA cB hP ha ra hAs haT
    enaR csAC csBD cAC hBC cBD hb rb hCs hbT hf1 Hf Hg Hfg.
  destruct (inversion_tProd (wfΣ := wfΣ) hP) as [hjP hBP].
  pose proof (conv_boundary_vass_typ hjP) as hA'T.
  pose proof (typing_wf_sort wfΣ hA'T) as wsa.
  pose proof (typing_wf_sort wfΣ hBP) as wsb.
  (* both arguments, at the left head's domain *)
  assert (haA' : typing Σ Γ a A').
  { eapply type_Cumul; [exact haT|exact hA'T|].
    exact (cumul_Sym _ _ _ _ _ _ _ cA). }
  pose proof (normal_ctx_bridge_typing wfΣ hm hbT) as hbΓ.
  assert (hbA' : typing Σ Γ b A').
  { eapply type_Cumul; [exact hbΓ|exact hA'T|].
    exact (cumul_Sym _ _ _ _ _ _ _ cAC). }
  pose proof (hArgument Γ Δ a b A C mArg nAa nCa sA sC A' hm ha hb
    (comp_sorted_at_here hAs) (comp_sorted_at_here hCs) haT hbT eArg ra rb
    haA' hbA') as cab.
  (* the right head, at the left head's product *)
  pose proof (Hfg _ hf1) as cfg.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cfg).2 as hg1.
  split; [|split; [|split]].
  - eapply type_App; [exact hjP|exact hBP|exact hf1|exact haA'].
  - intros U hU.
    exact (app_node_representative (wfΣ := wfΣ) ena csA csB cA hBA cB hP
      hf1 Hf U hU).
  - intros U hU.
    exact (app_node_representative (wfΣ := wfΣ) enaR csAC csBD cAC hBC cBD
      hP hg1 Hg U hU).
  - intros U hU.
    eapply conv_retarget_head; [exact (head_App _ _ _ _ _ _ _ _ _)|exact hU|].
    eapply (cumul_App typing Σ Γ Conv na' na' f1 g1 a b A' A' B' B' sa sa sb sb);
      [reflexivity|apply compare_sort_refl|exact wsa|apply compare_sort_refl
      |exact wsb|exact hjP|exact (cumul_Refl typing Σ Γ Conv A' _ hA'T)
      |exact (cumul_Refl typing Σ _ Conv B' _ hBP)|exact cfg|exact cab].
Qed.


(** An application: the head's representatives, extended by the node built
    at the head's product.  The node's own annotation is related to that
    product by the structural order the derivation records. *)
Theorem comp_neutral_app_comparison {r sa sb nf nDom nCod nArg} :
  CompTypeComparisonAt nDom -> CompTypeComparisonAt nCod ->
  CompTypeCumulAt nCod ->
  CompNeutralComparisonAt nf -> CompNormalComparisonAt nArg ->
  CompNeutralComparisonAt (nfApp r sa sb nf nDom nCod nArg).
Proof.
  intros hDomain hCodomain hCodCumul hFun hArgument
    Γ Δ t u T0 T0' s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_neutral_app_inv ht _ _ _ _ _ _ _ eq_refl hresL)
    as [na [sA [sB [A [B [f [a [na' [A' [B' [S [nA [nB
      [hf [hA' [hB' [hA [hB [ha
      [-> [er [el [rt [rp [_ [rf [rA' [rB' [rA [rB ra]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (comp_neutral_app_inv hu _ _ _ _ _ _ _ eq_refl hresR)
    as [nb [sC [sD [C [D [g [b [nb' [C' [D' [S2 [mA [mB
      [hg [hC' [hD' [hC [hD [hb
      [-> [er' [el' [_ [_ [rus [rg [rC' [rD' [rC [rD rb]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  apply andb_true_iff in e as [e0 eArg].
  apply andb_true_iff in e0 as [e1 eCod].
  apply andb_true_iff in e1 as [e2 eDom].
  apply andb_true_iff in e2 as [e3 eFun].
  apply andb_true_iff in e3 as [e4 eSB].
  apply andb_true_iff in e4 as [eRel eSA].
  apply eqb_eq in eRel. subst r0.
  destruct (inversion_App_parts htT) as (hj & hBty & hfT & haT).
  destruct (inversion_App_parts huT) as (hj' & hDty & hgT & hbT).
  (* the heads *)
  destruct (hFun Γ Δ f g _ _ _ _ _ _ _ hm hf hg eFun hfT hgT rf rg)
    as [f1 [g1 [hf1 [_ [Hf [Hg Hfg]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf1) as [SP hP].
  destruct (inversion_tProd (wfΣ := wfΣ) hP) as [hjP hBP].
  (* each node against its head's product *)
  destruct (comp_app_node_side hA' hB' hA hB hDomain hCodCumul
    (normal_ctx_bridge_refl (typing_wf_local hfT)) er el
    rA' rB' rA rB (conv_boundary_vass_typ hjP) hBP
    (conv_boundary_vass_typ hj) hBty)
    as [ena [csA [csB [cA [hBA [cB _]]]]]].
  assert (elR : normal_form_leqb Σ (nfProd r sa sb nDom nCod)
    (nfProd nb.(binder_relevance) sC sD mA mB) = true).
  { eapply normal_form_leqb_trans; [|exact el'].
    apply normal_form_eqb_leqb. cbn [normal_form_eqb].
    rw eqb_refl eSA eSB eDom eCod. reflexivity. }
  destruct (comp_app_node_side hA' hB' hC hD hDomain hCodCumul hm er elR
    rA' rB' rC rD (conv_boundary_vass_typ hjP) hBP
    (conv_boundary_vass_typ hj') hDty)
    as [enaR [csAC [csBD [cAC [hBC [cBD _]]]]]].
  destruct (comp_app_node_core hArgument hm eArg ena csA csB cA hBA cB hP
    ha ra (conv_boundary_vass_typ hj) haT
    enaR csAC csBD cAC hBC cBD hb rb
    (conv_boundary_vass_typ hj') hbT hf1 Hf Hg Hfg)
    as [htRep [HL [HR HLR]]].
  eexists _, _.
  exact (rt _ htRep, (rp _ (comp_principal_head (head_App _ _ _ _ _ _ _ _ _)
    htRep), (HL, (HR, HLR)))).
Qed.

(** ** The argument level

    An argument list is walked along a TELESCOPE, and each argument is compared
    by the comparison soundness of its own form.  What the certificate reads off
    each argument's derivation, the typing of the argument and the sorting of
    its type at the sort the telescope's declaration records, has to be supplied
    here, and [ctx_inst] does not carry the sortings: its predicate does not see
    the declaration's sort.  So the walk below carries both, and it is what a
    consumer builds from the declared telescope it eliminates. *)
Inductive comp_args_typing (Γ : context) : list term -> context -> Type :=
| cat_nil : comp_args_typing Γ [] []
| cat_ass na s A a args Δ :
    typing Σ Γ A (tSort s) -> typing Σ Γ a A ->
    comp_args_typing Γ args (subst_telescope [a] 0 Δ) ->
    comp_args_typing Γ (a :: args) (vass na s A :: Δ)
| cat_def na s b A args Δ :
    comp_args_typing Γ args (subst_telescope [b] 0 Δ) ->
    comp_args_typing Γ args (vdef na s b A :: Δ).
Derive Signature for comp_args_typing.

(** Forgetting the sortings gives back the walk the congruences ask for. *)
Lemma comp_args_typing_ctx_inst {Γ args Ξ} :
  comp_args_typing Γ args Ξ -> ctx_inst (typing Σ) Γ args Ξ.
Proof.
  intro h. induction h.
  - constructor.
  - constructor; [eassumption|exact IHh].
  - constructor. exact IHh.
Qed.

(** The walk a consumer builds: a declared telescope's own well formedness
    supplies each declaration's sorting, and the instantiation supplies the
    arguments' typings.  The bookkeeping is the one [PCUICCtxInst] uses for
    telescopes, a substitution accumulated as the telescope is consumed from
    its outer end. *)
Lemma comp_args_typing_aux (tel : context) :
  forall Γ Δ ss args,
    wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
    subslet Σ Γ ss Δ ->
    ctx_inst (typing Σ) Γ args (subst_telescope ss 0 tel) ->
    comp_args_typing Γ args (subst_telescope ss 0 tel).
Proof.
  induction tel as [|[na [b|] T sd] tel ih];
    intros Γ Δ ss args hw hsub hc.
  - cbn in hc |- *. depelim hc. constructor.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (unlift_TermTyp hj) as hwb.
    pose proof (substitution (Δ := []) hsub hwb) as hbs. cbn in hbs.
    assert (hsub' : subslet Σ Γ (subst0 ss b :: ss) (Δ ,, vdef na sd b T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vdef na sd b T) (subst0 ss b :: ss) args hw hsub' hc)
      as ihres.
    rw subst_telescope_cons. cbn. constructor.
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel). exact ihres.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    destruct hj as [_ (sd' & hT & es & rel)]. cbn in es. subst sd'.
    pose proof (substitution (Δ := []) hsub hT) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (i :: ss) (Δ ,, vass na sd T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [i] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vass na sd T) (i :: ss) inst hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|eassumption|].
    rw -(subst_app_telescope [i] ss 0 tel). exact ihres.
Qed.

Lemma comp_args_typing_of_ctx_inst {Γ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  comp_args_typing Γ args (List.rev Ξ).
Proof.
  intros hw hc.
  pose proof (comp_args_typing_aux (List.rev Ξ) Γ [] [] args) as h.
  rw subst_telescope_empty List.rev_involutive in h.
  cbn in h. apply h; [exact hw| |exact hc]. constructor.
Qed.

(** The two telescopes the eliminators walk, as instances of that
    construction.  A node's own typing is what supplies the instantiation, so
    this is all a consumer needs besides it. *)
Corollary comp_args_typing_ind_telescope {Γ i mdecl idecl u args} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  comp_args_typing Γ args (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros hw hd hu hc.
  exact (comp_args_typing_of_ctx_inst (conv_boundary_ind_telescope hw hd hu).1 hc).
Qed.

Corollary comp_args_typing_cstr_telescope {Γ i k md id cd u args} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  comp_args_typing Γ args (List.rev (cstr_telescope i md cd u)).
Proof.
  intros hw hd hu hc.
  exact (comp_args_typing_of_ctx_inst (conv_boundary_cstr_telescope hw hd hu) hc).
Qed.

(** The form of an argument list is a list of forms, one per argument, each of
    which has to be compared soundly in its own right. *)
Fixpoint comp_args_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail =>
      CompNormalComparisonAt head × comp_args_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_args_nil_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ args _ n => args = [] -> n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_comp_args_nil {j} (h : normal_derivation Σ j) :
  comp_args_nil_property j.
Proof.
  induction h; cbn [comp_args_nil_property] in *; try exact tt.
  - intros _. reflexivity.
  - intro enil. discriminate enil.
  - exact IHh.
Qed.

Lemma comp_args_nil_form {Γ Ξ n} : deep_args Σ Γ [] Ξ n -> n = nfNil.
Proof. intro h. exact (normal_derivation_comp_args_nil h eq_refl). Qed.

(** The joint inversion of the derivation and the walk at a non-empty argument
    list.  The two are peeled TOGETHER, so the type and the sort the walk
    supplies are the ones the derivation records, which is what the normal
    comparison of the argument needs.  Letting the telescope hold definitions
    is why this is one inversion and not two: a definition consumes a
    declaration without consuming an argument, in both walks at once. *)
Definition comp_args_cons_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_args Γ args Ξ n =>
      forall a rest, args = a :: rest -> comp_args_typing Γ args Ξ ->
        comp_residuals h ->
        ∑ nhead nrest A nA s Ξ' (ha : deep_normal Σ Γ a nhead A nA s)
          (hrest : deep_args Σ Γ rest Ξ' nrest),
          (n = nfCons nhead nrest) ×
          typing Σ Γ A (tSort s) × typing Σ Γ a A ×
          comp_args_typing Γ rest Ξ' ×
          comp_residuals ha × comp_residuals hrest
  | _ => unit
  end.

Lemma normal_derivation_comp_args_cons {j} (h : normal_derivation Σ j) :
  comp_args_cons_property h.
Proof.
  induction h; cbn [comp_args_cons_property comp_residuals] in *; try exact tt.
  - intros a rest ea. discriminate ea.
  - intros a0 rest ea hw [_ [r2 r3]]. injection ea as <- <-. depelim hw.
    exists na', nargs, A, nA, s, (subst_telescope [a] 0 Δ), h2, h3.
    exact (eq_refl, (t, (t0, (hw, (r2, r3))))).
  - intros a rest ea hw r1. depelim hw.
    exact (IHh a rest ea hw r1).
Qed.

Lemma comp_args_cons_parts {Γ args Ξ n a rest}
    (h : deep_args Σ Γ args Ξ n) :
  args = a :: rest -> comp_args_typing Γ args Ξ -> comp_residuals h ->
  ∑ nhead nrest A nA s Ξ' (ha : deep_normal Σ Γ a nhead A nA s)
    (hrest : deep_args Σ Γ rest Ξ' nrest),
    (n = nfCons nhead nrest) ×
    typing Σ Γ A (tSort s) × typing Σ Γ a A ×
    comp_args_typing Γ rest Ξ' ×
    comp_residuals ha × comp_residuals hrest.
Proof.
  intros ea hw hres.
  exact (normal_derivation_comp_args_cons h a rest ea hw hres).
Qed.

(** The walk: two argument lists whose forms agree are compared pairwise, each
    pair at any type its left member has. *)
Theorem comp_args_pairwise {Γ Δ args args' Ξ Ξ' n m}
    (hn : deep_args Σ Γ args Ξ n) (hn' : deep_args Σ Δ args' Ξ' m) :
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args Ξ -> comp_args_typing Δ args' Ξ' ->
  comp_residuals hn -> comp_residuals hn' ->
  All2 (fun a b => forall T, typing Σ Γ a T -> typing Σ Γ b T ->
    cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  induction args as [|a rest ih] in args', Ξ, Ξ', n, m, hn, hn' |- *;
    intros hm e hsound hw hw' hres hres'; destruct args' as [|b rest'].
  - constructor.
  - exfalso.
    pose proof (comp_args_nil_form hn) as ->.
    destruct (comp_args_cons_parts hn' eq_refl hw' hres')
      as [nb [mrest [B [mB [sb [Θ' [hb [hrest' [-> _]]]]]]]]].
    discriminate e.
  - exfalso.
    pose proof (comp_args_nil_form hn') as ->.
    destruct (comp_args_cons_parts hn eq_refl hw hres)
      as [na [nrest [A [nA [sa [Θ [ha [hrest [-> _]]]]]]]]].
    discriminate e.
  - destruct (comp_args_cons_parts hn eq_refl hw hres)
      as [na [nrest [A [nA [sa [Θ [ha [hrest
        [-> [hAs [haA [hwrest [resa resrest]]]]]]]]]]]]].
    destruct (comp_args_cons_parts hn' eq_refl hw' hres')
      as [nb [mrest [B [mB [sb [Θ' [hb [hrest'
        [-> [hBs [hbB [hwrest' [resb resrest']]]]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    cbn [comp_args_comparison_sound] in hsound.
    destruct hsound as [hhead htail].
    constructor.
    + intros T hT hbT.
      exact (hhead Γ Δ a b A B nb nA mB sa sb T hm ha hb
        (comp_sorted_at_here hAs) (comp_sorted_at_here hBs) haA hbB eh
        resa resb hT hbT).
    + exact (ih rest' Θ Θ' nrest mrest hrest hrest' hm et htail
        hwrest hwrest' resrest resrest').
Qed.

(** The two forms the congruences want, built with the certificate
    development's assemblers, which take only a walk and a pairwise relation and
    so needed no change. *)
Corollary comp_args_cumul_ctx_inst {c decl u v Θ Γ Δ args args' n m}
    (hn : deep_args Σ Γ args (List.rev Θ@[u]) n)
    (hn' : deep_args Σ Δ args' (List.rev Θ@[v]) m) :
  lookup_env Σ.1 c = Some decl ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ Γ ->
  wf_local (Σ.1, universes_decl_of_decl decl) Θ ->
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args (List.rev Θ@[u]) ->
  comp_args_typing Δ args' (List.rev Θ@[v]) ->
  comp_residuals hn -> comp_residuals hn' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (List.rev Θ@[u]).
Proof.
  intros look cu cv hcmp wfΓ hwΘ hm e hsound hw hw' hres hres'.
  exact (cumul_ctx_inst_instances_of_pairs (wfΣ := wfΣ) look cu cv hcmp wfΓ
    hwΘ (comp_args_typing_ctx_inst hw)
    (normal_ctx_bridge_ctx_inst wfΣ hm (comp_args_typing_ctx_inst hw'))
    (comp_args_pairwise hn hn' hm e hsound hw hw' hres hres')).
Qed.

(** The same at a constructor's telescope, whose two halves are instantiated
    separately. *)
Corollary comp_args_cumul_ctx_inst_cstr {i k md id cd u v Γ Δ args args' n m}
    (hn : deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) n)
    (hn' : deep_args Σ Δ args' (List.rev (cstr_telescope i md cd v)) m) :
  declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ Γ ->
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args (List.rev (cstr_telescope i md cd u)) ->
  comp_args_typing Δ args' (List.rev (cstr_telescope i md cd v)) ->
  comp_residuals hn -> comp_residuals hn' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (cstr_telescope i md cd u)).
Proof.
  intros hd cu cv hcmp wfΓ hm e hs hw hw'.
  revert hw hw' hn hn'. unfold cstr_telescope. rw -!subst_instance_app_ctx.
  intros hw hw' hn hn'.
  exact (comp_args_cumul_ctx_inst (c := inductive_mind i)
    (decl := InductiveDecl md) (Θ := md.(ind_params) ,,, cd.(cstr_args))
    hn hn' (conv_boundary_ind_lookup (wfΣ := wfΣ) (proj1 hd)) cu cv hcmp wfΓ
    (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) hd) hm e hs hw hw').
Qed.

(** ** The projection node

    The parameters are compared by the argument level, the scrutinee by its own
    neutral property at the inductive type the node's typing gives it, and the
    rest is the certificate development's chain, whose steps take only typings
    and conversions.  Every typing the chain needs comes from
    [annotated_projection_inversion] on the node's own typing. *)
Definition comp_neutral_proj_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall p ni nparams sp nc, n = nfProj p ni nparams sp nc ->
      comp_residuals h ->
      ∑ u params c md id cd pd u' args src
        (hargs : deep_args Σ Γ params
          (List.rev (subst_instance u (ind_params md : context))) nparams)
        (hc : deep_neutral Σ Γ c nc (tInd p.(proj_ind) u' args) src),
        (t = tProj p u params sp c) × (ni = normal_instance u) ×
        declared_projection Σ p md id cd pd ×
        (forall x, typing Σ Γ x (subst0 (c :: List.rev args) pd.(proj_type)@[u'])
          -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x
          (subst0 (c :: List.rev args) pd.(proj_type)@[u']) -> comp_principal Γ x T) ×
        comp_residuals hargs × comp_residuals hc
  | _ => unit
  end.

Lemma comp_neutral_proj_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_proj_inv_property h.
Proof.
  induction h; cbn [comp_neutral_proj_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? ? ? en; discriminate en).
  - (* the projection node *)
    intros pI niI nparamsI spI ncI en.
    injection en as ep ei eparams es enc. subst.
    intros [r1 [r2 [r3 [r4 [r5 [r6 r7]]]]]].
    exists u, params, c, mdecl, idecl, cdecl, pdecl, u', args, src, h3, h4.
    exact (eq_refl, (eq_refl, (d, (fun x hx => hx, (fun x hx => hx, (r3, r4)))))).
  - (* a reduction of the stored type keeps the form *)
    intros pI niI nparamsI spI ncI en [r1 r2].
    destruct (IHh1 pI niI nparamsI spI ncI en r1)
      as [xu [xpars [xc [xmd [xid [xcd [xpd [xu' [xargs [xsrc [xha [xhc
        [et [ei [xd [rt [rp rest]]]]]]]]]]]]]]]]].
    exists xu, xpars, xc, xmd, xid, xcd, xpd, xu', xargs, xsrc, xha, xhc.
    exact (et, (ei, (xd, (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
      (fun x hx => comp_principal_red h2 r2 (rp x hx), rest))))).
Qed.

Lemma comp_projection_inductive_telescope {p md id cd pd}
    (hd : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection hd) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.

Lemma comp_inductive_node_arguments {Γ ind u args T md id}
    (hd : declared_inductive Σ ind md id) (ht : typing Σ Γ (tInd ind u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  remember (tInd ind u args) as x eqn:ex.
  induction ht; try discriminate ex.
  - injection ex as <- <- <-.
    assert (same : mdecl = md /\ idecl = id).
    { pose proof hd as left. pose proof d as right.
      unshelve eapply declared_inductive_to_gen in left; tea.
      unshelve eapply declared_inductive_to_gen in right; tea.
      exact (declared_inductive_inj left right). }
    destruct same as [-> ->]. assumption.
  - eauto.
Qed.

Lemma comp_same_inductive {i md id md' id'} :
  declared_inductive Σ i md id -> declared_inductive Σ i md' id' ->
  md' = md /\ id' = id.
Proof.
  intros h h'.
  exact (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) h)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) h')).
Qed.

(** A projection is represented by the projection of its own scrutinee at
    the scrutinee's stored inductive type; the right node is represented by
    the projection of ITS scrutinee at that same type. *)
Theorem comp_neutral_proj_comparison {p u nparams sp nc} :
  comp_args_comparison_sound nparams -> CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt (nfProj p (normal_instance u) nparams sp nc).
Proof.
  intros hpar hscrut Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eScrut].
  apply andb_true_iff in e0 as [e1 eSort].
  apply andb_true_iff in e1 as [e2 eParams].
  apply andb_true_iff in e2 as [eProj eInst].
  apply eqb_eq in eProj. subst projection.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  pose proof (proj1 (normal_instance_eqb_spec Σ u v) eInst) as hcmp.
  destruct (comp_neutral_proj_inv ht _ _ _ _ _ eq_refl hresL)
    as [u0 [params [c [md [id [cd [pd [uL [argsL [src [hargs [hc
      [-> [eu0 [hd [rtL [rpL [resargs resc]]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_neutral_proj_inv hw _ _ _ _ _ eq_refl hresR)
    as [v0 [params' [d [md' [id' [cd' [pd' [uR [argsR [src' [hargs' [hd0
      [-> [ev0 [hd' [_ [_ [resargs' resd]]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in ev0. subst v0.
  destruct (annotated_projection_unique hd hd') as [x1 [x2 [x3 x4]]].
  subst md' id' cd' pd'.
  destruct (annotated_projection_inversion htT)
    as [mdL [idL [cdL [pdL [hdL [cuL [hct [hlen [hiL [hfieldL [hsortL _]]]]]]]]]]].
  destruct (annotated_projection_unique hd hdL) as [x1 [x2 [x3 x4]]].
  subst mdL idL cdL pdL.
  destruct (annotated_projection_inversion hwT')
    as [mdR [idR [cdR [pdR [hdR [cuR [hct' [hlen' [hiR0 [hfieldR [hsortR _]]]]]]]]]]].
  destruct (annotated_projection_unique hd hdR) as [x1 [x2 [x3 x4]]].
  subst mdR idR cdR pdR.
  pose proof (proj1 (proj1 hd)) as hdi.
  pose proof (typing_wf_local hct) as hwΓ.
  (* the scrutinees *)
  destruct (hscrut Γ Δ c d _ _ _ _ _ _ _ hm hc hd0 eScrut hct hct' resc resd)
    as [c1 [d1 [hc1 [Pc1 [Hc [Hd Hcd]]]]]].
  pose proof (cumul_typing wfΣ _ _ _ _ _ (Hc _ hct)).2 as hc1P.
  destruct (Pc1 _ hc1P) as [S0 [r [hIr [_ cI]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hct) as [r0 hI0].
  destruct (property1_ind_left hInj Γ Cumul p.(proj_ind) uL argsL _ r r0 S0
    (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind _ _ _ _ _)
    (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind _ _ _ _ _)
    hIr hI0 cI) as [u0 [args0 [md0 [id0 [e0 [hd0' [cuL' [cu0 [ce cw]]]]]]]]].
  injection e0 as <- <-.
  destruct (comp_same_inductive hdi hd0') as [-> ->].
  assert (cI1 : cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) uL argsL)
    (tInd p.(proj_ind) u params) (tSort id.(ind_sort)@[uL])).
  { eapply cumul_Ind; [exact hwΓ|exact hdi|exact cuL'|exact cu0|exact ce
      |exact cw]. }
  pose proof (conv_retarget_head (wfΣ := wfΣ)
    (head_Ind _ _ _ _ _ _ _ hdi) hIr cI1) as cA1.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA1).2 as hIPr.
  (* the parameters *)
  pose proof (conv_boundary_cstr_telescope hwΓ
    (declared_projection_constructor' hd) cuL) as hwparsL.
  assert (hwPL : wf_local Σ (Γ ,,, subst_instance u md.(ind_params))).
  { unfold cstr_telescope in hwparsL. rw app_context_assoc in hwparsL.
    exact (All_local_env_app_inv hwparsL).1. }
  pose proof (conv_boundary_cstr_telescope (typing_wf_local hct')
    (declared_projection_constructor' hd) cuR) as hwparsR.
  assert (hwPR : wf_local Σ (Δ ,,, subst_instance v md.(ind_params))).
  { unfold cstr_telescope in hwparsR. rw app_context_assoc in hwparsR.
    exact (All_local_env_app_inv hwparsR).1. }
  pose proof ((All_local_env_app_inv
    (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdi)).1) as hwθ.
  pose proof (comp_args_cumul_ctx_inst (c := inductive_mind p.(proj_ind))
    (decl := InductiveDecl md) hargs hargs'
    (conv_boundary_ind_lookup (wfΣ := wfΣ) hdi) cuL cuR hcmp hwΓ hwθ hm
    eParams hpar (comp_args_typing_of_ctx_inst hwPL hiL)
    (comp_args_typing_of_ctx_inst hwPR hiR0) resargs resargs') as hTyped.
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ params params' _ hTyped
    (fun t0 u0 A0 h => h.1)) as hConvArgs.
  assert (cIP : cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) u params)
    (tInd p.(proj_ind) v params') (tSort id.(ind_sort)@[u])).
  { eapply cumul_Ind; [exact hwΓ|exact hdi|exact cuL|exact cuR|exact hcmp|].
    rw (comp_projection_inductive_telescope hd u). exact hConvArgs. }
  pose proof (conv_retarget_head (wfΣ := wfΣ)
    (head_Ind _ _ _ _ _ _ _ hdi) hIPr cIP) as cA2.
  pose proof (cumul_Trans typing Σ Γ Conv _ _ _ _ (typing_closed_context hIr)
    cA1 cA2) as cA12.
  pose proof (cumul_Sym typing Σ Γ Conv _ _ _ cA12) as cVA.
  (* both scrutinees at the left scrutinee's stored type *)
  assert (hcI : typing Σ Γ c (tInd p.(proj_ind) uL argsL)).
  { eapply type_Cumul; [exact hct|exact hIr|].
    exact (cumul_Sym _ _ _ _ _ _ _ cA1). }
  pose proof (normal_ctx_bridge_typing wfΣ hm hct') as hctΓ.
  assert (hdI : typing Σ Γ d (tInd p.(proj_ind) uL argsL)).
  { eapply type_Cumul; [exact hctΓ|exact hIr|exact (cumul_of_conv cVA)]. }
  pose proof (comp_inductive_node_arguments hdi hIr) as walkL.
  rw (comp_projection_inductive_telescope hd uL) in walkL.
  assert (countL : #|argsL| = md.(ind_npars)).
  { pose proof (All2_length (cumul_ctx_inst_All2 cw)). lia. }
  set (sL := subst_instance_sort uL pd.(proj_sort)).
  pose proof (declared_projection_typing (wfΣ := wfΣ) hd hcI countL walkL)
    as htRep.
  pose proof (declared_projection_sorting (wfΣ := wfΣ) hd hcI countL walkL)
    as hfieldRep.
  pose proof (typing_wf_sort wfΣ hfieldRep) as wsL.
  (* the left node against its representative *)
  destruct (property1_ind_injective hInj Γ _ u uL params argsL r r r hIPr hIr
    (cumul_Sym typing Σ Γ Conv _ _ _ cA1))
    as [md1 [id1 [hd1 [_ [_ [cmpL cwL]]]]]].
  destruct (comp_same_inductive hdi hd1) as [-> ->].
  rw (comp_projection_inductive_telescope hd u) in cwL.
  assert (cStepL : cumulSpec0 typing Σ Γ Conv (tProj p u params sp c)
    (tProj p uL argsL sL c) (subst0 (c :: List.rev params) pd.(proj_type)@[u])).
  { eapply cumul_Proj;
      [exact hd| |exact wsL|exact cmpL|exact cuL|exact cuL'|exact hlen
      |exact hfieldL|exact cwL|exact (cumul_Refl typing Σ Γ Conv c _ hct)
      |exact hsortL].
    etransitivity; [symmetry; exact hsortL|].
    exact (compare_sort_instances_agree _ cmpL). }
  (* the right node against its representative *)
  destruct (property1_ind_injective hInj Γ _ v uL params' argsL r r r
    (cumul_typing wfΣ _ _ _ _ _ cVA).1 hIr cVA)
    as [md2 [id2 [hd2 [_ [_ [cmpR cwR]]]]]].
  destruct (comp_same_inductive hdi hd2) as [-> ->].
  rw (comp_projection_inductive_telescope hd v) in cwR.
  pose proof (comp_neutral_common Hc Hd Hcd _ hcI hdI) as cScr.
  exists (tProj p uL argsL sL c), (tProj p uL argsL sL d).
  refine (rtL _ htRep, (rpL _ (comp_principal_head
    (head_Proj _ _ _ _ _ _ _ _ _ _ _ hd) htRep), (_, (_, _)))).
  - intros U hU.
    exact (conv_retarget_head (wfΣ := wfΣ)
      (head_Proj _ _ _ _ _ _ _ _ _ _ _ hd) hU cStepL).
  - intros U hU.
    destruct (annotated_projection_inversion hU)
      as [mdU [idU [cdU [pdU [hdU [cuU [hdt [hlenU [hiU [hfieldU [hsortU _]]]]]]]]]]].
    destruct (annotated_projection_unique hd hdU) as [x1 [x2 [x3 x4]]].
    subst mdU idU cdU pdU.
    eapply conv_retarget_head;
      [exact (head_Proj _ _ _ _ _ _ _ _ _ _ _ hd)|exact hU|].
    eapply cumul_Proj;
      [exact hd| |exact wsL|exact cmpR|exact cuU|exact cuL'|exact hlenU
      |exact hfieldU|exact cwR|exact (cumul_Refl typing Σ Γ Conv d _ hdt)
      |exact hsortU].
    etransitivity; [symmetry; exact hsortU|].
    exact (compare_sort_instances_agree _ cmpR).
  - intros U hU.
    eapply conv_retarget_head;
      [exact (head_Proj _ _ _ _ _ _ _ _ _ _ _ hd)|exact hU|].
    eapply cumul_Proj;
      [exact hd|apply compare_sort_refl|exact wsL
      |apply cmp_universe_instance_refl; intro z; reflexivity
      |exact cuL'|exact cuL'|exact countL|exact hfieldRep
      |exact (cumul_ctx_inst_refl walkL)|exact cScr|apply compare_sort_refl].
Qed.

(** ** The context level

    Two contexts whose forms agree extend the bridge, which is what lets a
    comparison go under the binders a case opens.  The typings each declaration
    needs are the ones the two contexts' own well formedness carries, so this
    level asks for nothing the certificate version does not already ask for. *)
Definition comp_context_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_context Γ Δ n =>
      (Δ = [] -> n = nfNil) ×
      (forall na s A Θ, Δ = vass na s A :: Θ -> comp_residuals h ->
        ∑ nA nΘ (hΘ : deep_context Σ Γ Θ nΘ)
          (hA : deep_type Σ (Γ ,,, Θ) A nA s),
          (n = nfCons (nfAssum na.(binder_relevance) s nA) nΘ) ×
          comp_residuals hΘ × comp_residuals hA) ×
      (forall na s b A Θ, Δ = vdef na s b A :: Θ -> comp_residuals h ->
        ∑ nA nb nΘ (hΘ : deep_context Σ Γ Θ nΘ)
          (hA : deep_type Σ (Γ ,,, Θ) A nA s)
          (hb : deep_normal Σ (Γ ,,, Θ) b nb A nA s),
          (n = nfCons (nfDef na.(binder_relevance) s nA nb) nΘ) ×
          comp_residuals hΘ × comp_residuals hA × comp_residuals hb)
  | _ => unit
  end.

Lemma normal_derivation_comp_context_inv {j} (h : normal_derivation Σ j) :
  comp_context_inv_property h.
Proof.
  induction h; cbn [comp_context_inv_property comp_residuals] in *;
    try exact tt.
  - split; [reflexivity|]. split; intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros na0 s0 A0 Θ eq0. injection eq0 as <- <- <- <-.
      intros [r1 r2]. exists nA, nΔ, h1, h2. exact (eq_refl, (r1, r2)).
    + intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros; discriminate.
    + intros na0 s0 b0 A0 Θ eq0. injection eq0 as <- <- <- <- <-.
      intros [r1 [r2 r3]]. exists nA, nb, nΔ, h1, h2, h3.
      exact (eq_refl, (r1, (r2, r3))).
Qed.

Fixpoint comp_context_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfAssum _ _ nA) tail =>
      CompTypeComparisonAt nA × comp_context_comparison_sound tail
  | nfCons (nfDef _ _ nA nb) tail =>
      CompTypeComparisonAt nA × CompNormalComparisonAt nb ×
      comp_context_comparison_sound tail
  | _ => Empty_set
  end.

Theorem comp_context_bridge_ext Γ Δ Ξ0 Θ :
  forall Θ' nΘ nΘ' (hL : deep_context Σ Γ Θ nΘ) (hR : deep_context Σ Δ Θ' nΘ'),
  normal_ctx_move Σ Γ Ξ0 -> normal_ctx_data_eq Δ Ξ0 -> wf_local Σ Ξ0 ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  comp_residuals hL -> comp_residuals hR ->
  ∑ Ξ, normal_ctx_move Σ (Γ ,,, Θ) (Ξ0 ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Ξ0 ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hL hR hm0 he0 hw0 hwL hwR e hsound hresL hresR.
  - pose proof ((normal_derivation_comp_context_inv hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exact (existT _ ([] : context) (hm0, (normal_ctx_data_eq_refl, hw0))).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_comp_context_inv hR).2.2 na' s' b' A' Θ'
          eq_refl hresR) as [nA' [nb' [nΘ0 [hΘ' [hA' [hb' [-> _]]]]]]].
        discriminate e.
      * destruct ((normal_derivation_comp_context_inv hR).2.1 na' s' A' Θ'
          eq_refl hresR) as [nA' [nΘ0 [hΘ' [hA' [-> _]]]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_comp_context_inv hL).2.2 na sd b A Θ eq_refl
        hresL) as [nA [nb [nΘ0 [hΘ [hA [hb [-> [resΘ [resA resb]]]]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb'
               [-> [resΘ' [resA' resb']]]]]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eBody].
           apply andb_true_iff in e1 as [e2 eType].
           apply andb_true_iff in e2 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [comp_context_comparison_sound] in hsound.
           destruct hsound as [hTA [hNb hrest]].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR) as [hwRΘ hjR].
           cbn in hjL, hjR.
           destruct hjL as [hbL [sdL [hAtyL [esL relL]]]].
           destruct hjR as [hbR [sdR [hAtyR [esR relR]]]].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm0 he0 hw0 hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           assert (hA's : typing Σ (Γ ,,, Θ) A' (tSort sd)).
           { eapply (typing_retype_sort_eqb wfΣ);
               [exact (typing_wf_sort wfΣ hAtyL)|exact eSort|].
             exact (normal_ctx_bridge_typing wfΣ hmΘ hAtyR). }
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA' _ hAtyL hA's) as cA.
           assert (hb'A : typing Σ (Γ ,,, Θ) b' A).
           { eapply type_Cumul; [|exact hAtyL|now apply cumul_Sym].
             exact (normal_ctx_bridge_typing wfΣ hmΘ hbR). }
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' (comp_sorted_at_here hAtyL)
             (comp_sorted_at_here hAtyR) hbL hbR eBody
             resb resb' hbL hb'A) as cb.
           destruct (normal_ctx_bridge_vdef_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA cb eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vdef na' sd b' A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> _]]]]].
           discriminate e.
    + destruct ((normal_derivation_comp_context_inv hL).2.1 na sd A Θ eq_refl
        hresL) as [nA [nΘ0 [hΘ [hA [-> [resΘ resA]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb' [-> _]]]]]]].
           discriminate e.
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> [resΘ' resA']]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eType].
           apply andb_true_iff in e1 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [comp_context_comparison_sound] in hsound.
           destruct hsound as [hTA hrest].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR) as [hwRΘ hjR].
           cbn in hjL, hjR.
           destruct hjL as [_ (sdL & hAtyL & esL & relL)].
           destruct hjR as [_ (sdR & hAtyR & esR & relR)].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm0 he0 hw0 hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           assert (hA's : typing Σ (Γ ,,, Θ) A' (tSort sd)).
           { eapply (typing_retype_sort_eqb wfΣ);
               [exact (typing_wf_sort wfΣ hAtyL)|exact eSort|].
             exact (normal_ctx_bridge_typing wfΣ hmΘ hAtyR). }
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA' _ hAtyL hA's) as cA.
           destruct (normal_ctx_bridge_vass_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vass na' sd A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
Qed.

Theorem comp_context_bridge Γ Δ Θ :
  forall Θ' nΘ nΘ' (hL : deep_context Σ Γ Θ nΘ) (hR : deep_context Σ Δ Θ' nΘ'),
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros Θ' nΘ nΘ' hL hR [Ξ0 [hm0 [he0 hw0]]] hwL hwR e hsound hresL hresR.
  destruct (comp_context_bridge_ext Γ Δ Ξ0 Θ Θ' nΘ nΘ' hL hR
    hm0 he0 hw0 hwL hwR e hsound hresL hresR) as [Ξ [hmΞ [heΞ hwΞ]]].
  exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
  unfold app_context. apply All2_app; [exact heΞ|exact he0].
Qed.

(** ** The branch level

    Each branch's body is compared under the bridge its own branch context
    opens, and the typings the comparison needs are the ones a case node's
    typing already carries for every branch, which is why they are asked for in
    the shape [case_branch_typing] gives them. *)
Fixpoint comp_branches_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfBranch nctx nty nb) tail =>
      comp_context_comparison_sound nctx × CompTypeComparisonAt nty ×
      CompNormalComparisonAt nb × comp_branches_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_branches_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      (ctors = [] -> brs = [] × n = nfNil) ×
      (forall cdecl ctors', ctors = cdecl :: ctors' -> comp_residuals h ->
        ∑ br brs' s nctx nty nb nbs
          (hctx : deep_context Σ Γ
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1 nctx)
          (hty : deep_type Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s)
          (hbody : deep_normal Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            br.(bbody) nb
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s)
          (hrest : deep_branches Σ Γ ci md id p (S k) ctors' brs' nbs),
          (brs = br :: brs') ×
          (n = nfCons (nfBranch nctx nty nb) nbs) ×
          normal_sort_eqb Σ s p.(psort) = true ×
          comp_residuals hctx × comp_residuals hty ×
          comp_residuals hbody × comp_residuals hrest)
  | _ => unit
  end.

Lemma normal_derivation_comp_branches_inv {j} (h : normal_derivation Σ j) :
  comp_branches_inv_property h.
Proof.
  induction h; cbn [comp_branches_inv_property comp_residuals] in *;
    try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros cdecl0 ctors0 eq0. injection eq0 as <- <-.
    intros [r1 [r2 [r3 r4]]].
    exists br, brs, s, nctx, nty, nb, nbs, h1, h2, h3, h4.
    exact (eq_refl, (eq_refl, (e, (r1, (r2, (r3, r4)))))).
Qed.

(** The typings of the branches, in the shape [case_branch_typing] carries
    them: the branch context's well formedness, the body's typing and the
    branch type's sorting at the predicate's sort. *)
Definition comp_branch_typings (Γ : context) (ci : case_info)
    (md : mutual_inductive_body) (id : one_inductive_body)
    (p : predicate term) (ptm : term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) : Type :=
  All2i (fun i cdecl br =>
    let brctxty := case_branch_type ci.(ci_ind) md id p br ptm i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) ×
    typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
    typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort p.(psort)))
    k ctors brs.

Theorem comp_branches_comparison Γ Δ ci md id p p' :
  normal_sort_eqb Σ p.(psort) p'.(psort) = true ->
  forall ctors k brs brs' nbs nbs'
    (hL : deep_branches Σ Γ ci md id p k ctors brs nbs)
    (hR : deep_branches Σ Δ ci md id p' k ctors brs' nbs'),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nbs nbs' = true ->
  comp_branches_comparison_sound nbs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs' ->
  comp_branch_typings Γ ci md id p (case_predicate_term ci md id p) k
    ctors brs ->
  comp_branch_typings Δ ci md id p' (case_predicate_term ci md id p') k
    ctors brs' ->
  cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    Γ p brs brs'
    (case_branch_types ci md id p (case_predicate_term ci md id p) k ctors brs).
Proof.
  intros eps.
  induction ctors as [|cdecl ctors ih];
    intros k brs brs' nbs nbs' hL hR hm hresL hresR e hsound
      halphaL halphaR htyL htyR.
  - destruct ((normal_derivation_comp_branches_inv hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_comp_branches_inv hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_comp_branches_inv hL).2 cdecl ctors eq_refl
      hresL) as [br [brs0 [sL [nctx [nty [nb [nbs0
        [hctx [hty [hbody [hrest
          [-> [-> [esL [resctx [resty [resbody resrest]]]]]]]]]]]]]]]]].
    destruct ((normal_derivation_comp_branches_inv hR).2 cdecl ctors eq_refl
      hresR) as [br' [brs0' [sR [nctx' [nty' [nb' [nbs0'
        [hctx' [hty' [hbody' [hrest'
          [-> [-> [esR [resctx' [resty' [resbody' resrest']]]]]]]]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eBody].
    apply andb_true_iff in e1 as [eCtx eType].
    cbn [comp_branches_comparison_sound] in hsound.
    destruct hsound as [hCtxSound [hTySound [hBodySound hrestSound]]].
    depelim halphaL. depelim halphaR.
    depelim htyL. depelim htyR.
    match goal with
    | H : (wf_local Σ (Γ ,,, _) × _)%type |- _ =>
      destruct H as [hwL [hbodyL htyLsort]]
    end.
    match goal with
    | H : (wf_local Σ (Δ ,,, _) × _)%type |- _ =>
      destruct H as [hwR [hbodyR htyRsort]]
    end.
    pose proof (comp_context_bridge Γ Δ _ _ nctx nctx' hctx hctx'
      hm hwL hwR eCtx hCtxSound resctx resctx') as hmBody.
    pose proof (normal_ctx_bridge_typing wfΣ hmBody htyRsort) as hTyR.
    pose proof (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ htyLsort)
      eps hTyR) as hTyR'.
    pose proof (typing_retype_sort_eqb wfΣ (comp_deep_type_wf_sort hty)
      esL htyLsort) as htyLs.
    pose proof (typing_retype_sort_eqb wfΣ (comp_deep_type_wf_sort hty')
      esR htyRsort) as htyRs.
    pose proof (hTySound _ _ _ _ nty' sL sR hmBody hty hty' htyLs htyRs
      eType resty resty' _ htyLsort hTyR') as cTy.
    pose proof (normal_ctx_bridge_typing wfΣ hmBody hbodyR) as hbR.
    assert (hbR' : typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) k cdecl).1) (bbody br')
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) k cdecl).2).
    { eapply type_Cumul; [exact hbR|exact htyLsort|].
      apply cumul_of_conv, cumul_Sym. exact cTy. }
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' sL sR
      _ hmBody hbody hbody'
      (existT _ p.(psort) (htyLsort, normal_sort_eqb_sym Σ _ _ esL))
      (existT _ p'.(psort) (htyRsort, normal_sort_eqb_sym Σ _ _ esR))
      hbodyL hbodyR eBody resbody resbody' hbodyL hbR') as cBody.
    cbn [case_branch_types]. constructor.
    1:{ split.
      - transitivity (cstr_branch_context ci md cdecl); [exact a|now symmetry].
      - rw -(case_branch_context_eq (p := p) a). exact cBody. }
    exact (ih (S k) brs0 brs0' nbs0 nbs0' hrest hrest' hm resrest resrest'
      eTail hrestSound halphaL halphaR htyL htyR).
Qed.

(** ** The case nodes

    A case node holds its parameters and indices, the context its predicate
    opens, its return type, its branches and its scrutinee, so its comparison
    draws on every level.  The assembly is the certificate development's
    [case_comparison_assembled], which takes only typings and conversions; what
    is done here is to produce the component comparisons and to read the
    typings off the node's own typing with [annotated_case_parts]. *)
Definition comp_neutral_case_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nbs nc md id,
      declared_inductive Σ ind md id -> id.(ind_relevance) = Relevant ->
      n = nfCase ind npar r pso ni nparams nctx nret nbs nc nfNil ->
      comp_residuals h ->
      ∑ ci p c brs md' id' si Tc
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret s)
        (hbrs : deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs)
        (hc : deep_neutral Σ Γ c nc Tc si),
        (t = tCase ci p c brs) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        declared_inductive Σ ci.(ci_ind) md' id' ×
        (p.(psort) = s) ×
        (forall x, typing Σ Γ x (case_result_type ci md' id' p p.(pindices) c)
          -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x
          (case_result_type ci md' id' p p.(pindices) c) -> comp_principal Γ x T) ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret ×
        comp_residuals hbrs × comp_residuals hc
  | _ => unit
  end.

Lemma comp_neutral_case_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? ? hd hrel en; congruence).
  - (* the case node itself *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en.
    injection en as ei enp er eps eni epar ectx eret ebrs enc.
    subst indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI.
    intros [r1 [r2 [r3 [r4 [r5 [r6 [r7 r8]]]]]]].
    exists ci, p, c, brs, mdecl, idecl, si, Tc, h2, h3, h4, h5, h7.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, ((ncc_sort _ _ _ _ _ _ n), (fun x hx => hx, (fun x hx => hx,
      (r2, (r3, (r4, (r5, r7))))))))))))))%type.
  - (* the node at an inductive without constructors is excluded by the
         declaration's relevance *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en. exfalso.
    injection en as ei enp er eps eni epar ectx eret ebrs enc.
    subst indI nparI rI psoI niI nparamsI nctxI nretI ncI.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
  - (* a reduction of the stored type keeps the form *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en [r1 r2].
    destruct (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en r1) as [xci [xp [xc [xbrs [xmd [xid [xsi [xTc
        [xha [xhx [xhr [xhb [xhc X]]]]]]]]]]]]].
    destruct X as [et [ei [en' [er [eps [eu [xd [es [rt [rp rest]]]]]]]]]].
    exists xci, xp, xc, xbrs, xmd, xid, xsi, xTc, xha, xhx, xhr, xhb, xhc.
    exact (et, (ei, (en', (er, (eps, (eu, (xd, (es,
      (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
      (fun x hx => comp_principal_red h2 r2 (rp x hx), rest)))))))))).
Qed.

Theorem comp_neutral_case_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  destruct (comp_neutral_case_inv ht _ _ _ _ _ _ _ _ _ _ _ _ hd hrel eq_refl
    hresL) as
    [ci [p [c [brs [mdL [idL [siL [TcL
      [hargsL [hctxL [hretL [hbrsL [hcL hLL]]]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [esL [rtL [rpL
    [resargsL [resctxL [resretL [resbrsL rescL]]]]]]]]]]]]]].
  destruct (comp_neutral_case_inv hw _ _ _ _ _ _ _ _ _ _ _ _ hd hrel eq_refl
    hresR) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [TcR
      [hargsR [hctxR [hretR [hbrsR [hcR hRR]]]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [esR [_ [_
    [resargsR [resctxR [resretR [resbrsR rescR]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  (* the two nodes' typings *)
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = md /\ idL' = id) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = md /\ idR' = id) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  (* the typing's predicate sort is the node's *)
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  (* the parameters and indices *)
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst
    (c := inductive_mind ind) (decl := InductiveDecl md)
    (Θ := md.(ind_params) ,,, id.(ind_indices)) hargsL hargsR
    (conv_boundary_ind_lookup (wfΣ := wfΣ) hdL) cuL cuR hu hwΓ
    (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdL) hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  (* the predicate context *)
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _ hctxL hctxR
    hm0 he0 hw0 hwLp hwRp eCtx hctxS resctxL resctxR)
    as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR _ hretTL
    (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hretTL) eSort
      (normal_ctx_bridge_typing wfΣ hmPred hretTR))).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the branches *)
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbtyL : comp_branch_typings Γ (mk_case_info ind npar rel) md id p
    (case_predicate_term (mk_case_info ind npar rel) md id p) 0
    id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  assert (hbtyR : comp_branch_typings Δ (mk_case_info ind npar rel) md id p2
    (case_predicate_term (mk_case_info ind npar rel) md id p2) 0
    id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  pose proof (cbrs := comp_branches_comparison Γ Δ _ md id p p2 eSort
    id.(ind_ctors) 0 brs brs2 nbs nbs2 hbrsL hbrsR hm resbrsL resbrsR
    eBrs hbrsS hbcL hbcR hbtyL hbtyR).
  destruct (hscrutS Γ Δ c c2 TcL TcR siL siR nc2 _ _
    hm hcL hcR eScrut htcL htcR rescL rescR)
    as [c1 [d1 [_ [_ [Hc [Hd Hcd]]]]]].
  assert (cI : cumulSpec0 typing Σ Γ Conv
    (tInd ind (puinst p) (pparams p ++ pindices p))
    (tInd ind (puinst p2) (pparams p2 ++ pindices p2))
    (tSort id.(ind_sort)@[puinst p])).
  { eapply cumul_Ind; [exact hwΓ|exact hdL|exact cuL|exact cuR|exact hu|].
    exact (cumul_ctx_inst_impl hargs (fun _ _ _ h => h.1)). }
  assert (hc2I : typing Σ Γ c2 (tInd ind (puinst p) (pparams p ++ pindices p))).
  { eapply type_Cumul; [exact htcR'|exact (cumul_typing wfΣ _ _ _ _ _ cI).1|].
    exact (cumul_of_conv (cumul_Sym _ _ _ _ _ _ _ cI)). }
  pose proof (cscrut := comp_neutral_common Hc Hd Hcd _ htcL hc2I).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  assert (htA : typing Σ Γ (tCase (mk_case_info ind npar rel) p c brs)
    (case_result_type (mk_case_info ind npar rel) md id p p.(pindices) c)).
  { destruct (annotated_case_parts htT) as
      [ps0 [md0 [id0 [hd0 [hp0 [hc0 [hs0 hb0]]]]]]].
    destruct (comp_same_inductive hdL hd0) as [-> ->].
    exact (type_Case _ _ _ _ _ _ _ ps0 _ _ hd0 hp0 hc0 hs0 hb0
      (case_type_sorting hd0 hp0 hs0 hc0)). }
  pose proof (hhd := head_Case Σ Γ (mk_case_info ind npar rel) p c brs
    p.(pindices) md id hdL eq_refl).
  exists (tCase (mk_case_info ind npar rel) p c brs),
    (tCase (mk_case_info ind npar rel) p2 c2 brs2).
  refine (rtL _ htA, (rpL _ (comp_principal_head hhd htA),
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
     fun U hU => conv_retarget_head (wfΣ := wfΣ) hhd hU cstep)))).
Qed.

(** ** The case node on an inductive without constructors

    There are no branches to compare, and the scrutinee is at an IRRELEVANT
    inductive, so its comparison is proof irrelevance rather than anything the
    normalizer provides: the declaration's relevance is what the two scrutinees
    are compared by, once the right one is retyped at the left's inductive
    type, which the parameter comparison gives.  So this node asks nothing of
    the scrutinee's form. *)
Definition comp_neutral_case_empty_inv_property {j}
    (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nc md id,
      declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
      n = nfCase ind npar r pso ni nparams nctx nret nfNil nc nfNil ->
      comp_residuals h ->
      ∑ ci p c md' id'
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret s),
        (t = tCase ci p c []) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        declared_inductive Σ ci.(ci_ind) md' id' ×
        (id'.(ind_ctors) = []) × (p.(psort) = s) ×
        (forall x, typing Σ Γ x
          (case_result_type ci md' id' p p.(pindices) c) -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x
          (case_result_type ci md' id' p p.(pindices) c) -> comp_principal Γ x T) ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret
  | _ => unit
  end.

Lemma comp_neutral_case_empty_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_empty_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_empty_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? hd hrel en; congruence).
  1:{ (* the node at an inductive WITH constructors is excluded by the
           declaration's relevance *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
        hd hrel en. exfalso.
      injection en; intros; subst.
      pose proof hd as hd1. pose proof d as hd2.
      unshelve eapply declared_inductive_to_gen in hd1; tea.
      unshelve eapply declared_inductive_to_gen in hd2; tea.
      destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence. }
  1:{ (* the node itself *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
        hd hrel en.
      injection en; intros; subst.
      destruct X as [r1 [r2 [r3 r4]]].
      exists ci, p, c, mdecl, idecl, h1, h2, h3.
      exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
        (d, (e, ((ncc_sort _ _ _ _ _ _ n), (fun x hx => hx, (fun x hx => hx,
        (r1, (r2, r3)))))))))))))%type. }
  (* a reduction of the stored type keeps the form *)
  intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
    hd hrel en [r1 r2].
  destruct (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
    hd hrel en r1) as [xci [xp [xc [xmd [xid [xha [xhx [xhr X]]]]]]]].
  destruct X as [et [ei [en' [er [eps [eu [xd [ect [es [rt [rp rest]]]]]]]]]]].
  exists xci, xp, xc, xmd, xid, xha, xhx, xhr.
  exact (et, (ei, (en', (er, (eps, (eu, (xd, (ect, (es,
    (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
    (fun x hx => comp_principal_red h2 r2 (rp x hx), rest))))))))))).
Qed.

Theorem comp_neutral_case_empty_comparison {ind npar rel pso ui
    nparams nctx nret nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  pose proof (nfNil_eqb_shape (Σ := Σ) eBrs) as ->.
  destruct (comp_neutral_case_empty_inv ht _ _ _ _ _ _ _ _ _ _ _ hd hrel
    eq_refl hresL) as
    [ci [p [c [mdL [idL [hargsL [hctxL [hretL hLL]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [ectL [esL [rtL [rpL
    [resargsL [resctxL resretL]]]]]]]]]]]]].
  destruct (comp_neutral_case_empty_inv hw _ _ _ _ _ _ _ _ _ _ _ hd hrel
    eq_refl hresR) as
    [ci2 [p2 [c2 [mdR [idR [hargsR [hctxR [hretR hRR]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [ectR [esR [_ [_
    [resargsR [resctxR resretR]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = md /\ idL' = id) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = md /\ idR' = id) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst
    (c := inductive_mind ind) (decl := InductiveDecl md)
    (Θ := md.(ind_params) ,,, id.(ind_indices)) hargsL hargsR
    (conv_boundary_ind_lookup (wfΣ := wfΣ) hdL) cuL cuR hu hwΓ
    (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdL) hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _ hctxL hctxR
    hm0 he0 hw0 hwLp hwRp eCtx hctxS resctxL resctxR)
    as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR _ hretTL
    (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hretTL) eSort
      (normal_ctx_bridge_typing wfΣ hmPred hretTR))).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the scrutinees are compared by irrelevance, which the declaration gives *)
  destruct (annotated_typing_boundary htcL) as [sI hI].
  pose proof (annotated_ind_node_sort wfΣ hdL hI) as hIsort.
  pose proof (annotated_ind_is_irrelevant wfΣ hdL hrel hI) as hirr.
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cInd : cumulSpec0 typing Σ Γ Conv
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ind p2.(puinst) (p2.(pparams) ++ p2.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; [exact hwΓ|exact hdL|exact cuL|exact cuR|exact hu|
      exact hargsPlain]. }
  assert (htcR2 : typing Σ Γ c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    All3_nil cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  assert (htA : typing Σ Γ (tCase (mk_case_info ind npar rel) p c [])
    (case_result_type (mk_case_info ind npar rel) md id p p.(pindices) c)).
  { exact (type_Case _ _ _ _ _ _ _ _ _ _ hdL hretTL htcL hsideL hbrtL
      (case_type_sorting hdL hretTL hsideL htcL)). }
  pose proof (hhd := head_Case Σ Γ (mk_case_info ind npar rel) p c []
    p.(pindices) md id hdL eq_refl).
  exists (tCase (mk_case_info ind npar rel) p c []),
    (tCase (mk_case_info ind npar rel) p2 c2 []).
  refine (rtL _ htA, (rpL _ (comp_principal_head hhd htA),
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
     fun U hU => conv_retarget_head (wfΣ := wfΣ) hhd hU cstep)))).
Qed.

(** ** The case node of the irrelevant singleton rule

    The node carries the two type presentations its guard compared, and they
    are asked nothing: the congruence does not read them.  As at the node for
    an inductive without constructors, the scrutinee stands at an irrelevant
    inductive, so the two scrutinees are compared by irrelevance. *)
Definition comp_neutral_case_irrel_inv_property {j}
    (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nbs nc nl nr,
      n = nfCase ind npar r pso ni nparams nctx nret nbs nc
        (nfCons nl (nfCons nr nfNil)) ->
      comp_residuals h ->
      ∑ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs)
        (md' : mutual_inductive_body) (id' : one_inductive_body)
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ
          (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret s)
        (hbrs : deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs),
        (t = tCase ci p c brs) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        (p.(psort) = s) ×
        (md' = d.(ic_mdecl)) × (id' = d.(ic_idecl)) ×
        (forall x, typing Σ Γ x
          (case_result_type ci md' id' p p.(pindices) c) -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x
          (case_result_type ci md' id' p p.(pindices) c) -> comp_principal Γ x T) ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret ×
        comp_residuals hbrs
  | _ => unit
  end.

Lemma comp_neutral_case_irrel_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_irrel_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_irrel_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? ? ? en; congruence).
  1:{ (* the node itself.  Its branch walk stands at the single declared
           constructor and the single branch, which the data's two equations
           turn into the declaration's constructor list and the node's own
           branches. *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI en.
      injection en; intros; subst.
      destruct X as [r1 [r2 [r3 [r4 [r5 [r6 r7]]]]]].
      assert (eb : nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
          [d.(ic_cdecl)] [d.(ic_branch)] nbsI
        = nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
          d.(ic_idecl).(ind_ctors) brs nbsI).
      { pose proof d.(ic_one_branch) as ebr.
        pose proof d.(ic_one_constructor) as ect.
        rw -ebr. rw ect. reflexivity. }
      exists ci, p, c, brs, d, d.(ic_mdecl), d.(ic_idecl), h3, h4, h5.
      exists (eq_rect _ (fun k => normal_derivation Σ k) h6 _ eb).
      exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, ((ncc_sort _ _ _ _ _ _ n), (eq_refl, (eq_refl, (fun x hx => hx, (fun x hx => hx, (r3, (r4, (r5, comp_residuals_transport eb h6 r6))))))))))))))%type. }
  (* a reduction of the stored type keeps the form *)
  intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI
    en [r1 r2].
  destruct (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI
    en r1) as [xci [xp [xc [xbrs [xd [xmd [xid [xha [xhx [xhr [xhb X]]]]]]]]]]].
  destruct X as [et [ei [en' [er [eps [eu [es [emd [eid [rt [rp rest]]]]]]]]]]].
  exists xci, xp, xc, xbrs, xd, xmd, xid, xha, xhx, xhr, xhb.
  refine (et, (ei, (en', (er, (eps, (eu, (es, (emd, (eid,
    (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
    (fun x hx => comp_principal_red h2 r2 (rp x hx), rest))))))))))).
Qed.

Theorem comp_neutral_case_irrel_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc nl nr} :
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hparS hctxS hretS hbrsS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  destruct nts2; cbn [normal_form_eqb] in eTests; try discriminate.
  apply andb_true_iff in eTests as [eL eTests2].
  destruct nts2_2; cbn [normal_form_eqb] in eTests2; try discriminate.
  apply andb_true_iff in eTests2 as [eR eNil].
  destruct nts2_2_2; try discriminate eNil. clear eNil.
  destruct (comp_neutral_case_irrel_inv ht _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
    hresL) as [ci [p [c [brs [dL [mdLv [idLv
      [hargsL [hctxL [hretL [hbrsL hLL]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [esL [-> [-> [rtL [rpL
    [resargsL [resctxL [resretL resbrsL]]]]]]]]]]]]]].
  destruct (comp_neutral_case_irrel_inv hw _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
    hresR) as [ci2 [p2 [c2 [brs2 [dR [mdRv [idRv
      [hargsR [hctxR [hretR [hbrsR hRR]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [esR [emdR [eidR [_ [_
    [resargsR [resctxR [resretR resbrsR]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in emdR. rw eId in eidR. subst mdRv idRv.
  rw eMd in hdR. rw eId in hdR.
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  pose proof dL.(ic_one_constructor) as eCtorsL.
  (* the two nodes' typings *)
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = dL.(ic_mdecl) /\ idL' = dL.(ic_idecl)) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdLg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = dL.(ic_mdecl) /\ idR' = dL.(ic_idecl)) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdLg hx). intuition congruence. }
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst
    (c := inductive_mind ind) (decl := InductiveDecl dL.(ic_mdecl))
    (Θ := dL.(ic_mdecl).(ind_params) ,,, dL.(ic_idecl).(ind_indices))
    hargsL hargsR
    (conv_boundary_ind_lookup (wfΣ := wfΣ) hdL) cuL cuR hu hwΓ
    (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdL) hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _ hctxL hctxR
    hm0 he0 hw0 hwLp hwRp eCtx hctxS resctxL resctxR)
    as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p)
    (Δ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR _ hretTL
    (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hretTL) eSort
      (normal_ctx_bridge_typing wfΣ hmPred hretTR))).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ
    (Γ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the branches, along the single declared constructor *)
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl))
    dL.(ic_idecl).(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl))
    dL.(ic_idecl).(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbtyL : comp_branch_typings Γ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p) 0 dL.(ic_idecl).(ind_ctors) brs).
  { destruct hbrtL as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  assert (hbtyR : comp_branch_typings Δ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p2
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p2) 0 dL.(ic_idecl).(ind_ctors) brs2).
  { destruct hbrtR as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  pose proof (cbrs := comp_branches_comparison Γ Δ _ dL.(ic_mdecl)
    dL.(ic_idecl) p p2 eSort dL.(ic_idecl).(ind_ctors) 0 brs brs2 nbs nbs2
    hbrsL hbrsR hm resbrsL resbrsR eBrs hbrsS hbcL hbcR hbtyL hbtyR).
  (* the scrutinees, by irrelevance *)
  destruct (annotated_typing_boundary htcL) as [sI hI].
  pose proof (annotated_ind_node_sort wfΣ hdL hI) as hIsort.
  pose proof (annotated_ind_is_irrelevant wfΣ hdL dL.(ic_relevance) hI)
    as hirr.
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cInd : cumulSpec0 typing Σ Γ Conv
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ind p2.(puinst) (p2.(pparams) ++ p2.(pindices)))
    (tSort dL.(ic_idecl).(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; [exact hwΓ|exact hdL|exact cuL|exact cuR|exact hu|
      exact hargsPlain]. }
  assert (htcR2 : typing Σ Γ c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  assert (htA : typing Σ Γ (tCase (mk_case_info ind npar rel) p c brs)
    (case_result_type (mk_case_info ind npar rel) dL.(ic_mdecl) dL.(ic_idecl)
      p p.(pindices) c)).
  { exact (type_Case _ _ _ _ _ _ _ _ _ _ hdL hretTL htcL hsideL hbrtL
      (case_type_sorting hdL hretTL hsideL htcL)). }
  pose proof (hhd := head_Case Σ Γ (mk_case_info ind npar rel) p c brs
    p.(pindices) dL.(ic_mdecl) dL.(ic_idecl) hdL eq_refl).
  exists (tCase (mk_case_info ind npar rel) p c brs),
    (tCase (mk_case_info ind npar rel) p2 c2 brs2).
  refine (rtL _ htA, (rpL _ (comp_principal_head hhd htA),
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU,
     fun U hU => conv_retarget_head (wfΣ := wfΣ) hhd hU cstep)))).
Qed.

(** ** The spine level

    A spine carries a conversion of its two heads along, one application at a
    time.  The certificate's rule carries the typing of the head at the product
    its step stores; the computational rule does not, and that typing is
    recovered from the typing of the WHOLE application instead, by
    [annotated_mkApps_head] and [inversion_App_parts].  This is also why the
    walk is given the application's typing rather than the head's: the type a
    spine ends at is the node's recorded one, and nothing says the application
    is typed there. *)
Fixpoint comp_spine_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfArg _ _ _ nA nB narg) tail =>
      CompTypeComparisonAt nA × CompTypeCumulAt nB ×
      CompNormalComparisonAt narg × comp_spine_comparison_sound tail
  | _ => Empty_set
  end.

(** A spine step records the product its incoming type reduces to, the node's
    own annotation (only above that product), and the argument at the
    annotation's domain. *)
Definition comp_spine_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_spine Γ hd T args n A =>
      ((n = nfNil -> args = [] × A = T) ×
       (forall r sa sb nA nB narg rest,
        n = nfCons (nfArg r sa sb nA nB narg) rest -> comp_residuals h ->
        ∑ a args0 na' sA' sB' A' B' sT nAd nBd
          (hRed : deep_red_type Σ Γ T (tProd na' sA' sB' A' B') sT)
          (hP : deep_type Σ Γ (tProd na' sA' sB' A' B') (nfProd r sa sb nA nB) sT)
          (hAd : deep_type Σ Γ a.(aa_dom) nAd a.(aa_sdom))
          (hBd : deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
            a.(aa_cod) nBd a.(aa_scod))
          (harg : deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nAd a.(aa_sdom))
          (hsp : deep_spine Σ Γ (tApp na' sA' sB' A' B' hd a.(aa_arg))
            (B'{0 := a.(aa_arg)}) args0 rest A),
          (args = a :: args0) ×
          (normal_form_leqb Σ (nfProd r sa sb nA nB)
            (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod)
              nAd nBd) = true) ×
          comp_residuals hRed × comp_residuals hP ×
          comp_residuals hAd × comp_residuals hBd ×
          comp_residuals harg × comp_residuals hsp))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_spine_inv {j} (h : normal_derivation Σ j) :
  comp_spine_inv_property h.
Proof.
  induction h; cbn [comp_spine_inv_property comp_residuals] in *;
    try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros r sa sb nA1 nB1 narg1 rest eq0.
    injection eq0 as <- <- <- <- <- <- <-.
    intros [r2 [r4 [r5 [r6 [r7 [r8 [r10 [r11 r12]]]]]]]].
    exists a, args, na', sA', sB', A', B', sT, nA, nB, h6, h7, h3, h4, h5, h10.
    split; [reflexivity|].
    split; [assumption|].
    exact (r7, (r8, (r4, (r5, (r6, r12))))).
Qed.

(** Two spines whose forms agree carry the representatives of their heads
    along, one node at a time, as [deep_spine_comparison] does for
    certificates.  The representatives [f1] and [g1] are not the spines' own
    heads; the left one is typed at the left spine's incoming type and is
    principal there.  The typings of the arguments and of the node annotations
    are read off the typings of the two original applications. *)
Theorem comp_spine_comparison Γ Δ :
  forall nargs nargs' T T' A B args args' f g f1 g1 fo go T0 T0'
    (hL : deep_spine Σ Γ f T args nargs A)
    (hR : deep_spine Σ Δ g T' args' nargs' B),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nargs nargs' = true ->
  comp_spine_comparison_sound nargs ->
  typing Σ Γ (mkApps fo args) T0 ->
  typing Σ Δ (mkApps go args') T0' ->
  typing Σ Γ f1 T -> comp_principal Γ f1 T ->
  (forall U, typing Σ Γ fo U -> cumulSpec0 typing Σ Γ Conv fo f1 U) ->
  (forall U, typing Σ Γ go U -> cumulSpec0 typing Σ Γ Conv go g1 U) ->
  (forall U, typing Σ Γ f1 U -> cumulSpec0 typing Σ Γ Conv f1 g1 U) ->
  ∑ t' u', typing Σ Γ t' A × comp_principal Γ t' A
    × (forall U, typing Σ Γ (mkApps fo args) U ->
         cumulSpec0 typing Σ Γ Conv (mkApps fo args) t' U)
    × (forall U, typing Σ Γ (mkApps go args') U ->
         cumulSpec0 typing Σ Γ Conv (mkApps go args') u' U)
    × (forall U, typing Σ Γ t' U -> cumulSpec0 typing Σ Γ Conv t' u' U).
Proof.
  intro nargs. induction nargs;
    intros nargs' T T' A B args args' f g f1 g1 fo go T0 T0' hL hR
      hm hresL hresR e hsound htL0 htR0 htf1 hpf1 Hf Hg Hfg;
    cbn [comp_spine_comparison_sound] in hsound; try solve [destruct hsound].
  - destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct ((normal_derivation_comp_spine_inv hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_comp_spine_inv hR).1 eq_refl) as [-> _].
    exists f1, g1. exact (htf1, (hpf1, (Hf, (Hg, Hfg)))).
  - destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct nargs1; try solve [destruct hsound].
    destruct hsound as [hDom [hCod [hArg hrest]]].
    destruct nargs'1; cbn [normal_form_eqb] in e; try discriminate.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eArg].
    apply andb_true_iff in e1 as [e2 eCod].
    apply andb_true_iff in e2 as [e3 eDom].
    apply andb_true_iff in e3 as [e4 eSB].
    apply andb_true_iff in e4 as [eRel eSA].
    apply eqb_eq in eRel. subst.
    destruct ((normal_derivation_comp_spine_inv hL).2 _ _ _ _ _ _ _ eq_refl
      hresL) as [a [args0 [na' [sA' [sB' [A' [B' [sT [nAd [nBd
        [hRed [hP [hAd [hBd [harg [hspL
        [-> [leL [rRed [rP [rAd [rBd [rarg rspL]]]]]]]]]]]]]]]]]]]]]]].
    destruct ((normal_derivation_comp_spine_inv hR).2 _ _ _ _ _ _ _ eq_refl
      hresR) as [b [args0' [nb' [sC' [sD' [C' [D' [sT' [nCd [nDd
        [hRedR [hPR [hCd [hDd [hargR [hspR
        [-> [leR [rRedR [rPR [rCd [rDd [rargR rspR]]]]]]]]]]]]]]]]]]]]]]].
    destruct (comp_deep_type_prod_inv hP rP)
      as [-> [-> [er [hA' [hB' [rA' rB']]]]]].
    cbn [mkApps] in htL0, htR0 |- *.
    (* the left representative at the product its incoming type reduces to *)
    pose proof (hf1P := comp_red_retype hRed rRed f1 htf1).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hf1P) as [SP hPty].
    destruct (inversion_tProd (wfΣ := wfΣ) hPty) as [hjP hBP].
    (* the original nodes, from the typings of the original applications *)
    destruct (annotated_mkApps_head htL0) as [UL hUL].
    destruct (annotated_mkApps_head htR0) as [UR hUR].
    unfold mkApp in hUL, hUR.
    destruct (inversion_App_parts hUL) as (hj & hBty & _ & haT).
    destruct (inversion_App_parts hUR) as (hj' & hDty & _ & hbT).
    destruct (comp_app_node_side hA' hB' hAd hBd hDom hCod
      (normal_ctx_bridge_refl (typing_wf_local htf1)) er leL
      rA' rB' rAd rBd (conv_boundary_vass_typ hjP) hBP
      (conv_boundary_vass_typ hj) hBty)
      as [ena [csA [csB [cA [hBA [cB _]]]]]].
    let P := match type of leL with normal_form_leqb _ ?P _ = true => P end in
    assert (elR : normal_form_leqb Σ P
      (nfProd b.(aa_name).(binder_relevance) b.(aa_sdom) b.(aa_scod)
        nCd nDd) = true).
    { eapply normal_form_leqb_trans; [|exact leR].
      apply normal_form_eqb_leqb. cbn [normal_form_eqb].
      rw eqb_refl eSA eSB eDom eCod. reflexivity. }
    destruct (comp_app_node_side hA' hB' hCd hDd hDom hCod hm er elR
      rA' rB' rCd rDd (conv_boundary_vass_typ hjP) hBP
      (conv_boundary_vass_typ hj') hDty)
      as [enaR [csAC [csBD [cAC [hBC [cBD _]]]]]].
    destruct (comp_app_node_core hArg hm eArg ena csA csB cA hBA cB hPty
      harg rarg (conv_boundary_vass_typ hj) haT
      enaR csAC csBD cAC hBC cBD hargR rargR
      (conv_boundary_vass_typ hj') hbT hf1P Hf Hg Hfg)
      as [htRep [HL [HR HLR]]].
    exact (IHnargs2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hspL hspR hm rspL rspR
      eTail hrest htL0 htR0 htRep
      (comp_principal_head (head_App _ _ _ _ _ _ _ _ _) htRep) HL HR HLR).
Qed.

(** ** The block level

    The declared types are compared in the ambient context and the bodies in
    the block's own, so the types come first: their comparison is what BUILDS
    the bridge the bodies are compared under.  The typings are the ones a
    fixed point's typing carries for its block. *)
Fixpoint comp_mfix_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfMfix _ _ _ nty nb) tail =>
      CompTypeComparisonAt nty × CompNormalComparisonAt nb ×
      comp_mfix_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_mfix_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      ((defs = [] -> n = nfNil) ×
       (forall d ds, defs = d :: ds -> comp_residuals h ->
        ∑ nty nty_lift nb nds
          (hty : deep_type Σ Γ d.(dtype) nty d.(dsort))
          (hbody : deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb
            (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort))
          (hrest : deep_mfix Σ Γ Ξ ds nds),
          (n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
            d.(dsort) nty nb) nds) ×
          comp_residuals hty × comp_residuals hbody ×
          comp_residuals hrest))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_mfix_inv {j} (h : normal_derivation Σ j) :
  comp_mfix_inv_property h.
Proof.
  induction h; cbn [comp_mfix_inv_property comp_residuals] in *;
    try exact tt.
  - split; [reflexivity|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros d0 ds0 eq0. injection eq0 as <- <-.
    intros [r1 [r2 r3]].
    exists nty, nty_lift, nb, nds, h1, h2, h3.
    exact (eq_refl, (r1, (r2, r3))).
Qed.

Lemma comp_mfix_types_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds'
    (hL : deep_mfix Σ Γ Ξ mfix nds) (hR : deep_mfix Σ Δ Ξ' mfix' nds'),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hL hR hm hresL hresR e hsound htyL htyR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
      as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest' [-> _]]]]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl hresL)
      as [nty [ntyl [nb [nds0 [hty [hbody [hrest
        [-> [resty [resbody resrest]]]]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
        as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest'
          [-> [resty' [resbody' resrest']]]]]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel.
      cbn [comp_mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [_ hrestSound]].
      depelim htyL. depelim htyR.
      destruct o as [_ (sL0 & hdtyL & eL0 & _)]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & eR0 & _)]. cbn in hdtyR, eR0. subst sR0.
      constructor;
        [|exact (ih ds' nds0 nds0' hrest hrest' hm resrest resrest' eTail
            hrestSound htyL htyR)].
      exact (hTy Γ Δ _ _ nty' _ _ hm hty hty' hdtyL hdtyR eType
        resty resty' _ hdtyL
        (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hdtyL) eSort
          (normal_ctx_bridge_typing wfΣ hm hdtyR)), (eRel, eSort)).
Qed.

Theorem comp_mfix_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds'
    (hL : deep_mfix Σ Γ Ξ mfix nds) (hR : deep_mfix Σ Δ Ξ' mfix' nds'),
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ' Δ) mfix' ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody)
      (lift0 #|Ξ| d.(dtype)) ×
    d.(rarg) = d'.(rarg) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hL hR hm hmΞ hresL hresR e hsound
      htyL htyR hbodL hbodR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
      as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest' [-> _]]]]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl hresL)
      as [nty [ntyl [nb [nds0 [hty [hbody [hrest
        [-> [resty [resbody resrest]]]]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
        as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest'
          [-> [resty' [resbody' resrest']]]]]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel. apply eqb_eq in eRarg.
      cbn [comp_mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [hBody hrestSound]].
      depelim htyL. depelim htyR. depelim hbodL. depelim hbodR.
      destruct o as [_ (sL0 & hdtyL & eL0 & _)]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & eR0 & _)]. cbn in hdtyR, eR0. subst sR0.
      pose proof (unlift_TermTyp o1) as hbL. cbn in hbL.
      pose proof (unlift_TermTyp o2) as hbR. cbn in hbR.
      pose proof (weakening Σ Γ Ξ d.(dtype) (tSort d.(dsort)) wfΣ
        (typing_wf_local hbL) hdtyL) as hliftL. cbn in hliftL.
      pose proof (weakening Σ Δ Ξ' d'.(dtype) (tSort d'.(dsort)) wfΣ
        (typing_wf_local hbR) hdtyR) as hliftR. cbn in hliftR.
      constructor;
        [|exact (ih ds' nds0 nds0' hrest hrest' hm hmΞ resrest resrest' eTail
            hrestSound htyL htyR hbodL hbodR)].
      pose proof (cTy := hTy Γ Δ _ _ nty' _ _ hm hty hty' hdtyL hdtyR eType
        resty resty' _ hdtyL
        (typing_retype_sort_eqb wfΣ (typing_wf_sort wfΣ hdtyL) eSort
          (normal_ctx_bridge_typing wfΣ hm hdtyR))).
      refine (cTy, (_, (eRarg, (eRel, _)))).
      * pose proof (hbRΓ := normal_ctx_bridge_typing wfΣ hmΞ hbR).
        assert (eLen : #|Ξ'| = #|Ξ|).
        { pose proof (normal_ctx_bridge_length hm) as l1.
          pose proof (normal_ctx_bridge_length hmΞ) as l2.
          rw !app_context_length in l2. lia. }
        rw eLen in hbRΓ.
        pose proof (cW := weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := [])
          (Γ'' := Ξ) (typing_wf_local hbL)
          (typing_closed_context (cumul_typing wfΣ _ _ _ _ _ cTy).1) cTy).
        change (lift_context #|Ξ| 0 []) with (@nil context_decl) in cW.
        assert (cW' : cumulSpec0 typing Σ (Γ ,,, Ξ) Cumul (lift0 #|Ξ| (dtype d'))
          (lift0 #|Ξ| (dtype d)) (tSort (dsort d)))
          by now apply cumul_of_conv, cumul_Sym.
        pose proof (hbR' := type_Cumul _ _ _ _ _ _ hbRΓ
          (cumul_typing wfΣ _ _ _ _ _ cW).1 cW').
        exact (hBody (Γ ,,, Ξ) (Δ ,,, Ξ') _ _ _ _ nb' ntyl ntyl' _ _ _
          hmΞ hbody hbody'
          (comp_sorted_at_here hliftL) (comp_sorted_at_here hliftR)
          hbL hbR eBody resbody resbody' hbL hbR').
      * now apply normal_sort_eqb_spec.
Qed.

(** ** The fixed point node *)
Definition comp_neutral_fix_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall idx nds nargs, n = nfFix idx nds nargs -> comp_residuals h ->
      ∑ mfix decl args A'
        (hmf : deep_mfix Σ Γ (fix_context mfix) mfix nds)
        (hsp : deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A'),
        (t = mkApps (tFix mfix idx) args) ×
        nth_error mfix idx = Some decl ×
        (forall x, typing Σ Γ x A' -> typing Σ Γ x T) ×
        (forall x, comp_principal Γ x A' -> comp_principal Γ x T) ×
        comp_residuals hmf × comp_residuals hsp
  | _ => unit
  end.

Lemma comp_neutral_fix_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_fix_inv_property h.
Proof.
  induction h; cbn [comp_neutral_fix_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? en; discriminate en).
  - (* the fixed point node itself *)
    intros idx0 nds0 nargs0 en. injection en as eidx ends enargs.
    subst nds0 nargs0 idx0. intros [r1 [r2 [r3 r4]]].
    exists mfix, decl, args, A, h2, h3.
    exact (eq_refl, (e, (fun x hx => hx, (fun x hx => hx, (r2, r3))))).
  - (* a reduction of the stored type keeps the form *)
    intros idx0 nds0 nargs0 en [r1 r2].
    destruct (IHh1 idx0 nds0 nargs0 en r1) as
      [xm [xd [xa [xA [xmf [xsp [xe [xn [rt [rp rest]]]]]]]]]].
    exists xm, xd, xa, xA, xmf, xsp.
    exact (xe, (xn, (fun x hx => comp_red_retype h2 r2 _ (rt x hx),
      (fun x hx => comp_principal_red h2 r2 (rp x hx), rest)))).
Qed.

Theorem comp_neutral_fix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompNeutralComparisonAt (nfFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_neutral_fix_inv ht _ _ _ eq_refl hresL) as
    [mfix [decl [args [AL [hmfL [hspL [-> [hnth [rtL [rpL [resmfL resspL]]]]]]]]]]].
  destruct (comp_neutral_fix_inv hw _ _ _ eq_refl hresR) as
    [mfix' [decl' [args' [AR [hmfR [hspR [-> [hnth' [_ [_ [resmfR resspR]]]]]]]]]]].
  (* the two blocks' premises, from the two nodes' typings *)
  destruct (annotated_mkApps_head htT) as [UL hFixL].
  destruct (annotated_mkApps_head hwT') as [UR hFixR].
  destruct (typing_fix_block hFixL) as [hgL [htyL [hbodL [hwfL hobL]]]].
  destruct (typing_fix_block hFixR) as [hgR [htyR [hbodR [hwfR hobR]]]].
  pose proof (hwΓ := typing_wf_local htT).
  pose proof (hwΔ := typing_wf_local hwT').
  pose proof (hFixRΓ := normal_ctx_bridge_typing wfΣ hm
    (type_Fix Σ Δ mfix' idx decl' hwΔ hgR hnth' htyR hbodR hwfR hobR)).
  destruct (typing_fix_block hFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ [hwfRΓ hobRΓ]]]].
  (* the two blocks, definition by definition *)
  pose proof (htypes := comp_mfix_types_comparison Γ Δ _ _
    mfix mfix' nds m1 hmfL hmfR hm resmfL resmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1 hmfL hmfR
    hm hbridge resmfL resmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cFix := cumul_Fix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock hobL hobRΓ).
  (* and the congruence is carried along the two spines *)
  pose proof (hhd := head_Fix Σ Γ mfix idx decl hnth).
  pose proof (htf := type_Fix Σ Γ mfix idx decl hwΓ hgL hnth htyL hbodL hwfL hobL).
  destruct (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) AL AR args args'
    (tFix mfix idx) (tFix mfix' idx) (tFix mfix idx) (tFix mfix' idx)
    (tFix mfix idx) (tFix mfix' idx) T T' hspL hspR
    hm resspL resspR eArgs hargsS htT hwT' htf (comp_principal_head hhd htf)
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU)
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU)
    (fun U hU => conv_retarget_head (wfΣ := wfΣ) hhd hU cFix))
    as [t' [u' [ht' [hp' [Ht [Hu Htu]]]]]].
  exists t', u'. exact (rtL _ ht', (rpL _ hp', (Ht, (Hu, Htu)))).
Qed.

(** ** The applied inductive, as a type and as a term

    Its arguments are compared by the argument level, and the walk the
    congruence wants is the one the node's own typing records.  The node stores
    the declaration, the instance's consistency and the sort equation, so what
    is read off the typing is only the instantiation. *)
Lemma comp_deep_type_whnf_ind_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  forall i nu nargs, n = nfInd i nu nargs -> comp_residuals h ->
  ∑ u args mdecl idecl
    (hargs : deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs),
    (T = tInd i u args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_leqb Σ idecl.(ind_sort)@[u] S = true ×
    comp_residuals hargs.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros i0 nu nargs' en; cbn [comp_residuals];
    try discriminate en.
  - injection en as ei enu enargs.
    subst i0 nu nargs'.
    intro r1.
    exists u, args, mdecl, idecl, h.
    refine (eq_refl, (eq_refl, (_, (_, (_, r1))))); assumption.
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_type_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompTypeComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ A B m S S' hm hA hB htA htB e hresL hresR X hAX hBX.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 _].
  apply andb_true_iff in e0 as [ei _].
  apply eqb_eq in ei. subst name.
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRed [hA'whnf [hresRed hresW]]]].
  destruct (comp_deep_type_whnf_ind_inv hA'whnf _ _ _ eq_refl hresW)
    as [u0 [args [mdL [idL [hargsL [-> [eu0 [hdL [cuL [_ hresArgsL]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  eapply (comp_type_reduction_step hRed hA'whnf hB hm htA htB e
    hresRed hresR); [|exact hAX|exact hBX].
  intros Δ0 X0 p R hX hm0 htX ep hresX Y hY _.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate ep.
  apply andb_true_iff in ep as [ep0 eArgs0].
  apply andb_true_iff in ep0 as [ei0 eInst0].
  apply eqb_eq in ei0. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst0) as [v ->].
  destruct (comp_deep_type_whnf_ind_inv hX _ _ _ eq_refl hresX)
    as [v1 [args' [mdR [idR [hargsR [-> [ev1 [hdR [cuR [_ hresArgsR]]]]]]]]]].
  apply normal_instance_injective in ev1. subst v1.
  destruct (comp_same_inductive hdL hdR) as [-> ->].
  destruct (typing_ind_args hY i u args eq_refl) as [mdL' [idL' [hdL' [_ hiL]]]].
  destruct (comp_same_inductive hdL hdL') as [-> ->].
  destruct (typing_ind_args htX i v args' eq_refl)
    as [mdR' [idR' [hdR' [_ hiR]]]].
  destruct (comp_same_inductive hdL hdR') as [-> ->].
  pose proof (ecmp := proj1 (normal_instance_eqb_spec Σ u v) eInst0).
  pose proof (hargs := comp_args_cumul_ctx_inst
    (c := inductive_mind i) (decl := InductiveDecl mdL)
    (Θ := mdL.(ind_params) ,,, idL.(ind_indices)) hargsL hargsR
    (conv_boundary_ind_lookup (wfΣ := wfΣ) hdL) cuL cuR ecmp
    (typing_wf_local hY)
    (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdL) hm0 eArgs0 hat
    (comp_args_typing_ind_telescope (typing_wf_local hY) hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htX) hdL cuR hiR)
    hresArgsL hresArgsR).
  pose proof (@cumul_ctx_inst_impl _ (fun Δ1 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ1 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  exact (normal_ind_comparison_from_args wfΣ (typing_wf_local hY) hdL cuL cuR
    hY ecmp hargsPlain).
Qed.

Lemma comp_deep_normal_whnf_ind_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall i nu nargs, n = nfInd i nu nargs -> comp_residuals h ->
  ∑ u args mdecl idecl S
    (hargs : deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs),
    (t = tInd i u args) × (nu = normal_instance u) ×
    (A = tSort S) × (nA = nfSort S) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_leqb Σ idecl.(ind_sort)@[u] S = true ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros iI nuI nargsI en; cbn [comp_residuals];
    try discriminate en.
  2:{ intros _. exfalso.
      match goal with
      | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (normal_derivation_comp_neutral_nf hn) as hf
      end.
      cbn [comp_neutral_nf_property] in hf. rw en in hf.
      cbn [neutral_nf] in hf. discriminate hf. }
  injection en as ei enu enargs. subst nuI nargsI iI.
  intros [r1 r2]. exists u, args, mdecl, idecl, S, h2.
  refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_, r2))))))); assumption.
Qed.

Theorem comp_whnf_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hresL hresR
    htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_ind_inv ht _ _ _ eq_refl hresL)
    as [u0 [args [mdL [idL [S [hargsL
      [-> [eu0 [-> [-> [hdL [cuL [eSL resargsL]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_deep_normal_whnf_ind_inv hw _ _ _ eq_refl hresR)
    as [v [args' [mdR [idR [S' [hargsR
      [-> [-> [-> [-> [hdR [cuR [eSR resargsR]]]]]]]]]]]]].
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eInd eInst].
  apply eqb_eq in eInd. subst name.
  destruct (comp_deep_type_of_whnf (dn_whnf_ind Σ Γ i u args)
    (dn_type_ind Σ Γ i u args mdL idL S nargs hdL cuL
      (typing_wf_sort wfΣ htA) eSL hargsL)
    tt resargsL) as [hAt resAt].
  destruct (comp_deep_type_of_whnf (dn_whnf_ind Σ Δ i v args')
    (dn_type_ind Σ Δ i v args' mdR idR S' m2 hdR cuR
      (typing_wf_sort wfΣ huB) eSR hargsR)
    tt resargsR) as [hBt resBt].
  assert (e : normal_form_eqb Σ (nfInd i (normal_instance u) nargs)
    (nfInd i (normal_instance v) m2) = true).
  { cbn [normal_form_eqb]. now rw eqb_refl eInst eArgs. }
  exact (comp_type_ind_comparison hat Γ Δ (tInd i u args) (tInd i v args')
    (nfInd i (normal_instance v) m2) S S' hm hAt hBt htA huB e
    resAt resBt T htT huT).
Qed.

(** ** The cofixpoint node

    A cofixpoint applied to a spine is a value at its inductive type, so this
    is the fixed point's argument at the weak-head layer: the two blocks compare
    definition by definition and the congruence is carried along the two
    spines. *)
Lemma comp_deep_normal_whnf_cofix_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall idx nds nargs, n = nfCoFix idx nds nargs -> comp_residuals h ->
  ∑ mfix decl args TS
    (hmf : deep_mfix Σ Γ (fix_context mfix) mfix nds)
    (hsp : deep_spine Σ Γ (tCoFix mfix idx) decl.(dtype) args nargs TS),
    (t = mkApps (tCoFix mfix idx) args) ×
    nth_error mfix idx = Some decl ×
    comp_residuals hmf × comp_residuals hsp.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros idx0 nds0 nargs0 en; cbn [comp_residuals];
    try discriminate en.
  2:{ intros _. exfalso.
      match goal with
      | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (normal_derivation_comp_neutral_nf hn) as hf
      end.
      cbn [comp_neutral_nf_property] in hf. rw en in hf.
      cbn [neutral_nf] in hf. discriminate hf. }
  injection en as eidx eds eas. subst nds0 nargs0 idx0.
  intros [r1 [r2 [r3 r4]]].
  exists mfix, decl, args, T, h2, h3.
  exact (eq_refl, (e, (r2, r3))).
Qed.

Theorem comp_whnf_cofix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompWhnfComparisonAt (nfCoFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hresL hresR
    htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_deep_normal_whnf_cofix_inv ht _ _ _ eq_refl hresL)
    as [mfix [decl [args [TS [hmfL [hspL
      [-> [hnth [resmfL resspL]]]]]]]]].
  destruct (comp_deep_normal_whnf_cofix_inv hw _ _ _ eq_refl hresR)
    as [mfix' [decl' [args' [TS' [hmfR [hspR
      [-> [hnth' [resmfR resspR]]]]]]]]].
  destruct (annotated_mkApps_head htA) as [UL hCoL].
  destruct (annotated_mkApps_head huB) as [UR hCoR].
  destruct (typing_cofix_block hCoL) as [hgL [htyL [hbodL hwfL]]].
  destruct (typing_cofix_block hCoR) as [hgR [htyR [hbodR hwfR]]].
  pose proof (hwΓ := typing_wf_local htA).
  pose proof (hwΔ := typing_wf_local huB).
  pose proof (hCoFixRΓ := normal_ctx_bridge_typing wfΣ hm
    (type_CoFix Σ Δ mfix' idx decl' hwΔ hgR hnth' htyR hbodR hwfR)).
  destruct (typing_cofix_block hCoFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  pose proof (htypes := comp_mfix_types_comparison Γ Δ _ _
    mfix mfix' nds m1 hmfL hmfR hm resmfL resmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1 hmfL hmfR
    hm hbridge resmfL resmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cCoFix := cumul_CoFix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock).
  pose proof (hhd := head_CoFix Σ Γ mfix idx decl hnth).
  pose proof (htf := type_CoFix Σ Γ mfix idx decl hwΓ hgL hnth htyL hbodL hwfL).
  destruct (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) TS TS' args args'
    (tCoFix mfix idx) (tCoFix mfix' idx) (tCoFix mfix idx) (tCoFix mfix' idx)
    (tCoFix mfix idx) (tCoFix mfix' idx) A B hspL hspR
    hm resspL resspR eArgs hargsS htA huB htf (comp_principal_head hhd htf)
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU)
    (fun U hU => cumul_Refl typing Σ _ Conv _ _ hU)
    (fun U hU => conv_retarget_head (wfΣ := wfΣ) hhd hU cCoFix))
    as [t' [u' [_ [_ [Ht [Hu Htu]]]]]].
  exact (comp_neutral_common Ht Hu Htu T htT huT).
Qed.

(** ** The constructor node

    The arguments are compared by the argument level along the constructor's
    telescope, and [cumul_Construct] concludes at the type the node's
    declaration computes, which uniqueness of typing carries to the type the
    consumer asks for.  The instantiation the walk needs is the one the node's
    typing records, which [constructor_telescope_typing] reads off it. *)
Lemma comp_deep_normal_whnf_construct_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall i k u nargs md id cd,
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  n = nfConstruct i k (normal_instance u) nargs -> comp_residuals h ->
  ∑ args md' id' cd'
    (hargs : deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs),
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) md' id' cd' ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros iI kI uI nargsI mdI idI cdI hd0 hp en;
    cbn [comp_residuals]; try discriminate en.
  - injection en as ei ek enu enargs.
    subst nargsI iI kI.
    apply normal_instance_injective in enu. subst uI.
    intros [r1 [r2 r3]]. exists args, mdecl, idecl, cdecl, h2.
    exact (eq_refl, (d, r2)).
  - (* the record rule builds the same form, and the declaration's eta flag
       tells the two apart *)
    intros _. exfalso.
    injection en as ei ek enu enargs. subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_construct_comparison {i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct i k (normal_instance u) nargs).
Proof.
  intros hd0 hp hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hresL hresR
    htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_construct_inv ht _ _ _ _ _ _ _ hd0 hp
    eq_refl hresL)
    as [args [mdL [idL [cdL [hargsL [-> [hdL resargsL]]]]]]].
  destruct (comp_deep_normal_whnf_construct_inv hw _ _ _ _ _ _ _ hd0 hp
    eq_refl hresR)
    as [args' [mdR [idR [cdR [hargsR [-> [hdR resargsR]]]]]]].
  (* the declarations are the one the hypothesis names *)
  pose proof hd0 as hd0g. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hd0g; tea.
  unshelve eapply declared_constructor_to_gen in hdLg; tea.
  unshelve eapply declared_constructor_to_gen in hdRg; tea.
  destruct (declared_constructor_inj hd0g hdLg) as [-> [-> ->]].
  destruct (declared_constructor_inj hd0g hdRg) as [-> [-> ->]].
  (* the two instantiations, from the two nodes' typings *)
  destruct (typing_construct_origin htA i k u args eq_refl)
    as [mdL' [idL' [cdL' [hdL' cuL]]]].
  destruct (typing_construct_origin huB i k v args' eq_refl)
    as [mdR' [idR' [cdR' [hdR' cuR]]]].
  assert (mdL' = md /\ idL' = id /\ cdL' = cdR) as [-> [-> ->]].
  { pose proof hdL' as hx.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    destruct (declared_constructor_inj hdLg hx) as [? [? ?]]. intuition. }
  assert (mdR' = md /\ idR' = id /\ cdR' = cdR) as [-> [-> ->]].
  { pose proof hdR' as hx.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    destruct (declared_constructor_inj hdLg hx) as [? [? ?]]. intuition. }
  pose proof (hiL := constructor_telescope_typing wfΣ hdL htA).
  pose proof (hiR := constructor_telescope_typing wfΣ hdR huB).
  pose proof (hargs := comp_args_cumul_ctx_inst_cstr hargsL hargsR hdL cuL cuR
    (proj1 (normal_instance_eqb_spec Σ u v) eInst) (typing_wf_local htA)
    hm eArgs hat
    (comp_args_typing_cstr_telescope (typing_wf_local htA) hdL cuL hiL)
    (comp_args_typing_cstr_telescope (typing_wf_local huB) hdR cuR hiR)
    resargsL resargsR).
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cNode : cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i md cdR u args)).
  { eapply cumul_Construct;
      [exact (typing_wf_local htA)|exact hdL|exact cuL|exact cuR
      |exact (proj1 (normal_instance_eqb_spec Σ u v) eInst)|exact hargsPlain]. }
  exact (conv_retarget_head (wfΣ := wfΣ)
    (head_Construct Σ Γ i k u args md id cdR hdL) htT cNode).
Qed.

(** ** Record eta

    The node compares two record values through their expansions, which are
    constructor nodes applied to the parameters and the projections, so typing
    one asks for the walk of the constructor's telescope that its arguments
    make.  The certificate development never needs it, because its argument
    walk carries that instantiation as a typing premise; the computational walk
    carries none.  It is a theorem:
    [PCUICAnnotatedProjection.record_eta_instantiation] reads the projections'
    own typings, which come as a substitution for the SMASHED fields, back as a
    telescope walk.  The statement is still named here, since the node is
    stated at it, and discharged just below. *)
Definition RecordEtaInstantiation : Type :=
  forall Γ ind md id cd u params x S,
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    typing Σ Γ (tInd ind u params) (tSort S) ->
    typing Σ Γ x (tInd ind u params) ->
    ctx_inst (typing Σ) Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md id u params x)
      (List.rev (cstr_telescope ind md cd u)).

(** And it holds: the record's own type gives the parameters' walk and their
    number, and the expansion's projections are the substitution the declared
    projections already carry. *)
Theorem comp_record_eta_instantiation : RecordEtaInstantiation.
Proof.
  intros Γ ind md id cd u params x S hd heta hind hx.
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  destruct (typing_ind_args hind ind u params eq_refl)
    as [md' [id' [hd' [cu hpar]]]].
  pose proof (hdi := proj1 hd).
  pose proof hdi as hdig. pose proof hd' as hd'g.
  unshelve eapply declared_inductive_to_gen in hdig, hd'g; tea.
  destruct (declared_inductive_inj hdig hd'g) as [-> ->].
  assert (hlen : #|params| = md.(ind_npars)).
  { rw (record_params_length wfΣ hdi eindices hind).
    symmetry.
    exact (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hdi)). }
  assert (hip : ctx_inst (typing Σ) Γ params
    (List.rev (subst_instance u md.(ind_params)))).
  { unfold ind_telescope in hpar. rw eindices /= in hpar. exact hpar. }
  exact (record_eta_instantiation hd heta cu hx hlen hip).
Qed.

Lemma comp_deep_normal_whnf_record_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall ind u nargs md id cd,
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  n = nfConstruct ind 0 (normal_instance u) nargs -> comp_residuals h ->
  ∑ params md' id' cd'
    (hargs : deep_args Σ Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md' id' u params t)
      (List.rev (cstr_telescope ind md' cd' u)) nargs),
    (A = tInd ind u params) ×
    declared_constructor Σ (ind, 0) md' id' cd' ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  depelim h; intros indI uI nargsI mdI idI cdI hd0 heta en;
    cbn [comp_residuals]; try discriminate en.
  - (* the non-record constructor rule, ruled out by the eta flag *)
    intros _. exfalso.
    injection en as ei ek enu enargs. subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - injection en as ei enu enargs.
    subst nargsI indI.
    apply normal_instance_injective in enu. subst uI.
    intros [r1 [r2 r3]]. exists params, mdecl, idecl, cdecl, h3.
    exact (eq_refl, (d, r3)).
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_record_comparison {ind u nargs md id cd} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct ind 0 (normal_instance u) nargs).
Proof.
  intros hd heta hat
    Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hresL hresR htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_record_inv ht _ _ _ _ _ _ hd heta
    eq_refl hresL)
    as [params [mdL [idL [cdL [hargsL [-> [hdL resargsL]]]]]]].
  destruct (comp_deep_normal_whnf_record_inv hw _ _ _ _ _ _ hd heta
    eq_refl hresR)
    as [params' [mdR [idR [cdR [hargsR [-> [hdR resargsR]]]]]]].
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [-> [-> ->]].
  destruct (declared_constructor_inj hdg hdRg) as [-> [-> ->]].
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  (* the two record types are sorted, by the typing boundary of the two scrutinees *)
  destruct (annotated_typing_boundary htA) as [SL hindL].
  destruct (annotated_typing_boundary huB) as [SR hindR].
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  destruct (typing_ind_args hindL ind u params eq_refl)
    as [mdA [idA [hdA [cu hpar]]]].
  destruct (typing_ind_args hindR ind v params' eq_refl)
    as [mdB [idB [hdB [cv hparVΔ]]]].
  pose proof (proj1 hd) as hdi.
  pose proof hdi as hdig. pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdig, hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdig hdAg) as [-> ->].
  destruct (declared_inductive_inj hdig hdBg) as [-> ->].
  pose proof (hwΓ := typing_wf_local htA).
  (* the arguments of the two expansions, pairwise and along the telescope *)
  pose proof (hciL := comp_record_eta_instantiation Γ ind md id cdR u params t
    SL hd heta hindL htA).
  pose proof (hciR := comp_record_eta_instantiation Δ ind md id cdR v params' w
    SR hd heta hindR huB).
  pose proof (htyL := comp_args_typing_cstr_telescope hwΓ hd cu hciL).
  pose proof (htyR := comp_args_typing_cstr_telescope (typing_wf_local huB)
    hd cv hciR).
  pose proof (hpairs := comp_args_pairwise hargsL hargsR hm eArgs hat
    htyL htyR resargsL resargsR).
  pose proof (hargsC := comp_args_cumul_ctx_inst_cstr hargsL hargsR hd cu cv
    hu hwΓ hm eArgs hat htyL htyR resargsL resargsR).
  (* their parameter prefix is the parameter comparison *)
  pose proof (record_params_length wfΣ hdi eindices hindL) as hlenL.
  pose proof (record_params_length wfΣ hdi eindices hindR) as hlenR.
  assert (hlen : #|params| = #|params'|) by (rw hlenL hlenR; reflexivity).
  pose proof (hparPairs := All2_prefix hlen hpairs).
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm hparVΔ) as hparV.
  assert (hparcmp : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
    (List.rev (ind_telescope md id u))).
  { unfold ind_telescope in hpar, hparV |- *.
    exact (cumul_ctx_inst_instances_of_pairs (wfΣ := wfΣ)
      (c := inductive_mind ind) (decl := InductiveDecl md)
      (conv_boundary_ind_lookup (wfΣ := wfΣ) hdi) cu cv hu hwΓ
      (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hdi) hpar hparV
      hparPairs). }
  pose proof (htRΓ := normal_ctx_bridge_typing wfΣ hm huB).
  pose proof (record_scrutinee_retype wfΣ Γ ind md id u v params params' w
    hdi cu cv hu hpar hparcmp htRΓ) as htW.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ)
    (proj1 hdi)) as hnpars.
  rw -hnpars in hlenL hlenR.
  pose proof hparcmp as hparcmpP.
  pose proof hpar as hparU.
  unfold ind_telescope in hparcmpP, hparU, hparV.
  rw eindices /= in hparcmpP hparU hparV.
  assert (hParBack : All2
    (fun b a => forall U, typing Σ Γ b U -> typing Σ Γ a U ->
      cumulSpec0 typing Σ Γ Conv b a U) params' params).
  { eapply All2_swap. eapply All2_impl; [exact hparPairs|].
    intros a b hab U hb ha. exact (cumul_Sym typing Σ Γ Conv _ _ _ (hab U ha hb)). }
  pose proof (record_projections_reverse wfΣ Γ ind md id cdR u v
    params params' w hd hlenL hlenR eInst hparU hparV hparcmpP
    htW htRΓ) as hProjBack.
  assert (hAdjust : All2
    (fun b a => forall U, typing Σ Γ b U -> typing Σ Γ a U ->
      cumulSpec0 typing Σ Γ Conv b a U)
    (params' ++ PCUICCumulativitySpec.record_projections ind md id v params' w)
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params w)).
  { apply All2_app; assumption. }
  pose proof (typing_record_eta wfΣ hd heta hindL hciL) as hEtaL.
  (* the final arguments expand the right scrutinee at the LEFT record type *)
  pose proof (record_eta_instantiation (wfΣ := wfΣ) hd heta cu htW hlenL
    hparU) as hciW.
  pose proof (cumul_ctx_inst_typed_fst
    (cstr_cumul_ctx_inst_typed_then wfΣ Γ ind 0 u md id cdR _ _ _
      hd cu (typing_wf_local hEtaL) hciW hargsC hAdjust))
    as hCtorArgs.
  assert (cPrem : cumulSpec0 typing Σ Γ Conv
    (record_eta ind md id cdR u params t)
    (record_eta ind md id cdR u params w) (tInd ind u params)).
  { unfold record_eta.
    assert (cCtor : cumulSpec0 typing Σ Γ Conv
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t))
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params w))
      (cstr_node_type ind md cdR u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t))).
    { eapply cumul_Construct; [exact (typing_wf_local hEtaL)|exact hd|
        exact cu|exact cu|reflexivity|].
      exact hCtorArgs. }
    exact (conv_retarget_head (wfΣ := wfΣ)
      ltac:(eapply head_Construct; exact hd) hEtaL cCtor). }
  pose proof (cumul_η_record typing Σ Γ Conv t w ind md id cdR u params
    hd heta htA htW cPrem) as cEta.
  (* record eta is a fixed-type rule *)
  exact (hNarrow Γ Conv t w _ T cEta htT huT).
Qed.

(** ** A neutral type

    A type whose form is neutral is a neutral judgement at a sort, and the
    neutral property concludes at whichever type its consumer has a typing for,
    which here is the sort the type judgement records. *)
Theorem comp_type_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompTypeComparisonAt n.
Proof.
  intros hn hNeutral Γ Δ A B m S S' hm hA hB htA htB e hresL hresR.
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRedA [hA'whnf [hresRed hresW]]]].
  destruct (comp_deep_red_type_conv hRedA hresRed htA) as [htA' cAA'].
  eapply (comp_type_reduction_step hRedA hA'whnf hB hm htA htB e
    hresRed hresR).
  intros Δ0 X p R hX hm0 htX ep hresX Y hY hXY.
  destruct (comp_deep_type_whnf_neutral_inv hA'whnf hn hresW)
    as [sL [UL [hNL [_ hresNL]]]].
  destruct (comp_deep_type_whnf_neutral_inv hX
    (neutral_nf_eqb Σ n p hn ep) hresX) as [sR [UR [hNR [_ hresNR]]]].
  destruct (hNeutral Γ Δ0 A' X (tSort sL) (tSort sR) UL UR p
    (tSort S) (tSort R) hm0 hNL hNR ep htA' htX hresNL hresNR)
    as [t' [u' [_ [_ [Ht [Hu Htu]]]]]].
  exact (comp_neutral_common Ht Hu Htu Y hY hXY).
Qed.

(** ** The guard of the irrelevant iota step

    The step's rule normalizes its two tested types at the PREDICATE's sort,
    and the case node's own typing sorts both of them there: the left one by
    weakening the result type's sorting along the branch's context, the right
    one as a premise of the branch typing.  So the two normalizations the rule
    carries, read by comparison soundness, give the conversion the reduction
    asks for, and the guard is a theorem rather than an assumption. *)
Lemma comp_irrelevant_iota_guard_sorts {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {T} :
  typing Σ Γ (tCase ci p c brs) T ->
  wf_local Σ (ic_context d)
  × typing Σ (ic_context d) (ic_left d) (tSort p.(psort))
  × typing Σ (ic_context d) (ic_right d) (tSort p.(psort)).
Proof.
  intro ht.
  destruct (annotated_case_parts ht)
    as [ps [md [id [hd [hret [hc [hside hbrs]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hside; assumption).
  pose proof (case_type_sorting hd hret hside hc) as hres.
  destruct hbrs as [wfbrs hall].
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl))
    by (rw (ic_one_constructor d); reflexivity).
  assert (hbr : nth_error brs 0 = Some d.(ic_branch))
    by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  destruct (All2i_nth_error_r _ _ _ _ _ _ hall hbr) as [cd' [hcd' hbranch]].
  rw hcd in hcd'. injection hcd' as <-.
  destruct hbranch as [ha [hw [hbody hbodysort]]].
  split; [exact hw|].
  pose proof (weakening Σ Γ _
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c)
    (tSort ps) wfΣ hw hres) as hlift.
  cbn in hlift.
  split; [unfold ic_left, case_comparison_left|unfold ic_right];
    rw eps; [exact hlift|exact hbodysort].
Qed.

Lemma comp_irrelevant_iota_guard {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr}
    (hL : deep_type Σ (ic_context d) (ic_left d) nl p.(psort))
    (hR : deep_type Σ (ic_context d) (ic_right d) nr p.(psort)) :
  CompTypeComparisonAt nl -> comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nl nr = true ->
  forall T, typing Σ Γ (tCase ci p c brs) T ->
    cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d)
      (tSort p.(psort)).
Proof.
  intros hcmp resL resR e T ht.
  destruct (comp_irrelevant_iota_guard_sorts d ht) as [hw [htL htR]].
  exact (hcmp (ic_context d) (ic_context d) (ic_left d) (ic_right d) nr
    p.(psort) p.(psort) (normal_ctx_bridge_refl hw) hL hR htL htR e
    resL resR _ htL htR).
Qed.

(** ** The assembly

    Every judgement of the computational relation exposes the comparison its
    enclosing rule needs, so one induction over the derivation feeds each node
    the properties of its own components.  The weak-head layer and the normal
    judgement are distinguished here, since the bridge between them is a
    theorem rather than an identity. *)
(** A type's two comparison properties, carried down the components of a
    product, since an application compares against its head's product
    component by component. *)
Fixpoint comp_type_parts (n : normal_form) : Type :=
  match n with
  | nfProd _ _ _ a b =>
      (CompTypeComparisonAt a × CompTypeCumulAt a × comp_type_parts a) ×
      (CompTypeComparisonAt b × CompTypeCumulAt b × comp_type_parts b)
  | _ => unit
  end.

Definition comp_comparison_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      CompTypeComparisonAt n × CompTypeCumulAt n × comp_type_parts n
  | nj_normal _ _ n _ _ _ => CompNormalComparisonAt n
  | nj_normal_whnf _ _ n _ _ _ => CompWhnfComparisonAt n
  | nj_neutral _ _ n _ _ => CompNeutralComparisonAt n
  | nj_args _ _ _ n => comp_args_comparison_sound n
  | nj_spine _ _ _ _ n _ => comp_spine_comparison_sound n
  | nj_context _ _ n => comp_context_comparison_sound n
  | nj_branches _ _ _ _ _ _ _ _ n => comp_branches_comparison_sound n
  | nj_mfix _ _ _ n => comp_mfix_comparison_sound n
  | _ => unit
  end.

Lemma normal_derivation_comp_comparison_sound
    {j} (h : normal_derivation Σ j) : comp_comparison_property j.
Proof.
  induction h; cbn [comp_comparison_property] in *; try exact tt;
    cbn [comp_type_parts] in *;
    repeat match goal with H : _ × _ |- _ => destruct H end;
    try assumption.
  all: try solve [cbn [comp_spine_comparison_sound comp_args_comparison_sound
      comp_context_comparison_sound comp_branches_comparison_sound
      comp_mfix_comparison_sound]; repeat split; assumption].
  (* the type nodes, whose order is the equality away from a sort and a
     product *)
  all: try solve [cbn [comp_type_parts]; repeat split; first
    [ exact tt | assumption
    | eauto 7 using comp_type_sort_comparison, comp_type_product_comparison,
        comp_type_ind_comparison, comp_type_sort_cumul, comp_type_product_cumul
    | apply comp_type_cumul_of_comparison;
      [intros ? ?; discriminate|intros ? ? ? ? ? ?; discriminate|];
      eauto 7 using comp_type_ind_comparison ]].
  all: try solve [eauto 7 using comp_type_sort_comparison,
    comp_type_product_comparison, comp_type_ind_comparison,
    comp_normal_proof_comparison, comp_whnf_sort_comparison,
    comp_whnf_product_comparison, comp_whnf_lambda_comparison,
    comp_whnf_ind_comparison, comp_whnf_cofix_comparison,
    comp_whnf_construct_comparison, comp_neutral_rel_comparison,
    comp_neutral_const_comparison, comp_neutral_app_comparison,
    comp_neutral_proj_comparison, comp_neutral_case_comparison,
    comp_neutral_case_empty_comparison, comp_neutral_case_irrel_comparison,
    comp_neutral_fix_comparison].
  1:{ repeat split. 1: apply comp_type_ind_comparison; assumption. apply comp_type_cumul_of_comparison; [intros ? ?; discriminate|intros ? ? ? ? ? ?; discriminate|]. apply comp_type_ind_comparison; assumption. }
  (* a neutral form read as a type *)
  1:{ pose proof (normal_derivation_comp_neutral_nf h2) as hn.
      pose proof (comp_type_of_neutral hn IHh2) as hc.
      refine (hc, (_, _)).
      - apply comp_type_cumul_of_comparison; [| |exact hc].
        + intros ? ->. cbn in hn. discriminate hn.
        + intros ? ? ? ? ? ->. cbn in hn. discriminate hn.
      - destruct nA; try exact tt. cbn in hn. discriminate hn. }
  (* the bridge from the weak-head layer to the normal judgement *)
  1:{ apply comp_normal_of_whnf; [|exact IHh3].
      destruct n; cbn [proof_form]; try reflexivity.
      exfalso. exact (normal_derivation_comp_proof h3 _ eq_refl). }
  (* record eta, whose bookkeeping is the named statement *)
  1:{ exact (comp_whnf_record_comparison d e IHh3). }
  (* a neutral form at the weak-head layer *)
  eapply comp_whnf_of_neutral; [|exact IHh2].
  exact (normal_derivation_comp_neutral_nf h2).
Qed.

(** Every residual premise a derivation collects is a theorem or the quotient
    retyping statement.  The
    projection's is the named statement about a projected field's type, which
    speaks of no normalization; the irrelevant iota guard's is the comparison
    of the two types that node normalizes, which comparison soundness proves,
    and the residuals of the two sub-derivations it needs for that are the
    induction's own hypotheses.  This is what retires the guard: the
    assumption is replaced by an induction that uses the node's own
    components. *)
Lemma normal_derivation_comp_residuals {j} (h : normal_derivation Σ j) :
  comp_residuals h.
Proof.
  induction h; cbn [comp_residuals] in *; try exact tt;
    try solve [repeat split; assumption].
  (* the irrelevant iota guard, from the node's own two type derivations *)
  1:{ refine (_, (IHh1, IHh2)).
      exact (comp_irrelevant_iota_guard d h1 h2
        (normal_derivation_comp_comparison_sound h1).1 IHh1 IHh2
        (normal_case_guard_comparison _ _ _ _ e)). }
  all: intros T ht.
  (* a projected field: the constructor's own walk types it *)
  1: eapply (projected_field_retyping wfΣ hInj hSorts); eassumption.
  (* the quotient reducts: the retyping statement *)
  1: eapply (fst hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption.
  eapply (snd hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption.
Qed.

(** Equal computational forms imply conversion at the common assigned
    type, given both source typings and the corresponding type sortings. *)
Theorem comp_deep_normal_comparison_sound
    {Γ t u A n m nA mA s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  comp_sorted_at Γ A s -> comp_sorted_at Γ A s' ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu e hAs hAs' htA huA.
  pose proof (normal_derivation_comp_comparison_sound ht) as hs.
  exact (hs Γ Γ t u A A m nA mA s s' A
    (normal_ctx_bridge_refl (typing_wf_local htA)) ht hu hAs hAs' htA huA
    e (normal_derivation_comp_residuals ht)
    (normal_derivation_comp_residuals hu) htA huA).
Qed.

(** Declarative conversion for the irrelevant iota comparison guard. *)
Theorem comp_irrelevant_iota_guard_conversion : IrrelevantIotaGuardConversion Σ.
Proof.
  intros Γ ci p c brs d nl nr hL hR e T ht.
  exact (comp_irrelevant_iota_guard d hL hR
    (normal_derivation_comp_comparison_sound hL).1
    (normal_derivation_comp_residuals hL)
    (normal_derivation_comp_residuals hR) e T ht).
Qed.

Theorem comp_whred_comparison_sound {Γ t u T} (hr : whred Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  exact (comp_residuals_whred_sound wfΣ hInj hSorts hr
    (normal_derivation_comp_residuals hr)).
Qed.

(** ** The term level, assembled for the nodes it covers *)

End Comparison.
End ComputationalComparison.
