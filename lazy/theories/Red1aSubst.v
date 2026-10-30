(* Distributed under the terms of the MIT license. *)
(** * Red1aSubst.v — [red1a] under a mixed, reducing substitution (WP-M-b)

    [red1a] ([EngineSpec.v]) reduces the ERASED positions of a term only:
    the annotations ([tLambda]'s codomain, [tApp]'s domain and codomain,
    [tLetIn]'s body type, [tProj]'s parameters) are never reduced.  Hence a
    reduction [s →*a t] of a substituted term does not give
    [subst0 [s] u →*a subst0 [t] u] when the variable occurs in an
    annotation of [u].  The witness of the substituted term is instead the
    MIXED substitution [msubst ss ts k u]: [ss] at the erased occurrences,
    [ts] at the annotation occurrences.

    - [reds_map]: a one-step congruence of [red1a] is one of [reds_a].
    - §5: why the uniform substitution is not a [reds_a]-witness.
    - §6 (V3's "third way", the current path): [inject_holds] in origin
      form, witnessed by the uniform [subst0 rs u]; [held_subst_typing] is
      its metatheory.

    The mixed-substitution route (old §1, §3, §4: [msubst],
    [reds_a_msubst_gen]) needed the typing of [msubst], blocked by the guard
    axioms ([lazy/gates/WP-Mb.md], "Run 2"); it was abandoned in run 3 and
    deleted in W3a-1 (no consumer). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICOnOne PCUICInduction.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec OriginSyntactic.
From MetaRocq.Lazy Require Import ValueRep.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require OriginTyped Red1aRename.
From MetaRocq.PCUIC Require Import PCUICSubslet PCUICSubstitution PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".


Abbreviation red1a := EngineSpec.red1a.

(** ** 2. Many annotated steps, and their congruences *)

Section Reds.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

(** A one-step congruence is a many-step congruence. *)
Lemma reds_map {Γ Γ'} (f : term -> term) :
  (forall x y, red1a Σ Γ' x y -> red1a Σ Γ (f x) (f y)) ->
  forall x y, reds_a Σ Γ' x y -> reds_a Σ Γ (f x) (f y).
Proof.
  intros hf x y r. induction r as [t|t u w r _ IH]; [apply rs_refl|].
  exact (rs_step _ _ _ (hf _ _ r) IH).
Qed.

End Reds.

(** W3 lane (a) deleted the closed forms [reds_a_msubst],
    [reds_a_msubst_typed], [reds_a_msubst1] (no consumer; they typed the
    chain by subject reduction along [red1a], the guard's in-block steps).
    [reds_a_weaken] (subject reduction along [red1a]) lost its last consumer
    [ValueTreeGoodInject.reds_a_subst_msubst] in W3d-1 (exact injection
    environment) and was deleted ([lazy/gates/WP-urp-w3d1.md]).
    W3a-1 deleted the rest of the off-path WP-M-b route, which had no consumer:
    [msubst] and its equations ([msubst_same], [trans_msubst(_subst)]), the
    list/fixpoint congruences of [reds_a] ([reds_list(0)], [reds_onone2(_list)],
    [reds_mfix]), red-readiness ([ra_ready], [typing_ra_ready]),
    [reds_a_msubst_gen] (in-block [red1a] steps under a substitution), and
    [red1a_weakening(_holds)] ([lazy/gates/WP-urp-w3a1.md]). *)

(** ** 5. Why a uniform substitution does not REDUCE to the held term

    [red1a] never changes the codomain annotation of a λ (the λ is not a
    redex, and no congruence reaches the annotation), so a uniform
    [subst0 ss u] whose λ codomain mentions a substituted variable cannot
    reduce to [subst0 ts u] unless the two codomains coincide.  So a
    [holds]-witness of [subst0 ts u] itself would have to be [msubst]
    (§1–4), whose typing (WP-M-b (iii)) is blocked by the guard axioms.
    Spec v6.6 therefore states [inject_holds] in ORIGIN form: the value
    holds [subst0 rs u] (its own witness, by reflexivity), which is only
    CONVERTIBLE to [subst0 ts u]; §6 proves that conversion. *)

Lemma mkApps_tLambda_inv f args na sA sB A B b :
  mkApps f args = tLambda na sA sB A B b -> args = [] × f = tLambda na sA sB A B b.
Proof.
  induction args as [|a args IH] in f |- *; cbn; [intros ->; split; reflexivity|].
  intros e. destruct (IH _ e) as [_ e2]. unfold mkApp in e2. destruct a; discriminate.
Qed.

Lemma red1a_lambda_codomain {Σ Γ na sA sB A B b u} :
  red1a Σ Γ (tLambda na sA sB A B b) u -> ∑ A' b', u = tLambda na sA sB A' B b'.
Proof.
  intros r. remember (tLambda na sA sB A B b) as x eqn:ex.
  destruct r; try discriminate; try (injection ex; intros; subst; do 2 eexists; reflexivity).
  apply mkApps_tLambda_inv in ex as [-> ex]. discriminate.
Qed.

Lemma reds_a_lambda_codomain {Σ Γ na sA sB A B b u} :
  reds_a Σ Γ (tLambda na sA sB A B b) u -> ∑ A' b', u = tLambda na sA sB A' B b'.
Proof.
  intros r. remember (tLambda na sA sB A B b) as x eqn:ex.
  induction r as [t|t u w r _ IH] in A, b, ex |- *; subst.
  - do 2 eexists; reflexivity.
  - destruct (red1a_lambda_codomain r) as [A' [b' ->]]. exact (IH _ _ eq_refl).
Qed.

(** The concrete failing case: [Ξ = [x : s]], [u = λ (y : x). y] (codomain
    annotation [x], i.e. [tRel 1] under the binder).  Then [subst0 [r] u]
    reduces to [subst0 [t] u] only if [lift0 1 r = lift0 1 t]. *)
Lemma uniform_subst_not_witness Σ Γ na s s' r t :
  reds_a Σ Γ (subst0 [r] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0)))
             (subst0 [t] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0))) ->
  lift0 1 r = lift0 1 t.
Proof.
  cbn. intros h. destruct (reds_a_lambda_codomain h) as [A' [b' e]].
  injection e. intros _ e1 _. first [exact e1|exact (eq_sym e1)].
Qed.

(** ** 6. The third way: the uniform witness [subst0 rs t] (spec v6.6)

    The consumer is the instance of [inject_holds] (and of
    [closure_subst_holds], at [Ξ := Δ], [ts := List.rev ts]).  The
    environment's held values give witnesses [rs]: at an assumption of
    [Ξ] a typed [r] CONVERTIBLE to [t] (V3 run 5: [holds] carries its
    reduction in an existential context [Γr] (M-c), so at [Γ] the
    consumer reads [typing r B × cumulSpec0 r t B], [rep_c_conv]; the
    proofs below only ever used the conversion [reds_cumul] gave); at a let of [Ξ]
    with body [b] the value is [inject]'s thunk of [b] over the values
    below it ([ValueSpec.env_lets]; kernel: `esubst_of_context`), so its
    witness is exactly [subst0 rs' b] with [rs'] the witnesses below.
    [held_subst] is that relation constructor by constructor (mirroring
    [subslet]); [held_at] is the same thing position by position, in the
    [nth_error]/[skipn] form of [env_lets], and [held_subst_of_nth] turns
    one into the other.

    [held_subst_typing]: [subst0 rs t] is typed at [subst0 ts T] and
    convertible to [subst0 ts t] there — [typing_subst_congr_list] on the
    [conv_subslet Γ ts rs Ξ] of [held_conv_subslet].  At an assumption,
    [r]'s own type [B] is moved to [subst0 ts T] along the uniqueness path
    of the reduct [t] ([typing_unique_path]; [reds_cumul] types [t] at
    [B]), then to [subst0 rs T] by [type_Cumul] on the congruence of [T].
    At a let, both entries are substitution instances of [b] and the
    congruence of [b] relates them.  [held_subst_typing_at] is the same at
    any type [C] of [subst0 ts t] ([conversion_retype]), the form
    [closure_subst_holds] asks for.  [held_subslet]: [rs] is a typed
    [subslet] of [Ξ] with [conv_subslet Γ ts rs Ξ].  [held_at_typing]
    packs all of it in [inject_holds]' premise shape (v6.6.1: [env_holds]
    at assumptions, [env_lets] at lets). *)

Section ThirdWay.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Inductive held_subst (Γ : context) : list term -> list term -> context -> Type :=
| held_nil : held_subst Γ [] [] []
| held_ass Δ rs ts na s T r t B :
    held_subst Γ rs ts Δ -> typing Σ Γ r B -> cumulSpec0 typing Σ Γ Conv r t B ->
    held_subst Γ (r :: rs) (t :: ts) (Δ ,, vass na s T)
| held_def Δ rs ts na s b T :
    held_subst Γ rs ts Δ ->
    held_subst Γ (subst0 rs b :: rs) (subst0 ts b :: ts) (Δ ,, vdef na s b T).

Definition held_at (Γ : context) (rs ts : list term) (Ξ : context) : Type :=
  forall i r t decl, nth_error rs i = Some r -> nth_error ts i = Some t -> nth_error Ξ i = Some decl ->
    match decl_body decl return Type with
    | None => ∑ B, typing Σ Γ r B × cumulSpec0 typing Σ Γ Conv r t B
    | Some b => (r = subst0 (skipn (S i) rs) b : Type)
    end.

Lemma held_subst_of_nth {Γ rs ts Ξ} :
  #|rs| = #|ts| -> subslet Σ Γ ts Ξ -> held_at Γ rs ts Ξ -> held_subst Γ rs ts Ξ.
Proof.
  intros hl hs. rewrite (subslet_length hs) in hl. induction hs as [|Δ ts na s t T hs IH ht|Δ ts na s b T hs IH hb] in rs, hl |- *; intros hn.
  - destruct rs; [constructor|discriminate].
  - destruct rs as [|r rs]; [discriminate|]. cbn in hl.
    destruct (hn 0 r t (vass na s T) eq_refl eq_refl eq_refl) as [B [hr rt]].
    refine (held_ass Γ Δ rs ts na s T r t B (IH rs (eq_add_S _ _ hl) _) hr rt).
    intros i. exact (hn (S i)).
  - destruct rs as [|r rs]; [discriminate|]. cbn in hl.
    pose proof (e := hn 0 r (subst0 ts b) (vdef na s b T) eq_refl eq_refl eq_refl). cbn in e. subst r.
    refine (held_def Γ Δ rs ts na s b T (IH rs (eq_add_S _ _ hl) _)).
    intros i. exact (hn (S i)).
Qed.

Lemma held_conv_subslet {Γ rs ts Ξ} :
  wf_local Σ (Γ ,,, Ξ) -> held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> conv_subslet (Σ := Σ) Γ ts rs Ξ.
Proof.
  intros wfx h. induction h as [|Δ rs ts na s T r t B h IH hr rt|Δ rs ts na s b T h IH]; intros hs.
  - constructor.
  - depelim hs. depelim wfx.
    destruct l as [_ [s' [hT [es _]]]]. cbn in hT, es.
    pose proof (cs := IH wfx hs).
    pose proof (wfΓ := wf_local_app_l _ _ _ wfx).
    pose proof (hTrs := substitution (Δ := []) (conv_subslet_right cs) hT). cbn in hTrs.
    pose proof (cT := typing_subst_congr_list (wfΣ := wfΣ) wfΓ cs hT). cbn in cT.
    pose proof (crt := rt). pose proof (ht := (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ crt).2).
    pose proof (path := typing_unique_path wfΣ Γ t B (subst0 ts T) ht t1).
    pose proof (hr' := typing_along_cumul_path Γ r _ _ path hr).
    pose proof (crt' := conversion_along_cumul_path Γ Conv r t _ _ path crt).
    pose proof (hr'' := type_Cumul Σ Γ r (subst0 ts T) (subst0 rs T) s' hr' hTrs cT).
    exact (conv_subslet_ass Γ Δ ts rs na s T t r cs t1 hr''
      (cumul_Sym typing Σ Γ Conv r t _ crt')).
  - depelim hs. depelim wfx.
    pose proof (hb := l.1). cbn in hb.
    pose proof (cs := IH wfx hs).
    pose proof (wfΓ := wf_local_app_l _ _ _ wfx).
    pose proof (hbrs := substitution (Δ := []) (conv_subslet_right cs) hb). cbn in hbrs.
    pose proof (cb := typing_subst_congr_list (wfΣ := wfΣ) wfΓ cs hb).
    exact (conv_subslet_def Γ Δ ts rs na s T b cs t0 hbrs cb).
Qed.

(** [rs] is itself a typed instance of [Ξ], related to [ts]. *)
Corollary held_subslet {Γ rs ts Ξ} :
  wf_local Σ (Γ ,,, Ξ) -> held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ ->
  subslet Σ Γ rs Ξ × conv_subslet (Σ := Σ) Γ ts rs Ξ.
Proof.
  intros wfx h hs. pose proof (cs := held_conv_subslet wfx h hs).
  split; [exact (conv_subslet_right cs)|exact cs].
Qed.

(** The consumer lemma, at the telescope's type ([inject_holds]). *)
Theorem held_subst_typing {Γ Ξ rs ts t T} :
  held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  typing Σ Γ (subst0 rs t) (subst0 ts T) ×
  cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) (subst0 ts T).
Proof.
  intros h hs ht.
  pose proof (wfx := typing_wf_local ht).
  pose proof (cs := held_conv_subslet wfx h hs).
  pose proof (c := typing_subst_congr_list (wfΣ := wfΣ) (wf_local_app_l _ _ _ wfx) cs ht).
  split; [exact (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ c).2|exact c].
Qed.

(** The same at any type of [subst0 ts t] ([closure_subst_holds]' [C]). *)
Corollary held_subst_typing_at {Γ Ξ rs ts t T C} :
  held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  typing Σ Γ (subst0 ts t) C ->
  typing Σ Γ (subst0 rs t) C × cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) C.
Proof.
  intros h hs ht hC.
  destruct (held_subst_typing h hs ht) as [_ c].
  pose proof (c' := PCUICNormalSound.conversion_retype wfΣ c hC).
  split; [exact (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ c').2|exact c'].
Qed.

(** The same in [inject_holds]' premise shape (spec v6.6.1: [env_holds]
    gives [held_at]'s assumption clause through [rep_t], [env_lets] its
    let clause through the decode of [inject]'s thunk; [#|rs| = #|env| =
    #|ts|]). *)
Theorem held_at_typing {Γ Ξ rs ts t T} :
  #|rs| = #|ts| -> held_at Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  subslet Σ Γ rs Ξ × conv_subslet (Σ := Σ) Γ ts rs Ξ ×
  typing Σ Γ (subst0 rs t) (subst0 ts T) ×
  cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) (subst0 ts T).
Proof.
  intros hl hn hs ht. pose proof (h := held_subst_of_nth hl hs hn).
  destruct (held_subslet (typing_wf_local ht) h hs) as [hrs cs].
  split; [exact hrs|]. split; [exact cs|]. exact (held_subst_typing h hs ht).
Qed.

End ThirdWay.
