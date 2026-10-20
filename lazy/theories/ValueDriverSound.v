(* Distributed under the terms of the MIT license. *)
(** * WP-V4: soundness of the value-level conversion driver

    A functor over [ValueSpec.VALUE_ENGINE] (spec v5).  Part 0 lists the
    clauses the driver's soundness proof needs and v5 does not state (the
    gaps found by this WP, [VALUE_ENGINE_GAPS]); Part 1 is the invariant
    ("every value the driver holds means a typed term at the driver's
    context") and its preservation by each engine operation the driver
    calls; later parts are the driver steps. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 0 — what spec v5 does not state

    Found while stating the driver's steps against [VALUE_ENGINE]; each is
    needed by a step of plan §2.3 and none follows from v5's clauses.  They
    are stated here as a second functor parameter so that the proofs below
    are complete relative to them; they are PROPOSALS for spec v6 (to be
    reviewed as a spec change), not facts. *)
Module Type VALUE_ENGINE_GAPS (Import L : VALUE_ENGINE).

(** G1.  Weakening of [decode].  [decode] is stated at a depth, and every
    clause is stated at ONE depth; but the driver carries values under
    binders: η applies [v1]/[v2] (values at depth [d]) to the fresh level
    of depth [d] and needs their meaning at depth [d+1] ([apply_means] is
    stated at [#|Γ ,, vass …|]); the codomain closure of a product, the
    domain stored in the driver's value context, the bodies of a recursive
    block, the predicate and branches of a case: all are values created at
    [d] and used at [d + k].  A level [l] reads back as [tRel (d - 1 - l)],
    so one more binder lifts every free index by one; a level [l >= d] must
    not decode at [d] (as [decode_head]'s [HLevel] clause), otherwise this
    clause fails at [l = d].  Instance: the level clause of [il_to_tterm']
    is the only depth-dependent clause (plan §2.1). *)
Axiom decode_lift : forall P d v t,
  decode P d v = Some t -> decode P (S d) v = Some (Ast.lift 1 0 t).

Section Gaps.
Context {cf : checker_flags} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** G2.  Applying a CLOSURE of the view.  [view] exposes closures
    (a product's codomain, a λ's body, a recursive block's bodies, a case's
    predicate and branches) only through [decode_closure], the body under
    its [k] binders: the λ-nest's domains are not said to be the ones of
    the node.  [apply_means] needs a TYPED function [f] with [means v f];
    a λ-nest whose domains are unknown cannot be typed, so v5 gives no
    meaning to [apply cod [x]] (the codomain at an argument: η at a
    product, the domains of an application spine, the product case of
    [vrigid]) nor to the bodies of a block or the branches of a case under
    fresh levels.  The clause: a closure applied to the values of [ts]
    means its body instantiated (the β-reduct), with the origin certificate
    of [apply_means].  Instance: [apply] of a [Tclos] is [eval] of the body
    under the extended environment ([apply_sound]); [trbw]'s [td_clos]. *)
Axiom apply_closure_means : @spec_env cf Σ declarations -> forall n P Γ k c b ts B vs v',
  decode_closure P #|Γ| k c = Some (trans b) ->
  #|ts| = k -> Forall2 (fun v t => means P #|Γ| v t) vs ts ->
  typing Σ Γ (subst0 (List.rev ts) b) B ->
  apply n P c vs = Some v' ->
  ∥ @origin cf Σ P Γ (subst0 (List.rev ts) b) B v' ∥.
End Gaps.

(** G3.  The case frame's predicate.  v5's [decode_case] builds
    [pcontext := []] and [preturn := decode P d pred] (the whole λ-nest),
    while [trans] of a PCUIC case has [pcontext := map decl_name
    p.(pcontext)] (never empty on a typed case: the self binder) and
    [preturn := trans p.(preturn)] (the body).  So no value meaning a typed
    case has a view satisfying [view_means] (its decode would contain a
    [tCase] with [pcontext = []]); [view_means] is unprovable for any
    instance that loads a typed case.  The frame does not carry the
    predicate context's names, so [decode_case] cannot be fixed without
    them.  Proposal for v6: [FCase]/[HCase] carry [pnames : list aname]
    and [decode_case] uses [pcontext := pnames] and [preturn :=
    decode_closure P d #|pnames| pred].  Stated here without changing the
    view types: [pred_names P pred] are the names of the predicate
    closure's binders (instance: read off the predicate's [Ilam] nest), and
    [view_means_x] is [view_means] with the corrected case decoding; the
    driver's proofs use [view_means_x] only. *)
Parameter pred_names : prog -> value -> list aname.

Definition decode_case_x (P : prog) (d : nat) (ci : case_info) (u : Instance.t)
  (pars : list value) (pinv : option (list value)) (pred : value)
  (c : Ast.term) (brs : list (list aname * value)) : option Ast.term :=
  let names := pred_names P pred in
  match decodes P d pars, decode_closure P d #|names| pred, decode_branches P d brs with
  | Some pars', Some pred', Some brs' =>
    let pinv' := match pinv with Some l => decodes P d l | None => Some [] end in
    match pinv' with
    | Some pinv'' =>
      Some (Ast.tCase ci {| Ast.pparams := pars'; Ast.puinst := u; Ast.pcontext := names;
                            Ast.preturn := pred'; Ast.pinvert := option_map (fun _ => pinv'') pinv |}
              c brs')
    | None => None
    end
  | _, _, _ => None
  end.

Definition decode_head_x (P : prog) (d : nat) (h : vhead value) : option Ast.term :=
  match h with
  | HCase ci u pars pinv pred c brs =>
    match decode P d c with Some c' => decode_case_x P d ci u pars pinv pred c' brs | None => None end
  | _ => decode_head P d h
  end.

Definition decode_frame_x (P : prog) (d : nat) (F : vframe value) (x : Ast.term) : option Ast.term :=
  match F with
  | FCase ci u pars pinv pred brs => decode_case_x P d ci u pars pinv pred x brs
  | _ => decode_frame P d F x
  end.

Fixpoint decode_frames_x (P : prog) (d : nat) (K : list (vframe value)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match decode_frame_x P d F x with Some y => decode_frames_x P d K y | None => None end
  end.

Axiom view_means_x : forall P d v u h K,
  decode P d v = Some u ->
  view P v = (h, K) ->
  exists x, decode_head_x P d h = Some x /\ decode_frames_x P d K x = Some u.

End VALUE_ENGINE_GAPS.

(** ** Part 1 — the invariant and the operations *)
Module ValueDriverSound (L : VALUE_ENGINE) (X : VALUE_ENGINE_GAPS L).

Section Invariant.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation origin := (@L.origin cf Σ).

(** Weakening of the meaning (G1). *)
Lemma means_lift P d v t : L.means P d v t -> L.means P (S d) v (lift 1 0 t).
Proof.
  unfold L.means. intro decoded. rw trans_lift. exact (X.decode_lift _ _ _ _ decoded).
Qed.

Lemma means_lift_n P d v t k : L.means P d v t -> L.means P (k + d) v (lift k 0 t).
Proof.
  induction k as [|k ih] in |- *; intro meant.
  - cbn. rw lift0_id. exact meant.
  - change (S k + d)%nat with (S (k + d)). rw simpl_lift0.
    exact (means_lift _ _ _ _ (ih meant)).
Qed.

(** Transitivity of the conversion certificates the operations return. *)
Lemma value_trans_chain {Γ t u v A}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (second : cumulSpec0 typing Σ Γ Conv u v A) :
  cumulSpec0 typing Σ Γ Conv t v A.
Proof.
  eapply cumul_Trans; [|exact first|exact second].
  exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ first).1).
Qed.

Lemma origin_before {P Γ t u A v'}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (rest : origin P Γ u A v') :
  origin P Γ t A v'.
Proof.
  destruct rest as [w [meant converted]]. exists w. split; [exact meant|].
  exact (value_trans_chain first converted).
Qed.

(** [whnf] keeps the invariant (VL1, its head shape dropped: soundness
    reads only the conversion). *)
Lemma whnf_conv delta n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (meant : L.means P #|Γ| v t)
  (computed : L.whnf delta n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.whnf_origin env delta n P Γ t A v v' typed meant computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [unfold1] keeps the invariant (VL1c). *)
Lemma unfold1_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (meant : L.means P #|Γ| v t)
  (computed : L.unfold1 n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.unfold1_means env n P Γ t A v v' typed meant computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [fresh]: the binder entered at depth [d] is [tRel 0] one level down. *)
Lemma means_fresh P d : L.means P (S d) (L.fresh P d) (tRel 0).
Proof.
  unfold L.means. rw (L.fresh_means P d (S d)); [lia|]. cbn [trans]. do 2 f_equal. lia.
Qed.

(** η on a value (VL1b + G1): a function value applied to the fresh level
    of its depth means the η-expansion's body. *)
Lemma eta_apply n P {Γ na sa sb A B t s v w}
  (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
  (typed : typing Σ Γ t (tProd na sa sb A B))
  (meant : L.means P #|Γ| v t)
  (computed : L.apply n P v [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) B w ∥.
Proof.
  destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq typed)) as [body].
  exact (L.apply_means env n P (Γ ,, vass na sa A) (lift0 1 t)
    [mk_app_annot na sa sb (lift0 1 A) (lift 1 1 B) (tRel 0)] B v [L.fresh P #|Γ|] w
    body (means_lift _ _ _ _ meant) ltac:(constructor; [exact (means_fresh P #|Γ|)|constructor]) computed).
Qed.

(** A closure of one argument at the fresh level (G1 + G2): the codomain of
    a product, at the product's own binder. *)
Lemma closure_fresh1 n P {Γ d0 B T c w}
  (body : L.decode_closure P #|Γ| 1 c = Some (trans B))
  (typed : typing Σ (Γ ,, d0) B T)
  (computed : L.apply n P c [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, d0) B T w ∥.
Proof.
  unfold L.decode_closure in body.
  destruct (L.decode P #|Γ| c) as [T0|] eqn:decoded; [|discriminate].
  destruct T0; try discriminate body. cbn in body. injection body as erased.
  pose proof (lifted := X.decode_lift _ _ _ _ decoded). cbn [Ast.lift] in lifted.
  assert (body' : L.decode_closure P #|Γ ,, d0| 1 c = Some (trans (lift 1 1 B))).
  { unfold L.decode_closure. cbn [length]. rw lifted. cbn. now rw trans_lift erased. }
  pose proof (inst := ComputationalComparison.comp_subst_rel0_lift_id B). unfold subst1 in inst.
  assert (typed' : typing Σ (Γ ,, d0) (subst0 (List.rev [tRel 0]) (lift 1 1 B)) T).
  { cbn [List.rev app]. now rw inst. }
  pose proof (X.apply_closure_means env n P (Γ ,, d0) 1 c (lift 1 1 B) [tRel 0] T
    [L.fresh P #|Γ|] w body' eq_refl
    ltac:(constructor; [exact (means_fresh P #|Γ|)|constructor]) typed' computed) as res.
  cbn [List.rev app] in res. now rw inst in res.
Qed.

(** The conversion certificates compose: a step on each side and a
    conversion of the results (at any type of the left result). *)
Lemma conv_chain {Γ t t' u u' T U T'}
  (lt : cumulSpec0 typing Σ Γ Conv t t' T) (ru : cumulSpec0 typing Σ Γ Conv u u' U)
  (mid : cumulSpec0 typing Σ Γ Conv t' u' T') : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  pose proof (t'T := (cumul_typing wfΣ _ Conv _ _ _ lt).2).
  pose proof (midT := conv_retarget (wfΣ := wfΣ) mid t'T).
  pose proof (u'T := (cumul_typing wfΣ _ Conv _ _ _ midT).2).
  pose proof (back := conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ ru) u'T).
  exact (value_trans_chain lt (value_trans_chain midT back)).
Qed.

(** The driver's context of values: entry [i] is the type of [tRel i],
    meant at the current depth (the PCUIC typing of [tRel i]). *)
Definition vctx_ok (P : L.prog) (Γv : list L.value) (Γ : context) : Prop :=
  (#|Γv| = #|Γ|) /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    L.means P #|Γ| v (lift0 (S i) decl.(decl_type))).

Lemma vctx_ok_push P {Γv Γ dom na sa A}
  (ok : vctx_ok P Γv Γ) (meant : L.means P #|Γ| dom A) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  destruct ok as [same entries]. split; [cbn; lia|].
  intros [|i] v decl; cbn [nth_error].
  - intros [= <-] [= <-]. exact (means_lift _ _ _ _ meant).
  - intros fv fd. rw simpl_lift0. exact (means_lift _ _ _ _ (entries _ _ _ fv fd)).
Qed.

End Invariant.

(** ** Part 2 — [vcompare] (kernel [ccnv]; Rocq4All [template_compare_with]
    + [template_compare_step]): proof irrelevance by the type's sort, then
    the type's head: a product ⇒ η, else the untyped comparison
    [veqappr].  The step at budget [S n] over the operations at [n], as
    [TemplateConversion.template_compare_step].  (Record η: Part 3.) *)
Section Compare.
Context (P : L.prog).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition vcompare_step
  (whnf : L.value -> option L.value) (apply : L.value -> list L.value -> option L.value)
  (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool)
  (eqappr : list L.value -> L.value -> L.value -> option bool)
  (Γv : list L.value) (vA : L.value) (s : sort) (v1 v2 : L.value) : option bool :=
  if Sort.is_sprop s then Some true else
  let* vA' := whnf vA in
  match L.view P vA' with
  | (HProd na dom cod, []) =>
    let x := L.fresh P #|Γv| in
    let* w1 := apply v1 [x] in
    let* w2 := apply v2 [x] in
    let* c := apply cod [x] in
    compare (dom :: Γv) c s w1 w2
  | _ => eqappr Γv v1 v2
  end.
End Compare.

Section CompareSound.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Context (P : L.prog).

(** The value-level analogues of [TemplateConversionLevelSpec]'s facts:
    the operations at one budget, on values meaning typed terms. *)
Definition vlevel_terms (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A s r t u vA vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  L.means P #|Γ| vA A -> L.means P #|Γ| vt t -> L.means P #|Γ| vu u ->
  compare Γv vA r vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Definition vlevel_neutrals (eqappr : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  L.means P #|Γ| vt t -> L.means P #|Γ| vu u ->
  eqappr Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

Variable n : nat.
Variable compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool.
Variable eqappr : list L.value -> L.value -> L.value -> option bool.
Hypothesis terms : vlevel_terms compare.
Hypothesis neutrals : vlevel_neutrals eqappr.

Lemma vprod_view {Γ : context} {U v na dom cod}
  (meant : L.means P #|Γ| v U) (viewed : L.view P v = (HProd na dom cod, [])) :
  exists sa sb A B, U = tProd na sa sb A B /\ L.means P #|Γ| dom A /\
    L.decode_closure P #|Γ| 1 cod = Some (trans B).
Proof.
  destruct (X.view_means_x _ _ _ _ _ _ meant viewed) as [x [head frames]].
  cbn [X.decode_frames_x] in frames. injection frames as ->.
  cbn [X.decode_head_x L.decode_head] in head.
  destruct (L.decode P #|Γ| dom) as [A'|] eqn:mdom; [|discriminate].
  destruct (L.decode_closure P #|Γ| 1 cod) as [B'|] eqn:mcod; [|discriminate].
  injection head as shape.
  destruct (template_trans_product_inv _ _ _ _ (eq_sym shape)) as [sa [sb [A [B [[-> eA] eB]]]]].
  exists sa, sb, A, B. split; [reflexivity|split].
  - unfold L.means. now rw mdom eA.
  - now rw eB.
Qed.

Theorem vcompare_step_sound {Γ Γv A s r t u vA vt vu}
  (ok : vctx_ok P Γv Γ) (sorted : typing Σ Γ A (tSort s))
  (relevance : Sort.is_sprop r = Sort.is_sprop s)
  (left : typing Σ Γ t A) (right : typing Σ Γ u A)
  (mA : L.means P #|Γ| vA A) (mt : L.means P #|Γ| vt t) (mu : L.means P #|Γ| vu u)
  (computed : vcompare_step P (L.whnf true n P) (L.apply n P) compare eqappr Γv vA r vt vu = Some true) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  unfold vcompare_step in computed.
  destruct (Sort.is_sprop r) eqn:irrelevant.
  { sq. apply cumul_PI; [exact left|exact right|].
    exists s. split; [exact sorted|]. 
    destruct s; try discriminate relevance; reflexivity. }
  destruct (L.whnf true n P vA) as [vA'|] eqn:whnfA; [|discriminate].
  destruct (L.view P vA') as [h K] eqn:viewA.
  assert (fallback : eqappr Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
  { intro c. exact (neutrals _ _ _ _ _ _ _ _ ok left right mt mu c). }
  destruct h; try exact (fallback computed).
  destruct K; [|exact (fallback computed)].
  destruct (L.apply n P vt [L.fresh P #|Γv|]) as [w1|] eqn:ap1; [|discriminate].
  destruct (L.apply n P vu [L.fresh P #|Γv|]) as [w2|] eqn:ap2; [|discriminate].
  destruct (L.apply n P cod [L.fresh P #|Γv|]) as [c|] eqn:apc; [|discriminate].
  pose proof (depth := proj1 ok). rw depth in ap1, ap2, apc.
  destruct (whnf_conv wfΣ hInj translated true n P sorted mA whnfA) as [[U [mU convA]]].
  destruct (vprod_view mU viewA) as [sa [sb [A0 [B0 [-> [mdom mcod]]]]]].
  pose proof (sortedU := (cumul_typing wfΣ _ Conv _ _ _ convA).2).
  assert (leftU : typing Σ Γ t (tProd na sa sb A0 B0)) by (eapply type_Cumul; eassumption).
  assert (rightU : typing Σ Γ u (tProd na sa sb A0 B0)) by (eapply type_Cumul; eassumption).
  destruct (eta_apply wfΣ hInj translated n P sortedU leftU mt ap1) as [[e1 [me1 conv1]]].
  destruct (eta_apply wfΣ hInj translated n P sortedU rightU mu ap2) as [[e2 [me2 conv2]]].
  pose proof (codom := (inversion_tProd (wfΣ := wfΣ) sortedU).2).
  destruct (closure_fresh1 wfΣ hInj translated n P mcod codom apc) as [[B1 [mB1 convB]]].
  pose proof (sortedB1 := (cumul_typing wfΣ _ Conv _ _ _ convB).2).
  pose proof (e1B0 := (cumul_typing wfΣ _ Conv _ _ _ conv1).2).
  pose proof (e2B0 := (cumul_typing wfΣ _ Conv _ _ _ conv2).2).
  assert (e1B1 : typing Σ (Γ ,, vass na sa A0) e1 B1) by (eapply type_Cumul; eassumption).
  assert (e2B1 : typing Σ (Γ ,, vass na sa A0) e2 B1) by (eapply type_Cumul; eassumption).

  destruct (terms _ _ _ _ _ _ _ _ _ _ (vctx_ok_push P ok mdom) sortedB1
    (eq_trans irrelevant (eq_trans relevance (template_product_relevance wfΣ hInj sortedU))) e1B1 e2B1 mB1 me1 me2 computed)
    as [bodies].
  pose proof (eta := conv_chain wfΣ conv1 conv2 bodies).
  destruct (eta_fun_conversion (sq wfΣ) (sq sortedU) (sq leftU) (sq rightU) (sq eta)) as [converted].
  exact (sq (conv_retarget (wfΣ := wfΣ) converted left)).
Qed.
End CompareSound.

End ValueDriverSound.
