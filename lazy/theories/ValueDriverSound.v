(* Distributed under the terms of the MIT license. *)
(** * WP-V4: soundness of the value-level conversion driver

    THE value-level driver: a functor over [ValueSpec.VALUE_ENGINE] (spec
    v6).  Part 1 is the invariant ("every value the driver holds is
    [holds] of a typed term at the driver's context") and its preservation
    by each engine operation the driver calls; Part 2 the block (moved to
    [ValueDriverBlock.v], WP-V7, and included); Part 3
    the level facts, proved in [ValueDriverSound{A,B,C}.v] and assembled in
    [ValueDriverVerdict.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverBlock.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 1 — the invariant and the operations

    Spec v6 states every clause under the instance's representation
    invariant [holds P Γ v t] (WP-V4's G1–G3 and WP-V2's G4/G5 are in the
    spec now); the driver's invariant is [holds] for every value it holds,
    and [vctx_ok] for its context of types. *)

(** WP-U7f3b (§2.6 D2): the singleton guard of the block ([VGUARD]) with
    its soundness, the [lv_neutrals] fact of [ValueDriverVerdict.vsound_at]
    for [vtypes] ([vctx_ok] unfolded).  Instances: [ValueDriverSoundA.VGuard0S]
    (the fast test) and [ValueDriverVerdict.VGuard1S] (the [vtypes] of the block
    over [VGuard0S], sound by its [vsound_all]). *)
Module Type VGUARD_SOUND (L : VALUE_ENGINE).
Include VGUARD L.
Axiom guard_sound : forall {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog) (n : nat)
  (Γ : context) (Γv : list L.value) (t u T U : term) (vt vu : L.value),
  (L.ctx_ok declarations P Γ /\ (#|Γv| = #|Γ|) /\
   (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
     ∥ ∑ U s, @L.holds cf _ Σ declarations P Γ v U × cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥)) ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  guard (template_universes Σ) oracle P n Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
End VGUARD_SOUND.


Module ValueDriverSound (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).

Section Invariant.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).

Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation origin := (@L.origin cf _ Σ declarations).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf _ Σ declarations).

Lemma assumptions_vass na s A : assumptions [vass na s A].
Proof. constructor; [reflexivity|constructor]. Qed.

(** Weakening by one binder ([holds_lift]). *)
Lemma holds_lift1 P {Γ v t na s A}
  (held : holds P Γ v t) (wf : wf_local Σ (Γ ,, vass na s A)) :
  holds P (Γ ,, vass na s A) v (lift0 1 t).
Proof. exact (L.holds_lift env P Γ [vass na s A] v t held (assumptions_vass _ _ _) wf). Qed.

Lemma holds_decode P {Γ v t} (held : holds P Γ v t) : L.decode P #|Γ| v = Some (trans t).
Proof. exact (L.holds_means P Γ v t held). Qed.

(** A weak-head value: a fixed point of [whnf] (M2's premise of the view clauses). *)
Definition whnfd (P : L.prog) (v : L.value) : Prop := exists m, L.whnf m P v = Some v.

(** ARCH-S: a held fixed point of [whnf] at some fuel is a weak head
    ([L.is_whnf], the premise of the view and plug clauses), hence [whnf]'s
    answer on itself at every fuel. *)
Lemma is_whnf_at P {Γ v t m} (held : holds P Γ v t) (fixed : L.whnf m P v = Some v) : L.is_whnf P v.
Proof. exact (L.whnf_is_whnf P Γ t m v v held fixed). Qed.

Lemma whnfd_is_whnf P {Γ v t} (held : holds P Γ v t) (fixed : whnfd P v) : L.is_whnf P v.
Proof. destruct fixed as [m fixed]. exact (is_whnf_at P held fixed). Qed.

Lemma is_whnf_whnfd P v : L.is_whnf P v -> whnfd P v.
Proof. intros h. exists 0. exact (L.is_whnf_whnf 0 P v h). Qed.

(** [view_holds] read at a fuel at which the value is its own weak head
    (the pre-ARCH-S form of the clause, for the proofs written against it). *)
Lemma view_holds_at m P Γ v t h K :
  holds P Γ v t -> L.whnf m P v = Some v -> L.view P v = (h, K) ->
  ∥ @L.view_of cf _ Σ declarations P Γ t h K (L.head P v) ∥ /\ L.whnf m P (L.head P v) = Some (L.head P v).
Proof.
  intros held fixed vw. destruct (L.view_holds env P Γ v t h K held (is_whnf_at P held fixed) vw) as [vo fh].
  split; [exact vo|exact (L.is_whnf_whnf m P _ fh)].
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
  destruct rest as [w [held converted]]. exists w. split; [exact held|].
  exact (value_trans_chain first converted).
Qed.

(** [whnf] keeps the invariant (VL1, its head shape dropped). *)
Lemma whnf_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (held : holds P Γ v t)
  (computed : L.whnf n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.whnf_holds env n P Γ t A v v' typed held computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** One [unfold1] step keeps the invariant. *)
Lemma unfold1_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (held : holds P Γ v t)
  (computed : L.unfold1 n P v = Some (Some v')) : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.unfold1_holds env n P Γ t A v v' typed held computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [fresh]: the binder entered at depth [#|Γ|] is [tRel 0]. *)
Lemma holds_fresh P {Γ na s A v t}
  (held : holds P Γ v t) (wf : wf_local Σ (Γ ,, vass na s A)) :
  holds P (Γ ,, vass na s A) (L.fresh P #|Γ|) (tRel 0).
Proof. exact (L.fresh_holds P Γ na s A (L.holds_ctx P Γ v t held) wf). Qed.

(** η on a value: a function value applied to the fresh level of its
    depth means the η-expansion's body. *)
Lemma eta_apply n P {Γ na sa sb A B t s v w}
  (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
  (typed : typing Σ Γ t (tProd na sa sb A B))
  (held : holds P Γ v t)
  (computed : L.apply n P v [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) B w ∥.
Proof.
  destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq typed)) as [body].
  pose proof (wf := typing_wf_local body).
  exact (L.apply_holds env n P (Γ ,, vass na sa A) (lift0 1 t)
    [mk_app_annot na sa sb (lift0 1 A) (lift 1 1 B) (tRel 0)] B v [L.fresh P #|Γ|] w
    body (holds_lift1 P held wf) ltac:(constructor; [exact (holds_fresh P held wf)|constructor]) computed).
Qed.

(** A closure of one binder entered at the fresh level ([closure_enter_holds]). *)
Lemma closure_fresh1 n P {Γ na s A c B T w}
  (clos : holds_clos P Γ c [vass na s A] B) (wf : wf_local Σ (Γ ,, vass na s A))
  (typed : typing Σ (Γ ,, vass na s A) B T)
  (computed : L.apply n P c [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na s A) B T w ∥.
Proof.
  assert (args : L.fresh_args P #|Γ| [vass na s A] = [L.fresh P #|Γ|]).
  { unfold L.fresh_args. cbn. now rw Nat.add_0_r. }
  rw -args in computed.
  exact (L.closure_enter_holds env n P Γ [vass na s A] c B T w clos (assumptions_vass _ _ _) wf typed computed).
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

(** [env_lets] grows by an assumption (its value is not constrained). *)
Lemma env_lets_vass P d Δ vals x na s A :
  L.env_lets P d Δ vals -> L.env_lets P d (Δ ,, vass na s A) (x :: vals).
Proof.
  intros h i decl b hn hb. destruct i as [|i].
  - cbn in hn. injection hn as <-. discriminate hb.
  - exact (h i decl b hn hb).
Qed.

Lemma env_lets_nil P d vals : L.env_lets P d [] vals.
Proof. intros [|i] decl b hn; discriminate hn. Qed.

Lemma env_lets_vdef P d Δ vals bv na s b A :
  L.env_lets P d Δ vals -> L.inject P d vals (trans b) = Some bv ->
  L.env_lets P d (Δ ,, vdef na s b A) (bv :: vals).
Proof.
  intros h inj i decl b' hn hb. destruct i as [|i].
  - cbn in hn. injection hn as <-. cbn in hb. injection hb as <-. cbn. now rw inj.
  - exact (h i decl b' hn hb).
Qed.

Lemma env_holds_of_Forall2 P Γ Δ vals s :
  Forall2 (fun v t => holds P Γ v t) vals s -> (@L.env_holds cf _ Σ declarations P Γ Δ vals s).
Proof.
  intro h. split; [exact (Forall2_length h)|].
  intros i d v t _ _ hv ht.
  induction h as [|v0 t0 vals s h0 h ih] in i, hv, ht |- *; [destruct i; discriminate hv|].
  destruct i as [|i]; cbn in hv, ht.
  - injection hv as <-. injection ht as <-. exact h0.
  - exact (ih i hv ht).
Qed.

Lemma env_holds_cons P Γ Δ vals s d x a :
  @L.env_holds cf _ Σ declarations P Γ Δ vals s -> (decl_body d = None -> holds P Γ x a) ->
  @L.env_holds cf _ Σ declarations P Γ (Δ ,, d) (x :: vals) (a :: s).
Proof.
  intros [len h] hx. split; [cbn; lia|].
  intros [|i] d' v t hd hb hv ht; cbn in hd, hv, ht.
  - injection hd as <-. injection hv as <-. injection ht as <-. exact (hx hb).
  - exact (h i d' v t hd hb hv ht).
Qed.

(** Typing moved along a conversion of types ([type_Cumul]). *)
Lemma typing_conv_type {Γ t A A' s}
  (typed : typing Σ Γ t A) (conv : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) : typing Σ Γ t A'.
Proof. exact (type_Cumul _ _ _ _ _ _ typed (cumul_typing wfΣ _ Conv _ _ _ conv).2 conv). Qed.

(** The driver's context of values: entry [i] is the type of [tRel i]. *)
Definition vctx_ok (P : L.prog) (Γv : list L.value) (Γ : context) : Prop :=
  L.ctx_ok declarations P Γ /\ (#|Γv| = #|Γ|) /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    ∥ ∑ U s, holds P Γ v U × cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥).

(** Weakening a conversion by one assumption. *)
Lemma cumul_lift1 {Γ na s A M N T}
  (wf : wf_local Σ (Γ ,, vass na s A)) (c : cumulSpec0 typing Σ Γ Conv M N T) :
  cumulSpec0 typing Σ (Γ ,, vass na s A) Conv (lift0 1 M) (lift0 1 N) (lift0 1 T).
Proof.
  pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
  exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [vass na s A]) wf cl c).
Qed.

(** An entry held at a term convertible to its type, at a context of
    assumptions ([vctx_ok], [inject_holds]'s origin form). *)
Lemma vctx_ok_push_origin P {Γv Γ dom na sa A U s}
  (ok : vctx_ok P Γv Γ) (held : holds P Γ dom U) (conv : cumulSpec0 typing Σ Γ Conv A U (tSort s))
  (wf : wf_local Σ (Γ ,, vass na sa A)) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  destruct ok as [cok [same entries]]. split; [exact (L.ctx_ok_push P Γ na sa A cok)|].
  split; [cbn; lia|].
  intros [|i] v decl; cbn [nth_error].
  - intros [= <-] [= <-]. cbn [decl_type vass]. sq. exists (lift0 1 U), s.
    split; [exact (holds_lift1 P held wf)|exact (cumul_lift1 wf conv)].
  - intros fv fd. destruct (entries _ _ _ fv fd) as [[U' [s' [h c]]]].
    pose proof (c1 := cumul_lift1 wf c). cbn [lift] in c1.
    rw (simpl_lift (decl_type decl) (S i) 0 1 0 ltac:(lia) ltac:(lia)) in c1.
    sq. exists (lift0 1 U'), s'.
    split; [exact (holds_lift1 P h wf)|exact c1].
Qed.

Lemma vctx_ok_push P {Γv Γ dom na sa A}
  (ok : vctx_ok P Γv Γ) (held : holds P Γ dom A) (wf : wf_local Σ (Γ ,, vass na sa A)) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  pose proof (hA := unlift_TypUniv (All_local_env_tip wf).2).
  exact (vctx_ok_push_origin P ok held (cumul_Refl typing Σ Γ Conv A _ hA) wf).
Qed.

(** The view of a product: its domain is held, its codomain is a held
    closure ([view_holds]: the view is the term's own). *)
Lemma vprod_view P {Γ : context} {U v na dom cod}
  (held : holds P Γ v U) (fixed : whnfd P v) (viewed : L.view P v = (HProd na dom cod, [])) :
  exists sa sb A B, U = tProd na sa sb A B /\ holds P Γ dom A /\
    holds_clos P Γ cod [vass na sa A] B.
Proof.
  destruct (L.view_holds env P Γ v U _ _ held (whnfd_is_whnf P held fixed) viewed) as [[vo] _].
  depelim vo.
  1: { inversion h0; subst. inversion f; subst. now exists sA, sB, A, B0. }
  all: try (destruct vs; discriminate); discriminate.
Qed.

End Invariant.

(** ** Part 2 — the driver: [ValueDriverBlock.v] (WP-V7 step 1 moved the
    block and [value_compare] there verbatim, as a functor over
    [VALUE_OPS], so that it can be extracted). *)
Include ValueDriverBlock L G.

(** ARCH-S: the view [vreduce] returns with a weak head is that weak head's
    view (one [L.view] per stuck point, handed down). *)
Ltac vsplit H := repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H
  | (if ?x then _ else _) = _ => destruct x; try discriminate H
  end.

Lemma vreduce_view_sing universes oracle P : forall fuel,
  (forall Γv delta v w hK, vreduce universes oracle P fuel Γv delta v = Some (w, hK) -> hK = L.view P w) /\
  (forall Γv delta w hK w' hK', hK = L.view P w ->
     vsingleton universes oracle P fuel Γv delta w hK = Some (w', hK') -> hK' = L.view P w').
Proof.
  induction fuel as [|n IH]; split; intros *; vrows; simpl; try discriminate.
  - intros H. destruct (L.whnf n P v) as [w0|]; [|discriminate H].
    destruct delta; [destruct (vflex (fst (L.view P w0))); [destruct (L.unfold1 n P w0) as [[w'|]|]|]|].
    all: try discriminate H; try exact (proj1 IH _ _ _ _ _ H).
    all: destruct (vquot universes oracle P n Γv w0 (L.view P w0)) as [[r|]|]; try discriminate H;
      [exact (proj1 IH _ _ _ _ _ H)|exact (proj2 IH _ _ _ _ _ _ eq_refl H)].
  - intros e H. vsplit H.
    all: first [injection H as <- <-; exact e|exact (proj1 IH _ _ _ _ _ H)].
Qed.

Lemma vreduce_view universes oracle P fuel Γv delta v w hK :
  vreduce universes oracle P fuel Γv delta v = Some (w, hK) -> hK = L.view P w.
Proof. exact (proj1 (vreduce_view_sing universes oracle P fuel) Γv delta v w hK). Qed.

(** ** WP-KP item 2 (v6.15): the declaration views the block reads

    An injector agrees with [inject] of the telescope's entries from
    index [j] on ([inj_of tel] at 0 by definition, [dinject] of a
    reference at 0 by [dinject_tele]). *)
Definition inj_ok (P : L.prog) (tel : Ast.Env.context)
  (inj : nat -> nat -> list L.value -> option L.value) (j : nat) : Prop :=
  forall k decl d env, nth_error tel k = Some decl -> inj (j + k)%nat d env = L.inject P d env (decl_term decl).

Lemma inj_of_ok P tel : inj_ok P tel (inj_of P tel) 0.
Proof. intros k decl d env e. unfold inj_of. cbn. rw e. reflexivity. Qed.

Lemma inj_ok_tail P d tel inj j : inj_ok P (d :: tel) inj j -> inj_ok P tel inj (S j).
Proof. intros h k decl dd env e. rw -(h (S k) decl dd env e). f_equal. lia. Qed.

Lemma inj_ok_head P d tel inj j dd env : inj_ok P (d :: tel) inj j ->
  inj j dd env = L.inject P dd env (decl_term d).
Proof. intro h. rw -(h 0 d dd env eq_refl). f_equal. lia. Qed.

Lemma dinject_ok P r tel : L.tele P r = Some tel -> inj_ok P tel (L.dinject P r) 0.
Proof. intros e k decl d env n. exact (L.dinject_tele P r tel k decl d env e n). Qed.

Lemma vsame_key P w1 w2 h1 K1 h2 K2 k1 k2 :
  L.view P w1 = (h1, K1) -> L.view P w2 = (h2, K2) ->
  vhead_key h1 = Some k1 -> vhead_key h2 = Some k2 -> vsame P w1 w2 = true -> k1 = k2.
Proof.
  intros v1 v2 e1 e2. unfold vsame.
  destruct (L.decl_of P w1) as [[r D]|] eqn:d1; [|discriminate].
  destruct (L.decl_of P w2) as [[r' D']|] eqn:d2; [|discriminate].
  intro e. apply Pos.eqb_eq in e. subst r'.
  exact (L.decl_handle P w1 w2 h1 K1 h2 K2 r D D' k1 k2 v1 v2 d1 d2 e1 e2).
Qed.

(** The handle shortcut does not change a key comparison that is [true]
    on equal keys. *)
Lemma vsame_or P w1 w2 h1 K1 h2 K2 k1 k2 (b : bool) :
  L.view P w1 = (h1, K1) -> L.view P w2 = (h2, K2) ->
  vhead_key h1 = Some k1 -> vhead_key h2 = Some k2 -> (k1 = k2 -> b = true) ->
  (if vsame P w1 w2 then true else b) = b.
Proof.
  intros v1 v2 e1 e2 hb. destruct (vsame P w1 w2) eqn:e; [|reflexivity].
  symmetry. exact (hb (vsame_key P w1 w2 h1 K1 h2 K2 k1 k2 v1 v2 e1 e2 e)).
Qed.

Lemma vkey_same_eq P w1 w2 h1 K1 h2 K2 k1 k2 :
  L.view P w1 = (h1, K1) -> L.view P w2 = (h2, K2) ->
  vflex h1 = Some k1 -> vflex h2 = Some k2 ->
  vkey_same P w1 w2 k1 k2 = vkey_eqb k1 k2.
Proof.
  intros v1 v2 f1 f2. unfold vkey_same.
  destruct k1 as [c|l], k2 as [c'|l']; try reflexivity.
  destruct h1 as [| | | | | |c1 u1| | |]; try discriminate f1.
  destruct h2 as [| | | | | |c2 u2| | |]; try discriminate f2.
  cbn in f1, f2. injection f1 as <-. injection f2 as <-.
  apply (vsame_or P w1 w2 _ K1 _ K2 (KConst c1) (KConst c2) _ v1 v2 eq_refl eq_refl).
  intros [= <-]. cbn. apply eqb_refl.
Qed.

Lemma no_rec {X : Type} : false = true -> X.
Proof. discriminate. Qed.

Lemma if_true_true (x : bool) : (if x then true else true) = true.
Proof. now destruct x. Qed.

Lemma vdecl_ind_eq {declarations} P Γ w i u K : L.ctx_ok declarations P Γ ->
  L.view P w = (HInd i u, K) -> vdecl_ind P w i = template_inductive declarations i.
Proof.
  intros ok v. destruct (L.decl_of_eq P Γ w (HInd i u) K i.(inductive_mind) ok v eq_refl) as [r e].
  unfold vdecl_ind, template_inductive. rw e.
  destruct (template_lookup declarations (inductive_mind i)) as [[]|]; reflexivity.
Qed.

(** The cold callers' lookup ([vinductive], through [L.lookup]) is the
    term-level one ([lookup_eq]); so are the plain-frame and let checks
    built on it. *)
Lemma vinductive_eq {declarations} P Γ i : L.ctx_ok declarations P Γ ->
  vinductive P i = template_inductive declarations i.
Proof. intros ok. unfold vinductive, template_inductive. now rw (L.lookup_eq P Γ _ ok). Qed.

Lemma vplain_frame_ind {declarations} P Γ F : L.ctx_ok declarations P Γ ->
  vplain_frame (vinductive P) F = vplain_frame (template_inductive declarations) F.
Proof. intros ok. destruct F; try reflexivity. cbn. now rw (vinductive_eq P Γ _ ok). Qed.

Lemma vplain_frames_ind {declarations} P Γ K : L.ctx_ok declarations P Γ ->
  forallb (vplain_frame (vinductive P)) K = forallb (vplain_frame (template_inductive declarations)) K.
Proof. intros ok. induction K as [|F K ih]; cbn; [reflexivity|]. now rw (vplain_frame_ind P Γ F ok) ih. Qed.

(** WP-Q Q3/Q7: the constant lookup of the node test ([vqok]), term-level. *)
Definition template_constant_body (declarations : Ast.Env.global_declarations) (c : kername)
  : option Ast.Env.constant_body :=
  match template_lookup declarations c with Some (Ast.Env.ConstantDecl cb) => Some cb | _ => None end.

Lemma vconstant_eq {declarations} P Γ c : L.ctx_ok declarations P Γ ->
  vconstant P c = template_constant_body declarations c.
Proof. intros ok. unfold vconstant, template_constant_body. now rw (L.lookup_eq P Γ _ ok). Qed.

Lemma vplain_ind {declarations} P Γ hK : L.ctx_ok declarations P Γ ->
  vplain (vinductive P) hK = vplain (template_inductive declarations) hK.
Proof. intros ok. unfold vplain. now rw (vplain_frames_ind P Γ _ ok). Qed.

Lemma vquot_node_ind {declarations} P Γ hK : L.ctx_ok declarations P Γ ->
  vquot_node (vconstant P) hK = vquot_node (template_constant_body declarations) hK.
Proof. intros ok. unfold vquot_node. destruct hK as [[] K]; try reflexivity. now rw (vconstant_eq P Γ _ ok). Qed.

Lemma vnode_head_ind {declarations} P Γ h : L.ctx_ok declarations P Γ ->
  vnode_head (vconstant P) h = vnode_head (template_constant_body declarations) h.
Proof. intros ok. unfold vnode_head. destruct h; try reflexivity. now rw (vconstant_eq P Γ _ ok). Qed.

Lemma vframe_lets_ok_ind {declarations} P Γ F : L.ctx_ok declarations P Γ ->
  vframe_lets_ok (vinductive P) F = vframe_lets_ok (template_inductive declarations) F.
Proof. intros ok. destruct F; try reflexivity. cbn. now rw (vinductive_eq P Γ _ ok). Qed.

Lemma vframes_lets_ok_ind {declarations} P Γ K : L.ctx_ok declarations P Γ ->
  forallb (vframe_lets_ok (vinductive P)) K = forallb (vframe_lets_ok (template_inductive declarations)) K.
Proof. intros ok. induction K as [|F K ih]; cbn; [reflexivity|]. now rw (vframe_lets_ok_ind P Γ F ok) ih. Qed.

Lemma vreject_true P q hK1 hK2 r :
  vreject P q hK1 hK2 r = Some true -> r = Some true.
Proof.
  unfold vreject. destruct r as [[]|]; try easy.
  destruct (vplain _ _ && vplain _ _); [|discriminate].
  destruct (vqok P q hK1) as [[]|], (vqok P q hK2) as [[]|]; discriminate.
Qed.

Lemma decodes_app P d xs ys :
  L.decodes P d (xs ++ ys) =
  match L.decodes P d xs, L.decodes P d ys with Some a, Some b => Some (a ++ b) | _, _ => None end.
Proof.
  unfold L.decodes. induction xs as [|x xs ih]; cbn.
  - destruct (monad_map (L.decode P d) ys); reflexivity.
  - destruct (L.decode P d x); [|reflexivity]. rw ih.
    destruct (monad_map (L.decode P d) xs), (monad_map (L.decode P d) ys); reflexivity.
Qed.

(** [vnorm] does not change the meaning of the frames. *)
Lemma decode_frames_vnorm P d K x : L.decode_frames P d (vnorm K) x = L.decode_frames P d K x.
Proof.
  induction K as [|F K ih] in x |- *; [reflexivity|].
  destruct F as [xs| | |].
  2,3,4: change (vnorm (?F :: K)) with (F :: vnorm K); cbn [L.decode_frames];
    destruct (L.decode_frame _ _ _ x); [apply ih|reflexivity].
  change (vnorm (FApp xs :: K)) with
    (match vnorm K with FApp ys :: K' => FApp (xs ++ ys) :: K' | K' => FApp xs :: K' end).
  transitivity (match L.decodes P d xs with
    | Some a => L.decode_frames P d (vnorm K) (Ast.mkApps x a) | None => None end).
  2:{ cbn [L.decode_frames L.decode_frame]. destruct (L.decodes P d xs); cbn; [apply ih|reflexivity]. }
  destruct (vnorm K) as [|[ys| | |] K'] eqn:nk;
    cbn [L.decode_frames L.decode_frame]; destruct (L.decodes P d xs) as [a|] eqn:da; cbn [option_map]; try reflexivity.
  all: rw decodes_app da; destruct (L.decodes P d ys) as [b|]; cbn [option_map]; try reflexivity.
  now rw AstUtils.mkApps_app.
Qed.

(** The raw frames of a normalised frame ([vconsume]): a merged
    application frame is a maximal application run, any other frame is
    itself. *)
Definition fapp_headed {V} (K : list (vframe V)) : Prop := match K with FApp _ :: _ => True | _ => False end.

Lemma vnorm_fapp_headed (K : list (vframe L.value)) : fapp_headed K -> fapp_headed (vnorm K).
Proof.
  destruct K as [|[xs| | |] K]; cbn; try contradiction. intros _.
  destruct (vnorm K) as [|[ys| | |] K']; exact I.
Qed.

Lemma vapp_run_not_headed (K : list (vframe L.value)) : ~ fapp_headed K -> vapp_run K = ([], K).
Proof. destruct K as [|[xs| | |] K]; cbn; try reflexivity. intro n. exfalso. exact (n I). Qed.

Lemma vnorm_app_inv (K : list (vframe L.value)) xs K1 : vnorm K = FApp xs :: K1 ->
  fst (vapp_run K) ++ snd (vapp_run K) = K /\ vnorm (snd (vapp_run K)) = K1.
Proof.
  induction K as [|G K ih] in xs, K1 |- *; [discriminate|].
  destruct G as [ys| | |]; cbn [vnorm vapp_run]; try discriminate.
  destruct (vapp_run K) as [a b] eqn:run. cbn [fst snd].
  destruct (vnorm K) as [|[zs| | |] K'] eqn:nk; intros [= _ <-].
  all: try solve [rw (vapp_run_not_headed K) in run;
    [intro h; pose proof (h' := vnorm_fapp_headed K h); rw nk in h'; exact h'|];
    injection run as <- <-; split; [reflexivity|exact nk]].
  destruct (ih zs K' eq_refl) as [e1 e2]. cbn [fst snd] in e1, e2.
  split; [cbn [app]; f_equal; exact e1|exact e2].
Qed.

Lemma vnorm_other_inv (K : list (vframe L.value)) F K1 : vnorm K = F :: K1 -> ~ fapp_headed [F] ->
  K = F :: skipn 1 K /\ vnorm (skipn 1 K) = K1.
Proof.
  destruct K as [|G K]; [discriminate|]. intros e n.
  destruct G as [ys| | |].
  - exfalso. apply n. pose proof (h := vnorm_fapp_headed (FApp ys :: K) I). rw e in h. exact h.
  - cbn [vnorm] in e. injection e as <- <-. now split.
  - cbn [vnorm] in e. injection e as <- <-. now split.
  - cbn [vnorm] in e. injection e as <- <-. now split.
Qed.

(** ** Part 3 — the level facts: one per function of the block, at one
    budget, on values meaning typed terms (the value-level analogue of
    [TemplateConversionLevelSpec]); [vsound_at fuel] collects them, and
    every fact at [S n] follows from [vsound_at n] (the proof files). *)
Section Levels.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (declarations : Ast.Env.global_declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation whnfd := whnfd.

Definition lv_reduce (fuel : nat) : Prop :=
  forall delta Γ Γv t A v v' hK, vctx_ok P Γv Γ ->
  typing Σ Γ t A -> @L.holds cf _ Σ declarations P Γ v t ->
  vreduce universes oracle P fuel Γv delta v = Some (v', hK) ->
  ∥ @L.origin cf _ Σ declarations P Γ t A v' ∥ /\ whnfd P v'.

(** WP-Q Q3: the quotient step on a weak head ([vquot], LAZY_URP_NOFUEL
    §2.14 U4): a step's reduct means a term convertible to the input's
    (proved by WP-Q Q4, [lv_quot_step]). *)
Definition lv_quot (fuel : nat) : Prop :=
  forall Γ Γv t A w r, vctx_ok P Γv Γ ->
  typing Σ Γ t A -> @L.holds cf _ Σ declarations P Γ w t -> whnfd P w ->
  vquot universes oracle P fuel Γv w (L.view P w) = Some (Some r) ->
  ∥ @L.origin cf _ Σ declarations P Γ t A r ∥.

(** The singleton step on a weak head ([vsingleton], plan §2.5): its answer
    is a weak head meaning a term convertible to the input's. *)
Definition lv_singleton (fuel : nat) : Prop :=
  forall delta Γ Γv t A w w' hK', vctx_ok P Γv Γ ->
  typing Σ Γ t A -> @L.holds cf _ Σ declarations P Γ w t -> whnfd P w ->
  vsingleton universes oracle P fuel Γv delta w (L.view P w) = Some (w', hK') ->
  ∥ @L.origin cf _ Σ declarations P Γ t A w' ∥ /\ whnfd P w'.

Definition lv_terms (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A s r t u vA vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  @L.holds cf _ Σ declarations P Γ vA A -> @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  compare Γv vA r vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** An untyped comparison: accepted values are convertible at every type
    of the left one ([level_neutrals]). *)
Definition lv_neutrals (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  cmp Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** On weak-head values (the loop of [veqwhnf]). *)
Definition lv_wneutrals (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  cmp Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** The same, read through the views of two values (WP-KP 3b: the
    comparison takes the two views, [L.view] of the two values). *)
Definition lv_views (cmp : list L.value -> L.value -> L.value -> vview -> vview -> option bool) : Prop :=
  forall Γ Γv t u T U w1 w2, vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf _ Σ declarations P Γ w1 t -> @L.holds cf _ Σ declarations P Γ w2 u ->
  cmp Γv w1 w2 (L.view P w1) (L.view P w2) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** WP-U7f3b (§2.6 D1): the comparisons that carry [rec] ([veqappr],
    [veqwhnf], [vrigid]).  At [rec = true] (set by [vcompare] at an
    η-record type) the two sides share the left one's type: the premise
    record η against a constructor ([veta]) needs. *)
Definition lv_rneutrals (cmp : bool -> list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall rec Γ Γv t u T U vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U -> (rec = true -> typing Σ Γ u T) ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  cmp rec Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

Definition lv_rwneutrals (cmp : bool -> list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall rec Γ Γv t u T U vt vu, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  typing Σ Γ t T -> typing Σ Γ u U -> (rec = true -> typing Σ Γ u T) ->
  @L.holds cf _ Σ declarations P Γ vt t -> @L.holds cf _ Σ declarations P Γ vu u ->
  cmp rec Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

Definition lv_rviews (cmp : bool -> list L.value -> L.value -> L.value -> vview -> vview -> option bool) : Prop :=
  forall rec Γ Γv t u T U w1 w2, vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 ->
  typing Σ Γ t T -> typing Σ Γ u U -> (rec = true -> typing Σ Γ u T) ->
  @L.holds cf _ Σ declarations P Γ w1 t -> @L.holds cf _ Σ declarations P Γ w2 u ->
  cmp rec Γv w1 w2 (L.view P w1) (L.view P w2) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** [template_compare_prefix_sound] on values. *)
Definition lv_telescope (fuel : nat) : Prop :=
  forall Γ Γv tel Δ s s' args args' ws ws' vals xs ys, vctx_ok P Γv Γ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args ws (subst_telescope s 0 tel) ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args' ws' (subst_telescope s' 0 tel) ∥ ->
  @L.env_holds cf _ Σ declarations P Γ Δ vals s ->
  L.env_lets P #|Γ| Δ vals ->
  Forall2 (fun v t => @L.holds cf _ Σ declarations P Γ v t) xs ws ->
  Forall2 (fun v t => @L.holds cf _ Σ declarations P Γ v t) ys ws' ->
  forall inj j, inj_ok P (trans_local tel) inj j ->
  vtelescope universes oracle P fuel Γv vals (trans_local tel) inj j xs ys = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.

(** The arguments of two application spines, at the products of a type of
    the left function ([template_compare_argument_spine_accepts]). *)
Definition lv_args (fuel : nat) : Prop :=
  forall Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur', vctx_ok P Γv Γ ->
  typing Σ Γ f F -> @L.holds cf _ Σ declarations P Γ ty F -> cumulSpec0 typing Σ Γ Conv f g F ->
  typing Σ Γ (mkApps f zs1) T -> typing Σ Γ (mkApps g zs2) U ->
  Forall2 (fun v t => @L.holds cf _ Σ declarations P Γ v t) xs (map aa_arg zs1) ->
  Forall2 (fun v t => @L.holds cf _ Σ declarations P Γ v t) ys (map aa_arg zs2) ->
  vargs universes oracle P fuel Γv ty cur xs ys = Some (Some (ty', cur')) ->
  forall c, @L.holds cf _ Σ declarations P Γ cur c -> cumulSpec0 typing Σ Γ Conv f c F ->
  ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) (mkApps g zs2) T ∥ /\
  exists T' c', @L.holds cf _ Σ declarations P Γ ty' T' /\ ∥ typing Σ Γ (mkApps f zs1) T' ∥ /\
    @L.holds cf _ Σ declarations P Γ cur' c' /\ ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) c' T' ∥.

(** The application frames of two neutral spines. *)
Fixpoint vfapps (K : list (vframe L.value)) : option (list L.value) :=
  match K with
  | [] => Some []
  | FApp xs :: K => option_map (app xs) (vfapps K)
  | _ :: _ => None
  end.

(** A head the frame walk plugs into: not a saturated node (an inductive
    or a constructor carries its arguments, not frames). *)
Definition rigid_head (h : vhead L.value) : Prop :=
  match h with HInd _ _ | HConstruct _ _ _ => False | _ => True end.

(** A walked case frame passed [vcase_frame]'s let-freeness test (C4):
    the plugged case frames are on let-free inductives. *)
Definition vlet_free (F : vframe L.value) : Prop := vframe_lets_ok (template_inductive declarations) F = true.

(** The left value of a frame walk: its own weak head at the plug's fuel
    [m], holding the whole left term [t], its raw view frames the walked
    [Kw] (let-free case frames) followed by the rest [Kr]. *)
Definition vwalk (Γ : context) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (t : term) : Prop :=
  L.whnf m P w = Some w /\ @L.holds cf _ Σ declarations P Γ w t /\
  snd (L.view P w) = Kw ++ Kr /\ rigid_head (fst (L.view P w)) /\ Forall vlet_free Kw.

(** The frames of two neutral spines: [x1]/[x2] are the PCUIC partial
    spines so far (convertible), [ty] holds a type of [x1] and [cur] a
    term convertible to it; the frames are the terms' own ([frames_of]);
    the left frames [K1] are the normalised rest [Kr] of the raw frames of
    the left value [w], which holds the left term. *)
Definition lv_frames (fuel : nat) : Prop :=
  forall Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U, vctx_ok P Γv Γ ->
  vframes universes oracle P fuel Γv m w Kw Kr ty cur K1 K2 = Some true ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> @L.holds cf _ Σ declarations P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  @L.holds cf _ Σ declarations P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ @L.frames_of cf _ Σ declarations P Γ x1 K1 t ∥ -> ∥ @L.frames_of cf _ Σ declarations P Γ x2 K2 u ∥ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** A walk starts at the view. *)
Lemma vwalk_start Γ m w t h K :
  L.whnf m P w = Some w -> @L.holds cf _ Σ declarations P Γ w t -> L.view P w = (h, K) -> rigid_head h ->
  vwalk Γ m w [] K t.
Proof. intros f hw v r. unfold vwalk. rw v. cbn [fst snd app]. now repeat split. Qed.

(** A step of the walk: frames move from the rest to the walked. *)
Lemma vwalk_step Γ m w Kw Ks Kr t : Forall vlet_free Ks ->
  vwalk Γ m w Kw (Ks ++ Kr) t -> vwalk Γ m w (Kw ++ Ks) Kr t.
Proof.
  intros lf [f [hw [v [r a]]]]. unfold vwalk. rw -app_assoc.
  repeat split; try assumption. apply Forall_forall. intros x hx. apply in_app_or in hx as [hx|hx].
  - exact (proj1 (Forall_forall _ _) a x hx).
  - exact (proj1 (Forall_forall _ _) lf x hx).
Qed.

(** Application runs have no case frame. *)
Lemma vapp_run_let_free K : Forall vlet_free (fst (vapp_run K)).
Proof.
  induction K as [|[xs| | |] K ih]; cbn; try constructor.
  destruct (vapp_run K) as [a b]. cbn in ih |- *. constructor; [reflexivity|exact ih].
Qed.

(** [vsound_at] (all level facts at one budget) is assembled in
    [ValueDriverVerdict.v], with part B's [lv_block]. *)
End Levels.

End ValueDriverSound.
