(* Distributed under the terms of the MIT license. *)
(** * ValueTreeMeasureKn.v — the driver's termination measure over [red1a_kn] (GF-5 piece C)

    [ValueTreeMeasure]'s sections [Elements], [Typed], [Measure] and [Inv]
    restated over [Red1aOrdKn]'s element order ([ele]/[elt] built on
    [olt_kn]): a [red1a_kn] step of a typed side strictly lowers its
    element ([cel_red_oelt]), [core_elt]/[core_oelt] take an [olt_kn]
    descendant, and [QElt]/[wf_mu]/[wf_calls] are well founded from
    [SN_k] by [Red1aOrdKn.Acc_elt], which does not use
    [lazy_guard_stable].  The order-free parts ([cel], the quasi-order
    combinators, [ghost], [kind_of], [len_of]) are [ValueTreeMeasure]'s.
    The names shadow [ValueTreeMeasure]'s for importers of this file. *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICLiftSubst PCUICSigmaCalculus PCUICCumulativitySpec PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TypingCertificates.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import Red1aOrd Red1aK Red1aKTyping ValueTreeCore Red1aOrdK Red1aNb Red1aKnStrengthen
  ValueTreeMeasure Red1aOrdKn.
From MetaRocq.Lazy Require ValueCall.

Set Default Goal Selector "!".

(** ** 1. The element of a side, over [olt_kn] *)

Section Elements.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

Local Abbreviation ele := (@ele cf gc Σ).
Local Abbreviation elt := (@elt cf gc Σ).
Local Abbreviation typed := (@typed cf gc Σ).

(** [None] (no element) is below everything. *)
Definition oele (a b : option ecterm) : Prop :=
  match a, b with None, _ => True | Some a, Some b => ele a b | Some _, None => False end.
Definition oelt (a b : option ecterm) : Prop :=
  match a, b with None, Some _ => True | Some a, Some b => elt a b | _, _ => False end.

Lemma oele_refl a : oele a a.
Proof. destruct a; cbn; [apply ele_refl|exact I]. Qed.

Lemma oele_trans a b c : oele a b -> oele b c -> oele a c.
Proof. destruct a, b, c; cbn; try tauto. apply ele_trans. Qed.

Lemma oelt_oele a b : oelt a b -> oele a b.
Proof. destruct a, b; cbn; try tauto. apply elt_ele. Qed.

Lemma cel_some {Γ E t e} : cel Σ Γ E t = Some e -> e = (Γ, E, t).
Proof. unfold cel. destruct (core Σ E t); [|discriminate]. intros h; injection h as <-. reflexivity. Qed.

Lemma cel_none {Γ E t} : cel Σ Γ E t = None <-> core Σ E t = None.
Proof. unfold cel. destruct (core Σ E t); split; congruence. Qed.

Lemma cel_ctx {Γ Γ' E t} : cel Σ Γ E t = None -> cel Σ Γ' E t = None.
Proof. unfold cel. destruct (core Σ E t); congruence. Qed.

Lemma cel_typed {Γ E t e} : typed (Γ, E, t) -> cel Σ Γ E t = Some e -> typed e.
Proof. intros h e'. rewrite (cel_some e'). exact h. Qed.

(** An element below an image's. *)
Lemma cel_image_ole {Γ Γ' E E' t t'} : image (Σ := Σ) (Γ', E', t') (Γ, E, t) -> typed (Γ', E', t') ->
  (core Σ E t = None -> core Σ E' t' = None) -> oele (cel Σ Γ' E' t') (cel Σ Γ E t).
Proof.
  intros hi ht hn. unfold cel. destruct (core Σ E t) as [c|] eqn:ec.
  - destruct (core Σ E' t'); cbn; [|exact I]. exact (ele_image _ _ hi ht).
  - rewrite (hn eq_refl). exact I.
Qed.

Section Typed.
Context (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

Lemma typed_red {Γ E s s'} : typed (Γ, E, s) -> red1a_kn Σ Γ s s' -> typed (Γ, E, s').
Proof. intros [[T ht]] r. sq. exists T. exact (red1a_kn_typing wfΣ hInj _ _ _ _ ht r). Qed.

Lemma typed_reds {Γ E s s'} : clos_refl_trans term (fun a b => ∥ red1a_kn Σ Γ a b ∥) s s' ->
  typed (Γ, E, s) -> typed (Γ, E, s').
Proof.
  induction 1 as [a b [r]|a|a b c _ IH1 _ IH2]; intros h; auto. exact (typed_red h r).
Qed.

(** One [red1a_kn] step of a typed side strictly lowers its element (or
    removes it); a side without element does not step: a bare η-variable
    under passive frames is stuck ([frames_step_kn]: the head is an
    assumption, neither a λ nor a constructor). *)
Lemma cel_red_oelt {Γ E s s'} : eassum E Γ -> typed (Γ, E, s) -> red1a_kn Σ Γ s s' ->
  oelt (cel Σ Γ E s') (cel Σ Γ E s).
Proof.
  intros hE ht r. unfold cel at 2. destruct (core Σ E s) as [c|] eqn:ec.
  - unfold cel. destruct (core Σ E s'); cbn; [|exact I].
    apply elt_red; [exact (typed_red ht r)|sq; exact r].
  - exfalso. destruct (core_none E s ec) as (i & zs & -> & Ei & hz). destruct ht as [[T ht]]. cbn in ht.
    destruct (frames_step_kn wfΣ hInj hE zs (tRel i) s' T hz ht r)
      as [[[h' [rh _]]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)];
      [|discriminate e1|discriminate e1].
    destruct (hE i Ei) as (d & e & eb). exact (red1a_kn_assum e eb rh).
Qed.

(** Along [red1a_kn*] from a typed side, the element never rises. *)
Lemma cel_reds_oele {Γ E s s'} : eassum E Γ -> typed (Γ, E, s) ->
  clos_refl_trans term (fun a b => ∥ red1a_kn Σ Γ a b ∥) s s' -> oele (cel Σ Γ E s') (cel Σ Γ E s).
Proof.
  intros hE ht H. revert ht. induction H as [a b [r]|a|a b c H1 IH1 _ IH2]; intros ht.
  - exact (oelt_oele _ _ (cel_red_oelt hE ht r)).
  - apply oele_refl.
  - exact (oele_trans _ _ _ (IH2 (typed_reds H1 ht)) (IH1 ht)).
Qed.

End Typed.

(** The η child's side [lift0 1 f · x] is the η-image of [f] (core_eta). *)
Lemma cel_eta_ele {Γ E na s dom na' sA sB A B f T} : wf_local Σ (Γ ,, vass na s dom) ->
  typing Σ (Γ ,, vass na s dom) (tApp na' sA sB A B (lift0 1 f) (tRel 0)) T ->
  oele (cel Σ (Γ ,, vass na s dom) (Eη E) (tApp na' sA sB A B (lift0 1 f) (tRel 0))) (cel Σ Γ E f).
Proof.
  intros w ht. apply cel_image_ole.
  - exact (img_eta (Σ := Σ) Γ E na s dom na' sA sB A B f T w ht).
  - sq. eexists. exact ht.
  - intros hn. rewrite core_eta, hn. reflexivity.
Qed.

(** The typed projection clause: a [peta] projection of [n] is an image of [n]. *)
Lemma cel_proj_ele {Γ E p u pars s n T} : peta Σ p = true -> typing Σ Γ (tProj p u pars s n) T ->
  oele (cel Σ Γ E (tProj p u pars s n)) (cel Σ Γ E n).
Proof.
  intros hp ht. apply cel_image_ole.
  - exact (img_proj (Σ := Σ) Γ E p u pars s n T hp ht).
  - sq. eexists. exact ht.
  - intros hn. cbn. rewrite hp. exact hn.
Qed.

(** An [olt_kn]-descendant [a] (in its own context [Γ']) of the core of a
    side [t] is strictly below ([isub_core]), at any η-set [E'] above the
    shifted [E]. *)
Lemma core_elt {Γ Γ' E E' t a c} : core Σ E t = Some c -> olt_kn Σ (Γ', a) (Γ, c) ->
  (forall i, Eshift (#|Γ'| - #|Γ|) E i = true -> E' i = true) -> typed (Γ', E', a) ->
  elt (Γ', E', a) (Γ, E, t).
Proof.
  intros ec hlt hE ht. eapply ele_elt_elt.
  - apply ele_image; [|exact ht]. apply (img_E (Σ := Σ) Γ' (Eshift (#|Γ'| - #|Γ|) E) E' a hE).
  - apply elt_sub_core; [|exact ht].
    exists c. cbn. split; [exact ec|]. split; [exact hlt|]. intros i; reflexivity.
Qed.

Lemma core_oelt {Γ Γ' E E' t a c} : core Σ E t = Some c -> olt_kn Σ (Γ', a) (Γ, c) ->
  (forall i, Eshift (#|Γ'| - #|Γ|) E i = true -> E' i = true) -> typed (Γ', E', a) ->
  oelt (cel Σ Γ' E' a) (cel Σ Γ E t).
Proof.
  intros ec hlt hE ht. unfold cel at 2. rewrite ec. unfold cel. destruct (core Σ E' a); cbn; [|exact I].
  exact (core_elt ec hlt hE ht).
Qed.

Lemma sub_elt {Γ Γ' E E' t a} : isub Σ (Γ', a) (Γ, t) -> core Σ E t = Some t ->
  (forall i, Eshift (#|Γ'| - #|Γ|) E i = true -> E' i = true) -> typed (Γ', E', a) ->
  elt (Γ', E', a) (Γ, E, t).
Proof. intros hs ec. exact (core_elt ec (olt_kn_sub Σ _ _ hs)). Qed.

(** An immediate subterm [a] of a side [t] that is its own core. *)
Lemma sub_oelt {Γ Γ' E E' t a} : isub Σ (Γ', a) (Γ, t) -> core Σ E t = Some t ->
  (forall i, Eshift (#|Γ'| - #|Γ|) E i = true -> E' i = true) -> typed (Γ', E', a) ->
  oelt (cel Σ Γ' E' a) (cel Σ Γ E t).
Proof. intros hs ec. exact (core_oelt ec (olt_kn_sub Σ _ _ hs)). Qed.

(** Growing the η-set does not raise the element. *)
Lemma cel_E_ole {Γ E E' s} : (forall i, E i = true -> E' i = true) -> typed (Γ, E, s) ->
  oele (cel Σ Γ E' s) (cel Σ Γ E s).
Proof.
  intros hE ht. apply cel_image_ole.
  - exact (img_E (Σ := Σ) Γ E E' s hE).
  - exact ht.
  - intros hn. destruct (core Σ E' s) as [c'|] eqn:ec'; [|reflexivity].
    destruct (core_mono_kn Γ hE s c' ec') as (c & ec & _). congruence.
Qed.

(** Retyping the context along a conversion (same let-bodies) does not
    raise the element. *)
Lemma cel_retype_ole {Γ Γ' E s} : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ Γ' Γ -> wf_local Σ Γ' ->
  (forall i d d', nth_error Γ i = Some d -> nth_error Γ' i = Some d' -> d.(decl_body) = d'.(decl_body)) ->
  typed (Γ', E, s) -> oele (cel Σ Γ' E s) (cel Σ Γ E s).
Proof.
  intros hc w hb ht. apply cel_image_ole; [exact (img_retype (Σ := Σ) Γ Γ' E s hc w hb)|exact ht|exact (fun h => h)].
Qed.

End Elements.

(** ** 3. The measure [μ] *)

Section Measure.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (sn : SN_k Σ).

(** Sides with their η-sets under [⪯]/[≺], good when typed. *)
Program Definition QElt : QO := {| qc := ecterm; qle := @ele cf gc Σ; qlt := @elt cf gc Σ; qgood := @typed cf gc Σ |}.
Next Obligation. intros. apply ele_refl. Qed.
Next Obligation. intros. eapply ele_trans; eassumption. Qed.
Next Obligation. intros. apply elt_ele. exact H. Qed.
Next Obligation. intros. eapply elt_ele_elt; eassumption. Qed.
Next Obligation. intros. eapply ele_elt_elt; eassumption. Qed.
Next Obligation. intros.
  induction (Acc_elt wfΣ hNorm hInj hComparison sn x H) as [x _ IH]. constructor. intros y [r g]. exact (IH y r g).
Qed.

(** μ := (mode, (C₁, C₂), τ, own, kind, len), lexicographic; [C] is
    compared componentwise (the sides never swap: a refinement of the
    multiset order of the plan). *)
Definition Mu : QO :=
  Lex QNat (Lex (Prod (OBot QElt) (OBot QElt)) (Lex (OBot QElt) (Lex (OTop (OBot QElt)) (Lex QNat QNat)))).

Definition mu (g : ghost) : qc Mu :=
  (g.(g_mode), ((g.(g_c1), g.(g_c2)), (g.(g_tau), (g.(g_own), (g.(g_kind), g.(g_len)))))).

Definition mu_lt (g' g : ghost) : Prop := qlt (mu g') (mu g).
Definition mu_le (g' g : ghost) : Prop := qle (mu g') (mu g).
Definition mu_good (g : ghost) : Prop := qgood (mu g).

Theorem wf_mu : forall g, mu_good g -> Acc (fun a b => mu_lt a b /\ mu_good a) g.
Proof.
  intros g h. pose proof (qwf Mu (mu g) h) as A. clear h.
  remember (mu g) as m eqn:Em. revert g Em. induction A as [m _ IH]. intros g ->.
  constructor. intros g' [r gd]. exact (IH (mu g') (conj r gd) g' eq_refl).
Qed.

(** Good ghost data: every present element is typed. *)
Lemma mu_good_iff g : mu_good g <->
  opt_good QElt g.(g_c1) /\ opt_good QElt g.(g_c2) /\ opt_good QElt g.(g_tau) /\ opt_good (OBot QElt) g.(g_own).
Proof. unfold mu_good, mu. cbn. repeat (unfold pair_good; cbn). tauto. Qed.

End Measure.

(** ** 4. The forward invariant (skeleton) *)

Section Inv.
Import ValueCall.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (sn : SN_k Σ).

(** [wit Γ v r]: [r] is a witness of the value [v] in the PCUIC context
    [Γ] (phase 2: [VGReduct.rwit P Γ v r]). *)
Context (wit : context -> ILLazyMachine.tvalue -> term -> Prop).

(** The [own] clause of a reduced value's witness [r]: [⪯] the ghost
    element, or a bare η-variable at ⊥ (WP-Q Q5). *)
Definition own_le (Γ : context) (E : nat -> bool) (r : term) (o : option ecterm) : Prop :=
  match o with Some e => ele (Σ := Σ) (Γ, E, r) e | None => exists i, r = tRel i /\ E i = true end.

(** A side [v] whose element is [⪯] the ghost element [c]. *)
Definition side_le (Γ : context) (E : nat -> bool) (v : ILLazyMachine.tvalue) (c : option ecterm) : Prop :=
  exists r, wit Γ v r /\ oele (Σ := Σ) (cel Σ Γ E r) c.

(** The skeleton: the ghost's mode, kind and length are the call's; the
    η-variables are assumptions; the compared values' elements are below
    the ghost's; a reduced value's element is below [own]; a non-leaf
    [Dcompare] has its type as [τ].  Phase 2 adds the wrappers' ghost sides
    (the spawning [Dneutral]'s) and the per-constructor facts the decrease
    lemmas consume (the Sound lemmas' conclusions, read forward). *)
Record Inv (m : bool) (c : drcall) (g : ghost) : Prop := {
  inv_good : mu_good wfΣ hNorm hInj hComparison sn g;
  inv_mode : g.(g_mode) = if m then 1 else 0;
  inv_kind : exists leaf, g.(g_kind) = kind_of leaf c;
  inv_len : g.(g_len) = len_of c;
  inv_ctx : exists Γ E, eassum E Γ /\
    match c with
    | Dcompare _ A _ v1 v2 => side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2) /\
        (g.(g_kind) = 2 \/ exists rA, wit Γ A rA /\ g.(g_tau) = Some (Γ, E, rA))
    | Dtypes _ v1 v2 | Deqappr _ _ v1 v2 | Deqwhnf _ _ v1 v2 _ _ | Drigid _ _ v1 v2 _ _ | Dneutral _ v1 v2 _ _ =>
        side_le Γ E v1 g.(g_c1) /\ side_le Γ E v2 g.(g_c2) /\ g.(g_tau) = None
    | Dreduce _ _ v | Dquot _ v _ | Dsingleton _ _ v _ | Dqnode _ v =>
        (forall o, g.(g_own) = Some o -> exists r, wit Γ v r /\ own_le Γ E r o)
    | _ => g.(g_tau) = None
    end }.

(** The calls with their ghost data, ordered by [μ]. *)
Definition gcall : Type := { mc : bool * drcall & { g : ghost | Inv (fst mc) (snd mc) g } }.
Definition gcall_lt (x y : gcall) : Prop := mu_lt wfΣ hNorm hInj hComparison sn (proj1_sig (projT2 x)) (proj1_sig (projT2 y)).

Theorem wf_calls : well_founded gcall_lt.
Proof.
  enough (H : forall g, Acc (fun a b => mu_lt wfΣ hNorm hInj hComparison sn a b /\ mu_good wfΣ hNorm hInj hComparison sn a) g ->
            forall mc (hg : Inv (fst mc) (snd mc) g), Acc gcall_lt (existT _ mc (@exist ghost (fun g0 => Inv (fst mc) (snd mc) g0) g hg))).
  { intros [mc [g hg]]. exact (H g (wf_mu wfΣ hNorm hInj hComparison sn g (inv_good _ _ _ hg)) mc hg). }
  intros g A. induction A as [g _ IH]. intros mc hg.
  constructor. intros [mc' [g' hg']] r. unfold gcall_lt in r. cbn in r.
  exact (IH g' (conj r (inv_good _ _ _ hg')) mc' hg').
Qed.

End Inv.
