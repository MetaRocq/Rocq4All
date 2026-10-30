(* Distributed under the terms of the MIT license. *)
(** * ValueTypedChain.v — [rredc]: the measure's chain and the Sound's conversion, split (W-PLAN §4.3, packet W0)

    The Domain relates witnesses by [rred Γ r r' := ∥reds_a Σ Γ r r'∥] for two different uses: the
    measure ([Acc] along [red1a_kb], [SN_k] on the typed start: the chain may step inside blocks)
    and the Sound ([reds_cumul], subject reduction along the chain, which needs [GuardRed1Stable]
    for the block steps).  [rredc] carries both, separately: a [reds_a] chain (untyped, in-block
    steps allowed) and, for every type of the source, the target's typing and the conversion.

    - [rredc_refl], [rredc_trans];
    - [rredc_of_nb]: a non-block chain gives both halves ([Red1aNb.reds_nb_cumul], no guard);
    - [reds_a_cumul], [rredc_of_reds_a]: subject reduction along a [reds_a] chain
      ([OriginTyped.red1a_cumul], guarded: the case frame only);
    - [rredc_of_conv]: a chain and a conversion (P2, [ValueTypedSubst.csub_conv], for the
      injection's in-block chain [Red1aSubst.reds_a_msubst]);
    - [reds_nb_reds_a], [reds_nb_weaken]: a non-block chain from a typed term is a [reds_a] chain
      after weakening, each step typed by [red1a_nb_typing] ([Red1aRename.red1a_lift0] needs the
      step's source typed) — the replacement of [Red1aSubst.reds_a_weaken], whose step typing is
      [OriginTyped.red1a_cumul] (guard stability).  This is the W0 decision on risk R8 (gate record
      [lazy/gates/WP-urp-w0.md]): no untyped reflection, no [Red1aRenameReady]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst.
From MetaRocq.Lazy Require Red1aRename OriginTyped.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Chain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

(** GF-3 session 4: the chain half is a [reds_a] chain (W0).  The case frame's chain steps inside
    blocks (the engine's readback of the environment, W3-PLUGX-NB), so a non-block chain is too
    narrow; the consumers read the chain only as [reds_a] ([rredc_reds_a]). *)
Definition rredc (Γ : context) (r r' : term) : Prop :=
  ∥ reds_a Σ Γ r r' ∥ /\ (forall B, typing Σ Γ r B -> ∥ typing Σ Γ r' B × conv Γ r r' B ∥).

Lemma rredc_refl Γ r : rredc Γ r r.
Proof. split; [constructor; apply rs_refl|]. intros B h. constructor. exact (h, conv_refl h). Qed.

Lemma rredc_trans {Γ r r' r''} : rredc Γ r r' -> rredc Γ r' r'' -> rredc Γ r r''.
Proof.
  intros [[c1] h1] [[c2] h2]. split; [constructor; exact (reds_trans _ c1 c2)|].
  intros B hB. destruct (h1 B hB) as [[hB' k1]]. destruct (h2 B hB') as [[hB'' k2]].
  constructor. exact (hB'', conv_trans wfΣ k1 k2).
Qed.

Lemma reds_nb_reds_a {Γ t u} : reds_nb Σ Γ t u -> reds_a Σ Γ t u.
Proof. induction 1 as [|t u w r _ IH]; [apply rs_refl|]. exact (rs_step _ _ _ (red1a_of_nb Σ r) IH). Qed.

Lemma rredc_of_nb {Γ r r'} : reds_nb Σ Γ r r' -> rredc Γ r r'.
Proof.
  intros c. split; [constructor; exact (reds_nb_reds_a c)|].
  intros B hB. destruct (reds_nb_cumul wfΣ hInj hB c) as [k h]. constructor. exact (h, k).
Qed.

(** The chain half. *)
Lemma rredc_reds_a {Γ r r'} : rredc Γ r r' -> ∥ reds_a Σ Γ r r' ∥.
Proof. exact proj1. Qed.

Lemma rredc_of_conv {Γ r r'} : reds_a Σ Γ r r' ->
  (forall B, typing Σ Γ r B -> conv Γ r r' B) -> rredc Γ r r'.
Proof.
  intros c k. split; [constructor; exact c|]. intros B hB. constructor. exact (conv_r wfΣ (k B hB), k B hB).
Qed.

(** Subject reduction along a [reds_a] chain: each step by [OriginTyped.red1a_cumul], which steps
    inside blocks and so needs [GuardRed1Stable] (the case frame's chain, W3-PLUGX-NB). *)
Lemma reds_a_cumul {Γ t u B} : typing Σ Γ t B -> reds_a Σ Γ t u -> ∥ typing Σ Γ u B × conv Γ t u B ∥.
Proof.
  intros h c. induction c as [t|t u w s _ IH] in h |- *; [constructor; exact (h, conv_refl h)|].
  pose proof (k1 := OriginTyped.red1a_cumul wfΣ hInj Γ t u B h s).
  destruct (IH (cumul_typing wfΣ _ _ _ _ _ k1).2) as [[hw k2]]. constructor. exact (hw, conv_trans wfΣ k1 k2).
Qed.

Lemma rredc_of_reds_a {Γ r r'} : reds_a Σ Γ r r' -> rredc Γ r r'.
Proof. intros c. split; [constructor; exact c|]. intros B hB. exact (reds_a_cumul hB c). Qed.

(** The conversion half gives the target's typing and conversion at the source's types. *)
Lemma rredc_conv {Γ r r' B} : rredc Γ r r' -> typing Σ Γ r B -> ∥ typing Σ Γ r' B × conv Γ r r' B ∥.
Proof. intros [_ h] hB. exact (h B hB). Qed.

Lemma reds_nb_weaken {Γ Δ t u T} : typing Σ Γ t T -> reds_nb Σ Γ t u ->
  reds_a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof.
  intros h r. induction r as [t|t u w r _ IH] in T, h |- *; [exact (rs_refl _)|].
  pose proof (hu := red1a_nb_typing wfΣ hInj h r).
  exact (rs_step _ _ _ (Red1aRename.red1a_lift0 wfΣ h (red1a_of_nb Σ r)) (IH T hu)).
Qed.

End Chain.
