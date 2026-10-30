(* Distributed under the terms of the MIT license. *)
(** * Red1aOrdNb.v — the element order on the non-block fragment (W3-HALT plan §4, packet H2)

    [olt_nb]: [Red1aOrd.olt] with its reduction steps restricted to
    [red1a_nb] (no step inside a (co)fixpoint block), "a [red1a_nb]-reduct
    in the same context, or an immediate subterm ([isub])", transitively.
    It is contained in [olt] ([olt_nb_olt]), so typed terms are accessible
    for it from [EngineSpec.SN] ([Acc_olt_nb], from [Red1aOrd.Acc_sub_red]).
    It preserves typing ([olt_nb_ctyped]): [red1a_nb_typing] for the steps,
    [Red1aOrdK.isub_ctyped] for the subterms.  Neither lemma reads
    [lazy_guard_stable]: [red1a_nb_typing]'s transitive
    dependencies use only the [lazy_guard_correct] half of the class
    (WP-urp-h2 records the check). *)

From Stdlib Require Import List Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import Red1aOrd Red1aNb Red1aOrdK.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".

Section OrdNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Definition ostep_nb (y x : cterm) : Prop :=
  (fst y = fst x /\ ∥ red1a_nb Σ (fst x) (snd x) (snd y) ∥) \/ isub Σ y x.

Definition olt_nb : cterm -> cterm -> Prop := clos_trans cterm ostep_nb.

Lemma ostep_nb_ostep y x : ostep_nb y x -> ostep Σ y x.
Proof. intros [[e [r]]|h]; [left; split; [exact e|sq; exact (red1a_of_nb Σ r)]|right; exact h]. Qed.

Lemma olt_nb_olt y x : olt_nb y x -> olt Σ y x.
Proof.
  induction 1 as [y x h|y z x _ IH1 _ IH2]; [apply t_step; exact (ostep_nb_ostep _ _ h)|].
  eapply t_trans; eassumption.
Qed.

Lemma Acc_olt_nb_of_olt x : Acc (olt Σ) x -> Acc olt_nb x.
Proof.
  induction 1 as [x _ IH]. constructor. intros y h. exact (IH y (olt_nb_olt _ _ h)).
Qed.

Theorem Acc_olt_nb (sn : EngineSpec.SN Σ) Γ t A : typing Σ Γ t A -> Acc olt_nb (Γ, t).
Proof. intros ht. exact (Acc_olt_nb_of_olt _ (Acc_sub_red Σ sn Γ t A ht)). Qed.

End OrdNb.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma ostep_nb_ctyped y x : ctyped (Σ := Σ) x -> ostep_nb Σ y x -> ctyped (Σ := Σ) y.
Proof.
  intros h [[e [r]]|hs]; [|exact (isub_ctyped wfΣ y x h hs)].
  destruct h as [[T ht]]. destruct x as [Γ t], y as [Δ u]; cbn in *. subst Δ.
  sq. exists T. exact (red1a_nb_typing wfΣ hInj ht r).
Qed.

Lemma olt_nb_ctyped y x : ctyped (Σ := Σ) x -> olt_nb Σ y x -> ctyped (Σ := Σ) y.
Proof.
  intros h H. induction H as [y x H|y z x _ IH1 _ IH2]; [exact (ostep_nb_ctyped _ _ h H)|].
  exact (IH1 (IH2 h)).
Qed.

End Typed.
