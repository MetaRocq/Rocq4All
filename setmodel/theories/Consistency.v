(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelGlobal ConsistencySpec.

(** * Consistency, in every model of [IZFU]

    A closed proof of [forall P, P] would denote an element of the
    interpretation of its type, which holds only if [∅], the proof of every
    true proposition, belongs to every proposition, [∅] included. *)

Module Consistency (Z : IZFU) : ConsistencySig.
Import Z.
Module Import M := ModelGlobal.ModelGlobal Z.
Import L.

Lemma consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  wf_ext Σ -> no_inductives Σ.1 -> no_axioms Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  destruct Σ as [[univs decls retro] φ].
  intros [[hu hdecls] hud] hni hna hs ht.
  pose proof (env_model_wf univs retro decls hu hdecls hni hna) as hm.
  destruct (sound_in _ φ hm hni) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [_ [_ [v hv]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

Definition sprop_consistency Σ na t hwf hni hna ht :=
  @consistency_gen sprop_checker_flags Σ na sSProp t hwf hni hna eq_refl ht.

Definition prop_consistency Σ na t hwf hni hna ht :=
  @consistency_gen prop_checker_flags Σ na sProp t hwf hni hna eq_refl ht.


End Consistency.
