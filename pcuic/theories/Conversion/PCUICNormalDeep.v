(* Distributed under the terms of the MIT license. *)
(** The deep closure lemma: related closures have equal normal forms.

   By induction on the left derivation ([COMPLETENESS_PLAN.md], section
   3.2), using the simulation along a reduction and the presentation of
   weak-head normal forms. This file starts with the relation between the
   two contexts. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalRename PCUICNormalInjectivity PCUICNormalComplete PCUICAlgoConvSound
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure PCUICNormalSource
  PCUICNormalEta PCUICNormalSim
  PCUICNormalSimTyping PCUICNormalSimTerm PCUICNormalHeadRel.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Contexts.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Related contexts: the same length, local definitions at the same
    positions with related bodies, and related types of variables. *)
Definition ctx_rel (Δ Δ' : context) : Type :=
  (#|Δ| = #|Δ'|) ×
  (forall i b, option_map decl_body (nth_error Δ i) = Some (Some b) ->
    ∑ b', (option_map decl_body (nth_error Δ' i) = Some (Some b')) ×
      clos_rel Σ Δ Δ' (lift0 (S i) b) (lift0 (S i) b')) ×
  (forall i b', option_map decl_body (nth_error Δ' i) = Some (Some b') ->
    ∑ b, option_map decl_body (nth_error Δ i) = Some (Some b)) ×
  (forall i d d', nth_error Δ i = Some d -> nth_error Δ' i = Some d' ->
    clos_rel Σ Δ Δ' (lift0 (S i) d.(decl_type)) (lift0 (S i) d'.(decl_type))).

Lemma lift0_S_shift i t : lift0 (S (S i)) t = (lift0 (S i) t).[↑].
Proof using Type. now sigma. Qed.

(** Extension by related domains. *)
Lemma ctx_rel_ext {Δ Δ' na na' A A'} :
  ctx_rel Δ Δ' -> wf_local Σ (Δ ,, vass na A) -> wf_local Σ (Δ' ,, vass na' A') ->
  clos_rel Σ Δ Δ' A A' -> ctx_rel (Δ ,, vass na A) (Δ' ,, vass na' A').
Proof using wfΣ.
  intros (el & hb & hb' & ht) w w' hA. repeat split.
  - cbn. now rw el.
  - intros [|i] b e; cbn in e; [discriminate e|].
    destruct (hb i b e) as (b' & e' & hc). exists b'. split; [exact e'|].
    rw !lift0_S_shift. exact (clos_rel_shift w w' hc).
  - intros [|i] b' e; cbn in e; [discriminate e|]. exact (hb' i b' e).
  - intros [|i] d d' e e'; cbn in e, e'.
    + noconf e. noconf e'. cbn.
      replace (lift0 1 A) with A.[↑] by now sigma.
      replace (lift0 1 A') with A'.[↑] by now sigma.
      exact (clos_rel_shift w w' hA).
    + rw !lift0_S_shift. exact (clos_rel_shift w w' (ht i d d' e e')).
Qed.

End Contexts.

Section Tools.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (no_records : forall p mdecl idecl cdecl pdecl,
  declared_projection Σ p mdecl idecl cdecl pdecl -> False).
Context (hfrag : forall Ξ v, whne Σ Ξ v -> ∑ y, head_var v = Some y).
Context (no_data : forall Ξ Ξ' v g', nf_related Σ Ξ Ξ' v g' ->
  (∑ i u args, v = mkApps (tInd i u) args) + (∑ i k u args, v = mkApps (tConstruct i k u) args) +
  (∑ mfix idx args, v = mkApps (tCoFix mfix idx) args) -> False).
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ') (hctx : ctx_rel (Σ := Σ) Δ Δ').

Local Notation shyp := (sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ')).

(** A reduction of the left closure to a weak-head normal form is matched by
    a reduction of the right one to the same head. *)
Lemma present_red {T T' W} :
  clos_rel Σ Δ Δ' T T' -> shyp T T' -> whred Σ Δ T W -> whnf Σ Δ W ->
  ∑ W', whred Σ Δ' T' W' × head_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ') W W'.
Proof using wfΣ norm hInj gaps htel hHead hirr no_records hfrag no_data w w' hctx.
  intros hc hyp r hw.
  destruct (sim_red hInj gaps htel hHead hirr no_records w w' hfrag hctx.2.1 r _ _ eq_refl
    T' hc hyp) as (T1' & r1 & hc1 & hyp1).
  destruct (present hInj gaps htel hHead hirr no_records hfrag w w' no_data hc1 [] [] All2_nil
    hyp1 hw) as (W' & r2 & hh).
  exists W'. exact (whred_trans r1 r2, hh).
Qed.

(** What is known of a pair of types. *)
Lemma type_sim_hyp {A A' s s'} :
  typing Σ Δ A (tSort s) -> typing Σ Δ' A' (tSort s') -> shyp A A'.
Proof using wfΣ.
  intros h h'. split; [|now exists (tSort s')].
  destruct (PCUICValidityFull.validity_sort_full h) as [S hS].
  exists (tSort s), (Sort.super s). split; [exact h|]. split; [exact (sort_typing_canon hS)|].
  split; [now destruct s|].
  intros na D C r. pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** What is known of a pair of relevant terms, the left one at a type whose
    weak-head normal form is not a product. *)
Lemma term_sim_hyp {T T' A A0 A' s} :
  typing Σ Δ T A -> typing Σ Δ A (tSort s) -> Sort.is_prop s = false ->
  whred Σ Δ A A0 -> whnf Σ Δ A0 -> (forall na D C, A0 <> tProd na D C) ->
  typing Σ Δ' T' A' -> shyp T T'.
Proof using wfΣ.
  intros hT hA p r hw hn hT'. split; [|now exists A'].
  exists A, s. split; [exact hT|]. split; [exact hA|]. split; [exact p|].
  intros na D C r'.
  exact (hn _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_prod Σ Δ na D C))).
Qed.

End Tools.
