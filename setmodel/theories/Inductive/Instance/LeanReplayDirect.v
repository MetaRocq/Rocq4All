(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import ModelLeanGuard ReplaySelection.

Module LeanReplayDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedGuardDirect.NestedGuardDirectCore Z C.
Module Select := ReplaySelectionF Z C D.
Module R := Select.M.
Import D L.

Theorem replay_at {cf : checker_flags} find :
  guard_solutions_at (R.replay_guard find).
Proof.
  intros Σ φ hm _ _ hu.
  exact (@R.replay_solutions cf structural_guard_checker _ _ _ Σ φ
    (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=structural_guard_checker)
      (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ _ hu) eq_refl find).
Qed.

Theorem selected_at {cf : checker_flags} stage :
  guard_solutions_at (R.replay_guard (Select.selected stage)).
Proof. exact (replay_at _). Qed.

(** Definitions checked with replay may use all the inductive blocks
    of a structurally checked base. The hints are unrestricted. *)
Section Extension.
Context {cf : checker_flags} (find : R.hints)
  (Σ : global_env_ext) (top bottom : global_declarations).
Let base := mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge).
Local Existing Instance structural_guard_checker.
Context (empty : Σ.1.(retroknowledge) = Retroknowledge.empty)
  (split_env : Σ.1.(declarations) = top ++ bottom)
  (base_wf : @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker base)
  (free : axiom_free base)
  (accepted : direct_okb base = true)
  (defs : Forall is_definition top)
  (typed : @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf (R.replay_guard find) Σ).

Theorem replay_model : env_model Σ.1.
Proof.
  unfold base in *. destruct Σ as [[univs decls retro] φ].
  cbn in *. subst decls. destruct base_wf as [[hu] hbot]. destruct typed as [[_ htop] _].
  have hn := accepted. rw direct_okb_spec in hn.
  refine (@env_model_wf_nestedc_guard (R.replay_guard find) cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ _ _ _
    (fun _ _ => False) univs retro top bottom empty _ hu hbot hn
    (axiom_free_axioms_ok _ _ free) defs htop (fun _ _ _ h => h) (replay_at find)).
  intros ????? _ [].
Qed.

Theorem replay_typing Γ t T :
  @typing cf (R.replay_guard find) Σ Γ t T ->
  PtyX Σ (genv_of Σ.1.(declarations)) Γ t T.
Proof.
  have hm := replay_model. destruct Σ as [Σ1 φ].
  exact ((@R.replay_sound_in cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ _ Σ1 φ
    (mk_global_env Σ1.(universes) bottom Σ1.(retroknowledge)) hm base_wf eq_refl find).2 Γ t T).
Qed.

Theorem replay_consistency na s t :
  Sort.is_propositional s = true ->
  @typing cf (R.replay_guard find) Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hs ht. destruct (replay_typing _ _ _ ht) as [[_ [hsem]] _].
  destruct typed as [_ [[_ [_ [v hv]]]]].
  have h := hsem v (fun _ => ∅) hv ttS. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as impossible. cbn in impossible.
  destruct (ZFinempty _ impossible).
Qed.

Theorem replay_empty_inductive ind u args t md id :
  declared_inductive Σ.1 ind md id -> id.(ind_ctors) = [] ->
  @typing cf (R.replay_guard find) Σ [] t (tInd ind u args) -> False.
Proof.
  intros hd hc ht. have hm := replay_model.
  destruct (replay_typing _ _ _ ht) as [[_ [hsem]] _].
  destruct typed as [_ [[_ [_ [v hv]]]]].
  enough (hF : FalseS) by destruct hF.
  have h := hsem v (fun _ => ∅) hv ttS. cbn in h.
  destruct (em_noctors _ hm ind md id u v _ _ hd hc h) as [hF]. exact hF.
Qed.
End Extension.
End LeanReplayDirect.
