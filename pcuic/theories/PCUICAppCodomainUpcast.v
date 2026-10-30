(* Distributed under the terms of the MIT license. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICLiftSubst PCUICWeakeningTyp
  PCUICConversionBoundary PCUICClosedTyp PCUICSigmaCalculus PCUICWfUniverses.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Under cumulative exact typing an application node may record a codomain
    strictly larger than the one its head is typed at.  Such a node is
    convertible to the node recording the head's own codomain: eta expand the
    head, raise the expansion's product along the codomain comparison, and
    beta reduce under the larger annotation, which [cumul_beta] allows since
    the lambda's codomain is only compared at [Cumul] with the application's. *)

Lemma lift11_subst_rel0 X : (lift 1 1 X){0 := tRel 0} = X.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 X (le_n 0)). apply lift0_id.
Qed.

Section Upcast.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The upcast: [tApp] at the larger codomain [B] and at the head's codomain
    [B'] are convertible, at the larger instantiated codomain. *)
Lemma app_codomain_upcast {Γ na sA sB sB' A B B' g a} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- B' : tSort sB' ->
  compare_sort Σ Cumul sB' sB ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Cumul B' B (tSort sB) ->
  Σ ;;; Γ |- g : tProd na sA sB' A B' ->
  Σ ;;; Γ |- a : A ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B g a) (tApp na sA sB' A B' g a) (B {0 := a}).
Proof using wfΣ gcc.
  intros hj hB hB' cs cB hg ha.
  pose proof (hw1 := typing_wf_local hB').
  pose proof (hw := typing_wf_local hg).
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na sA A])
    (Γ'' := [vass na sA A]) hw1 hB') as tB'L. cbn in tB'L.
  pose proof (All_local_env_tip (typing_wf_local tB'L)).2 as hjL.
  pose proof (weakening Σ Γ [vass na sA A] g _ wfΣ hw1 hg) as hgL. cbn in hgL.
  pose proof (type_Rel Σ _ 0 (vass na sA A) hw1 eq_refl) as hRel. cbn in hRel.
  set (body := tApp na sA sB' (lift0 1 A) (lift 1 1 B') (lift0 1 g) (tRel 0)).
  assert (hbody : Σ ;;; Γ ,, vass na sA A |- body : B').
  { pose proof (type_App Σ _ _ na _ _ sA sB' _ hjL tB'L hgL hRel) as h.
    rw lift11_subst_rel0 in h. exact h. }
  set (lam := tLambda na sA sB' A B' body).
  assert (hlam : Σ ;;; Γ |- lam : tProd na sA sB' A B')
    by (eapply type_Lambda; eassumption).
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na sA A])
    (Γ'' := [vass na sA A]) hw1 hbody) as hbodyL. cbn in hbodyL.
  (* the eta premise: the expanded side beta reduces back *)
  assert (cEta : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv body
      (tApp na sA sB' (lift0 1 A) (lift 1 1 B') (lift0 1 lam) (tRel 0)) B').
  { apply cumul_Sym.
    assert (h : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
      (tApp na sA sB' (lift0 1 A) (lift 1 1 B')
        (tLambda na sA sB' (lift0 1 A) (lift 1 1 B') (lift 1 1 body)) (tRel 0))
      ((lift 1 1 body) {0 := tRel 0}) ((lift 1 1 B') {0 := tRel 0})).
    { eapply cumul_beta; [exact hjL|exact tB'L|exact tB'L|apply compare_sort_refl
        |exact (cumul_Refl typing Σ _ Cumul _ _ tB'L)|exact hbodyL|exact hRel]. }
    rw !lift11_subst_rel0 in h. exact h. }
  pose proof (cumul_η_fun typing Σ Γ Conv na g lam A B' sA sB'
    hj hB' hg hlam cEta) as etaC.
  pose proof (type_Prod Σ Γ na A B sA sB hj hB) as hPi.
  assert (cPi : cumulSpec0 typing Σ Γ Cumul (tProd na sA sB' A B') (tProd na sA sB A B)
                 (tSort (Sort.sort_of_product sA sB))).
  { eapply cumul_Prod; [reflexivity|apply compare_sort_refl| |exact cs| |exact hj
      |exact hB'|exact (cumul_Refl typing Σ _ Conv _ _ (unlift_TypUniv hj))|exact cB].
    - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    - exact (typing_wf_sort wfΣ hB). }
  pose proof (cumul_Cumul typing Σ Γ Conv g lam _ _ _ etaC hPi cPi) as etaC'.
  assert (appC : cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B g a) (tApp na sA sB A B lam a)
                   (B {0 := a})).
  { eapply cumul_App; [reflexivity|apply compare_sort_refl| |apply compare_sort_refl|
      |exact hj|exact (cumul_Refl typing Σ _ Conv _ _ (unlift_TypUniv hj))
      |exact (cumul_Refl typing Σ _ Conv _ _ hB)|exact etaC'
      |exact (cumul_Refl typing Σ _ Conv _ _ ha)].
    - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    - exact (typing_wf_sort wfΣ hB). }
  pose proof (cumul_beta typing Σ Γ Conv na A body a B B' sA sB sB'
    hj hB hB' cs cB hbody ha) as betaC.
  assert (ebody : body {0 := a} = tApp na sA sB' A B' g a).
  { subst body. cbn [subst1 subst].
    unfold subst1. rw !simpl_subst_k //. f_equal. simpl. apply lift0_id. }
  rw ebody in betaC.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact appC|exact betaC].
Qed.
End Upcast.
