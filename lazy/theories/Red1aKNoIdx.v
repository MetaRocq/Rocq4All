(* Distributed under the terms of the MIT license. *)
(** * Red1aKNoIdx.v — the index-free singleton guard from typing (ARCH-K)

    lazy/gates/ARCH-PLAN.md §4 (ARCH-K), LAZY_URP_NOFUEL §2.18.  Rocq's
    kernel steps an inversion case on an index-free singleton WITHOUT any
    conversion ([cClosure.case_inversion]: [if Array.is_empty indices then
    Some v]).  The spec's guard [Red1aK.rk_guard] is a conversion of the
    motive at the stored scrutinee against the branch's type; when the
    inductive has no indices and the constructor no arguments, the two are
    the motive applied (one annotated application node, the same annotation)
    to the scrutinee and to the constructor applied to the parameters, two
    inhabitants of the same SProp inductive: [cumul_PI] relates the
    arguments, [app_argument_comparison_sound] the applications.  So the
    guard follows from the case node's typing alone ([rk_guard_noidx]), as
    the kernel's short-circuit says. *)
From Stdlib Require Import List.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICAnnotatedSpine
  PCUICAlphaAdmissible PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICCaseInstantiation PCUICIrrelevantIota
  PCUICGlobalEnv PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalSyntax PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import Red1aK.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NoIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma app_spine_tel_no_args Δt s T σ : app_spine_tel Δt s T σ [] = [].
Proof.
  induction Δt as [|d Δt IH] in σ |- *; cbn; [reflexivity|].
  destruct (decl_body d); [apply IH|reflexivity].
Qed.

(** The guard of an index-free, field-less singleton case, from the case's
    typing. *)
Theorem rk_guard_noidx Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) T :
  d.(ic_cdecl).(cstr_args) = [] -> d.(ic_idecl).(ind_indices) = [] ->
  typing Σ Γ (tCase ci p c brs) T -> rk_guard Σ d.
Proof.
  intros ea ei ht. split; [exact ea|].
  rewrite (ic_context_nil Σ d ea).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (ComputationalSoundness.annotated_ind_is_irrelevant wfΣ (ic_declared d) (ic_relevance d) hI) as hirl.
  pose proof hs as hs'. destruct hs' as [_ _ _ _ _ _ _ _ _ _ _ eps].
  (* no indices: the predicate context is the scrutinee's binder alone *)
  destruct (case_predicate_spine_subst_split (typing_wf_local hc) hd hs hc)
    as [na [sd [ty [Δ [s [he [hcs [hci [hsl [ha hty]]]]]]]]]].
  rewrite ei in ha. cbn in ha. depelim ha.
  depelim hcs.
  rewrite subst_empty in hty. subst ty.
  rewrite H in hc. rewrite H in hsort. rewrite H in hI. rewrite H in hirl. rewrite app_nil_r in hc. rewrite app_nil_r in hI. rewrite app_nil_r in hirl. subst ps.
  assert (hcd : declared_constructor Σ (ci.(ci_ind), 0) d.(ic_mdecl) d.(ic_idecl) d.(ic_cdecl))
    by (split; [exact hd|rewrite (ic_one_constructor d); reflexivity]).
  pose proof (declared_constructor_indices_length (Σ := Σ) (wfΣ := wfΣ) hcd) as li.
  rewrite ei in li. cbn in li.
  destruct (cstr_indices (ic_cdecl d)) eqn:eci; [|discriminate li].
  (* the branch type's sorting (the right side of the guard) *)
  pose proof hb as [_ hall].
  assert (hcd0 : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)) by (rewrite (ic_one_constructor d); reflexivity).
  assert (hbr0 : nth_error brs 0 = Some d.(ic_branch)) by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  destruct (All2i_nth_error hall hcd0 hbr0) as [_ [_ [_ tyr]]].
  change (typing Σ (Γ ,,, (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1)
    (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).2 (tSort (psort p))) in tyr.
  rewrite (ic_fields_nil Σ d ea) in tyr. change (Γ ,,, []) with Γ in tyr.
  unfold case_branch_result, case_branch_type, case_branch_type_gen in tyr. cbv zeta in tyr.
  rewrite ea, eci in tyr. cbn [length map app] in tyr.
  rewrite lift0_id, lift0_context in tyr.
  change (case_predicate_context_gen ci (ic_mdecl d) (ic_idecl d) (pparams p) (puinst p) (forget_types (pcontext p)))
    with (case_predicate_context ci (ic_mdecl d) (ic_idecl d) p) in tyr.
  unfold case_predicate_term in tyr. rewrite he in tyr. cbn in tyr.
  unfold ic_left, case_comparison_left. rewrite (ic_fields_nil Σ d ea). cbn [length]. rewrite lift0_id.
  unfold ic_right, case_branch_result, case_branch_type, case_branch_type_gen. cbv zeta.
  rewrite ea, eci, H. cbn [length map app].
  rewrite lift0_id, lift0_context.
  change (case_predicate_context_gen ci (ic_mdecl d) (ic_idecl d) (pparams p) (puinst p) (forget_types (pcontext p)))
    with (case_predicate_context ci (ic_mdecl d) (ic_idecl d) p).
  unfold case_result_type, case_type, case_predicate_term in *.
  rewrite he in *. cbn. cbn in hsort.
  assert (eA : map (subst0 []) (pparams p ++ pindices p) = pparams p).
  { rewrite H, app_nil_r. rewrite <- (map_id (pparams p)) at 2. apply map_ext. intros x. apply subst_empty. }
  rewrite eA in hsort, tyr |- *.
  rewrite H in hsort, tyr |- *. rewrite ?app_nil_r in hsort, tyr |- *.
  unfold mkApp in hsort, tyr |- *. cbn [PCUICToTemplate.P.aa_arg aa_arg] in hsort, tyr |- *.
  apply (ComputationalSoundness.app_argument_comparison_sound wfΣ hsort).
  apply cumul_PI; [exact hc| |exact hirl].
  pose proof (annotated_app_argument tyr) as hk. cbn in hk |- *. rewrite app_nil_r. exact hk.
Qed.

End NoIdx.
