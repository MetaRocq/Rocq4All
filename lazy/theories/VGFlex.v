(** * VGFlex — [vflex_head] (V2's δ-blocked form) into the spec's form

    [ValueOrigin.vflex_head] records a δ-redex at the bottom of the spine
    under application, case, projection and a fixpoint's recursive
    argument, without relevance conditions.  The spec's [flex_head]
    (mirror: [ValueWhnf.vflex7]) asks for a relevant inductive at a case
    and a relevant recursive argument at a fixpoint.  On a typed term the
    two differ only by neutrals: an irrelevant case is [ws_case_irrel]
    whatever its scrutinee, a fixpoint on an irrelevant recursive argument
    is [ws_fix_irrel] whatever that argument.  [vflex_split] is the
    converter: a typed [vflex_head] is [whnf_s] or [vflex7].

    The induction carries the neutral side under every further spine
    ([forall l, whne_s (mkApps w l)]), so that the application case does
    not need to invert [whne_s] at a fixpoint head. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCaseComplete PCUICAlphaCase.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import OriginReady ValueOrigin ValueWhnf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Flex.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma vflex7_mkApps Γ f l : vflex7 Σ Γ f -> vflex7 Σ Γ (mkApps f l).
Proof.
  induction l as [|a l IH] in f |- *; intros H; cbn; [exact H|]. apply IH. unfold mkApp. apply vf_app. exact H.
Qed.

Lemma isFixApp_mkApps h l : isFixApp (mkApps h l) = isFixApp h.
Proof. unfold isFixApp. rewrite head_mkApps. reflexivity. Qed.

(** A neutral whose head is not a fixpoint stays neutral under any spine. *)
Lemma whne_ext Γ h : EngineSpec.whne_s Σ Γ h -> isFixApp h = false ->
  forall l, EngineSpec.whne_s Σ Γ (mkApps h l).
Proof.
  intros Hh Hf l. induction l as [|x l IH] using rev_ind; [exact Hh|].
  rewrite mkApps_app. cbn. unfold mkApp. apply EngineSpec.ws_app; [exact IH|].
  rewrite isFixApp_mkApps. exact Hf.
Qed.

Lemma vflex_split_gen Γ w : vflex_head Σ Γ w -> forall B, typing Σ Γ w B ->
  (forall l, EngineSpec.whne_s Σ Γ (mkApps w l)) + vflex7 Σ Γ w.
Proof.
  induction 1 as [c u decl body Hd Eb|i decl body Ei Eb|na sA sB A B f a Hf IH|ci p c brs Hc IH
    |p u pars s c Hc IH|mfix idx args narg fn a Eu Ea Ha IH]; intros T h.
  - right. exact (vf_const _ _ _ _ _ _ Hd Eb).
  - right. exact (vf_rel _ _ _ _ _ Ei Eb).
  - destruct (IH _ (annotated_app_head h)) as [Hn|Hn].
    + left. intros l.
      exact (Hn ({| aa_name := na; aa_sdom := sA; aa_scod := sB; aa_dom := A; aa_cod := B; aa_arg := a |} :: l)).
    + right. apply vf_app. exact Hn.
  - destruct (inversion_tCase (wfΣ := wfΣ) h) as [md [id [indices [ps [hd _]]]]].
    destruct (ind_relevance id) eqn:Er.
    + destruct (IH _ (typing_case_scrutinee h)) as [Hn|Hn].
      * left. apply whne_ext; [|reflexivity].
        exact (EngineSpec.ws_case _ _ _ _ _ _ _ _ hd Er (Hn [])).
      * right. exact (vf_case _ _ _ _ _ _ _ _ hd Er Hn).
    + left. apply whne_ext; [|reflexivity]. exact (EngineSpec.ws_case_irrel _ _ _ _ _ _ _ _ hd Er).
  - destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    destruct (IH _ hc) as [Hn|Hn].
    + left. apply whne_ext; [|reflexivity]. exact (EngineSpec.ws_proj _ _ _ _ _ _ _ (Hn [])).
    + right. apply vf_proj. exact Hn.
  - rewrite nth_error_map in Ea. destruct (nth_error args narg) as [arg|] eqn:Earg; cbn in Ea; [|discriminate].
    injection Ea as <-.
    assert (Hlt : narg < #|args|) by (apply nth_error_Some; rewrite Earg; discriminate).
    destruct (relevance_of_sort arg.(aa_sdom)) eqn:Er.
    + destruct (IH _ (fst (spine_argument_typing h Earg))) as [Hn|Hn].
      * left. intros l. rewrite <- mkApps_app.
        apply (EngineSpec.ws_fix_stuck _ _ _ _ _ _ _ (aa_arg arg) Eu); [|exact (Hn [])].
        rewrite map_app, nth_error_app1 by (rewrite length_map; exact Hlt).
        rewrite nth_error_map, Earg. reflexivity.
      * right. exact (vf_fix _ _ _ _ _ _ _ _ Eu Earg Er Hn).
    + left. intros l. rewrite <- mkApps_app.
      apply (EngineSpec.ws_fix_irrel _ _ _ _ _ _ _ arg Eu); [|exact Er].
      rewrite nth_error_app1 by exact Hlt. exact Earg.
Qed.

(** The converter: a typed [vflex_head] is [whnf_s] (an irrelevant case
    or an irrelevant recursive argument on the way down) or the spec's
    [flex_head]. *)
Theorem vflex_split Γ w B : typing Σ Γ w B -> vflex_head Σ Γ w ->
  EngineSpec.whnf_s Σ Γ w + vflex7 Σ Γ w.
Proof.
  intros h Hf. destruct (vflex_split_gen Γ w Hf B h) as [Hn|Hn].
  - left. apply EngineSpec.wf_ne. exact (Hn []).
  - right. exact Hn.
Qed.

End Flex.
