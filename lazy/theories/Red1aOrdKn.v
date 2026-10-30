(* Distributed under the terms of the MIT license. *)
(** * Red1aOrdKn.v — the [red1a_kn] order kit (W3-GF5 piece B)

    The order of [Red1aOrdK] with [red1a_kn] (no fixpoint congruences) for [red1a_k]:
    [ostep_kn]/[olt_kn]/[ole_kn], their inclusion into the [k] order (hence [Acc_olt_kn] from
    [SN_k]), the step/subterm introductions, [core_ole_kn], typing along the order, the
    unrenaming of steps ([ostep_kn_unren]/[olt_kn_unren], via [Red1aKnStrengthen]) and the
    passive-frame step lemmas [frames_step_nb]/[frames_step_kn] (twins of
    [ValueTreeCore.frames_step]/[Red1aOrdK.frames_step_k]).  None depends on [lazy_guard_stable].

    TWIN: [frames_step_nb]/[frames_step_kn] and [*_kn_unren] duplicate their [red1a]/[red1a_k]
    versions (W3-GF5-PLAN §2.6). *)
From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICSigmaCalculus PCUICOnOne.
From MetaRocq.PCUIC.Syntax Require Import PCUICRenameDef.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import Red1aOrd Red1aNb Red1aK Red1aOrdK ValueTreeCore Red1aStrengthen Red1aKStrengthen
  Red1aKnStrengthen.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section OrdKn.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Definition ostep_kn (y x : cterm) : Prop :=
  (fst y = fst x /\ ∥ red1a_kn Σ (fst x) (snd x) (snd y) ∥) \/ isub Σ y x.
Definition olt_kn : cterm -> cterm -> Prop := clos_trans cterm ostep_kn.
Definition ole_kn : cterm -> cterm -> Prop := clos_refl_trans cterm ostep_kn.

Lemma ostep_kn_ostep_k y x : ostep_kn y x -> ostep_k Σ y x.
Proof. intros [[e [r]]|h]; [left; split; [exact e|sq; exact (red1a_kn_k Σ _ _ _ r)]|right; exact h]. Qed.

Lemma olt_kn_olt_k y x : olt_kn y x -> olt_k Σ y x.
Proof.
  induction 1 as [y x h|y z x _ IH1 _ IH2]; [apply t_step; exact (ostep_kn_ostep_k _ _ h)|].
  eapply t_trans; eassumption.
Qed.

Lemma ole_kn_ole_k y x : ole_kn y x -> ole_k Σ y x.
Proof.
  induction 1 as [y x h|x|y z x _ IH1 _ IH2]; [apply rt_step; exact (ostep_kn_ostep_k _ _ h)|apply rt_refl|].
  eapply rt_trans; eassumption.
Qed.

Lemma Acc_olt_kn_of_olt_k x : Acc (olt_k Σ) x -> Acc olt_kn x.
Proof. induction 1 as [x _ IH]. constructor. intros y h. exact (IH y (olt_kn_olt_k _ _ h)). Qed.

Theorem Acc_olt_kn (sn : SN_k Σ) Γ t A : typing Σ Γ t A -> Acc olt_kn (Γ, t).
Proof. intros ht. exact (Acc_olt_kn_of_olt_k _ (Acc_sub_red_k Σ sn Γ t A ht)). Qed.

Lemma olt_kn_red Γ t u : ∥ red1a_kn Σ Γ t u ∥ -> olt_kn (Γ, u) (Γ, t).
Proof. intros H. apply t_step. left. split; [reflexivity|exact H]. Qed.

Lemma olt_kn_sub y x : isub Σ y x -> olt_kn y x.
Proof. intros H. apply t_step. right. exact H. Qed.

Lemma olt_kn_ole_kn x y z : olt_kn x y -> ole_kn y z -> olt_kn x z.
Proof.
  intros h1 h2. induction h2 as [y z h|y|y w z _ IH1 _ IH2] in x, h1 |- *;
    [eapply t_trans; [exact h1|apply t_step; exact h]|exact h1|exact (IH2 _ (IH1 _ h1))].
Qed.

(* the pure-subterm half of [ValueTreeCore.ole_plug]/[core_ole], stated in the kn order *)
Lemma ole_kn_plug Γ : forall zs h, ole_kn (Γ, h) (Γ, plug zs h).
Proof.
  induction zs as [|f zs IH]; intros h; [apply rt_refl|]. cbn. eapply rt_trans; [|exact (IH _)].
  apply rt_step. right. destruct f as [a|p u pars s]; cbn; [unfold mkApp; apply is_app_l|apply is_proj_c].
Qed.

Lemma core_ole_kn E Γ t c : core Σ E t = Some c -> ole_kn (Γ, c) (Γ, t).
Proof. intros e. destruct (core_decomp E t c e) as [zs [-> _]]. apply ole_kn_plug. Qed.

End OrdKn.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

Lemma red1a_kn_assum {Γ i d u} : nth_error Γ i = Some d -> d.(decl_body) = None -> red1a_kn Σ Γ (tRel i) u -> False.
Proof. intros e hb r. exact (red1a_k_assum e hb (red1a_kn_k Σ _ _ _ r)). Qed.

Lemma ostep_kn_ctyped y x : ctyped (Σ := Σ) x -> ostep_kn Σ y x -> ctyped (Σ := Σ) y.
Proof.
  intros h [[e [r]]|hs]; [|exact (isub_ctyped wfΣ y x h hs)].
  destruct h as [[T ht]]. destruct x as [Γ t], y as [Δ u]; cbn in *. subst Δ.
  sq. exists T. eapply red1a_kn_typing; eassumption.
Qed.

Lemma olt_kn_ctyped y x : ctyped (Σ := Σ) x -> olt_kn Σ y x -> ctyped (Σ := Σ) y.
Proof.
  intros h H. induction H as [y x H|y z x _ IH1 _ IH2]; [exact (ostep_kn_ctyped _ _ h H)|].
  exact (IH1 (IH2 h)).
Qed.

Lemma ole_kn_ctyped y x : ctyped (Σ := Σ) x -> ole_kn Σ y x -> ctyped (Σ := Σ) y.
Proof.
  intros h H. induction H as [y x H|x|y z x _ IH1 _ IH2]; [exact (ostep_kn_ctyped _ _ h H)|exact h|].
  exact (IH1 (IH2 h)).
Qed.

(** One [ostep_kn] step of a renamed term is the renaming of one, in a renamed context
    extension ([Red1aOrdK.ostep_k_unren]). *)
Lemma ostep_kn_unren {Γ c T Δ f y} : typing Σ Γ c T -> ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  ostep_kn Σ y (Δ, rename f c) ->
  exists Ξ t1, fst y = Δ ,,, rename_context f Ξ /\ snd y = rename (shiftn #|Ξ| f) t1 /\
    ostep_kn Σ (Γ ,,, Ξ, t1) (Γ, c) /\ ctyped (Σ := Σ) (Γ ,,, Ξ, t1).
Proof.
  destruct y as [Δy ty]. intros ht hf hg [[e [r]]|hs]; cbn in *.
  - subst Δy. destruct (red1a_kn_unrename wfΣ hf hg ht r) as [u0 [-> r0]].
    exists [], u0. split; [reflexivity|]. split; [apply rename_shift0|]. split.
    + left. split; [reflexivity|sq; exact r0].
    + sq. exists T. exact (red1a_kn_typing wfΣ hInj _ _ _ _ ht r0).
  - destruct (isub_unren_ctx wfΣ ht hs) as (Ξ & t1 & -> & -> & hs1 & hty).
    exists Ξ, t1. split; [reflexivity|]. split; [reflexivity|]. split; [right; exact hs1|exact hty].
Qed.

Lemma olt_kn_unren {y x} : olt_kn Σ y x -> forall Γ c T Δ f, x = (Δ, rename f c) -> typing Σ Γ c T ->
  ren_b Γ Δ f -> guard_unren (Σ := Σ) Γ Δ f ->
  exists Ξ t1, fst y = Δ ,,, rename_context f Ξ /\ snd y = rename (shiftn #|Ξ| f) t1 /\
    olt_kn Σ (Γ ,,, Ξ, t1) (Γ, c) /\ ctyped (Σ := Σ) (Γ ,,, Ξ, t1).
Proof.
  induction 1 as [y x H|y z x _ IH1 _ IH2]; intros Γ c T Δ f -> ht hf hg.
  - destruct (ostep_kn_unren ht hf hg H) as (Ξ & t1 & e1 & e2 & hs & hty).
    exists Ξ, t1. split; [exact e1|]. split; [exact e2|]. split; [apply t_step; exact hs|exact hty].
  - destruct (IH2 Γ c T Δ f eq_refl ht hf hg) as (Ξ1 & t1 & e1 & e2 & hs1 & [[T1 ht1]]).
    destruct z as [Δz tz]; cbn in e1, e2; subst Δz tz.
    destruct (IH1 (Γ ,,, Ξ1) t1 T1 (Δ ,,, rename_context f Ξ1) (shiftn #|Ξ1| f) eq_refl ht1
      (ren_b_ctx Ξ1 hf) (guard_unren_app Ξ1 hg)) as (Ξ2 & t2 & e3 & e4 & hs2 & hty2).
    exists (Ξ1 ,,, Ξ2), t2. split; [|split; [|split]].
    + rewrite e3, rename_context_app, app_context_assoc. reflexivity.
    + rewrite e4. apply rename_ext. intros i. rewrite shiftn_add, app_context_length. reflexivity.
    + rewrite app_context_assoc. eapply t_trans; eassumption.
    + rewrite app_context_assoc. exact hty2.
Qed.

End Typed.

(** ** Steps under passive frames *)

Section Frames.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma red1a_nb_rel_body Γ i u : red1a_nb Σ Γ (tRel i) u -> exists d b, nth_error Γ i = Some d /\ d.(decl_body) = Some b.
Proof. intros r. exact (red1a_rel_body Γ i u (red1a_of_nb Σ r)). Qed.

Lemma frames_step_nb {Γ E} (hE : eassum E Γ) : forall zs h u T, pfs_ok Σ E zs -> typing Σ Γ (plug zs h) T ->
  red1a_nb Σ Γ (plug zs h) u ->
  (∑ h', red1a_nb Σ Γ h h' × (u = plug zs h')) +
  (∑ na sA sB A B e z zs', (h = tLambda na sA sB A B e) × (zs = PApp z :: zs') × (u = plug zs' (e {0 := z.(aa_arg)}))) +
  (∑ p u0 pars s u' args arg zs', (h = tConstruct p.(proj_ind) 0 u' args) × (zs = PProj p u0 pars s :: zs') ×
     (nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) × (u = plug zs' arg)).
Proof.
  induction zs as [|f zs IH]; intros h u T hz ht r.
  - left. left. exists u. split; [exact r|reflexivity].
  - apply pfs_ok_cons in hz as [hf hz']. cbn in ht, r.
    destruct (IH _ _ _ hz' ht r) as [[[h2 [r2 ->]]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)];
      [|destruct f; discriminate e1|destruct f; discriminate e1].
    destruct (plug_typed wfΣ zs _ _ ht) as [T1 ht1].
    destruct f as [z|p u0 pars s].
    + unfold pf_ok, evar_arg in hf. destruct (aa_arg z) eqn:ei; try discriminate hf. rename n into i. rename hf into Ei.
      cbn in r2. unfold mkApp in r2. rewrite ei in r2.
      remember (tApp (aa_name z) (aa_sdom z) (aa_scod z) (aa_dom z) (aa_cod z) h (tRel i)) as X eqn:EX.
      destruct r2; try discriminate EX.
      * injection EX as -> -> -> -> -> <- ->. left. right.
        exists na', sA', sB', A', B', t, z, zs. split; [reflexivity|]. split; [reflexivity|]. rewrite ei. reflexivity.
      * destruct (mkApps_eq_tApp _ _ _ _ _ _ _ _ _ EX) as [[-> eX]|[args0 [-> eh]]]; [discriminate eX|].
        subst h. match goal with hc : is_constructor _ _ = true |- _ => rename hc into hcon end.
        match goal with hn : nth_error (_ ++ _) narg = Some _ |- _ => rename hn into hnth end.
        destruct (Compare_dec.lt_dec narg #|args0|) as [lt|ge]; [|apply Nat.nlt_ge in ge].
        -- left. left. exists (mkApps fn args0). split.
           ++ eapply rn_fix; [eassumption| | |eassumption].
              ** unfold is_constructor in *. rewrite map_app, nth_error_app_lt in hcon by (rewrite length_map; exact lt). exact hcon.
              ** rewrite nth_error_app_lt in hnth by exact lt. exact hnth.
           ++ rewrite mkApps_app. cbn. unfold mkApp. f_equal. f_equal. destruct z; cbn in *. f_equal. symmetry. exact ei.
        -- exfalso. unfold is_constructor in hcon. rewrite map_app in hcon.
           rewrite nth_error_app_ge in hcon by (rewrite length_map; exact ge).
           rewrite length_map in hcon. destruct (narg - #|args0|) as [|k]; cbn in hcon; [discriminate|].
           destruct k; discriminate.
      * injection EX as -> -> -> -> -> -> ->. left. left. exists f'. split; [exact r2|].
        cbn. unfold mkApp. rewrite ei. destruct z; reflexivity.
      * injection EX as -> -> -> -> -> -> ->. exfalso. destruct (red1a_nb_rel_body _ _ _ r2) as (d & b & e & eb).
        destruct (hE _ Ei) as (d' & e' & eb'). rewrite e in e'. injection e' as <-. congruence.
    + cbn in hf, r2, ht1. remember (tProj p u0 pars s h) as X eqn:EX. destruct r2; try discriminate EX.
      * exfalso. destruct args using rev_ind; cbn in EX; [discriminate EX|]. rewrite mkApps_app in EX. discriminate EX.
      * injection EX as ? ? ? ? ?; subst. exfalso. exact (proj_cofix_absurd wfΣ hInj hf ht1).
      * injection EX as ? ? ? ? ?; subst. right.
        do 8 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|reflexivity].
      * injection EX as ? ? ? ? ?; subst. left. left. exists c'. split; [exact r2|reflexivity].
Qed.

(** [Red1aOrdK.frames_step_k] for [red1a_kn]: the same case analysis without the four fixpoint
    congruences; the [rkn_red1a] case is [frames_step_nb] on the one frame. *)
Lemma frames_step_kn {Γ E} (hE : eassum E Γ) : forall zs h u T, pfs_ok Σ E zs -> typing Σ Γ (plug zs h) T ->
  red1a_kn Σ Γ (plug zs h) u ->
  (∑ h', red1a_kn Σ Γ h h' × (u = plug zs h')) +
  (∑ na sA sB A B e z zs', (h = tLambda na sA sB A B e) × (zs = PApp z :: zs') × (u = plug zs' (e {0 := z.(aa_arg)}))) +
  (∑ p u0 pars s u' args arg zs', (h = tConstruct p.(proj_ind) 0 u' args) × (zs = PProj p u0 pars s :: zs') ×
     (nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) × (u = plug zs' arg)).
Proof.
  induction zs as [|f zs IH]; intros h u T hz ht r.
  - left. left. exists u. split; [exact r|reflexivity].
  - apply pfs_ok_cons in hz as [hf hz']. cbn in ht, r.
    destruct (IH _ _ _ hz' ht r) as [[[h2 [r2 ->]]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)];
      [|destruct f; discriminate e1|destruct f; discriminate e1].
    destruct (plug_typed wfΣ zs _ _ ht) as [T1 ht1].
    remember (plug1 f h) as X eqn:EX. destruct r2.
    + (* a [red1a_nb] step: [frames_step_nb] on the one frame *)
      subst. destruct (frames_step_nb hE [f] h _ T1 (pfs_ok_one E f hf) ht1 r0)
        as [[[h' [r' ->]]|(na & sA & sB & A & B & e & z & zs' & -> & ez & ->)]|(p & u0 & pars & s & u' & args & arg & zs' & -> & ez & ea & ->)].
      * left. left. exists h'. split; [exact (rkn_red1a Σ Γ h h' r')|reflexivity].
      * injection ez as -> <-. left. right. exists na, sA, sB, A, B, e, z, zs. repeat split.
      * injection ez as -> <-. right. exists p, u0, pars, s, u', args, arg, zs. repeat split. exact ea.
    + destruct f; discriminate EX.
    + (* quot_lift / quot_ind at the root: the matched node would be the
         η-variable, not a [Quot.mk] spine *)
      destruct f as [z|]; cbn in EX; [|discriminate EX]. unfold mkApp in EX.
      injection EX as _ _ _ _ _ _ e7. exfalso. unfold pf_ok, evar_arg in hf.
      rewrite <- e7 in hf. match goal with H : aa_arg _ = mkApps _ _ |- _ => rewrite H in hf end.
      discriminate hf.
    + destruct f as [z|]; cbn in EX; [|discriminate EX]. unfold mkApp in EX.
      injection EX as _ _ _ _ _ _ e7. exfalso. unfold pf_ok, evar_arg in hf.
      rewrite <- e7 in hf. match goal with H : aa_arg _ = mkApps _ _ |- _ => rewrite H in hf end.
      discriminate hf.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + (* app_l *) destruct f as [z|]; [|discriminate EX]. cbn in EX. unfold mkApp in EX. injection EX as -> -> -> -> -> -> ->.
      left. left. exists f'. split; [exact r2|]. destruct z; reflexivity.
    + (* app_r: the argument is an η-variable *)
      destruct f as [z|]; [|discriminate EX]. cbn in EX. unfold mkApp in EX. injection EX as -> -> -> -> -> -> ->.
      exfalso. unfold pf_ok, evar_arg in hf. destruct (aa_arg z) eqn:ei; try discriminate hf.
      destruct (hE _ hf) as (d & e & eb). exact (red1a_kn_assum e eb r2).
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + destruct f; discriminate EX.
    + (* proj_c *) destruct f as [|p0 u0 pars0 s0]; [discriminate EX|]. cbn in EX. injection EX as -> -> -> -> ->.
      left. left. exists c'. split; [exact r2|reflexivity].
Qed.


End Frames.
(** [Red1aOrdK]'s imports, for the element order. *)
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICTelescopeWf PCUICOnFreeVars PCUICOnOne PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Syntax Require Import PCUICRenameDef.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TypingCertificates.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFoundationsFuel.
Import TemplateConversionFoundations.TemplateConversionCase.
From MetaRocq.Lazy Require EngineSpec Normalization.
From MetaRocq.Lazy Require Import OriginTyped Red1aRename Red1aStrengthen Red1aOrd Red1aK Red1aKTyping Red1aKStrengthen
  ValueTreeCore.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

(** ** The element order over [olt_kn]

    [Red1aOrdK]'s section [Elements] (the element order [elt] and [Acc_elt]) restated over
    [olt_kn]: the reduction steps are [red1a_kn] steps, so the unrenaming chase uses
    [red1a_kn_unrename]/[olt_kn_unren] and well-foundedness [Acc_olt_kn], and no
    [lazy_guard_stable] is needed.  The names shadow [Red1aOrdK]'s for importers of this file. *)

Lemma core_mono_kn {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {E E'} Γ :
  (forall i, E i = true -> E' i = true) ->
  forall t c', core Σ E' t = Some c' -> exists c, core Σ E t = Some c /\ ole_kn Σ (Γ, c') (Γ, c).
Proof.
  intros hE. induction t; intros c' e; cbn in e |- *;
    try (injection e as <-; eexists; split; [reflexivity|apply rt_refl]).
  - destruct (E' n) eqn:e1; [discriminate|]. injection e as <-.
    destruct (E n) eqn:e2; [rewrite (hE _ e2) in e1; discriminate|]. eexists; split; [reflexivity|apply rt_refl].
  - destruct t4; try (injection e as <-; eexists; split; [reflexivity|apply rt_refl]).
    destruct (E' n) eqn:e1.
    + destruct (E n) eqn:e2.
      * exact (IHt3 _ e).
      * eexists; split; [reflexivity|]. eapply rt_trans; [exact (core_ole_kn Σ E' Γ _ _ e)|].
        apply rt_step. right. apply is_app_l.
    + injection e as <-. destruct (E n) eqn:e2; [rewrite (hE _ e2) in e1; discriminate|].
      eexists; split; [reflexivity|apply rt_refl].
  - destruct (peta Σ p); [exact (IHt _ e)|injection e as <-; eexists; split; [reflexivity|apply rt_refl]].
Qed.

Section ElementsKn.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** The neutral injectivity [red1a_k]'s subject reduction reads (the
    quotient reducts' retyping, [Red1aKQuot]) is a component of
    [hComparison]: no new hypothesis. *)
#[local] Instance elements_heads : LazyHeads Σ := Build_LazyHeads _ _ _ (comparison_neutral_injectivity hComparison).

(** The order-free pieces are [Red1aOrdK]'s. *)
Local Abbreviation typed := (@Red1aOrdK.typed cf gc Σ).
Local Abbreviation image := (@Red1aOrdK.image cf gc Σ).
Local Abbreviation image_typed := (@Red1aOrdK.image_typed cf gc gcc Σ wfΣ).
Local Abbreviation core_ctyped := (@Red1aOrdK.core_ctyped cf gc gcc Σ wfΣ).
Local Abbreviation conv_ctx_extend := (@Red1aOrdK.conv_ctx_extend cf gc gcc Σ wfΣ).


(** [y] is an [olt_k]-descendant of the core of [x]; under [k] binders its
    η-set is [x]'s shifted by [k]. *)
Definition isub_core (y x : ecterm) : Prop :=
  exists c, core Σ (eE x) (et x) = Some c /\ olt_kn Σ (eΓ y, et y) (eΓ x, c) /\
    forall i, eE y i = Eshift (#|eΓ y| - #|eΓ x|) (eE x) i.

Definition ostep_E (y x : ecterm) : Prop :=
  (eΓ y = eΓ x /\ (forall i, eE y i = eE x i) /\ ∥ red1a_kn Σ (eΓ x) (et x) (et y) ∥) \/ isub_core y x.
Definition olt_E : ecterm -> ecterm -> Prop := clos_trans ecterm ostep_E.
Definition ole_E : ecterm -> ecterm -> Prop := clos_refl_trans ecterm ostep_E.

Lemma ostep_E_olt_kn y x : ostep_E y x -> olt_kn Σ (eπ y) (eπ x).
Proof.
  intros [(e & _ & r)|(c & ec & h & _)]; unfold eπ.
  - rewrite e. exact (olt_kn_red Σ _ _ _ r).
  - eapply olt_kn_ole_kn; [exact h|]. exact (core_ole_kn Σ _ _ _ _ ec).
Qed.

Lemma olt_E_olt_kn y x : olt_E y x -> olt_kn Σ (eπ y) (eπ x).
Proof.
  induction 1 as [y x h|y z x _ IH1 _ IH2]; [exact (ostep_E_olt_kn _ _ h)|]. eapply t_trans; eassumption.
Qed.

Lemma Acc_olt_E_from a : Acc (olt_kn Σ) a -> forall x, eπ x = a -> Acc olt_E x.
Proof.
  induction 1 as [a _ IH]. intros x <-. constructor. intros y hy.
  exact (IH (eπ y) (olt_E_olt_kn _ _ hy) y eq_refl).
Qed.

Theorem Acc_olt_E (sn : SN_k Σ) x : typed x -> Acc olt_E x.
Proof.
  intros [[T ht]]. exact (Acc_olt_E_from _ (Acc_olt_kn Σ sn _ _ _ ht) x eq_refl).
Qed.

(** Typing along the order. *)

Lemma ostep_E_typed y x : typed x -> ostep_E y x -> typed y.
Proof.
  intros h [(e & _ & [r])|(c & ec & hlt & _)].
  - destruct h as [[T ht]]. sq. exists T. rewrite e. exact (red1a_kn_typing wfΣ hInj _ _ _ _ ht r).
  - exact (olt_kn_ctyped wfΣ hInj _ _ (core_ctyped (Γ := eΓ x) h ec) hlt).
Qed.

Lemma olt_E_typed y x : typed x -> olt_E y x -> typed y.
Proof. intros h H. induction H as [y x H|y z x _ IH1 _ IH2]; [exact (ostep_E_typed _ _ h H)|exact (IH1 (IH2 h))]. Qed.

Lemma ole_E_typed y x : typed x -> ole_E y x -> typed y.
Proof.
  intros h H. induction H as [y x H|x|y z x _ IH1 _ IH2]; [exact (ostep_E_typed _ _ h H)|exact h|exact (IH1 (IH2 h))].
Qed.

(** ** 5. Images *)





(** A context conversion extends by a common well-formed tail. *)

(** The weakening chase of an [olt_k] chain below a lifted core. *)
Lemma weaken_sub_chase {Γ Γ' Δ E Ey c T z} : assumption_context Δ ->
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ') -> typing Σ (Γ ,,, Γ') c T ->
  (forall i, Eins #|Γ'| #|Δ| E i = true -> Ey i = true) -> typed z ->
  olt_kn Σ (eΓ z, et z) (Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ', lift #|Δ| #|Γ'| c) ->
  (forall i, eE z i = Eshift (#|eΓ z| - #|Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ'|) Ey i) ->
  exists Ξ t1, image z (Γ ,,, (Γ' ,,, Ξ), Eshift #|Ξ| E, t1) /\ olt_kn Σ (Γ ,,, (Γ' ,,, Ξ), t1) (Γ ,,, Γ', c).
Proof.
  intros hΔ wbig hc hE [[Tz hz]] hlt hEz.
  destruct z as [[Γz Ez] sz]. cbn [eΓ eE et fst snd] in *.
  rewrite lift_rename in hlt.
  destruct (olt_kn_unren wfΣ hInj hlt (Γ ,,, Γ') c T _ _ eq_refl hc (ren_b_weaken Γ Γ' Δ)
    (guard_unren_weaken wfΣ hNorm hInj hComparison Γ Γ' Δ wbig)) as (Ξ & t1 & e1 & e2 & hs & _).
  cbn in e1, e2. subst Γz sz.
  assert (ectx : Γ ,,, Δ ,,, lift_context #|Δ| 0 Γ' ,,, rename_context (lift_renaming #|Δ| #|Γ'|) Ξ =
    Γ ,,, Δ ,,, lift_context #|Δ| 0 (Γ' ,,, Ξ)).
  { rewrite rename_context_lift_context, lift_context_app, Nat.add_0_r, app_context_assoc. reflexivity. }
  assert (eterm : rename (shiftn #|Ξ| (lift_renaming #|Δ| #|Γ'|)) t1 = lift #|Δ| #|Γ' ,,, Ξ| t1).
  { rewrite lift_rename, app_context_length. apply rename_ext. intros i. rewrite shiftn_lift_renaming. reflexivity. }
  exists Ξ, t1. split; [|rewrite app_context_assoc; exact hs].
  rewrite ectx in hz, hEz |- *. rewrite eterm in hz |- *.
  eapply img_trans; [|apply img_weaken; [exact hΔ|exact (typing_wf_local hz)]].
  apply img_E. intros i hi. rewrite hEz.
  rewrite app_context_length, Eins_Eshift in hi. apply (Eshift_mono _ _ _ hE) in hi.
  rewrite (Eshift_ext _ #|Ξ|); [exact hi|]. repeat rewrite ?app_context_length, ?lift_context_length. lia.
Qed.

(** ** 6. The chase: a step of an image is the image of a step *)







Lemma chase_step0 y x : image y x -> typed x -> forall z, ostep_E z y -> typed z ->
  exists z0, image z z0 /\ ostep_E z0 x.
Proof.
  intros H. induction H as [Γ Γ' Δ E t hΔ wbig|Γ Γ' E t hc w hb|Γ E E' t hE|Γ E na s dom na' sA sB A B t T w ht
    |Γ E p u pars s n T hp ht|a b c h1 IH1 h2 IH2]; intros hx z hz htz.
  - (* weakening *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. destruct hx as [[T ht]]. cbn in ht. rewrite lift_rename in r.
      destruct (red1a_kn_unrename wfΣ (ren_b_weaken Γ Γ' Δ) (guard_unren_weaken wfΣ hNorm hInj hComparison Γ Γ' Δ wbig)
        ht r) as [u0 [-> r0]].
      exists (Γ ,,, Γ', E, u0). split.
      * rewrite <- lift_rename. eapply img_trans; [|exact (img_weaken Γ Γ' Δ E u0 hΔ wbig)].
        apply img_E. exact (Eext_sub e2).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
    + rewrite lift_rename, (core_rename (E := E) (Eins_lift #|Γ'| #|Δ| E)) in ec.
      destruct (core Σ E t) as [c|] eqn:ecore; cbn in ec; [|discriminate]. injection ec as <-.
      rewrite <- lift_rename in hlt.
      destruct (core_ctyped (Γ := Γ ,,, Γ') hx ecore) as [[Tc hcty]].
      destruct (weaken_sub_chase (Ey := Eins #|Γ'| #|Δ| E) (z := (Γz, Ez, sz)) hΔ wbig hcty (fun i h => h) htz hlt hEz)
        as (Ξ & t1 & himg & hlt1).
      exists (Γ ,,, (Γ' ,,, Ξ), Eshift #|Ξ| E, t1). split; [exact himg|].
      right. exists c. cbn. split; [exact ecore|]. split; [exact hlt1|].
      intros i. apply Eshift_ext. rewrite !app_context_length. lia.
  - (* retype *)
    pose proof (All2_fold_length hc) as hl.
    pose proof (ren_b_retype (eq_sym hl) hb) as hf.
    pose proof (guard_unren_retype wfΣ Γ Γ' hc w) as hg.
    destruct hx as [[T ht]]. cbn in ht.
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. rewrite <- (rename_id_fun t) in r.
      destruct (red1a_kn_unrename wfΣ hf hg ht r) as [u0 [-> r0]]. rewrite rename_id_fun.
      exists (Γ, E, u0). split.
      * eapply img_trans; [|exact (img_retype Γ Γ' E u0 hc w hb)]. apply img_E. exact (Eext_sub e2).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
    + destruct (core_ctyped (Γ := Γ) (sq (T; ht)) ec) as [[Tc hcty]].
      rewrite <- (rename_id_fun c') in hlt.
      destruct (olt_kn_unren wfΣ hInj hlt Γ c' Tc Γ' (fun i => i) eq_refl hcty hf hg) as (Ξ & t1 & e1 & e2 & hs & [[T1 ht1]]).
      cbn in e1, e2. rewrite rename_context_id_fun in e1. rewrite rename_shiftn_id in e2. subst Γz sz.
      destruct (conv_ctx_extend (Ξ := Ξ) hc w (typing_wf_local ht1)) as [w' hc'].
      exists (Γ ,,, Ξ, Eshift #|Ξ| E, t1). split.
      * eapply img_trans; [|exact (img_retype _ _ _ t1 hc' w' (bodies_app hb))].
        apply img_E. intros i hi. rewrite hEz. rewrite (Eshift_ext _ #|Ξ|); [exact hi|]. rewrite !app_context_length. lia.
      * right. exists c'. cbn. split; [exact ec|]. split; [exact hs|].
        intros i. apply Eshift_ext. rewrite !app_context_length. lia.
  - (* E grows *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & r)|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz. exists (Γ, E, sz). split.
      * apply img_E. intros i hi. rewrite e2. exact (hE i hi).
      * left. cbn. split; [reflexivity|]. split; [reflexivity|exact r].
    + destruct (core_mono_kn Γ hE t c' ec) as (c & ecore & hole).
      exists (Γz, Eshift (#|Γz| - #|Γ|) E, sz). split.
      * apply img_E. intros i hi. rewrite hEz. exact (Eshift_mono _ _ _ hE i hi).
      * right. exists c. cbn. split; [exact ecore|]. split; [exact (olt_kn_ole_kn Σ _ _ _ hlt hole)|].
        reflexivity.
  - (* the η-image *)
    destruct hx as [[T0 ht0]]. cbn in ht0.
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz.
      assert (hE0 : eassum (fun i => Nat.eqb i 0) (Γ ,, vass na s dom)).
      { intros [|i] h; [|discriminate]. eexists; split; reflexivity. }
      destruct (frames_step_kn wfΣ hInj hE0 [PApp (mk_app_annot na' sA sB A B (tRel 0))] (lift0 1 t) sz T
        eq_refl ht r)
        as [[[h' [r' esz]]|(fna & fsA & fsB & A0' & B0' & e' & z' & zs' & eh & ezs & esz)]|(? & ? & ? & ? & ? & ? & ? & ? & _ & ezs & _)];
        [| |discriminate ezs].
      * (* a step of the lifted side: the weakening unrename *)
        rewrite lift_rename in r'.
        destruct (red1a_kn_unrename wfΣ (ren_b_weaken Γ [] [vass na s dom])
          (guard_unren_weaken wfΣ hNorm hInj hComparison Γ [] [vass na s dom] w) ht0 r') as [t' [-> r0]].
        rewrite <- lift_rename in esz. subst sz. destruct htz as [[Tz htz]]. cbn in htz.
        exists (Γ, E, t'). split.
        -- eapply img_trans; [|exact (img_eta Γ E na s dom na' sA sB A B t' Tz w htz)].
           apply img_E. exact (Eext_sub e2).
        -- left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r0.
      * (* the β consuming the η-variable: the retype image of the λ's body *)
        destruct t as [| | | | |na0 sA0 sB0 A0 B0 e0| | | | | | | | | | ]; cbn in eh; try discriminate eh.
        injection eh as <- <- <- <- <- <-. injection ezs as <- <-. cbn in esz. rewrite subst_rel0_lift_id in esz. subst sz.
        destruct (eta_beta_retype wfΣ hNorm hInj hComparison ht ht0) as [cc wl].
        exists (Γ ,, vass na0 sA0 A0, Eshift 1 E, e0). split.
        -- eapply img_trans; [|exact (img_retype _ _ _ e0 cc w bodies_snoc)].
           apply img_E. intros i hi. rewrite e2. exact (Eshift1_eta E i hi).
        -- right. eexists. cbn. split; [reflexivity|]. split; [exact (olt_kn_sub Σ _ _ (is_lam_r Σ Γ na0 sA0 sB0 A0 B0 e0))|].
           intros i. apply Eshift_ext. cbn. lia.
    + rewrite core_eta in ec. destruct (core Σ E t) as [c|] eqn:ecore; cbn in ec; [|discriminate]. injection ec as <-.
      destruct (core_ctyped (Γ := Γ) (sq (T0; ht0)) ecore) as [[Tc hcty]].
      assert (hΔ : assumption_context [vass na s dom]) by (repeat constructor).
      destruct (weaken_sub_chase (Γ' := []) (Δ := [vass na s dom]) (E := E) (Ey := Eη E) (z := (Γz, Ez, sz))
        hΔ w hcty (Eins01_eta E) htz hlt hEz) as (Ξ & t1 & himg & hlt1).
      exists (Γ ,,, ([] ,,, Ξ), Eshift #|Ξ| E, t1). split; [exact himg|].
      right. exists c. cbn. split; [exact ecore|]. split; [exact hlt1|].
      intros i. apply Eshift_ext. rewrite !app_context_length. cbn. lia.
  - (* the projection image *)
    destruct z as [[Γz Ez] sz]. destruct hz as [(e1 & e2 & [r])|(c' & ec & hlt & hEz)]; cbn [eΓ eE et fst snd] in *.
    + subst Γz.
      assert (hE0 : eassum (fun _ => false) Γ) by (intros i h; discriminate).
      assert (hz0 : pfs_ok Σ (fun _ => false) [PProj p u pars s]) by (unfold pfs_ok; cbn; now rewrite hp).
      destruct (frames_step_kn wfΣ hInj hE0 [PProj p u pars s] n sz T hz0 ht r)
        as [[[h' [r' esz]]|(? & ? & ? & ? & ? & ? & ? & ? & _ & ezs & _)]|(p' & u0 & pars' & s' & u' & args & arg & zs' & en & ezs & ea & esz)];
        [|discriminate ezs|].
      * subst sz. destruct htz as [[Tz htz]]. cbn in htz.
        exists (Γ, E, h'). split.
        -- eapply img_trans; [|exact (img_proj Γ E p u pars s h' Tz hp htz)]. apply img_E. exact (Eext_sub e2).
        -- left. cbn. split; [reflexivity|]. split; [reflexivity|]. sq. exact r'.
      * injection ezs as -> -> -> -> <-. cbn in esz. subst sz n.
        exists (Γ, E, arg). split.
        -- apply img_E. exact (Eext_sub e2).
        -- right. eexists. cbn. split; [reflexivity|].
           split; [exact (olt_kn_sub Σ _ _ (is_construct_arg Σ Γ _ _ _ args _ arg ea))|].
           intros i. rewrite Nat.sub_diag. symmetry. apply Eshift_0.
    + cbn in ec. rewrite hp in ec.
      exists (Γz, Ez, sz). split; [apply image_refl|].
      right. exists c'. cbn. split; [exact ec|]. split; [exact hlt|exact hEz].
  - (* composition *)
    pose proof (image_typed _ _ hx h2) as hb.
    destruct (IH1 hb z hz htz) as (z1 & hi1 & hs1).
    destruct (IH2 hx z1 hs1 (ostep_E_typed _ _ hb hs1)) as (z0 & hi0 & hs0).
    exists z0. split; [exact (img_trans _ _ _ hi1 hi0)|exact hs0].
Qed.

Lemma chase_step {x y z} : typed x -> image y x -> typed y -> ostep_E z y -> typed z ->
  exists z0, image z z0 /\ olt_E z0 x /\ typed z0.
Proof.
  intros hx hi _ hz htz. destruct (chase_step0 _ _ hi hx z hz htz) as (z0 & h0 & hs).
  exists z0. split; [exact h0|]. split; [apply t_step; exact hs|exact (ostep_E_typed _ _ hx hs)].
Qed.

Lemma chase_olt {x y z} : typed x -> image y x -> olt_E z y -> exists z0, image z z0 /\ olt_E z0 x /\ typed z0.
Proof.
  intros hx hi H. pose proof (image_typed _ _ hx hi) as hy.
  induction H as [z y H|z w y _ IH1 _ IH2] in x, hx, hi, hy |- *.
  - exact (chase_step hx hi hy H (ostep_E_typed _ _ hy H)).
  - destruct (IH2 x hx hi hy) as (w0 & hw & hw0 & hwt).
    destruct (IH1 w0 hwt hw (image_typed _ _ hwt hw)) as (z0 & hz & hz0 & hzt).
    exists z0. split; [exact hz|]. split; [eapply t_trans; eassumption|exact hzt].
Qed.

(** ** 7. The element order of the measure *)

(** Weak step: an image, or [olt_E]-below an image; strict step:
    [olt_E]-below an image.  Both carry the typing of the lower element. *)
Definition W (y x : ecterm) : Prop := typed y /\ exists z, image z x /\ (y = z \/ olt_E y z).
Definition Sx (y x : ecterm) : Prop := typed y /\ exists z, image z x /\ olt_E y z.

Definition ele : ecterm -> ecterm -> Prop := clos_refl_trans ecterm W.
Definition elt (y x : ecterm) : Prop := exists a b, ele y a /\ Sx a b /\ ele b x.

Lemma ele_refl x : ele x x.
Proof. apply rt_refl. Qed.

Lemma ele_trans x y z : ele x y -> ele y z -> ele x z.
Proof. intros; eapply rt_trans; eassumption. Qed.

Lemma elt_ele x y : elt x y -> ele x y.
Proof.
  intros (a & b & h1 & [ht [z [hz hs]]] & h2). eapply ele_trans; [exact h1|]. eapply ele_trans; [|exact h2].
  apply rt_step. split; [exact ht|]. exists z. split; [exact hz|right; exact hs].
Qed.

Lemma elt_ele_elt x y z : elt x y -> ele y z -> elt x z.
Proof. intros (a & b & h1 & hs & h2) h3. exists a, b. split; [exact h1|]. split; [exact hs|]. eapply ele_trans; eassumption. Qed.

Lemma ele_elt_elt x y z : ele x y -> elt y z -> elt x z.
Proof. intros h1 (a & b & h2 & hs & h3). exists a, b. split; [eapply ele_trans; eassumption|]. split; [exact hs|exact h3]. Qed.

Lemma elt_trans x y z : elt x y -> elt y z -> elt x z.
Proof. intros h1 h2. exact (elt_ele_elt _ _ _ h1 (elt_ele _ _ h2)). Qed.

(** Introduction forms. *)
Lemma ele_image y x : image y x -> typed y -> ele y x.
Proof. intros h ht. apply rt_step. split; [exact ht|]. exists y. split; [exact h|left; reflexivity]. Qed.

Lemma elt_olt_image y z x : olt_E y z -> image z x -> typed y -> elt y x.
Proof.
  intros h hi ht. exists y, x. split; [apply ele_refl|]. split; [|apply ele_refl].
  split; [exact ht|]. exists z. split; [exact hi|exact h].
Qed.

Lemma elt_olt_E y x : olt_E y x -> typed y -> elt y x.
Proof. intros h ht. exact (elt_olt_image y x x h (image_refl x) ht). Qed.

Lemma ole_E_cases y x : ole_E y x -> y = x \/ olt_E y x.
Proof.
  induction 1 as [y x h|x|y w x _ IH1 _ IH2]; [right; apply t_step; exact h|left; reflexivity|].
  destruct IH1 as [->|h1], IH2 as [->|h2]; [left; reflexivity|right; exact h2|right; exact h1|].
  right; eapply t_trans; eassumption.
Qed.

Lemma ele_ole_E y x : ole_E y x -> typed y -> ele y x.
Proof.
  intros h ht. destruct (ole_E_cases y x h) as [->|h']; [apply ele_refl|]. exact (elt_ele _ _ (elt_olt_E y x h' ht)).
Qed.

Lemma elt_red Γ E t u : typed (Γ, E, u) -> ∥ red1a_kn Σ Γ t u ∥ -> elt (Γ, E, u) (Γ, E, t).
Proof.
  intros ht r. apply elt_olt_E; [|exact ht]. apply t_step. left. cbn. split; [reflexivity|]. split; [reflexivity|exact r].
Qed.

Lemma elt_sub_core y x : isub_core y x -> typed y -> elt y x.
Proof. intros h ht. apply elt_olt_E; [|exact ht]. apply t_step. right. exact h. Qed.

(** ** 8. Well-foundedness *)

Lemma chase_ele {x0 x y} : typed x0 -> image x x0 -> ele y x ->
  exists y0, image y y0 /\ ole_E y0 x0 /\ typed y0.
Proof.
  intros h0 hi H. apply clos_rt_rt1n in H. induction H as [|y z x hW _ IH].
  - exists x0. split; [exact hi|]. split; [apply rt_refl|exact h0].
  - destruct (IH hi) as (z0 & hz & hzs & hzt). destruct hW as [_ [w [hw [->|hlt]]]].
    + exists z0. split; [exact (img_trans _ _ _ hw hz)|]. split; [exact hzs|exact hzt].
    + destruct (chase_olt hzt (img_trans _ _ _ hw hz) hlt) as (y0 & hy & hys & hyt).
      exists y0. split; [exact hy|]. split; [eapply rt_trans; [apply clos_t_clos_rt; exact hys|exact hzs]|exact hyt].
Qed.

Lemma olt_E_ole_E x y z : olt_E x y -> ole_E y z -> olt_E x z.
Proof.
  intros h1 h2. induction h2 as [y z h|y|y w z _ IH1 _ IH2] in x, h1 |- *.
  - eapply t_trans; [exact h1|apply t_step; exact h].
  - exact h1.
  - exact (IH2 _ (IH1 _ h1)).
Qed.

Lemma ole_E_olt_E x y z : ole_E x y -> olt_E y z -> olt_E x z.
Proof.
  intros h1 h2. induction h1 as [x y h|y|x w y _ IH1 _ IH2] in z, h2 |- *.
  - eapply t_trans; [apply t_step; exact h|exact h2].
  - exact h2.
  - exact (IH1 _ (IH2 _ h2)).
Qed.

Lemma chase_elt {x0 x y} : typed x0 -> image x x0 -> elt y x ->
  exists y0, image y y0 /\ olt_E y0 x0 /\ typed y0.
Proof.
  intros h0 hi (a & b & h1 & [_ [z [hz hs]]] & h2).
  destruct (chase_ele h0 hi h2) as (b0 & hb & hbs & hbt).
  destruct (chase_olt hbt (img_trans _ _ _ hz hb) hs) as (a0 & ha & has & hat).
  destruct (chase_ele hat ha h1) as (y0 & hy & hys & hyt).
  exists y0. split; [exact hy|]. split; [|exact hyt].
  eapply ole_E_olt_E; [exact hys|]. eapply olt_E_ole_E; [exact has|exact hbs].
Qed.

Lemma Acc_elt_image x0 : Acc olt_E x0 -> typed x0 -> forall x, image x x0 -> Acc elt x.
Proof.
  induction 1 as [x0 _ IH]. intros h0 x hi. constructor. intros y hy.
  destruct (chase_elt h0 hi hy) as (y0 & hyi & hys & hyt). exact (IH y0 hys hyt y hyi).
Qed.

(** [elt] is well founded below every typed element, from [SN_k]. *)
Theorem Acc_elt (sn : SN_k Σ) x : typed x -> Acc elt x.
Proof. intros h. exact (Acc_elt_image x (Acc_olt_E sn x h) h x (image_refl x)). Qed.

Corollary Acc_elt_ele (sn : SN_k Σ) x y : typed x -> ele y x -> Acc elt y.
Proof.
  intros h hy. destruct (chase_ele h (image_refl x) hy) as (y0 & hyi & _ & hyt).
  exact (Acc_elt_image y0 (Acc_olt_E sn y0 hyt) hyt y hyi).
Qed.

End ElementsKn.
