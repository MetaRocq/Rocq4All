(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodOps.v — WP-U7f3i′ (LAZY_URP_NOFUEL §2.9 (2)–(4)): the op side of
    [ValueTreeDomain]'s interface, for the lazy instance.
    Gate [lazy/gates/WP-U7f3ip.md].

    §1 Transfer: the results of a tree fragment are its fuel run at large
       fuel ([tres_fuel]); a view is the fuelled view at a refuelled program
       ([view_fuel]); the view's named heads do not depend on the load fuel.
    §2 The call-free facts: [H_tele_ok], [H_dconst_ok], [H_dproj_ok]. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec VGInstance VGReduct.
From MetaRocq.Lazy Require PartialLazyFuel ValueTreeOps ValueTreeVerdict ValueTreeDomain ValueTreeGood VGView VGDecl VGInject.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 1. Transfer *)

Local Abbreviation G := (graph ebody).
Local Abbreviation ftop := (PartialLazyFuel.f_top ebody ebot).
Local Abbreviation fdepth := (PartialLazyFuel.f_depth ebody ebot).

(** The results of a fragment are its fuel run, at every large fuel. *)
Lemma tres_fuel {C} (t : tree C) w : ValueTreeDomain.tres t w ->
  exists K, forall L N m, K <= L -> K <= N -> K <= m -> PartialLazyFuel.interp (ftop L N) (fdepth (ftop L N) m) t = w.
Proof.
  induction 1 as [x|x k v w Hg _ [K2 IH2]|md x k v w Hg _ [K2 IH2]|x e v w Hg Hr _].
  - exists 0. intros. reflexivity.
  - destruct (PartialLazyFuel.graph_fuel_good ebody ebot (ebody x) v Hg) as [K1 IH1].
    exists (Nat.max (S K1) K2). intros L N m hL hN hm. destruct m as [|m]; [lia|].
    destruct (IH1 L N m ltac:(lia) ltac:(lia) ltac:(lia)) as [_ E1].
    cbn [PartialLazyFuel.interp]. rewrite PartialLazyFuel.f_depth_S, E1. apply IH2; lia.
  - destruct (PartialLazyFuel.graph_fuel_good ebody ebot (ebody x) v Hg) as [K1 IH1].
    exists (Nat.max (S (S K1)) K2). intros L N m hL hN hm. cbn [PartialLazyFuel.interp].
    assert (E : PartialLazyFuel.lsel md (ftop L N) (fdepth (ftop L N) m) x = v).
    { destruct md; cbn [PartialLazyFuel.lsel].
      - destruct m as [|m]; [lia|]. rewrite PartialLazyFuel.f_depth_S.
        exact (proj2 (IH1 L N m ltac:(lia) ltac:(lia) ltac:(lia))).
      - destruct L as [|L]; [lia|]. destruct N as [|N]; [lia|]. cbn [PartialLazyFuel.f_top].
        rewrite PartialLazyFuel.f_depth_S. exact (proj2 (IH1 L (S N) N ltac:(lia) ltac:(lia) ltac:(lia))). }
    rewrite E. apply IH2; lia.
  - destruct (PartialLazyFuel.graph_fuel_good ebody ebot (ebody x) v Hg) as [K1 IH1].
    exists (S K1). intros L N m hL hN hm. destruct m as [|m]; [lia|].
    destruct (IH1 L N m ltac:(lia) ltac:(lia) ltac:(lia)) as [_ E1].
    cbn [PartialLazyFuel.interp]. rewrite PartialLazyFuel.f_depth_S, E1.
    exact (ValueTreeDomain.tres_ret_inv _ _ Hr).
Qed.

Section View.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.

(** A view of the fuel-free tree is the fuelled view of a refuelled program. *)
Lemma view_fuel w hK : ValueTreeDomain.tres (pview_t (strip_lazy Q) w) hK ->
  exists Q', strip_lazy Q' = strip_lazy Q /\
    LazyEngine.reduce_front (vp_fuel Q') (vp_decls Q') (vp_ctx Q') (vp_goal Q') = Some (vp_P Q') /\
    VGView.vview Q' w = hK.
Proof.
  intros Ht. destruct (tres_fuel _ _ Ht) as [K HK]. destruct (Hrf K) as (Q' & hle & E & R).
  exists Q'. split; [exact E|]. split; [exact R|].
  rewrite <- (HK (vp_fuel Q') (vp_fuel Q') (vp_fuel Q') hle hle hle), <- E. symmetry.
  exact (ValueTreeOps.interp_pview Q' _ _ (fun F mr G c env => ValueTreeOps.top_eval (vp_fuel Q') F mr G c env) w).
Qed.

Lemma vhandle_strip Q' : vp_P Q' = vp_P Q -> forall v, VGDecl.vhandle Q' v = VGDecl.vhandle Q v.
Proof. revert Q'. destruct Q as [P0 ? ? ? ? ? ? ? ? ? ? ?]. intros [P0' ? ? ? ? ? ? ? ? ? ? ?] E v. cbn in E. subst P0'. reflexivity. Qed.

Lemma hhead_strip Q' : vp_P Q' = vp_P Q -> forall h, VGDecl.hhead Q' h = VGDecl.hhead Q h.
Proof. revert Q'. destruct Q as [P0 ? ? ? ? ? ? ? ? ? ? ?]. intros [P0' ? ? ? ? ? ? ? ? ? ? ?] E h. cbn in E. subst P0'. reflexivity. Qed.

(** A named head of the view does not depend on the load fuel. *)
Lemma vview_head_strip Q' w h : vp_P Q' = vp_P Q -> fst (VGView.vview Q' w) = h -> head_name h <> None ->
  fst (VGView.vview Q w) = h.
Proof.
  intros E Eh Hn. pose proof (VGDecl.vhandle_spine Q' w []) as H1. pose proof (VGDecl.vhandle_spine Q w []) as H2.
  unfold VGView.vview in Eh |- *. rewrite (vhandle_strip Q' E) in H1.
  destruct (VGDecl.vhandle Q w) as [hd|].
  - rewrite H2. rewrite (hhead_strip Q' E) in H1. congruence.
  - exfalso. rewrite Eh in H1. exact (Hn H1).
Qed.

Lemma view_head w hK : ValueTreeDomain.tres (pview_t (strip_lazy Q) w) hK -> head_name (fst hK) <> None ->
  VGView.vview Q w = (fst hK, snd (VGView.vview Q w)).
Proof.
  intros Ht Hn. destruct (view_fuel w hK Ht) as (Q' & E & _ & Ev).
  rewrite <- (vview_head_strip Q' w (fst hK) (f_equal pp_P E) (f_equal fst Ev) Hn). apply surjective_pairing.
Qed.

End View.

(** ** 2. The call-free facts: telescopes and declaration injections *)

Section Tele.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Local Abbreviation P := (strip_lazy Q).

Lemma wit_decls Γ v r : rwit (Σ := Σ) (declarations := declarations) Q Γ v r -> vp_decls Q = declarations.
Proof. intros ((Ed & _) & _). exact Ed. Qed.

Theorem H_tele_ok : ValueTreeDomain.H_tele_spec Q (rwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ w r hK Hw Ht. pose proof (rwit_ctx Hw) as Hc. rewrite (wit_decls Γ w r Hw).
  split.
  - intros i u Eh. pose proof (view_head Q Hrf w hK Ht ltac:(rewrite Eh; discriminate)) as Ev. rewrite Eh in Ev.
    change (ot_tele otree P (DInd w)) with (ptele P (DInd w)). rewrite ValueTreeOps.ptele_eq.
    split; [exact (VGDecl.vtele_ind Q Γ w i u _ Hc Ev)|].
    intros tel j decl Et Ej d env. exact (VGDecl.vdinject_tele Q (DInd w) tel j decl d env Et Ej).
  - intros i k u Eh. pose proof (view_head Q Hrf w hK Ht ltac:(rewrite Eh; discriminate)) as Ev. rewrite Eh in Ev.
    change (ot_tele otree P (DCtor w)) with (ptele P (DCtor w)). rewrite ValueTreeOps.ptele_eq.
    split; [exact (VGDecl.vtele_ctor Q Γ w i k u _ Hc Ev)|].
    intros tel j decl Et Ej d env. exact (VGDecl.vdinject_tele Q (DCtor w) tel j decl d env Et Ej).
Qed.

Theorem H_dconst_ok : ValueTreeDomain.H_dconst_spec Q (rwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ w r hK Hw Ht c u Eh k cb Ed. pose proof (rwit_ctx Hw) as Hc. rewrite (wit_decls Γ w r Hw).
  pose proof (view_head Q Hrf w hK Ht ltac:(rewrite Eh; discriminate)) as Ev. rewrite Eh in Ev.
  change (ot_decl_of otree P w) with (pdecl_of P w) in Ed. rewrite ValueTreeOps.pdecl_of_eq in Ed.
  destruct (VGDecl.vdecl_of_eq Q Γ w _ _ c Hc Ev eq_refl) as [r0 Er]. rewrite Er in Ed.
  destruct (TemplateConversion.template_lookup declarations c) as [D|] eqn:El; [|discriminate].
  injection Ed as _ ED. subst D. split; [reflexivity|].
  intros d env. exact (VGDecl.vdinject_const Q Γ w c u _ cb d env Hc Ev El).
Qed.

Theorem H_dproj_ok : ValueTreeDomain.H_dproj_spec Q (rwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ w r hK Hw Ht i u Eh md id Ed. pose proof (rwit_ctx Hw) as Hc. rewrite (wit_decls Γ w r Hw).
  pose proof (view_head Q Hrf w hK Ht ltac:(rewrite Eh; discriminate)) as Ev. rewrite Eh in Ev.
  unfold vdecl_ind_g in Ed. change (ot_decl_of otree P w) with (pdecl_of P w) in Ed. rewrite ValueTreeOps.pdecl_of_eq in Ed.
  destruct (VGDecl.vdecl_of_eq Q Γ w _ _ (inductive_mind i) Hc Ev eq_refl) as [r0 Er]. rewrite Er in Ed.
  assert (Ei : TemplateConversion.template_inductive declarations i = Some (md, id)).
  { unfold TemplateConversion.template_inductive.
    destruct (TemplateConversion.template_lookup declarations (inductive_mind i)) as [[cb|md']|]; cbn in Ed |- *; try discriminate.
    destruct (nth_error (Ast.Env.ind_bodies md') (inductive_ind i)) as [id'|] eqn:En; cbn in Ed; [|discriminate].
    injection Ed as E1 E2. subst md' id'. reflexivity. }
  split; [exact Ei|]. intros p pd Ep d env. exact (VGDecl.vdinject_proj Q Γ w i u _ md id p pd d env Hc Ev Ei Ep).
Qed.

(** The [gwit] readings (LAZY_URP_NOFUEL §2.9 (3)): the witness is read as [rwit] only. *)
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).

Theorem H_tele_ok_g : ValueTreeDomain.H_tele_spec Q gw.
Proof. exact (ValueTreeDomain.H_tele_sub Q gw _ (ValueTreeGood.gwit_rwit Q) H_tele_ok). Qed.

Theorem H_dconst_ok_g : ValueTreeDomain.H_dconst_spec Q gw.
Proof. exact (ValueTreeDomain.H_dconst_sub Q gw _ (ValueTreeGood.gwit_rwit Q) H_dconst_ok). Qed.

Theorem H_dproj_ok_g : ValueTreeDomain.H_dproj_spec Q gw.
Proof. exact (ValueTreeDomain.H_dproj_sub Q gw _ (ValueTreeGood.gwit_rwit Q) H_dproj_ok). Qed.

End Tele.
