(* Distributed under the terms of the MIT license. *)
(** * Determinism of normalization up to universes

    Two terms that are equal up to equivalent universes have normal forms
    that are equal as normal forms. The proof follows the determinism of
    normalization ([normal_derivation_det]), with the two derivations about
    related terms rather than identical ones. This is what relates two
    instances of a declared term at universe instances with equal normal
    forms, which the closure lemma needs for the types of constants and the
    types of projections. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInduction
  PCUICEquality PCUICUnivSubst PCUICUnivSubstitutionConv PCUICCases PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal PCUICNormalReduction
  PCUICNormalDet.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UnivEq.
Context {cf : checker_flags} (φ : UnivConstraintSet.t).

(** Equality up to equivalent universes, with universe instances compared
    pointwise (no variance: the global environment is empty). *)
Definition ueq (t u : term) : Type :=
  eq_term_upto_univ empty_global_env (compare_universe φ) (compare_sort φ) Conv t u.

(** Pointwise equivalent instances give equivalent instances of a
    universe. *)
Lemma val_subst_instance_eq {u u' v} l :
  cmp_universe_instance (eq_universe φ) u u' -> satisfies v φ ->
  val v (subst_instance_universe u l) = val v (subst_instance_universe u' l).
Proof.
  intros hu hv.
  rw (subst_instance_universe_val u l v (subst_instance_valuation u' v)); [reflexivity| |].
  2: now rw subst_instance_universe_val'.
  intro n. cbn. revert n. induction hu as [|a a' u u' ha hu IH]; intros [|n]; cbn; try reflexivity.
  - exact (ha v hv).
  - exact (IH n).
Qed.

Lemma eq_universe_subst_instance {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' ->
  eq_universe φ (subst_instance_universe u l) (subst_instance_universe u' l).
Proof. intros hu v hv. exact (val_subst_instance_eq l hu hv). Qed.

Lemma cmp_instance_subst_instance {u u'} i :
  cmp_universe_instance (eq_universe φ) u u' ->
  cmp_universe_instance (compare_universe φ Conv) (subst_instance u i) (subst_instance u' i).
Proof.
  intro hu. unfold cmp_universe_instance, subst_instance. cbn. unfold subst_instance_instance.
  induction i as [|a i IH]; cbn; constructor; [|exact IH].
  exact (eq_universe_subst_instance a hu).
Qed.

Lemma compare_sort_subst_instance {u u'} s :
  cmp_universe_instance (eq_universe φ) u u' ->
  compare_sort φ Conv (subst_instance_sort u s) (subst_instance_sort u' s).
Proof.
  intro hu. destruct s; cbn; try exact I. exact (eq_universe_subst_instance t hu).
Qed.

(** Two instances of a term at pointwise equivalent universe instances. *)
Lemma ueq_subst_instance {u u'} t :
  cmp_universe_instance (eq_universe φ) u u' -> ueq (subst_instance u t) (subst_instance u' t).
Proof.
  intro hu. unfold ueq. generalize 0 as napp.
  induction t using term_forall_list_ind; intro napp; cbn; try solve [constructor].
  - constructor. induction X; cbn; constructor; auto.
  - constructor. exact (compare_sort_subst_instance s hu).
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto.
  - constructor. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - destruct X as (Xpars & Xidx & _ & Xr). constructor.
    + cbn. repeat split.
      * clear -Xpars. cbn. revert Xpars. generalize (pparams p). intros l0 X. induction X; cbn; constructor; auto.
      * clear -Xidx. cbn. revert Xidx. generalize (pindices p). intros l0 X. induction X; cbn; constructor; auto.
      * exact (cmp_instance_subst_instance _ hu).
      * cbn. reflexivity.
      * exact (Xr 0).
    + exact (IHt 0).
    + clear -X0. unfold eq_branches. induction X0 as [|b l [_ hb] _ IH]; cbn; constructor; auto.
      split; [reflexivity|exact (hb 0)].
  - constructor. auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - destruct p as [? [] ]; cbn in X |- *; constructor; try constructor; cbn in *; auto.
    all: destruct X as (Xt & Xd & Xv).
    + exact (eq_universe_subst_instance _ hu).
    + exact (Xd 0).
    + exact (Xt 0).
    + clear -Xv. induction Xv; cbn; constructor; auto.
Qed.

(** ** Basic properties *)

Lemma ueq_refl t : ueq t t.
Proof. unfold ueq. reflexivity. Qed.

Lemma ueq_sym {t u} : ueq t u -> ueq u t.
Proof. unfold ueq. intro h. now symmetry. Qed.

Lemma ueq_trans {t u v} : ueq t u -> ueq u v -> ueq t v.
Proof. unfold ueq. intros h h'. now transitivity u. Qed.

Lemma ueq_lift n k {t t'} : ueq t t' -> ueq (lift n k t) (lift n k t').
Proof. intro h. exact (eq_term_upto_univ_lift _ _ _ _ n 0 k _ _ h). Qed.

Lemma ueq_subst {s s'} k {t t'} : All2 ueq s s' -> ueq t t' -> ueq (subst s k t) (subst s' k t').
Proof.
  intros hs h. eapply eq_term_upto_univ_substs; [intros ? ? x; exact x|intros ? ? x; exact x|exact h|exact hs].
Qed.

Lemma ueq_subst1 {a a' t t'} : ueq a a' -> ueq t t' -> ueq (t {0 := a}) (t' {0 := a'}).
Proof. intros ha h. unfold subst1. apply ueq_subst; [constructor; [exact ha|constructor]|exact h]. Qed.

Lemma All2_ueq_refl l : All2 ueq l l.
Proof. induction l; constructor; [apply ueq_refl|assumption]. Qed.

(** ** Contexts, position by position *)

Definition uopt (o o' : option term) : Type :=
  match o, o' with
  | None, None => unit
  | Some b, Some b' => ueq b b'
  | _, _ => False
  end.

Definition udecl (d d' : context_decl) : Type :=
  eq_binder_annot d.(decl_name) d'.(decl_name) × uopt d.(decl_body) d'.(decl_body) ×
  ueq d.(decl_type) d'.(decl_type).

Definition uctx : context -> context -> Type := All2 udecl.

Lemma udecl_refl d : udecl d d.
Proof.
  split; [reflexivity|split; [|apply ueq_refl]]. destruct (decl_body d); [apply ueq_refl|exact tt].
Qed.

Lemma uctx_refl Γ : uctx Γ Γ.
Proof. induction Γ; constructor; [apply udecl_refl|assumption]. Qed.

Lemma udecl_map {f g d d'} : (forall t t', ueq t t' -> ueq (f t) (g t')) ->
  udecl d d' -> udecl (map_decl f d) (map_decl g d').
Proof.
  intros hf (hn & hb & ht). split; [exact hn|split; [|exact (hf _ _ ht)]].
  destruct d as [na [b|] T], d' as [na' [b'|] T']; cbn in *; try contradiction; auto.
Qed.

Lemma uctx_fold_context_k {f g Γ Γ'} :
  (forall k t t', ueq t t' -> ueq (f k t) (g k t')) -> uctx Γ Γ' ->
  uctx (fold_context_k f Γ) (fold_context_k g Γ').
Proof.
  intros hf h. induction h as [|d d' Γ Γ' hd h IH]; [constructor|].
  rw !fold_context_k_snoc0. rw -(All2_length h). constructor; [|exact IH].
  exact (udecl_map (hf _) hd).
Qed.

Lemma uctx_subst_context {s s'} k {Γ Γ'} : All2 ueq s s' -> uctx Γ Γ' ->
  uctx (subst_context s k Γ) (subst_context s' k Γ').
Proof. intros hs. apply uctx_fold_context_k. intros k' t t'. exact (ueq_subst _ hs). Qed.

Lemma uctx_lift_context n k {Γ Γ'} : uctx Γ Γ' -> uctx (lift_context n k Γ) (lift_context n k Γ').
Proof. apply uctx_fold_context_k. intros k' t t'. exact (ueq_lift _ _). Qed.

Lemma uctx_app {Γ Γ' Δ Δ'} : uctx Γ Γ' -> uctx Δ Δ' -> uctx (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. intros h h'. unfold uctx, app_context. apply All2_app; assumption. Qed.

Lemma uctx_subst_instance {u u'} Γ :
  cmp_universe_instance (eq_universe φ) u u' -> uctx (subst_instance u Γ) (subst_instance u' Γ).
Proof.
  intro hu. induction Γ as [|[na [b|] T] Γ IH]; [constructor| |]; constructor; try exact IH.
  all: split; [reflexivity|split; cbn; try exact tt]; now apply ueq_subst_instance.
Qed.

Lemma uctx_length {Γ Γ'} : uctx Γ Γ' -> #|Γ| = #|Γ'|.
Proof. exact (All2_length). Qed.

Lemma uctx_assumptions {Γ Γ'} : uctx Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  induction 1 as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) _ IH]; cbn in *; try contradiction; congruence.
Qed.

Lemma uctx_reln {Γ Γ'} acc n : uctx Γ Γ' -> reln acc n Γ = reln acc n Γ'.
Proof.
  intro h. revert acc n.
  induction h as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) _ IH]; intros acc n;
    cbn in *; try contradiction; auto.
Qed.

Lemma uctx_to_extended_list_k {Γ Γ'} k : uctx Γ Γ' -> to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof. exact (uctx_reln [] k). Qed.

Lemma ueq_extended_subst {Γ Γ'} n : uctx Γ Γ' -> All2 ueq (extended_subst Γ n) (extended_subst Γ' n).
Proof.
  intro h. revert n.
  induction h as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) h IH]; intro n;
    cbn in *; try contradiction; constructor; auto.
  - rw (uctx_assumptions h) (All2_length (IH n)). apply ueq_subst; [exact (IH n)|].
    now apply ueq_lift.
  - apply ueq_refl.
Qed.

Lemma ueq_expand_lets_k {Γ Γ'} k {t t'} : uctx Γ Γ' -> ueq t t' ->
  ueq (expand_lets_k Γ k t) (expand_lets_k Γ' k t').
Proof.
  intros h ht. unfold expand_lets_k. rw (uctx_assumptions h) (uctx_length h).
  apply ueq_subst; [exact (ueq_extended_subst 0 h)|now apply ueq_lift].
Qed.

Lemma uctx_expand_lets_k_ctx {Γ Γ'} k {Δ Δ'} : uctx Γ Γ' -> uctx Δ Δ' ->
  uctx (expand_lets_k_ctx Γ k Δ) (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros h hd. unfold expand_lets_k_ctx. rw (uctx_assumptions h) (uctx_length h).
  apply uctx_subst_context; [exact (ueq_extended_subst 0 h)|now apply uctx_lift_context].
Qed.

Lemma ueq_inds m {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' -> All2 ueq (inds m u l) (inds m u' l).
Proof.
  intro hu. unfold inds. induction #|l|; constructor; auto.
  constructor. cbn. exact hu.
Qed.

(** Contexts that differ only by the names of their binders. *)
Lemma uctx_set_binder_names {nas nas' Γ Γ'} :
  All2 eq_binder_annot nas nas' -> uctx Γ Γ' ->
  uctx (map2 set_binder_name nas Γ) (map2 set_binder_name nas' Γ').
Proof.
  intro hn. revert Γ Γ'. induction hn as [|na na' nas nas' e hn IH]; intros Γ Γ' h; [constructor|].
  destruct h as [|d d' Γ Γ' (_ & hb & ht) h]; [constructor|]. cbn. constructor; [|exact (IH _ _ h)].
  exact (e, (hb, ht)).
Qed.

Lemma forget_types_names {Γ Γ'} : eq_context_upto_names Γ Γ' ->
  All2 eq_binder_annot (forget_types Γ) (forget_types Γ').
Proof. induction 1 as [|d d' Γ Γ' [] _ IH]; constructor; assumption. Qed.

(** Contexts that differ only by names, at pointwise equivalent universe
    instances. *)
Lemma uctx_names_subst_instance {u u' Γ Γ'} :
  cmp_universe_instance (eq_universe φ) u u' -> eq_context_upto_names Γ Γ' ->
  uctx (subst_instance u Γ) (subst_instance u' Γ').
Proof.
  intro hu. induction 1 as [|d d' Γ Γ' [na na' T e|na na' b T e] _ IH]; constructor; try exact IH.
  all: split; [exact e|split; cbn; try exact tt]; now apply ueq_subst_instance.
Qed.

Lemma uctx_inst_case_context {pars pars' u u' Γ Γ'} :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> eq_context_upto_names Γ Γ' ->
  uctx (inst_case_context pars u Γ) (inst_case_context pars' u' Γ').
Proof.
  intros hp hu hn. unfold inst_case_context. apply uctx_subst_context.
  - now apply All2_rev.
  - exact (uctx_names_subst_instance hu hn).
Qed.

(** ** Applications, binders and the functions of matches *)

Lemma ueq_napp {t t'} n : ueq t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv n t t'.
Proof.
  intro h. eapply (eq_term_upto_univ_leq _ _ _ Conv 0 n); [intros ? ? x; exact x|intros ? ? x; exact x|lia|exact h].
Qed.

(** Without a global environment, the number of arguments a term is applied
    to does not matter: no inductive has a variance. *)
Lemma ueq_napp_any {t t'} n m :
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv n t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv m t t'.
Proof.
  induction t in t', n, m |- * using term_forall_list_ind; intro h; depelim h; constructor; eauto.
Qed.

Lemma ueq_mkApps {f f' l l'} : ueq f f' -> All2 ueq l l' -> ueq (mkApps f l) (mkApps f' l').
Proof. intros hf hl. apply eq_term_upto_univ_mkApps; [exact (ueq_napp _ hf)|exact hl]. Qed.

Lemma ueq_mkLambda_or_LetIn {d d' t t'} : udecl d d' -> ueq t t' ->
  ueq (mkLambda_or_LetIn d t) (mkLambda_or_LetIn d' t').
Proof.
  intros (hn & hb & hT) h. destruct d as [na [b|] T], d' as [na' [b'|] T']; cbn in *; try contradiction.
  - constructor; assumption.
  - constructor; assumption.
Qed.

Lemma ueq_it_mkLambda_or_LetIn {Γ Γ' t t'} : uctx Γ Γ' -> ueq t t' ->
  ueq (it_mkLambda_or_LetIn Γ t) (it_mkLambda_or_LetIn Γ' t').
Proof.
  intro h. revert t t'. induction h as [|d d' Γ Γ' hd h IH]; intros t t' ht; [exact ht|].
  cbn. apply IH. exact (ueq_mkLambda_or_LetIn hd ht).
Qed.

Definition upred (p p' : predicate term) : Type := eq_predicate ueq (eq_universe φ) p p'.

Lemma All2_eq_context_upto_names_refl Γ : eq_context_upto_names Γ Γ.
Proof. induction Γ as [|[na [b|] T] Γ IH]; constructor; auto; constructor; reflexivity. Qed.

Lemma uctx_case_predicate_context ind mdecl idecl {p p'} : upred p p' ->
  uctx (case_predicate_context ind mdecl idecl p) (case_predicate_context ind mdecl idecl p').
Proof.
  intros (hpars & _ & hu & hctx & _). unfold case_predicate_context, case_predicate_context_gen.
  apply uctx_set_binder_names; [exact (forget_types_names hctx)|].
  unfold pre_case_predicate_context_gen.
  exact (uctx_inst_case_context hpars hu (All2_eq_context_upto_names_refl _)).
Qed.

Lemma uctx_case_branch_context_gen ind mdecl {pars pars' u u' nas nas'} cdecl :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> All2 eq_binder_annot nas nas' ->
  uctx (case_branch_context_gen ind mdecl pars u nas cdecl) (case_branch_context_gen ind mdecl pars' u' nas' cdecl).
Proof.
  intros hp hu hn. unfold case_branch_context_gen. apply uctx_set_binder_names; [exact hn|].
  unfold pre_case_branch_context_gen.
  exact (uctx_inst_case_context hp hu (All2_eq_context_upto_names_refl _)).
Qed.

Lemma ueq_case_branch_type_gen ind mdecl idecl {pars pars' u u' nas nas' ptm ptm'} i cdecl :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> All2 eq_binder_annot nas nas' ->
  ueq ptm ptm' ->
  uctx (case_branch_type_gen ind mdecl idecl pars u nas ptm i cdecl).1
       (case_branch_type_gen ind mdecl idecl pars' u' nas' ptm' i cdecl).1 ×
  ueq (case_branch_type_gen ind mdecl idecl pars u nas ptm i cdecl).2
      (case_branch_type_gen ind mdecl idecl pars' u' nas' ptm' i cdecl).2.
Proof.
  intros hp hu hn ht. cbn. split; [exact (uctx_case_branch_context_gen ind mdecl cdecl hp hu hn)|].
  apply ueq_mkApps; [now apply ueq_lift|]. apply All2_app.
  - apply All2_map. clear -hp hu. induction (cstr_indices cdecl) as [|x l IH]; constructor; [|exact IH].
    apply ueq_subst; [now apply All2_rev|].
    apply ueq_expand_lets_k; [exact (uctx_subst_instance _ hu)|].
    apply ueq_subst; [exact (ueq_inds _ _ hu)|]. now apply ueq_subst_instance.
  - constructor; [|constructor]. apply ueq_mkApps.
    + constructor. cbn. exact hu.
    + apply All2_app; [|apply All2_ueq_refl]. apply All2_map. clear -hp.
      induction hp; constructor; [now apply ueq_lift|assumption].
Qed.

Definition ubranch (br br' : branch term) : Type := eq_branch ueq br br'.

Lemma ueq_iota_red npar {p p' args args' br br'} :
  upred p p' -> All2 ueq args args' -> ubranch br br' ->
  ueq (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  intros (hpars & _ & hu & _) ha (hctx & hb). unfold iota_red.
  apply ueq_subst; [apply All2_rev; now apply All2_skipn|].
  apply ueq_expand_lets_k; [|exact hb].
  exact (uctx_inst_case_context hpars hu hctx).
Qed.

Definition umfix (mfix mfix' : mfixpoint term) : Type := eq_mfixpoint ueq mfix mfix'.

Lemma ueq_fix_subst {mfix mfix'} : umfix mfix mfix' -> All2 ueq (fix_subst mfix) (fix_subst mfix').
Proof.
  intro h. unfold fix_subst. rw -(All2_length h).
  induction #|mfix|; constructor; [constructor; exact h|assumption].
Qed.

Lemma ueq_cofix_subst {mfix mfix'} : umfix mfix mfix' -> All2 ueq (cofix_subst mfix) (cofix_subst mfix').
Proof.
  intro h. unfold cofix_subst. rw -(All2_length h).
  induction #|mfix|; constructor; [constructor; exact h|assumption].
Qed.

Lemma umfix_nth {mfix mfix' idx d} : umfix mfix mfix' -> nth_error mfix idx = Some d ->
  ∑ d', (nth_error mfix' idx = Some d') × ueq d.(dtype) d'.(dtype) × ueq d.(dbody) d'.(dbody) ×
    (d.(rarg) = d'.(rarg)) × eq_binder_annot d.(dname) d'.(dname).
Proof.
  intros h e. destruct (All2_nth_error_Some _ _ h e) as (d' & e' & hd). exists d'. split; [exact e'|exact hd].
Qed.

Lemma ueq_unfold_fix {mfix mfix' idx narg fn} : umfix mfix mfix' ->
  unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × ueq fn fn'.
Proof.
  intros h e. unfold unfold_fix in *. destruct (nth_error mfix idx) as [d|] eqn:ed; [|discriminate e].
  noconf e. destruct (umfix_nth h ed) as (d' & -> & _ & hb & er & _).
  exists (subst0 (fix_subst mfix') (dbody d')). rw -er. split; [reflexivity|].
  exact (ueq_subst 0 (ueq_fix_subst h) hb).
Qed.

Lemma ueq_unfold_cofix {mfix mfix' idx narg fn} : umfix mfix mfix' ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × ueq fn fn'.
Proof.
  intros h e. unfold unfold_cofix in *. destruct (nth_error mfix idx) as [d|] eqn:ed; [|discriminate e].
  noconf e. destruct (umfix_nth h ed) as (d' & -> & _ & hb & er & _).
  exists (subst0 (cofix_subst mfix') (dbody d')). rw -er. split; [reflexivity|].
  exact (ueq_subst 0 (ueq_cofix_subst h) hb).
Qed.

Lemma ueq_make_projections ci {c c' pars pars' idx idx' u u' pctx pctx'} bctx {ctx ctx' args args'} :
  ueq c c' -> All2 ueq pars pars' -> All2 ueq idx idx' -> cmp_universe_instance (eq_universe φ) u u' ->
  eq_context_upto_names pctx pctx' -> #|ctx| = #|ctx'| -> uctx args args' ->
  All2 ueq (make_projections ci c pars idx u pctx bctx ctx args)
    (make_projections ci c' pars' idx' u' pctx' bctx ctx' args').
Proof.
  intros hc hp hi hu hn el h.
  induction h as [|[na [b|] T] [na' [b'|] T'] args args' (_ & hb & hT) h IH]; cbn in *;
    try contradiction; [constructor|exact IH|].
  constructor; [|exact IH]. constructor; [|exact hc|].
  - repeat split; cbn; try assumption.
    rw (All2_length hn). apply ueq_lift. apply ueq_subst; [exact IH|].
    exact (ueq_expand_lets_k 0 h hT).
  - constructor; [|constructor]. split; cbn; [apply All2_eq_context_upto_names_refl|].
    rw el (All2_length h). apply ueq_refl.
Qed.

End UnivEq.

(** * The irrelevant-case data of universe-equivalent matches *)

Section IrrelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

Lemma ueq_case_predicate_term ci mdecl idecl {p p'} : upred φ p p' ->
  ueq φ (case_predicate_term ci mdecl idecl p) (case_predicate_term ci mdecl idecl p').
Proof.
  intro hp. unfold case_predicate_term.
  apply ueq_it_mkLambda_or_LetIn; [exact (uctx_case_predicate_context φ _ _ _ hp)|].
  exact hp.2.2.2.2.
Qed.

Lemma ueq_case_branch_result ci mdecl idecl {p p' br br'} cdecl :
  upred φ p p' -> ubranch φ br br' ->
  uctx φ (case_branch_result ci mdecl idecl p br cdecl).1 (case_branch_result ci mdecl idecl p' br' cdecl).1 ×
  ueq φ (case_branch_result ci mdecl idecl p br cdecl).2 (case_branch_result ci mdecl idecl p' br' cdecl).2.
Proof.
  intros hp hb. unfold case_branch_result, case_branch_type.
  apply ueq_case_branch_type_gen.
  - exact hp.1.
  - exact hp.2.2.1.
  - exact (forget_types_names hb.1).
  - exact (ueq_case_predicate_term ci mdecl idecl hp).
Qed.

Lemma ueq_irrelevant_case {Γ Γ' ci p p' c c' brs brs'}
    (d : irrelevant_case_data Σ Γ ci p c brs) (d' : irrelevant_case_data Σ Γ' ci p' c' brs') :
  upred φ p p' -> ueq φ c c' -> eq_branches (ueq φ) brs brs' ->
  (ic_mdecl d = ic_mdecl d') × (ic_idecl d = ic_idecl d') × (ic_cdecl d = ic_cdecl d') ×
  uctx φ (case_branch_result ci (ic_mdecl d) (ic_idecl d) p (ic_branch d) (ic_cdecl d)).1
    (case_branch_result ci (ic_mdecl d') (ic_idecl d') p' (ic_branch d') (ic_cdecl d')).1 ×
  ueq φ (ic_left d) (ic_left d') × ueq φ (ic_right d) (ic_right d') × ueq φ (ic_reduct d) (ic_reduct d').
Proof.
  intros hp hc hbrs.
  pose proof (ic_declared d) as hd. pose proof (ic_declared d') as hd'.
  unshelve eapply declared_inductive_to_gen in hd, hd'; tea.
  destruct (declared_inductive_inj hd hd') as [em0 ei0].
  pose proof (eq_sym em0) as em. pose proof (eq_sym ei0) as ei. clear em0 ei0.
  assert (ec : ic_cdecl d = ic_cdecl d').
  { pose proof (ic_one_constructor d) as h. rw ei (ic_one_constructor d') in h. congruence. }
  assert (hb : ubranch φ (ic_branch d) (ic_branch d')).
  { pose proof (ic_one_branch d) as h. pose proof (ic_one_branch d') as h'. rw h h' in hbrs.
    now depelim hbrs. }
  destruct (ueq_case_branch_result ci (ic_mdecl d) (ic_idecl d) (ic_cdecl d) hp hb) as [hctx hty].
  split; [exact em|split; [exact ei|split; [exact ec|]]].
  unfold ic_left, ic_right, ic_reduct, case_comparison_left. rw -em -ei -ec.
  split; [exact hctx|]. split; [|split; [exact hty|]].
  - rw (uctx_length φ hctx). apply ueq_lift. unfold case_result_type.
    apply ueq_mkApps; [exact (ueq_case_predicate_term ci _ _ hp)|].
    rw -(ic_pindices d) -(ic_pindices d'). apply All2_app; [exact hp.2.1|].
    constructor; [exact hc|constructor].
  - apply ueq_iota_red; [exact hp| |exact hb].
    apply All2_rev. apply ueq_make_projections.
    + exact hc.
    + exact hp.1.
    + exact hp.2.1.
    + exact hp.2.2.1.
    + exact hp.2.2.2.1.
    + exact (uctx_length φ hctx).
    + exact hctx.
Qed.

End IrrelevantCase.

(** * Steps up to universes *)

Section Steps.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

Lemma uctx_lookup {Γ Γ' i d} : uctx φ Γ Γ' -> nth_error Γ i = Some d ->
  ∑ d', (nth_error Γ' i = Some d') × udecl φ d d'.
Proof. intros h e. exact (All2_nth_error_Some _ _ h e). Qed.

Lemma ueq_isConstruct_app {a a'} : ueq φ a a' -> isConstruct_app a = true -> isConstruct_app a' = true.
Proof.
  intros h hc. unfold isConstruct_app in hc |- *.
  destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc. destruct hd; try discriminate hc.
  pose proof (decompose_app_inv eda). subst a.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h) as (h0 & l0 & (hh & _) & ->).
  depelim hh. now rw decompose_app_mkApps.
Qed.

Lemma udet_step j (h : normal_derivation Σ j) :
  normal_step_property (fun Γ t v => forall Γ' t' v', uctx φ Γ Γ' -> ueq φ t t' ->
    whred1 Σ Γ' t' v' -> ueq φ v v') j.
Proof.
  induction h; cbn [normal_step_property] in *; try exact tt;
    intros Γ' t' v' hΓ ht h'; unfold whred1 in h'.
  - (* beta *)
    unfold ueq in ht. depelim ht. depelim ht1. depelim h'.
    + exact (ueq_subst1 φ ht2 ht1_2).
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tLambda; eassumption.
  - (* zeta *)
    unfold ueq in ht. depelim ht. depelim h'. exact (ueq_subst1 φ ht1 ht3).
  - (* a local definition *)
    unfold ueq in ht. depelim ht. depelim h'.
    destruct (nth_error Γ i) as [dl|] eqn:el; cbn in e; [|discriminate e].
    destruct (uctx_lookup hΓ el) as (dr & er & (_ & hb & _)). rw er in e0. cbn in e0.
    destruct dl as [? [bl|] ?], dr as [? [br|] ?]; cbn in *; try discriminate; noconf e; noconf e0.
    apply ueq_lift. exact hb.
  - (* delta *)
    unfold ueq in ht. depelim ht. depelim h'.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. rw e in e0. noconf e0.
    now apply ueq_subst_instance.
  - (* relevant iota *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst args0.
      destruct (All2_nth_error_Some _ _ e3 e0) as (br1 & e7 & hbr). rw e5 in e7. noconf e7.
      exact (ueq_iota_red φ _ e2 hl hbr).
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
  - (* irrelevant iota *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exact (ueq_irrelevant_case d d0 e0 ht e1).2.2.2.2.2.2.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (ic_relevance d). congruence.
  - (* cofixpoint under a match *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hm : eq_mfixpoint _ mfix mfix' |- _ =>
        destruct (ueq_unfold_cofix φ hm e0) as (fn' & ef & hf) end.
      match goal with hu : unfold_cofix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      constructor; [exact e1| |exact e2]. exact (ueq_mkApps φ hf hl).
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
  - (* cofixpoint under a projection *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hm : eq_mfixpoint _ mfix mfix' |- _ =>
        destruct (ueq_unfold_cofix φ hm e) as (fn' & ef & hf) end.
      match goal with hu : unfold_cofix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      constructor. exact (ueq_mkApps φ hf hl).
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
  - (* projection of a constructor *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      destruct (All2_nth_error_Some _ _ hl e) as (a1 & e1 & ha). rw e0 in e1. noconf e1. exact ha.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
  - (* fixpoint *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
    depelim hh.
    match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
    destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & hf).
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hu : unfold_fix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      apply ueq_mkApps; [exact hf|]. apply All2_app; [exact hl|constructor; [exact ht2|constructor]].
    + exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      pose proof (ueq_isConstruct_app ht2 e2) as hc.
      unfold isConstruct_app in hc. destruct (decompose_app u') as [hd tl] eqn:eda; cbn in hc.
      destruct hd; try discriminate hc. pose proof (decompose_app_inv eda). subst u'.
      eapply deep_whred1_tConstruct; eassumption.
    + exfalso. eapply deep_whred1_tFix_short; [exact ef| |eassumption]. rw -(All2_length hl). lia.
  - (* the argument of a fixpoint *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
    depelim hh.
    match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
    destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & hf).
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hc0 : isConstruct_app u' = true |- _ =>
        pose proof (ueq_isConstruct_app (ueq_sym φ ht2) hc0) as hc end.
      unfold isConstruct_app in hc. destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc.
      destruct hd; try discriminate hc. pose proof (decompose_app_inv eda). subst a.
      eapply deep_whred1_tConstruct; eassumption.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      constructor; [exact ht1|exact (IHh _ _ _ hΓ ht2 ltac:(eassumption))].
    + exfalso. eapply deep_whred1_tFix_short; [exact ef| |eassumption]. rw -(All2_length hl). lia.
  - (* the head of an application *)
    unfold ueq in ht. depelim ht. pose proof (ht1' := ueq_napp_any φ 1 0 ht1). depelim h'.
    + exfalso. depelim ht1'. eapply deep_whred1_tLambda; exact h.
    + exfalso. pose proof (hs := ueq_sym φ ht1'). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
      destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
      eapply deep_whred1_tFix_short; [exact ef| |exact h]. rw -(All2_length hl). lia.
    + exfalso. pose proof (hs := ueq_sym φ ht1'). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
      destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
      eapply deep_whred1_tFix_short; [exact ef| |exact h]. rw -(All2_length hl). lia.
    + constructor; [exact (ueq_napp φ 1 (IHh _ _ _ hΓ ht1' ltac:(eassumption)))|exact ht2].
  - (* the scrutinee of a match *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tConstruct; exact h.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tCoFix; exact h.
    + constructor; [assumption|exact (IHh _ _ _ hΓ ht ltac:(eassumption))|assumption].
  - (* the argument of a projection *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tCoFix; exact h.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tConstruct; exact h.
    + constructor. exact (IHh _ _ _ hΓ ht ltac:(eassumption)).
Qed.

End Steps.

(** * Reductions along certified paths

    A step of one side cannot be mirrored on the other: steps carry typing
    premises, and typing does not transfer along [ueq]. Reductions are
    therefore compared along paths whose steps are certified: the term that
    steps has no weak-head normal form equal to it up to universes. The
    certificates come from the derivations, and determinism of the reduct
    then follows from [udet_step] alone. *)

Section Paths.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

(** A term that steps has no weak-head normal form up to universes. *)
Definition ustep (Γ : context) (t : term) : Type :=
  forall Γ' t', uctx φ Γ Γ' -> ueq φ t t' -> whnf Σ Γ' t' -> False.

(** A weak-head normal form: nothing equal to it up to universes steps. *)
Definition unostep (Γ : context) (u : term) : Type :=
  forall Γ' u' w, uctx φ Γ Γ' -> ueq φ u u' -> whred1 Σ Γ' u' w -> False.

Inductive good_path (Γ : context) : term -> term -> Type :=
| gp_refl t : good_path Γ t t
| gp_step t z u : whred1 Σ Γ t z -> ustep Γ t -> good_path Γ z u -> good_path Γ t u.

Lemma gp_whred {Γ t u} : good_path Γ t u -> whred Σ Γ t u.
Proof. induction 1; [apply whred_refl|]. eapply dn_red_step; eassumption. Qed.

Lemma gp_trans {Γ t u v} : good_path Γ t u -> good_path Γ u v -> good_path Γ t v.
Proof. induction 1; intro h; [exact h|]. econstructor; eauto. Qed.

Lemma unostep_self {Γ u w} : unostep Γ u -> whred1 Σ Γ u w -> False.
Proof. intros h st. exact (h Γ u w (uctx_refl φ Γ) (ueq_refl φ u) st). Qed.

Lemma whred_nostep {Γ u x} : (forall w, whred1 Σ Γ u w -> False) -> whred Σ Γ u x -> x = u.
Proof. intros hn r. unfold whred in r. depelim r; [reflexivity|]. exfalso. exact (hn _ r1). Qed.

(** A suffix of a certified path, by determinism of steps. *)
Lemma gp_suffix {Γ t u x} : good_path Γ t u -> whred Σ Γ t x ->
  (forall w, whred1 Σ Γ u w -> False) -> good_path Γ x u.
Proof.
  intro h. revert x. induction h as [t|t z u st hs h IH]; intros x r hn.
  - rw (whred_nostep hn r). constructor.
  - unfold whred in r. depelim r; [econstructor; eassumption|].
    pose proof (deep_whred1_det st r1) as ->. exact (IH _ r2 hn).
Qed.

(** Determinism of reductions up to universes, along a certified path. *)
Lemma ured_good {Γ Γ' x u x' v} : good_path Γ x u -> unostep Γ u -> uctx φ Γ Γ' ->
  ueq φ x x' -> whred Σ Γ' x' v -> whnf Σ Γ' v -> ueq φ u v.
Proof.
  intros h. revert x' v. induction h as [t|t z u st hs h IH]; intros x' v hn hΓ ht r hv.
  - unfold whred in r. depelim r; [exact ht|]. exfalso. exact (hn _ _ _ hΓ ht r1).
  - unfold whred in r. depelim r.
    + exfalso. exact (hs _ _ hΓ ht hv).
    + exact (IH _ _ hn hΓ (udet_step _ st Γ' _ _ hΓ ht r1) r2 hv).
Qed.

(** Types related up to universes and reduction. The left side is reached
    from a term [X] along a certified path, or reduces to it; [X] is equal up
    to universes to [X'], and the right side and [X'] are related by
    reduction in either direction. *)
Definition uzig (Γ Γ' : context) (A A' : term) : Type :=
  ∑ X X', (good_path Γ X A + whred Σ Γ A X) × ueq φ X X' ×
    (whred Σ Γ' A' X' + whred Σ Γ' X' A').

Lemma uzig_of_ueq {Γ Γ' A A'} : ueq φ A A' -> uzig Γ Γ' A A'.
Proof. intro h. exists A, A'. split; [left; constructor|split; [exact h|left; apply whred_refl]]. Qed.

Lemma uzig_red_l {Γ Γ' A A' A1} : uzig Γ Γ' A A' -> good_path Γ A A1 ->
  (forall w, whred1 Σ Γ A1 w -> False) -> uzig Γ Γ' A1 A'.
Proof.
  intros (X & X' & hl & hx & hr) hp hn. exists X, X'. split; [|split; [exact hx|exact hr]].
  left. destruct hl as [g|r].
  - exact (gp_trans g hp).
  - exact (gp_suffix hp r hn).
Qed.

Lemma uzig_red_r {Γ Γ' A A' A1'} : uzig Γ Γ' A A' -> whred Σ Γ' A' A1' -> uzig Γ Γ' A A1'.
Proof.
  intros (X & X' & hl & hx & hr) r. exists X, X'. split; [exact hl|split; [exact hx|]].
  destruct hr as [r'|r'].
  - destruct (whred_prefix r r') as [h|h]; [left; exact h|right; exact h].
  - right. exact (whred_trans r' r).
Qed.

(** Using the relation: the weak-head normal forms reached on the two sides
    are equal up to universes. *)
Lemma uzig_use {Γ Γ' A A' A1 B1} : uzig Γ Γ' A A' -> good_path Γ A A1 -> unostep Γ A1 ->
  uctx φ Γ Γ' -> whred Σ Γ' A' B1 -> whnf Σ Γ' B1 -> ueq φ A1 B1.
Proof.
  intros (X & X' & hl & hx & hr) hp hn hΓ rB wB.
  assert (hpx : good_path Γ X A1).
  { destruct hl as [g|r]; [exact (gp_trans g hp)|exact (gp_suffix hp r (fun w => unostep_self hn))]. }
  assert (rx : whred Σ Γ' X' B1).
  { destruct hr as [r|r].
    - destruct (whred_prefix r rB) as [h|h]; [exact h|].
      rw (whred_nostep (fun w => deep_whnf_nostep_det wB) h). apply whred_refl.
    - exact (whred_trans r rB). }
  exact (ured_good hpx hn hΓ hx rx wB).
Qed.

End Paths.
