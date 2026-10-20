(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality PCUICTyping PCUICCumulSize PCUICGuardCondition
  PCUICContextSubst PCUICCtxInst PCUICCases PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive ModelCase ConsistencySpec.

(** * Soundness of typing and conversion in the model

    For a fixed environment and an interpretation [g] of its constants:
    a typed term denotes an element of its type, and convertible terms
    denote the same set, under every valuation satisfying the environment's
    constraints and every assignment of the variables that satisfies the
    context.  The proof is one induction over typing and conversion
    together, [typing_cumulSpec0_ind].  Without inductive declarations, the
    rules for inductives, matches, projections and fixpoints have premises
    that cannot hold, and cofixpoints are ruled out by the guard. *)

#[local] Transparent relevance_of_family.


Module ModelSound (Import Z : IZFU).
Include ModelCase.ModelCase Z.
Import L.

Set Default Goal Selector "!".

(** ** Contexts *)

Fixpoint sat_ctx (g : genv) (v : valuation) (γ : nat -> ZFSet) (Γ : context) : SProp :=
  match Γ with
  | [] => TrueS
  | d :: Γ =>
    sat_ctx g v (fun n => γ (S n)) Γ ∧
    (γ 0 ∈ interp g v (fun n => γ (S n)) d.(decl_type)) ∧
    match d.(decl_body) with
    | Some b => γ 0 ≡ interp g v (fun n => γ (S n)) b
    | None => TrueS
    end
  end.

Lemma sat_ctx_nth g v Γ : forall γ n d,
  sat_ctx g v γ Γ -> nth_error Γ n = Some d ->
  (γ n ∈ interp g v (fun k => γ (S n + k)) d.(decl_type)) ∧
  match d.(decl_body) with
  | Some b => γ n ≡ interp g v (fun k => γ (S n + k)) b
  | None => TrueS
  end.
Proof.
  induction Γ as [|d' Γ IH]; intros γ n d hγ hn; [now destruct n|].
  destruct n as [|n]; cbn in hn.
  - injection hn as ->. destruct hγ as [_ [h1 h2]]. split; [exact h1|exact h2].
  - destruct hγ as [hγ _]. exact (IH _ n d hγ hn).
Qed.

(** ** Sorts *)

Lemma interp_tSort g v γ s : interp g v γ (tSort s) = interp_sort v s.
Proof. reflexivity. Qed.

Lemma to_csort_eq φ v (s s' : sort) :
  satisfies v φ -> eq_sort φ s s' -> Sort.to_csort v s = Sort.to_csort v s'.
Proof.
  intros hv e. destruct s, s'; cbn in e; try contradiction; try reflexivity.
  cbn. f_equal. now apply e.
Qed.

Lemma eq_sort_propositional φ (s s' : sort) :
  eq_sort φ s s' -> Sort.is_propositional s = Sort.is_propositional s'.
Proof. destruct s, s'; cbn; easy. Qed.

Lemma interp_sort_prop v (s : sort) :
  Sort.is_propositional s = true -> interp_sort v s = 𝒫 oneS.
Proof. destruct s; easy. Qed.

Lemma irrelevant_propositional (s : sort) :
  isSortRel s Irrelevant -> Sort.is_propositional s = true.
Proof. destruct s; cbn; easy. Qed.

Lemma in_type_univ v (s : sort) X :
  Sort.is_propositional s = false -> X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v s).
Proof. destruct s; cbn; easy. Qed.

Lemma lvl_product_dom v (s1 s2 : sort) X :
  Sort.is_propositional s2 = false -> X ∈ interp_sort v s1 ->
  X ∈ 𝕍 (lvl v (Sort.sort_of_product s1 s2)).
Proof.
  intros hs2 hX. destruct s2; try discriminate.
  unfold lvl. rw to_csort_sort_of_product.
  destruct s1; cbn in *.
  - now apply sub_oneS_in_univ, ZFinpower.
  - now apply sub_oneS_in_univ, ZFinpower.
  - refine (univ_le_incl _ X hX). lia.
Qed.

Lemma lvl_product_cod v (s1 s2 : sort) X :
  Sort.is_propositional s2 = false -> X ∈ interp_sort v s2 ->
  X ∈ 𝕍 (lvl v (Sort.sort_of_product s1 s2)).
Proof.
  intros hs2 hX. destruct s2; try discriminate.
  unfold lvl. rw to_csort_sort_of_product.
  destruct s1; cbn in *; [exact hX|exact hX|].
  refine (univ_le_incl _ X hX). lia.
Qed.

Lemma product_sorted v (s1 s2 : sort) A B :
  A ∈ interp_sort v s1 -> (∀ a ∈ A, B a ∈ interp_sort v s2) ->
  (if Sort.is_propositional s2 then propPi A B
   else setPi (lvl v (Sort.sort_of_product s1 s2)) A B)
  ∈ interp_sort v (Sort.sort_of_product s1 s2).
Proof.
  intros hA hB. destruct (Sort.is_propositional s2) eqn:hs2.
  - destruct s2; try discriminate; destruct s1; apply propPi_in_prop.
  - assert (hT : interp_sort v (Sort.sort_of_product s1 s2) =
                 𝕍 (lvl v (Sort.sort_of_product s1 s2))).
    { destruct s2; try discriminate. unfold interp_sort, lvl.
      rw to_csort_sort_of_product. now destruct s1. }
    rw hT. apply setPi_typing.
    + now apply lvl_product_dom.
    + intros a ha. now apply lvl_product_cod, hB.
Qed.

Lemma lvl_product_eq φ v (s1 s2 s1' s2' : sort) :
  satisfies v φ -> eq_sort φ s1 s1' -> eq_sort φ s2 s2' ->
  lvl v (Sort.sort_of_product s1 s2) = lvl v (Sort.sort_of_product s1' s2').
Proof.
  intros hv e1 e2. unfold lvl. rw !to_csort_sort_of_product.
  now rw (to_csort_eq φ v s1 s1' hv e1) (to_csort_eq φ v s2 s2' hv e2).
Qed.

(** ** Instances *)

Lemma instance_val φ v u u' :
  satisfies v φ -> cmp_universe_instance (eq_universe φ) u u' ->
  forall i, val v (nth i u Universe.zero) = val v (nth i u' Universe.zero).
Proof.
  intros hv h. induction h as [|x y u u' hxy h IH]; intros [|i]; cbn; auto.
Qed.

(** ** The fragment *)

Lemma cofix_guard_false {cf : checker_flags} Σ Γ mfix : cofix_guard Σ Γ mfix -> False.
Proof.
  intros h. apply (Guard.guard_spec CoFix Σ Γ mfix) in h. discriminate.
Qed.

Lemma wfm_mkApps P k f args : wfm P k (mkApps f args) -> wfm P k f.
Proof.
  induction args in f |- *; cbn; auto.
  intros h. apply IHargs in h. cbn in h. now rtoProp.
Qed.

(** The global names of an environment. *)
Definition declared_name (Σ : global_env) (c : kername) : bool :=
  existsb (fun d => eqb d.1 c) Σ.(declarations).

Lemma declared_name_In (Σ : global_env) c d :
  In (c, d) Σ.(declarations) -> declared_name Σ c.
Proof.
  intros h. unfold declared_name. apply existsb_exists. exists (c, d). split; [exact h|].
  cbn. apply eqb_refl.
Qed.

(** ** Soundness *)

Definition ind_informative (idecl : one_inductive_body) : Prop :=
  idecl.(ind_ctors) <> [] \/ idecl.(ind_kelim) <> None.

Lemma ind_informative_dec idecl : sumbool (ind_informative idecl) (~ ind_informative idecl).
Proof.
  unfold ind_informative.
  destruct (ind_ctors idecl) as [|c cs]; [|left; left; discriminate].
  destruct (ind_kelim idecl) as [k|]; [left; right; discriminate|].
  right. intros [h|h]; apply h; reflexivity.
Qed.

Lemma allowed_informative idecl s :
  is_allowed_ind_elimination idecl.(ind_kelim) s -> ind_informative idecl.
Proof. intros h. right. intros e. rw e in h. discriminate h. Qed.

Definition pars_fit (g : genv) (mdecl : mutual_inductive_body) (w : valuation)
    (args : list ZFSet) : SProp :=
  (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
  tsat g w (ptel mdecl) junk (firstn mdecl.(ind_npars) args).

Lemma pars_fit_intro g mdecl w pv iv :
  #|pv| = mdecl.(ind_npars) -> tsat g w (ptel mdecl) junk pv -> pars_fit g mdecl w (pv ++ iv).
Proof.
  intros hl hp. split.
  - destruct (Nat.leb_spec mdecl.(ind_npars) #|pv ++ iv|) as [|h]; [exact ttS|].
    rw length_app in h. lia.
  - now rw firstn_app_left.
Qed.

Section Sound.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
  Context (hg : genv_ok g).

  Context (hconst : forall c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext Σ cb.(cst_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    g.(g_const) c u v ∈ interp g v γ (subst_instance u cb.(cst_type))).
  Context (hdelta : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    g.(g_const) c u v ≡ interp g v γ (subst_instance u b)).

  Definition Pty (Γ : context) (t T : term) : Type :=
    wfm (declared_name Σ) #|Γ| t ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ∈ interp g v γ T).

  Definition Pcu (Γ : context) (pb : conv_pb) (t u A : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ≡ interp g v γ u).

  Lemma lift_sort {Q : term -> term -> Type} {tm A s r} :
    lift_typing0 Q (Judge tm A (Some s) r) ->
    Q A (tSort s) × option_default (fun t => Q t A) tm unit.
  Proof.
    intros [h1 [s' [h2 [e _]]]]. cbn in e. subst s'. split; [exact h2|exact h1].
  Qed.

  (** ** Typed telescopes of arguments *)

  Abbreviation TPΓ := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Δ t T)%type).

  Lemma ctx_inst_sem Γ args T :
    ctx_inst TPΓ Γ args T ->
    forallb (wfm (declared_name Σ) #|Γ|) args ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)).
  Proof.
    intros h. split.
    - induction h as [|na s t i inst Δ [_ [hw _]] _ IH|na s b t inst Δ _ IH]; cbn;
        [reflexivity|now rw hw IH|exact IH].
    - constructor. intros v γ hv hγ.
      apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args T); [|exact hγ].
      eapply ctx_inst_impl; [exact h|]. intros t U [_ [_ [hs]]]. constructor.
      intros γ' hγ'. exact (hs v γ' hv hγ').
  Qed.

  Lemma context_assumptions_subst_telescope s k Δ :
    context_assumptions (subst_telescope s k Δ) = context_assumptions Δ.
  Proof.
    unfold subst_telescope, mapi. generalize 0 as n.
    induction Δ as [|[na [b|] ty sd] Δ IH]; intros n; cbn; [reflexivity|apply IH|].
    f_equal. apply IH.
  Qed.

  Lemma ctx_inst_length {P Γ args T} : ctx_inst P Γ args T -> #|args| = context_assumptions T.
  Proof.
    induction 1 as [|na s t i inst Δ _ _ IH|na s b t inst Δ _ IH]; cbn;
      try rw context_assumptions_subst_telescope in IH; lia.
  Qed.

  Lemma cumul_ctx_inst_eq Γ args args' T :
    cumul_ctx_inst (fun Δ t u A => (cumulSpec0 typing Σ Δ Conv t u A × Pcu Δ Conv t u A)%type)
      Γ args args' T ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           map (interp g v γ) args ≡ map (interp g v γ) args').
  Proof.
    induction 1 as [|na s t i i' inst inst' Δ [_ [hi]] _ [IH]|na s b t inst inst' Δ _ [IH]];
      constructor; intros v γ hv hγ; cbn.
    - reflexivity.
    - exact (fequal2 (fun x y => x :: y) (hi v γ hv hγ) (IH v γ hv hγ)).
    - exact (IH v γ hv hγ).
  Qed.

  (** ** Well-formed contexts *)

  Lemma All_local_env_cons_inv {Pj : context -> judgment -> Type} {d Γ} :
    All_local_env Pj (d :: Γ) ->
    All_local_env Pj Γ ×
    match d.(decl_body) with
    | None => Pj Γ (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort))
    | Some b => Pj Γ (Judge (Some b) d.(decl_type) (Some d.(decl_sort))
                       (Some d.(decl_name).(binder_relevance)))
    end.
  Proof. intros h. inversion h; subst; cbn; split; assumption. Qed.

  Lemma wfl_sat Γ Δ :
    All_local_env (lift_typing1 TPΓ) (Γ ,,, Δ) ->
    Box (forall v E, satisfies v (global_ext_constraints Σ) ->
           sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ)).
  Proof.
    induction Δ as [|d Δ IH]; intros h; constructor; intros v E hv hΓ hΔ.
    - exact hΓ.
    - destruct (All_local_env_cons_inv h) as [h' hd]. destruct (IH h') as [IH'].
      cbn in hΔ. destruct hΔ as [hΔ hd'].
      have hrest := IH' v (fun n => E (S n)) hv hΓ hΔ.
      cbn. split; [exact hrest|].
      destruct d as [na [b|] ty sd]; cbn in *.
      + destruct (lift_sort hd) as [_ [_ [_ [hb]]]].
        split; [|exact hd'].
        exact (transpS (fun x => x ∈ _) (sym hd') (hb v _ hv hrest)).
      + split; [exact hd'|exact ttS].
  Qed.

  Lemma sat_ass_same_shape v E Δ Δ' :
    All2 same_shape (List.rev Δ) (List.rev Δ') -> sat_ass g v E Δ -> sat_ass g v E Δ'.
  Proof.
    intros h. apply All2_rev in h. rw !List.rev_involutive in h.
    induction h as [|d d' Δ Δ' [hb ht] _ IH] in E |- *; cbn; [easy|].
    intros [h1 h2]. split; [exact (IH _ h1)|]. rw -hb -ht. exact h2.
  Qed.

  (** ** What the soundness of inductive types assumes of [g] *)

  (** The equation of an inductive type with constructors or an elimination
      is only asked at an instance and a valuation the typing provides,
      where its parameters fit; its inhabitants are always constructor
      values.  A type with neither constructors nor eliminations, such as
      the arities a block's constructors are checked against, only has to
      be in its sort. *)
  Context (hind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args).
  Context (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args).
  Context (hempty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (hsmall : forall ind mdecl idecl k cdecl u v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    tsmall g (subst_instance_valuation u v) (lvl (subst_instance_valuation u v) idecl.(ind_sort))
      (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv)).

  Lemma interp_sort_relevant v (s : sort) :
    Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
  Proof. destruct s; easy. Qed.

  Lemma lvl_subst_instance v u (s : sort) :
    lvl v (subst_instance_sort u s) = lvl (subst_instance_valuation u v) s.
  Proof. unfold lvl. now rw subst_instance_sort_val'. Qed.

  Lemma ind_telescope_split v u mdecl idecl γ av :
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tsat g v (List.rev (ind_telescope mdecl idecl u)) γ av ->
    tsat g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
      (firstn mdecl.(ind_npars) av) ∧
    tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
      (tenv g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ av)
      (skipn mdecl.(ind_npars) av).
  Proof.
    intros hn h. unfold ind_telescope in h.
    apply (fstS (tsat_subst_instance g v u _ γ av hg)) in h.
    rw /app_context List.rev_app_distr in h. apply tsat_app in h. destruct h as [h1 h2].
    rw context_assumptions_rev -hn in h2. split; [|exact h2].
    rw -(firstn_skipn mdecl.(ind_npars) av) in h1.
    destruct (Nat.leb_spec mdecl.(ind_npars) #|av|) as [hl|hl].
    - have hle : context_assumptions (List.rev (ind_params mdecl)) <= #|firstn (ind_npars mdecl) av|
        by (rw context_assumptions_rev length_firstn; lia).
      exact (tsat_args_app g _ _ γ _ (skipn (ind_npars mdecl) av) hle h1).
    - rw skipn_all2 in h1; [lia|]. rw app_nil_r in h1. exact h1.
  Qed.

  Lemma params_fit v mdecl γ av :
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tsat g v (List.rev mdecl.(ind_params)) γ av ->
    tsat g v (ptel mdecl) junk av.
  Proof.
    intros hc h. exact (fstS (fstS (tclosed_sem g v _ 0 _ γ junk av hc
                                       (fun i hi => match Nat.nlt_0_r i hi with end))) h).
  Qed.

  Lemma ind_sem_sorted mdecl idecl ind u v pv iv :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    ind_sem g mdecl idecl u v (pv ++ iv) ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)).
  Proof.
    intros hd hu hv hpv hfit.
    have hcl := hclosed _ _ _ hd.
    have hn : #|pv| = mdecl.(ind_npars) by (rw (ic_npars _ _ _ hcl)).
    unfold ind_sem. rw !firstn_app_left // !skipn_all_app_eq //.
    destruct (Sort.is_propositional (ind_sort idecl)) eqn:hprop.
    - rw interp_sort_prop; [now rw is_propositional_subst_instance|].
      apply ZFinpower. intros x hx. apply ZFincomp in hx. destruct hx as [hx _].
      unfold ind_carrier in hx. now rw hprop in hx.
    - rw interp_sort_relevant; [now rw is_propositional_subst_instance|].
      rw lvl_subst_instance.
      set (n := lvl (subst_instance_valuation u v) (ind_sort idecl)).
      apply setComp_sorting. unfold ind_carrier. rw hprop.
      apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
      have hs := hsmall _ _ _ _ _ u v pv hd hk hu hv hprop ltac:(lia) hfit.
      have ht := tset_in_univ g _ n _ _ hs.
      apply repl_in_univ; [exact ht|].
      intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
      exact (ZFuniv_trans _ _ _ he ht).
  Qed.

  Lemma ind_mem Γ ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tInd ind u args) ∈ interp g v γ (tSort (subst_instance_sort u idecl.(ind_sort)))).
  Proof.
    intros hd hu hlen [hs]. have hcl := hclosed _ _ _ hd.
    constructor. intros v γ hv hγ. cbn.
    set (av := map (interp g v γ) args).
    destruct (ind_telescope_split v u mdecl idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ)) as [hp _].
    have hlen' : mdecl.(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    have hpf := params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hp.
    assert (hpars : pars_fit g mdecl (subst_instance_valuation u v) av).
    { split; [|exact hpf]. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia]. }
    destruct (ind_informative_dec idecl) as [hinf|hninf].
    2:{ exact (hempty _ _ _ u v _ hd hninf hu hv hpars). }
    refine (transpS (fun X => X ∈ _) (sym (hind _ _ _ u v _ hd hinf hu hv hpars)) _).
    rw -(firstn_skipn mdecl.(ind_npars) av).
    apply (ind_sem_sorted mdecl idecl ind); [exact hd|exact hu|exact hv| |exact hpf].
    rw length_firstn -(ic_npars _ _ _ hcl). lia.
  Qed.

  Lemma sound_tInd Γ ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst TPΓ Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    Pty Γ (tInd ind u args) (tSort (subst_instance_sort u idecl.(ind_sort))).
  Proof.
    intros hd hu hinst. destruct (ctx_inst_sem _ _ _ hinst) as [hw hs].
    split; [cbn; rw (declared_name_In _ _ _ (proj1 hd)) hw; reflexivity|].
    exact (ind_mem Γ ind u args mdecl idecl hd hu (ctx_inst_length hinst) hs).
  Qed.

  Lemma cstr_telescope_eq ind mdecl cdecl u :
    cstr_telescope ind mdecl cdecl u = subst_instance u (mdecl.(ind_params) ,,, cdecl.(cstr_args)).
  Proof.
    unfold cstr_telescope, app_context.
    now rw /subst_instance /subst_instance_context /map_context_su map_app.
  Qed.

  (** The environment the constructor's arguments make, over the
      parameters' values, is the one the declaration's telescope gives. *)
  Lemma cstr_env_agree v u mdecl cdecl γ av :
    let v' := subst_instance_valuation u v in
    let n := mdecl.(ind_npars) in
    n = context_assumptions mdecl.(ind_params) -> n <= #|av| ->
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
    (forall i, i < #|cdecl.(cstr_args)| + #|mdecl.(ind_params)| ->
       tenv g v' (List.rev cdecl.(cstr_args)) (tenv g v' (List.rev mdecl.(ind_params)) γ av)
         (skipn n av) i ≡
       tenv g v' (ctel cdecl) (penv g v' mdecl (firstn n av)) (skipn n av) i) ∧
    (tsat g v' (List.rev cdecl.(cstr_args)) (tenv g v' (List.rev mdecl.(ind_params)) γ av) (skipn n av) ↔
     tsat g v' (ctel cdecl) (penv g v' mdecl (firstn n av)) (skipn n av)).
  Proof.
    intros v' n hn hav hcp hca.
    assert (hbase : forall i, i < #|mdecl.(ind_params)| ->
              tenv g v' (List.rev mdecl.(ind_params)) γ av i ≡ penv g v' mdecl (firstn n av) i).
    { intros i hi. rw -{1}(firstn_skipn n av).
      have hle : context_assumptions (List.rev mdecl.(ind_params)) <= #|firstn n av|
        by (rw context_assumptions_rev length_firstn; lia).
      refine (trans (tenv_args_app g v' _ γ _ (skipn n av) hle i) _).
      apply (sndS (tclosed_sem g v' _ 0 _ γ junk _ hcp (fun i hi => match Nat.nlt_0_r i hi with end))).
      rw List.length_rev. lia. }
    destruct (tclosed_sem g v' _ _ _ _ _ (skipn n av) hca hbase) as [h1 h2].
    split; [|exact h1]. intros i hi. apply h2. rw List.length_rev. exact hi.
  Qed.

  Lemma tele_split v u mdecl Δ γ av :
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tsat g v (List.rev (subst_instance u (mdecl.(ind_params) ,,, Δ))) γ av ->
    tsat g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
      (firstn mdecl.(ind_npars) av) ∧
    tsat g (subst_instance_valuation u v) (List.rev Δ)
      (tenv g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ av)
      (skipn mdecl.(ind_npars) av).
  Proof.
    intros hn h.
    apply (fstS (tsat_subst_instance g v u _ γ av hg)) in h.
    rw /app_context List.rev_app_distr in h. apply tsat_app in h. destruct h as [h1 h2].
    rw context_assumptions_rev -hn in h2. split; [|exact h2].
    rw -(firstn_skipn mdecl.(ind_npars) av) in h1.
    destruct (Nat.leb_spec mdecl.(ind_npars) #|av|) as [hl|hl].
    - have hle : context_assumptions (List.rev (ind_params mdecl)) <= #|firstn (ind_npars mdecl) av|
        by (rw context_assumptions_rev length_firstn; lia).
      exact (tsat_args_app g _ _ γ _ (skipn (ind_npars mdecl) av) hle h1).
    - rw skipn_all2 in h1; [lia|]. rw app_nil_r in h1. exact h1.
  Qed.

  Lemma node_index_sem v u γ ind mdecl cdecl args s t :
    context_subst (cstr_telescope ind mdecl cdecl u) args s ->
    #|args| = context_assumptions (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
    wfm (declared_name Σ) (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|) t ->
    let v' := subst_instance_valuation u v in
    let av := map (interp g v γ) args in
    interp g v γ (subst0 (List.rev args) (expand_lets (cstr_telescope ind mdecl cdecl u) (subst_instance u t))) ≡
    interp g v' (tenv g v' (ctel cdecl) (penv g v' mdecl (firstn mdecl.(ind_npars) av))
                    (skipn mdecl.(ind_npars) av)) t.
  Proof.
    intros hcs hlen hn hcp hca ht v' av.
    rw -(context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    refine (trans (interp_subst_list g v _ _ γ) _).
    refine (trans (interp_ext _ _ _ _ _ (context_subst_env g v _ _ _ hcs γ)) _).
    refine (trans (interp_subst_instance _ _ _ _ _ hg) _).
    rw cstr_telescope_eq.
    refine (trans (interp_ext _ _ _ _ _ (sndS (tsat_subst_instance g v u _ γ av hg))) _).
    rw /app_context List.rev_app_distr.
    refine (trans (interp_ext _ _ _ _ _ (tenv_app _ _ _ _ _ _)) _).
    rw context_assumptions_rev -hn.
    have hav : mdecl.(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen cstr_telescope_eq context_assumptions_rev
        context_assumptions_subst_instance /app_context context_assumptions_app. lia. }
    destruct (cstr_env_agree v u mdecl cdecl γ av hn hav hcp hca) as [hag _].
    apply (interp_closed g v' _ t _ _ (declared_name Σ) ht). exact hag.
  Qed.

  Lemma eqS_of_eq {A : Set} (x y : A) : x = y -> x ≡ y.
  Proof. intros ->. reflexivity. Qed.

  Lemma ctor_closed {mdecl idecl k cdecl} :
    ind_closed (declared_name Σ) mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) /\
    forallb (wfm (declared_name Σ) (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|)) cdecl.(cstr_indices) /\
    #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices).
  Proof.
    intros hcl hk. have h := ic_ctors _ _ _ hcl. rw Forall_forall in h.
    apply h. now apply nth_error_In in hk.
  Qed.

  Lemma ctor_mem Γ ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|args| = context_assumptions (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (cstr_telescope ind mdecl cdecl u)) γ (map (interp g v γ) args)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tConstruct ind i u args) ∈ interp g v γ (cstr_node_type ind mdecl cdecl u args)).
  Proof.
    intros [hd hk] hu hlen [hs].
    have hcs := @mk_ctx_subst_spec (cstr_telescope ind mdecl cdecl u) args
                  ltac:(rw hlen context_assumptions_rev; reflexivity).
    set (s := mk_ctx_subst _ args) in hcs.
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk) as [hca [hidx _]].
    constructor. intros v γ hv hγ.
    set (v' := subst_instance_valuation u v).
    set (av := map (interp g v γ) args).
    set (n := mdecl.(ind_npars)).
    have hav : n <= #|av|.
    { unfold av, n. rw length_map hlen cstr_telescope_eq context_assumptions_rev
        context_assumptions_subst_instance /app_context context_assumptions_app. lia. }
    pose proof (hs v γ hv hγ) as hsat0. rw cstr_telescope_eq in hsat0.
    destruct (tele_split v u mdecl _ γ av hn hsat0) as [hpars0 _].
    have hpf := params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hpars0.
    have hinf : ind_informative idecl.
    { left. intros e. rw e in hk. destruct i; discriminate. }
    have hfl : #|firstn n av| = mdecl.(ind_npars) by (rw length_firstn; lia).
    cbn [interp]. unfold cstr_node_type. cbn [interp].
    rw map_app -hn -firstn_map. fold av.
    refine (transp2S (fun x X => x ∈ X) (sym (hctor _ i _ _ u v _ hd))
              (sym (hind _ _ _ u v _ hd hinf hu hv
                      (pars_fit_intro _ _ _ _ _ hfl hpf))) _).
    have e : ctor_sem mdecl idecl i u v av = ctor_sem mdecl idecl i u v (firstn n av ++ skipn n av)
      by now rw firstn_skipn.
    rw e. apply ind_sem_intro; [rw length_firstn; lia|].
    unfold ctor_fits. rw hk.
    pose proof (hs v γ hv hγ) as hsat. rw cstr_telescope_eq in hsat.
    destruct (tele_split v u mdecl _ γ av hn hsat) as [_ hargs].
    destruct (cstr_env_agree v u mdecl cdecl γ av hn hav (ic_params _ _ _ hcl) hca) as [_ hiff].
    split; [|split].
    - apply eqS_of_eq. rw length_skipn. unfold av. rw length_map hlen cstr_telescope_eq
        context_assumptions_rev context_assumptions_subst_instance /app_context
        context_assumptions_app. lia.
    - exact (fstS hiff hargs).
    - unfold cindices, cstr_node_indices. rw !map_map.
      apply sym, map_eqS. eapply All_impl; [exact (forallb_All _ _ hidx)|].
      intros t ht. constructor.
      exact (node_index_sem v u γ ind mdecl cdecl args s t hcs hlen hn (ic_params _ _ _ hcl) hca ht).
  Qed.

  Lemma sound_tConstruct Γ ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst TPΓ Γ args (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    Pty Γ (tConstruct ind i u args) (cstr_node_type ind mdecl cdecl u args).
  Proof.
    intros hdc hu hinst. destruct (ctx_inst_sem _ _ _ hinst) as [hw hs].
    split; [cbn; rw (declared_name_In _ _ _ (proj1 (proj1 hdc))) hw; reflexivity|].
    exact (ctor_mem Γ ind i u args mdecl idecl cdecl hdc hu (ctx_inst_length hinst) hs).
  Qed.

  (** ** Matches *)

  Context (hsingle_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0).
  Context (hsingle_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs).

  Lemma all_empty_repeat bs m : #|bs| = m -> all_in (fun x => x ≡ ∅) bs -> repeat ∅ m ≡ bs.
  Proof.
    intros <-. induction bs as [|b bs IH]; cbn; intros h; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (sym (fstS h)) (IH (sndS h))).
  Qed.

  Lemma ind_inst_params_subst Γ mdecl idecl pu pp idx :
    #|pp| = context_assumptions mdecl.(ind_params) ->
    ctx_inst (typing Σ) Γ (pp ++ idx) (List.rev (ind_telescope mdecl idecl pu)) ->
    ∑ s, context_subst (subst_instance pu mdecl.(ind_params)) pp s.
  Proof.
    intros hl h. unfold ind_telescope, app_context in h.
    rw /subst_instance /subst_instance_context /map_context_su map_app List.rev_app_distr in h.
    have ha : context_assumptions (List.rev (map (map_decl_su (subst_instance pu) (subst_instance pu)) (ind_params mdecl))) = #|pp|.
    { rw context_assumptions_rev hl. apply context_assumptions_map_su. }
    destruct (ctx_inst_app_split ha h) as [s [hs _]].
    exists s. apply make_context_subst_spec in hs. now rw List.rev_involutive in hs.
  Qed.

  Lemma map_lift0_interp v E n l :
    (forall i, E (n + i) ≡ E (n + i)) ->
    map (interp g v E) (map (lift0 n) l) ≡ map (interp g v (fun i => E (n + i))) l.
  Proof.
    intros _. rw map_map. apply map_eqS. apply All_refl. intros t. constructor.
    apply interp_lift0.
  Qed.

  Lemma nth_map_seq {A} (f : nat -> A) n i (d : A) : i < n -> nth i (map f (seq 0 n)) d = f i.
  Proof.
    intros h. rw (nth_indep _ _ (f 0)); [rw length_map length_seq; lia|]. rw map_nth seq_nth; [lia|]. reflexivity.
  Qed.

  (** The environment of a branch, from the values of its constructor's
      arguments. *)
  Definition branch_env v (mdecl : mutual_inductive_body) cdecl pu pv bs γ : nat -> ZFSet :=
    let v' := subst_instance_valuation pu v in
    ctx_env #|cdecl.(cstr_args)|
      (map (tenv g v' (ctel cdecl) (penv g v' mdecl pv) bs) (seq 0 #|cdecl.(cstr_args)|)) γ.

  Lemma branch_env_arg v mdecl cdecl pu pv bs γ i :
    i < #|cdecl.(cstr_args)| ->
    branch_env v mdecl cdecl pu pv bs γ i ≡
    tenv g (subst_instance_valuation pu v) (ctel cdecl) (penv g (subst_instance_valuation pu v) mdecl pv) bs i.
  Proof.
    intros h. unfold branch_env, ctx_env. rw (proj2 (Nat.ltb_lt _ _) h) nth_map_seq //.
  Qed.

  Lemma branch_env_shift v mdecl cdecl pu pv bs γ i :
    branch_env v mdecl cdecl pu pv bs γ (#|cdecl.(cstr_args)| + i) ≡ γ i.
  Proof.
    unfold branch_env, ctx_env. destruct (Nat.ltb_spec (#|cstr_args cdecl| + i) #|cstr_args cdecl|); [lia|].
    now replace (#|cstr_args cdecl| + i - #|cstr_args cdecl|) with i by lia.
  Qed.

  Lemma context_assumptions_map2_set_binder_name (nas : list aname) Δ :
    #|nas| = #|Δ| -> context_assumptions (map2 set_binder_name nas Δ) = context_assumptions Δ.
  Proof.
    induction nas as [|na nas IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; intros h; try lia.
    destruct (decl_body d); cbn; rw IH; lia.
  Qed.

  Lemma case_predicate_context_assumptions ci mdecl idecl p :
    #|p.(pcontext)| = S #|idecl.(ind_indices)| ->
    context_assumptions (case_predicate_context ci mdecl idecl p) =
    S (context_assumptions idecl.(ind_indices)).
  Proof.
    intros h. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rw context_assumptions_map2_set_binder_name.
    { unfold forget_types. rw length_map inst_case_context_length ind_predicate_context_length. exact h. }
    rw inst_case_context_assumptions. unfold ind_predicate_context. cbn.
    now rw context_assumptions_expand_lets_ctx.
  Qed.

  Lemma branch_type_eq v γ ci mdecl idecl p br k cdecl s bs indices c :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    let pv := map (interp g v γ) p.(pparams) in
    let v' := subst_instance_valuation p.(puinst) v in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
    #|p.(pparams)| = mdecl.(ind_npars) ->
    #|p.(pcontext)| = S #|idecl.(ind_indices)| ->
    #|indices| = context_assumptions idecl.(ind_indices) ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    cindices g v' mdecl cdecl pv bs ≡ map (interp g v γ) indices ->
    interp g v γ c ≡ ctor_val idecl k bs ->
    interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ)
      (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).2 ≡
    interp g v γ (case_type predctx p indices c).
  Proof.
    intros predctx ptm pv v' hd hk hcs hpp hpc hidx hbl hci hcv.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca [hwi hli]].
    set (E := branch_env v mdecl cdecl p.(puinst) pv bs γ).
    have hsup : Sort.is_propositional (Sort.super (psort p)) = false by (now destruct (psort p)).
    have hpa := case_predicate_context_assumptions ci.(ci_ind) mdecl idecl p hpc.
    unfold case_branch_type, case_branch_type_gen, case_type. cbn [snd]. unfold app_spine.
    refine (trans (interp_mkApps_spine g v _ _ _ _ _ _ E hsup _) _).
    { rw length_app !length_map context_assumptions_rev context_assumptions_lift_context.
      change (case_predicate_context_gen _ _ _ _ _ _) with predctx. rw hpa. cbn. lia. }
    refine (trans _ (sym (interp_mkApps_spine g v _ _ _ _ _ _ γ hsup _))).
    2:{ rw length_app context_assumptions_rev hpa. cbn. lia. }
    apply fequal2.
    - refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros i.
      apply branch_env_shift.
    - rw !map_app. apply fequal2.
      + rw !map_map. refine (trans _ hci). unfold cindices.
        apply map_eqS. eapply All_impl; [exact (forallb_All _ _ hwi)|]. intros t ht.
        constructor.
        apply (branch_index_sem g hg (declared_name Σ) v mdecl cdecl (pparams p) (puinst p) s γ
                 _ bs t hcs (ic_params _ _ _ hcl) ht).
        intros i hi. rw nth_map_seq //.
      + cbn [map]. apply (fequal (fun x => [x])).
        cbn [interp]. refine (trans (hctor _ k _ _ _ v _ hd) _).
        unfold ctor_sem. rw map_app skipn_all_app_eq; [len; lia|].
        refine (trans _ (sym hcv)). apply fequal.
        apply (to_extended_list_sem g v v' _ (penv g v' mdecl pv)); [exact hbl|].
        intros i hi. apply branch_env_arg. exact hi.
  Qed.

  Lemma sat_ctx_ext v Γ E E' :
    (forall i, E i ≡ E' i) -> sat_ctx g v E Γ -> sat_ctx g v E' Γ.
  Proof.
    induction Γ as [|d Γ IH] in E, E' |- *; intros e; cbn; [easy|].
    intros [h1 [h2 h3]].
    assert (e' : forall i, E (S i) ≡ E' (S i)) by (intros i; apply e).
    split; [exact (IH _ _ e' h1)|]. split.
    - refine (transp2S (fun x X => x ∈ X) (e 0) _ h2). now apply interp_ext.
    - destruct decl_body; [|exact ttS].
      refine (trans (sym (e 0)) (trans h3 _)). now apply interp_ext.
  Qed.

  Lemma branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs :
    let ptm := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p in
    let brctx := (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1 in
    let pv := map (interp g v γ) p.(pparams) in
    let v' := subst_instance_valuation p.(puinst) v in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    All_local_env (lift_typing1 TPΓ) (Γ ,,, brctx) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    tsat g v' (ctel cdecl) (penv g v' mdecl pv) bs ->
    sat_ctx g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) (brctx ++ Γ).
  Proof.
    intros ptm brctx pv v' hd hk hcs heq hwfl hv hγ hbs.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca _].
    have hbl : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)|.
    { unfold forget_types. rw length_map (All2_length heq). apply cstr_branch_context_length. }
    have hbr : #|brctx| = #|cdecl.(cstr_args)|.
    { unfold brctx. rw case_branch_type_fst. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. lia. }
    set (E := branch_env v mdecl cdecl p.(puinst) pv bs γ).
    destruct (branch_ctx_sem g hg (declared_name Σ) v ci.(ci_ind) mdecl cdecl p
                (forget_types br.(bcontext)) s γ bs hbl hcs (ic_params _ _ _ hcl) hca) as [hiff htenv].
    destruct (wfl_sat Γ brctx hwfl) as [h]. apply h; [exact hv| |].
    - apply (sat_ctx_ext _ _ γ); [|exact hγ]. intros i. rw hbr. exact (sym (branch_env_shift _ _ _ _ _ _ _ i)).
    - have hsa := tsat_sat_ass g v brctx γ bs (sndS hiff hbs).
      apply (sat_ass_ext g v brctx (tenv g v (List.rev brctx) γ bs) E); [|exact hsa]. intros i.
      destruct (Nat.ltb_spec i #|cdecl.(cstr_args)|) as [hi|hi].
      + refine (trans (htenv i hi) _). exact (sym (branch_env_arg _ _ _ _ _ _ _ i hi)).
      + replace i with (#|cdecl.(cstr_args)| + (i - #|cdecl.(cstr_args)|)) by lia.
        refine (trans _ (sym (branch_env_shift _ _ _ _ _ _ _ _))).
        have e := tenv_shift g v (List.rev brctx) γ bs (i - #|cdecl.(cstr_args)|).
        rw List.length_rev hbr in e. exact e.
  Qed.

  Lemma nth_mapi {A B} (f : nat -> A -> B) l k a (d : B) :
    nth_error l k = Some a -> nth k (mapi f l) d = f k a.
  Proof.
    intros h. unfold mapi.
    rw (nth_mapi_rec_lt f l 0 k d a); [now apply nth_error_Some_length in h|].
    now rw (nth_error_nth _ _ _ h).
  Qed.

  Lemma All2i_forallb {A B} (P : nat -> A -> B -> Type) (q : B -> bool) n l l' :
    All2i P n l l' -> (forall k a b, P k a b -> q b) -> forallb q l'.
  Proof.
    induction 1 as [|k a b l l' h _ IH]; intros hq; cbn; [reflexivity|].
    rw (hq _ _ _ h). now apply IH.
  Qed.

  Lemma case_branches_wfm Γ ci mdecl idecl p ps brs :
    let ptm := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p in
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    forallb (fun br => wfm (declared_name Σ) (#|br.(bcontext)| + #|Γ|) br.(bbody)) brs.
  Proof.
    intros ptm [_ hbt]. apply (All2i_forallb _ _ _ _ _ hbt).
    intros k cdecl br [heq [_ [[_ [hw _]] _]]].
    len in hw.
    rw case_branch_type_fst in hw. unfold case_branch_context, case_branch_context_gen in hw.
    rw MRList.map2_length in hw. unfold pre_case_branch_context_gen in hw.
    rw inst_case_context_length cstr_branch_context_length in hw.
    have hl : #|bcontext br| = #|cstr_args cdecl|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    unfold forget_types in hw. rw length_map hl Nat.min_id in hw. now rw hl.
  Qed.

  Lemma eqS_nat_elim (n m : nat) (Q : SProp) : n ≡ m -> (n = m -> Q) -> Q.
  Proof.
    intros e h. destruct (Nat.eq_dec n m) as [e'|ne]; [exact (h e')|].
    have hb := transpS (fun x => if Nat.eqb n x then TrueS else FalseS) e
                 ltac:(cbn; rw Nat.eqb_refl; exact ttS).
    cbn in hb. rw (proj2 (Nat.eqb_neq n m) ne) in hb. destruct hb.
  Qed.

  Lemma branch_val_eq v γ ci (p : predicate term) mdecl idecl k cdecl br bs pv cv :
    declared_inductive Σ ci mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv ≡ bs ->
    interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci k p.(puinst) v pv cv) γ) br.(bbody) ≡
    interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) br.(bbody).
  Proof.
    intros hd hk hl hbs. apply interp_ext. intros i.
    unfold branch_env, ctx_env. rw hl. destruct (i <? #|cstr_args cdecl|); [|reflexivity].
    apply (fequal (fun l => nth i l ∅)). refine (trans (hbranch _ _ _ _ _ _ _ _ hd) _).
    unfold branch_sem. rw hk. exact (fequal (fun X => map (tenv g _ _ _ X) _) hbs).
  Qed.

  Lemma case_params_fit Γ ind mdecl idecl (p : predicate term) indices v γ :
    declared_inductive Σ ind mdecl idecl ->
    ctx_inst TPΓ Γ (p.(pparams) ++ indices) (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    #|p.(pparams)| = mdecl.(ind_npars) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    tsat g (subst_instance_valuation p.(puinst) v) (ptel mdecl) junk (map (interp g v γ) p.(pparams)).
  Proof.
    intros hd hinst hpp hv hγ.
    have hcl := hclosed _ _ _ hd.
    destruct (ctx_inst_sem _ _ _ hinst) as [_ [hs]].
    destruct (ind_telescope_split v p.(puinst) mdecl idecl γ _ (ic_npars _ _ _ hcl) (hs v γ hv hγ))
      as [hp _].
    rw map_app -hpp firstn_app_left in hp; [now len|].
    exact (params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hp).
  Qed.

  Lemma case_mem Γ ci p c brs indices ps mdecl idecl :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ c ∈ interp g v γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    Pty Γ (case_type predctx p indices c) (tSort ps) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tCase ci p c brs) ∈ interp g v γ (case_type predctx p indices c)).
  Proof.
    intros predctx ptm hd [hc] hsc hbt [_ [hct]].
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctx_inst_sem _ _ _ ind_inst) as [hwi [hsi]].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    have hilen := ctx_inst_length ind_inst.
    have hidx : #|indices| = context_assumptions idecl.(ind_indices).
    { rw length_app context_assumptions_rev in hilen. unfold ind_telescope in hilen.
      rw context_assumptions_subst_instance /app_context context_assumptions_app in hilen. lia. }
    have hpc : #|p.(pcontext)| = S #|idecl.(ind_indices)|.
    { destruct wf_pred as [_ hf]. apply Forall2_length in hf. unfold forget_types in hf.
      rw length_map in hf. exact hf. }
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    constructor. intros v γ hv hγ. rw interp_tCase.
    set (pv := map (interp g v γ) (pparams p)).
    set (iv := map (interp g v γ) indices).
    set (cv := interp g v γ c).
    set (v' := subst_instance_valuation (puinst p) v).
    pose proof (hc v γ hv hγ) as hcm. cbn [interp] in hcm. rw map_app in hcm.
    pose proof (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ allowed_elim) hcm)) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hbl [hbs hbi]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl [[_ hbody] _]]]]].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have htyE := branch_type_eq v γ ci mdecl idecl p br k cdecl s bs indices c hd hk hcs hpp hpc
                   hidx hbl' hbi hcv.
    destruct hbody as [_ [hb]].
    pose proof (transpS (fun X => _ ∈ X) htyE (hb v E hv hsatE)) as hmem.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - have hT := hct v γ hv hγ. cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hT hmem) hmem).
    - refine (transpS (fun x => x ∈ _) _ hmem). apply sym. unfold case_val.
      destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
      + have hps' : Sort.is_propositional ps = false by (now rw -sort_eq).
        have hk0 := hsingle_ctors _ _ _ ps k cdecl hd hip hps' allowed_elim hk. subst k.
        have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
        have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
        have hall := hsingle_args _ _ _ ps cdecl (puinst p) v pv bs hd hip hps' allowed_elim hk hcons hv
                       hpvl hpf hbl' hbs.
        assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
        destruct brs as [|br0 brs]; [discriminate|]. cbn in hbr. injection hbr as <-.
        refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                  interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                    (bbody br)) (br0 :: brs))) hcv0) _).
        refine (trans (case_sel_empty _ _) _).
        apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl 0 cdecl br0 bs pv ∅ hd hk hbcl).
        unfold branch_bs. rw hip. exact (all_empty_repeat _ _ hbl' hall).
      + refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                  interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                    (bbody br)) brs)) (hcv : cv ≡ ctor_val idecl k bs)) _).
        unfold ctor_val at 1. rw hip.
        assert (hkl : k < #|brs|) by (now apply nth_error_Some_length in hbr).
        eapply trans; [apply case_sel_ctor; rw mapi_length; exact hkl|].
        rw (nth_mapi _ _ _ _ _ hbr).
        apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl k cdecl br bs pv _ hd hk hbcl).
        rw -hbl'. exact (dec_ctor_val idecl k bs hip).
  Qed.


  (** A match in Type on a constructor's value takes that constructor's
      branch. *)
  Lemma case_select v γ ci (p : predicate term) brs mdecl idecl k cdecl br bs pv cv (ps : sort) :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    Sort.is_propositional ps = false -> is_allowed_ind_elimination idecl.(ind_kelim) ps ->
    consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
    satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation p.(puinst) v) (ptel mdecl) junk pv ->
    tsat g (subst_instance_valuation p.(puinst) v) (ctel cdecl)
      (penv g (subst_instance_valuation p.(puinst) v) mdecl pv) bs ->
    cv ≡ ctor_val idecl k bs ->
    case_val g v γ ci p brs pv cv ≡ interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) br.(bbody).
  Proof.
    intros hd hk hbr hbcl hbl hps hel hcons hv hpvl hpf hbs hcv. unfold case_val.
    destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
    - have hk0 := hsingle_ctors _ _ _ ps k cdecl hd hip hps hel hk. subst k.
      have hall := hsingle_args _ _ _ ps cdecl (puinst p) v pv bs hd hip hps hel hk hcons hv hpvl hpf hbl hbs.
      assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
      destruct brs as [|br0 brs]; [discriminate|]. cbn in hbr. injection hbr as <-.
      refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                  (bbody br)) (br0 :: brs))) hcv0) _).
      refine (trans (case_sel_empty _ _) _).
      apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl 0 cdecl br0 bs pv ∅ hd hk hbcl).
      unfold branch_bs. rw hip. exact (all_empty_repeat _ _ hbl hall).
    - refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                  (bbody br)) brs)) hcv) _).
      unfold ctor_val at 1. rw hip.
      assert (hkl : k < #|brs|) by (now apply nth_error_Some_length in hbr).
      eapply trans; [apply case_sel_ctor; rw mapi_length; exact hkl|].
      rw (nth_mapi _ _ _ _ _ hbr).
      apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl k cdecl br bs pv _ hd hk hbcl).
      rw -hbl. exact (dec_ctor_val idecl k bs hip).
  Qed.

  Lemma iota_red_sem v γ npar p args br :
    #|skipn npar args| = context_assumptions br.(bcontext) ->
    interp g v γ (iota_red npar p args br) ≡
    interp g v (tenv g v (List.rev (inst_case_branch_context p br)) γ
                  (map (interp g v γ) (skipn npar args))) br.(bbody).
  Proof.
    intros hl. unfold iota_red.
    have hcs := @mk_ctx_subst_spec (inst_case_branch_context p br) (skipn npar args)
                  ltac:(unfold inst_case_branch_context; rw inst_case_context_assumptions hl; reflexivity).
    rw -(context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    refine (trans (interp_subst_list g v _ _ γ) _).
    exact (interp_ext _ _ _ _ _ (context_subst_env g v _ _ _ hcs γ)).
  Qed.

  Lemma icbc_branch_env v γ ci mdecl idecl p br k cdecl s bs :
    declared_inductive Σ ci mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
    forall i, tenv g v (List.rev (inst_case_branch_context p br)) γ bs i ≡
              branch_env v mdecl cdecl p.(puinst) (map (interp g v γ) p.(pparams)) bs γ i.
  Proof.
    intros hd hk hcs heq i.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca _].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    destruct (inst_case_branch_ctx_sem g hg (declared_name Σ) v ci mdecl cdecl p br s γ bs
                heq hcs (ic_params _ _ _ hcl) hca) as [_ ht].
    destruct (Nat.ltb_spec i #|cdecl.(cstr_args)|) as [hi|hi].
    - refine (trans (ht i hi) _). exact (sym (branch_env_arg _ _ _ _ _ _ _ i hi)).
    - replace i with (#|cdecl.(cstr_args)| + (i - #|cdecl.(cstr_args)|)) by lia.
      refine (trans _ (sym (branch_env_shift _ _ _ _ _ _ _ _))).
      have e := tenv_shift g v (List.rev (inst_case_branch_context p br)) γ bs
                  (i - #|cdecl.(cstr_args)|).
      rw List.length_rev in e. unfold inst_case_branch_context in e.
      rw inst_case_context_length hbcl in e. exact e.
  Qed.

  Lemma sound_iota_rel Γ pb ci mdecl idecl cdecl c u args p ps brs br indices :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    ctx_inst TPΓ Γ args (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
    cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args =
      tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Pcu Γ pb (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
      (iota_red ci.(ci_npar) p args br) (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)).
  Proof.
    intros predctx ptm hd hk hinst heqty hsc hbt hbr hlen.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk) as [hca _].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br' [hbr' [heq [hwfl [[_ hbody] [_ hbrty]]]]]].
    rw hbr in hbr'. injection hbr' as <-.
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hass : context_assumptions br.(bcontext) = context_assumptions cdecl.(cstr_args).
    { rw (eq_context_upto_names_context_assumptions _ _ heq). apply cstr_branch_context_assumptions. }
    have hfirst : firstn mdecl.(ind_npars) args = p.(pparams).
    { unfold cstr_node_type in heqty. injection heqty as heqa.
      rw hn. apply app_inj_length_l in heqa as [h _]; [exact h|].
      rw length_firstn hpp -hn. lia. }
    constructor. intros v γ hv hγ.
    set (av := map (interp g v γ) args).
    set (pv := map (interp g v γ) (pparams p)).
    set (bs := map (interp g v γ) (skipn ci.(ci_npar) args)).
    have hpv : pv = firstn mdecl.(ind_npars) av by (unfold pv, av; now rw -hfirst firstn_map).
    have hbsav : bs = skipn mdecl.(ind_npars) av by (unfold bs, av; now rw eq_npars skipn_map).
    have hbl : #|bs| = context_assumptions cdecl.(cstr_args).
    { unfold bs. rw length_map length_skipn. lia. }
    have hav : mdecl.(ind_npars) <= #|av| by (unfold av; rw length_map; lia).
    destruct (ctx_inst_sem _ _ _ hinst) as [_ [hs]].
    pose proof (hs v γ hv hγ) as hsat. rw cstr_telescope_eq in hsat.
    destruct (tele_split v (puinst p) mdecl _ γ av hn hsat) as [_ hargs].
    destruct (cstr_env_agree v (puinst p) mdecl cdecl γ av hn hav (ic_params _ _ _ hcl) hca) as [_ hiff].
    pose proof (fstS hiff hargs) as hbs. rw -hpv -hbsav in hbs.
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br c cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have hTE := icbc_branch_env v γ ci mdecl idecl p br c cdecl s bs hd hk hcs heq.
    have hsk : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext) by (rw length_skipn; lia).
    refine (trans _ (sym (iota_red_sem v γ _ p args br hsk))).
    refine (trans _ (sym (interp_ext _ _ _ _ _ hTE))).
    rw interp_tCase.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - destruct hbody as [_ [hb]]. destruct hbrty as [_ [hty]].
      have hmem := hb v E hv hsatE. have hT := hty v E hv hsatE.
      cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (sym (in_prop_empty _ _ hT hmem)).
    - have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
      have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
      apply (case_select v γ ci p brs mdecl idecl c cdecl br bs pv _ ps hd hk hbr hbcl hbl
               ltac:(now rw -sort_eq) allowed_elim hcons hv hpvl hpf hbs).
      cbn [interp]. refine (trans (hctor _ c _ _ u v _ hd) _). unfold ctor_sem.
      fold av. rw -hbsav. reflexivity.
  Qed.

  (** ** Irrelevant iota *)

  Context (hirr_prop : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort)).

  Definition body_shape (Δ : context) : list bool :=
    map (fun d => match d.(decl_body) with None => true | Some _ => false end) Δ.

  Lemma body_shape_map_tel F T : body_shape (map_tel F T) = body_shape T.
  Proof.
    unfold body_shape, map_tel, mapi. generalize 0 as k.
    induction T as [|d T IH]; intros k; cbn; [reflexivity|].
    f_equal; [now destruct d as [? [] ? ?]|apply IH].
  Qed.

  Lemma body_shape_rev Δ : body_shape (List.rev Δ) = List.rev (body_shape Δ).
  Proof. unfold body_shape. now rw List.map_rev. Qed.

  Lemma body_shape_fold f Δ : body_shape (fold_context_k f Δ) = body_shape Δ.
  Proof.
    rw -(List.rev_involutive (fold_context_k f Δ)) body_shape_rev rev_fold_context_k
       body_shape_map_tel body_shape_rev List.rev_involutive. reflexivity.
  Qed.

  Lemma body_shape_subst_instance u Δ : body_shape (subst_instance u Δ) = body_shape Δ.
  Proof.
    unfold body_shape. rw /subst_instance /subst_instance_context /map_context_su map_map.
    apply map_ext. intros [? [] ? ?]; reflexivity.
  Qed.

  Lemma body_shape_map2 (nas : list aname) X :
    #|nas| = #|X| -> body_shape (map2 set_binder_name nas X) = body_shape X.
  Proof.
    induction nas as [|na nas IH] in X |- *; destruct X as [|d X]; cbn; intros h; try lia;
      [reflexivity|]. f_equal. apply IH. lia.
  Qed.

  Lemma body_shape_case_branch_context ci mdecl p (bnames : list aname) cdecl :
    #|bnames| = #|cdecl.(cstr_args)| ->
    body_shape (case_branch_context ci mdecl p bnames cdecl) = body_shape cdecl.(cstr_args).
  Proof.
    intros hl. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
    rw body_shape_map2; [now len|].
    unfold inst_case_context, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx,
      subst_context, lift_context.
    rw body_shape_fold. rw body_shape_subst_instance. rw body_shape_fold. rw body_shape_fold. reflexivity.
  Qed.

  Lemma nth_error_body_shape Δ Δ' j d :
    body_shape Δ = body_shape Δ' -> nth_error Δ j = Some d -> d.(decl_body) = None ->
    exists d', nth_error Δ' j = Some d' /\ d'.(decl_body) = None.
  Proof.
    intros e hj hb.
    have h1 : nth_error (body_shape Δ) j = Some true by (unfold body_shape; now rw nth_error_map hj /= hb).
    rw e in h1. unfold body_shape in h1. rw nth_error_map in h1.
    destruct (nth_error Δ' j) as [d'|]; cbn in h1; [|discriminate].
    exists d'. split; [reflexivity|]. destruct (decl_body d'); [discriminate|reflexivity].
  Qed.

  Lemma skipn_repeat {A} (x : A) n m : skipn n (repeat x m) = repeat x (m - n).
  Proof.
    induction n as [|n IH] in m |- *; destruct m; cbn; auto.
  Qed.

  Lemma tenv_repeat_empty v Δ γ m j d :
    nth_error Δ j = Some d -> d.(decl_body) = None ->
    tenv g v (List.rev Δ) γ (repeat ∅ m) j ≡ ∅.
  Proof.
    induction Δ as [|d0 Δ IH] in j, m |- *; [destruct j; discriminate|].
    intros hj hb. cbn [List.rev]. refine (trans (tenv_app _ _ _ _ _ _ j) _).
    rw skipn_repeat. destruct j as [|j]; cbn in hj.
    - injection hj as ->. destruct d as [na b ty s]; cbn in hb |- *. subst b.
      destruct (m - _); reflexivity.
    - destruct d0 as [na [b|] ty s]; cbn; apply IH; assumption.
  Qed.

  (** Every projection [make_projections] emits denotes [∅] when the value
      of its record is [∅] and its branch reads an assumption at [∅]. *)
  Lemma make_projections_empty v γ ci (c : term) pp pi pu pctx bctx ctx pre ctx_args :
    ctx = pre ++ ctx_args ->
    interp g v γ c ≡ ∅ ->
    (forall j d, nth_error ctx j = Some d -> d.(decl_body) = None ->
       ctx_env #|bctx| (g.(g_branch) ci.(ci_ind) 0 pu v (map (interp g v γ) pp) ∅) γ j ≡ ∅) ->
    all_in (fun x => x ≡ ∅)
      (map (interp g v γ) (make_projections ci c pp pi pu pctx bctx ctx ctx_args)).
  Proof.
    intros hctx hc hH. induction ctx_args as [|d rest IH] in pre, hctx |- *; cbn; [exact ttS|].
    have IH' := IH (pre ++ [d]) ltac:(now rw -app_assoc).
    destruct d as [na [b|] ty s]; cbn; [exact IH'|].
    split; [|exact IH'].
    destruct (Sort.is_propositional s); [reflexivity|].
    refine (trans (fequal (fun x => case_sel x
              [ctx_env #|bctx| (g_branch g (ci_ind ci) 0 pu v (map (interp g v γ) pp) x) γ
                 (#|ctx| - S #|rest|)]) hc) _).
    refine (trans (case_sel_empty _ _) _).
    apply (hH _ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}); [|reflexivity].
    rw hctx nth_error_app2; [rw length_app; cbn; lia|].
    replace (#|pre ++ _ :: rest| - S #|rest| - #|pre|) with 0 by (rw length_app; cbn; lia).
    reflexivity.
  Qed.

  Lemma all_in_rev (P : ZFSet -> SProp) l : all_in P l -> all_in P (List.rev l).
  Proof.
    induction l as [|a l IH]; cbn; [easy|]. intros [h1 h2].
    have h := IH h2. clear IH h2. induction (List.rev l) as [|b l' IH']; cbn in *.
    - split; [exact h1|exact ttS].
    - split; [exact (fstS h)|exact (IH' (sndS h))].
  Qed.

  Lemma sound_iota_irrel Γ pb ci mdecl idecl cdecl indices c p ps brs br :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    Pty Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 cbty.1) in
    Pcu Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br) (case_type predctx p indices c).
  Proof.
    intros predctx ptm hd hirr hall [_ [hc]] hsc hbt hk0 hbr0 cbty ci_br get_proj.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk0) as [hca _].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk0) as [br' [hbr' [heq [hwfl [[_ hbody] [_ hbrty]]]]]].
    rw hbr0 in hbr'. injection hbr' as <-.
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hass : context_assumptions br.(bcontext) = context_assumptions cdecl.(cstr_args).
    { rw (eq_context_upto_names_context_assumptions _ _ heq). apply cstr_branch_context_assumptions. }
    have hip := hirr_prop _ _ _ hd hirr.
    have hs0 : Sort.is_propositional Sort.type0 = false by reflexivity.
    have hbnl : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)| by (unfold forget_types; now len).
    have hctxeq : cbty.1 = case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl
      by apply case_branch_type_fst.
    have hctxl : #|cbty.1| = #|cdecl.(cstr_args)|.
    { rw hctxeq. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. lia. }
    have hctxa : context_assumptions cbty.1 = context_assumptions cdecl.(cstr_args).
    { have e := body_shape_case_branch_context ci.(ci_ind) mdecl p _ cdecl hbnl.
      rw -hctxeq in e. clear -e. revert e. generalize (cstr_args cdecl) as Δ'. generalize cbty.1 as Δ.
      induction Δ as [|d Δ IH]; destruct Δ' as [|d' Δ']; cbn; intros e; try discriminate; auto.
      injection e as e1 e2. rw (IH _ e2).
      destruct (decl_body d), (decl_body d'); cbn in *; congruence. }
    constructor. intros v γ hv hγ.
    set (pv := map (interp g v γ) (pparams p)).
    set (cv := interp g v γ c).
    pose proof (hc v γ hv hγ) as hcm. cbn [interp] in hcm. rw map_app in hcm.
    pose proof (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ (hall Sort.type0)) hcm)) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl'|] eqn:hk;
      [|destruct hfit].
    have hk' := hsingle_ctors _ _ _ Sort.type0 k cdecl' hd hip hs0 (hall _) hk. subst k.
    rw hk0 in hk. injection hk as <-.
    destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
    have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
    have hall0 := hsingle_args _ _ _ Sort.type0 cdecl (puinst p) v pv bs hd hip hs0 (hall _) hk0 hcons hv
                    hpvl hpf hbl' hbs.
    assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
    set (m := context_assumptions cdecl.(cstr_args)).
    have hrep := all_empty_repeat _ _ hbl' hall0.
    (* the projections *)
    have hpl : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext).
    { unfold get_proj. rw skipn_0 List.length_rev make_projections_length hctxa hass. reflexivity. }
    assert (hproj : map (interp g v γ) (skipn 0 (get_proj c)) ≡ repeat ∅ m).
    { rw skipn_0. unfold get_proj. rw List.map_rev.
      apply sym, all_empty_repeat; [rw List.length_rev length_map make_projections_length hctxa; reflexivity|].
      apply all_in_rev.
      apply (make_projections_empty v γ ci_br c _ _ _ _ _ cbty.1 [] cbty.1 eq_refl hcv0).
      intros j d hj hb. unfold ctx_env.
      have hjl : j < #|cbty.1| by (now apply nth_error_Some_length in hj).
      rw cstr_branch_context_length. rw (proj2 (Nat.ltb_lt j #|cstr_args cdecl|) ltac:(lia)).
      apply (fequal (fun l => nth j l ∅)) in hrep.
      refine (trans (fequal (fun l => nth j l ∅) (hbranch _ _ _ _ _ _ _ _ hd)) _).
      unfold branch_sem. rw hk0. unfold branch_bs. rw hip. rw nth_map_seq; [lia|].
      rw hctxeq in hj.
      destruct (nth_error_body_shape _ _ _ _ (body_shape_case_branch_context _ _ _ _ _ hbnl) hj hb)
        as [d' [hj' hb']].
      exact (tenv_repeat_empty _ _ _ _ _ _ hj' hb'). }
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hTE := icbc_branch_env v γ ci.(ci_ind) mdecl idecl p br 0 cdecl s bs hd hk0 hcs heq.
    refine (trans _ (sym (iota_red_sem v γ 0 p (get_proj c) br hpl))).
    refine (trans _ (sym (interp_ext _ _ _ _ _ (fun i => trans (fequal (fun l => tenv g v _ γ l i) (trans hproj hrep)) (hTE i))))).
    rw interp_tCase.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br 0 cdecl s bs hd hk0 hcs heq hwfl hv hγ hbs.
      destruct hbody as [_ [hb]]. destruct hbrty as [_ [hty]].
      have hmem := hb v E hv hsatE. have hT := hty v E hv hsatE.
      cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (sym (in_prop_empty _ _ hT hmem)).
    - apply (case_select v γ ci p brs mdecl idecl 0 cdecl br bs pv cv ps hd hk0 hbr0 hbcl hbl'
               ltac:(now rw -sort_eq) allowed_elim hcons hv hpvl hpf hbs hcv).
  Qed.

  (** ** The fragment: no projections and no fixpoints *)

  Context (hnoproj : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) = []).
  Context (hnofix : forall mfix, wf_fixpoint Σ mfix -> False).

  Lemma no_projection p mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl -> False.
  Proof.
    intros [[hd _] [hp _]]. rw (hnoproj _ _ _ hd) in hp. destruct (proj_arg p); discriminate.
  Qed.

  (** ** Conversion and the membership of its left side

      [cumul_Case] has no typing premise for its scrutinee, and the branch a
      match selects is only known for a scrutinee in the inductive's carrier.
      A conversion's induction hypothesis therefore also says that its left
      side inhabits the type the conversion is at. *)

  Definition Mem (Γ : context) (t T : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ∈ interp g v γ T).

  Definition Pcm (Γ : context) (pb : conv_pb) (t u A : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ∈ interp g v γ A ∧ interp g v γ t ≡ interp g v γ u).

  Lemma pcm_mem {Γ pb t u A} : Pcm Γ pb t u A -> Mem Γ t A.
  Proof. intros [h]. constructor. intros v γ hv hγ. exact (fstS (h v γ hv hγ)). Qed.

  Lemma pcm_eq {Γ pb t u A} : Pcm Γ pb t u A -> Pcu Γ pb t u A.
  Proof. intros [h]. constructor. intros v γ hv hγ. exact (sndS (h v γ hv hγ)). Qed.

  Lemma pcm_intro {Γ pb t u A} : Mem Γ t A -> Pcu Γ pb t u A -> Pcm Γ pb t u A.
  Proof.
    intros [h1] [h2]. constructor. intros v γ hv hγ.
    split; [exact (h1 v γ hv hγ)|exact (h2 v γ hv hγ)].
  Qed.

  Lemma pcm_rhs {Γ pb t u A} : Mem Γ u A -> Pcu Γ pb t u A -> Pcm Γ pb t u A.
  Proof.
    intros [h1] [h2]. constructor. intros v γ hv hγ. split; [|exact (h2 v γ hv hγ)].
    exact (transpS (fun x => x ∈ _) (sym (h2 v γ hv hγ)) (h1 v γ hv hγ)).
  Qed.

  Abbreviation CPΓ := (fun Δ t u A => (cumulSpec0 typing Σ Δ Conv t u A × Pcm Δ Conv t u A)%type).

  Lemma cumul_ctx_inst_left {R : context -> term -> term -> term -> Type}
      {Q : context -> term -> term -> Type} {Γ args args' T} :
    cumul_ctx_inst R Γ args args' T -> (forall t u A, R Γ t u A -> Q Γ t A) -> ctx_inst Q Γ args T.
  Proof.
    induction 1 as [|na s t i i' inst inst' Δ r _ IH|na s b t inst inst' Δ _ IH]; intros h.
    - constructor.
    - constructor; [exact (h _ _ _ r)|exact (IH h)].
    - constructor. exact (IH h).
  Qed.

  Lemma mem_tsat Γ args T :
    ctx_inst (fun Δ t A => Mem Δ t A) Γ args T ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)).
  Proof.
    intros h. constructor. intros v γ hv hγ.
    apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args T); [|exact hγ].
    eapply ctx_inst_impl; [exact h|]. intros t U [hs]. constructor.
    intros γ' hγ'. exact (hs v γ' hv hγ').
  Qed.

  Lemma cumul_ctx_inst_sem Γ args args' T :
    cumul_ctx_inst CPΓ Γ args args' T ->
    (#|args| = context_assumptions T) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           map (interp g v γ) args ≡ map (interp g v γ) args').
  Proof.
    intros h.
    have hl := @cumul_ctx_inst_left _ (fun Δ t A => Mem Δ t A) _ _ _ _ h (fun t u A r => pcm_mem r.2).
    split; [exact (ctx_inst_length hl)|split; [exact (mem_tsat _ _ _ hl)|]].
    apply (cumul_ctx_inst_eq _ _ _ T). eapply cumul_ctx_inst_impl; [exact h|].
    intros t u A [r hr]. exact (r, pcm_eq hr).
  Qed.

  Lemma inst_agree_cmp v u u' :
    satisfies v (global_ext_constraints Σ) ->
    cmp_universe_instance (compare_universe Σ Conv) u u' -> inst_agree u u' v v.
  Proof. intros hv e. split; [reflexivity|]. exact (instance_val _ v u u' hv e). Qed.

  (** ** Congruence of a match *)

  Lemma case_val_cong v γ ci (p p' : predicate term) brs pv pv' cv cv' :
    inst_agree p.(puinst) p'.(puinst) v v -> pv ≡ pv' -> cv ≡ cv' ->
    case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs pv' cv'.
  Proof.
    intros hu hp hc.
    refine (transpS (fun x => case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs x cv') hp _).
    refine (transpS (fun x => case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs pv x) hc _).
    unfold case_val. apply fequal. apply mapi_eqS.
    induction brs as [|br brs IH]; constructor; [|exact IH].
    constructor. intros k. apply interp_ext. intros i. unfold ctx_env.
    destruct (i <? #|bcontext br|); [|reflexivity].
    apply (fequal (fun l => nth i l ∅)). destruct hg as [_ [_ [_ hb]]].
    exact (hb _ _ _ _ v v pv cv hu).
  Qed.

  Lemma all3_nth {A B C} {P : A -> B -> C -> Type} {l1 l2 l3 n x} :
    All3 P l1 l2 l3 -> nth_error l1 n = Some x ->
    ∑ y z, (nth_error l2 n = Some y) × (nth_error l3 n = Some z) × P x y z.
  Proof.
    induction 1 as [|a b c l1 l2 l3 h _ IH] in n |- *; destruct n; cbn; intros e; try discriminate.
    - injection e as <-. exact (b; (c; (eq_refl, (eq_refl, h)))).
    - exact (IH _ e).
  Qed.

  Lemma sat_ctx_same_shape v E Δ Δ' Γ :
    All2 same_shape Δ Δ' -> sat_ctx g v E (Δ ++ Γ) -> sat_ctx g v E (Δ' ++ Γ).
  Proof.
    induction 1 as [|d d' Δ Δ' [hb ht] _ IH] in E |- *; cbn; [intros h; exact h|].
    intros [h1 [h2 h3]]. split; [exact (IH _ h1)|]. rw -hb -ht. split; [exact h2|exact h3].
  Qed.

  Lemma same_shape_via Δ Δ' X :
    All2 same_shape Δ X -> All2 same_shape Δ' X -> All2 same_shape Δ Δ'.
  Proof.
    induction 1 as [|d x Δ X [hb ht] _ IH] in Δ' |- *; intros h.
    - inversion h. constructor.
    - inversion h as [|d' x' Δ'' X' [hb' ht'] h']. subst.
      constructor; [split; congruence|exact (IH _ h')].
  Qed.

  Lemma branch_ctx_same_shape ci mdecl idecl p br ptm k cdecl :
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
    All2 same_shape (case_branch_type ci mdecl idecl p br ptm k cdecl).1
      (inst_case_branch_context p br).
  Proof.
    intros heq. rw case_branch_type_fst.
    have hbl : #|forget_types br.(bcontext)| =
               #|inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ci mdecl cdecl)|.
    { unfold forget_types. rw length_map inst_case_context_length. exact (All2_length heq). }
    have h1 := map2_set_binder_name_same_shape _ _ hbl.
    have h2 := same_shape_inst_case_context p.(pparams) p.(puinst) _ _ (eq_upto_names_same_shape _ _ heq).
    apply All2_rev in h1, h2. rw !List.rev_involutive in h1 h2.
    exact (same_shape_via _ _ _ h1 h2).
  Qed.

  Lemma case_cong Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    compare_sort Σ Conv ps ps' ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p' ps' mdecl idecl indices' (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
    cumul_predicate CPΓ (compare_universe Σ Conv) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
    Pcm Γ Conv c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    cumul_branches CPΓ Γ p brs brs' typs ->
    Pcu Γ pb (tCase ci p c brs) (tCase ci p' c' brs') (case_type predctx p indices c).
  Proof.
    intros predctx ptm hd eps hsc hbt hsc' [hpars [hu _]] [hc] hbrs.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hsc' as [_ wf_pred' _ _ _ _ _ _ _ _ _ sort_eq'].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    have hpp' : #|p'.(pparams)| = mdecl.(ind_npars) by apply wf_pred'.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (cumul_ctx_inst_sem _ _ _ _ hpars) as [_ [_ [hpe]]].
    constructor. intros v γ hv hγ. rw !interp_tCase sort_eq sort_eq'.
    rw -(eq_sort_propositional _ _ _ eps).
    destruct (Sort.is_propositional ps) eqn:hps; [reflexivity|].
    set (pv := map (interp g v γ) (pparams p)).
    set (cv := interp g v γ c).
    assert (hpv : pv ≡ map (interp g v γ) (pparams p')).
    { have e1 : firstn mdecl.(ind_npars) (map (interp g v γ) (pparams p ++ pindices p)) = pv.
      { unfold pv. rw map_app firstn_app_left; [len; lia|reflexivity]. }
      have e2 : firstn mdecl.(ind_npars) (map (interp g v γ) (pparams p' ++ pindices p')) =
                map (interp g v γ) (pparams p').
      { rw map_app firstn_app_left; [len; lia|reflexivity]. }
      rw -e1 -e2. exact (fequal (firstn _) (hpe v γ hv hγ)). }
    destruct (hc v γ hv hγ) as [hcm hce].
    refine (trans _ (case_val_cong v γ ci p p' brs' pv _ cv _
                       (inst_agree_cmp v _ _ hv hu) hpv hce)).
    cbn [interp] in hcm. rw map_app in hcm.
    pose proof (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ allowed_elim) hcm)) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl _]]]].
    destruct (all3_nth hbrs hbr) as [br' [ty [hbr' [_ [heq' [_ [hb]]]]]]].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hbcl' : #|br'.(bcontext)| = #|cdecl.(cstr_args)| by (rw -(All2_length heq'); exact hbcl).
    have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
    have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
    refine (trans (case_select v γ ci p brs mdecl idecl k cdecl br bs pv cv ps hd hk hbr hbcl hbl'
                     hps allowed_elim hcons hv hpvl hpf hbs hcv) _).
    refine (trans _ (sym (case_select v γ ci p brs' mdecl idecl k cdecl br' bs pv cv ps hd hk hbr'
                            hbcl' hbl' hps allowed_elim hcons hv hpvl hpf hbs hcv))).
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have hsat := sat_ctx_same_shape v E _ _ Γ (branch_ctx_same_shape _ _ _ p br _ k cdecl heq) hsatE.
    exact (sndS (hb v E hv hsat)).
  Qed.

  (** ** Record η, for records without fields *)

  Lemma unit_val mdecl idecl cdecl u v args x :
    idecl.(ind_ctors) = [cdecl] -> context_assumptions cdecl.(cstr_args) = 0 ->
    x ∈ ind_sem g mdecl idecl u v args -> x ≡ ctor_val idecl 0 [].
  Proof.
    intros hc ha hx. unfold ind_sem in hx. apply ZFincomp in hx.
    destruct (sndS hx) as [k [bs [hxv hfit]]].
    unfold ctor_fits in hfit. rw hc in hfit.
    destruct k as [|k]; [|destruct k; destruct hfit].
    cbn in hfit. destruct hfit as [hbl _]. rw ha in hbl.
    destruct bs as [|b bs]; [exact hxv|].
    apply (eqS_nat_elim _ _ _ hbl). intros e. discriminate.
  Qed.

  Lemma eta_record_eq Γ pb ind mdecl idecl cdecl univ args t u :
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    Mem Γ t (tInd ind univ args) -> Mem Γ u (tInd ind univ args) ->
    Pcu Γ pb t u (tInd ind univ args).
  Proof.
    intros [hd hk] he [ht] [hu].
    assert (hc : ind_ctors idecl = [cdecl] /\ context_assumptions cdecl.(cstr_args) = 0).
    { revert he hk. unfold eta_record. rw (hnoproj _ _ _ hd).
      destruct (ind_ctors idecl) as [|c0 [|c1 cs]]; cbn; try (intros he; discriminate he).
      destruct (ind_indices idecl); [|intros he; discriminate he].
      intros he hk. injection hk as <-. split; [reflexivity|]. destruct (context_assumptions (cstr_args c0)); [reflexivity|discriminate he]. }
    destruct hc as [hc ha].
    constructor. intros v γ hv hγ.
    have hinf : ind_informative idecl by (left; rw hc; discriminate).
    refine (trans (unit_val mdecl idecl cdecl univ v _ _ hc ha
                     (sndS (hind_sub _ _ _ _ _ _ _ hd hinf (ht v γ hv hγ)))) _).
    exact (sym (unit_val mdecl idecl cdecl univ v _ _ hc ha
                  (sndS (hind_sub _ _ _ _ _ _ _ hd hinf (hu v γ hv hγ))))).
  Qed.

  (** ** Soundness *)

  Theorem model_sound :
    (forall Γ t T, Σ ;;; Γ |- t : T -> Pty Γ t T) ×
    (forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Γ pb t u A).
  Proof.
    apply (typing_cumulSpec0_ind Σ Pty Pcm).
    - (* type_Rel *)
      intros Γ n decl _ hn. split.
      + cbn. apply Nat.ltb_lt. now apply nth_error_Some_length in hn.
      + constructor. intros v γ hv hγ.
        destruct (sat_ctx_nth g v Γ γ n decl hγ hn) as [h _]. cbn.
        exact (transpS (fun X => γ n ∈ X) (sym (interp_lift0 _ _ _ _ _)) h).
    - (* type_Sort *)
      intros Γ s _ _. split; [reflexivity|]. constructor. intros v γ _ _. cbn.
      unfold interp_sort. rw to_csort_super.
      destruct (Sort.to_csort v s); [apply prop_in_univ|apply prop_in_univ|].
      apply ZFuniv_hierarchy.
    - (* type_Prod *)
      intros Γ na A B s1 s2 hA _ [hwB [hB]].
      destruct (lift_sort hA) as [[_ [hwA [hA']]] _].
      split; [cbn; now rw hwA hwB|]. constructor. intros v γ hv hγ.
      apply product_sorted.
      + exact (hA' v γ hv hγ).
      + intros a ha. apply (hB v (scons a γ) hv). cbn. split; [exact hγ|split; [exact ha|exact ttS]].
    - (* type_Lambda *)
      intros Γ na A t B s1 s2 hA _ [hwB [hB]] _ [hwt [ht]].
      destruct (lift_sort hA) as [[_ [hwA [hA']]] _].
      split; [cbn; now rw hwA hwB hwt|]. constructor. intros v γ hv hγ. cbn.
      assert (hext : forall a, a ∈ interp g v γ A -> sat_ctx g v (scons a γ) (Γ ,, vass na s1 A)).
      { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      destruct (Sort.is_propositional s2) eqn:hs2.
      + apply empty_in_propPi. intros a ha.
        pose proof (hB v _ hv (hext a ha)) as hBa.
        pose proof (ht v _ hv (hext a ha)) as hta.
        rw interp_tSort (interp_sort_prop v s2 hs2) in hBa.
        exact (transpS (fun X => X ∈ _) (in_prop_empty _ _ hBa hta) hta).
      + apply lam_in_pi.
        * intros a ha. apply lvl_product_cod; [exact hs2|]. exact (hB v _ hv (hext a ha)).
        * intros a ha. exact (ht v _ hv (hext a ha)).
    - (* type_LetIn *)
      intros Γ na b B t A s sA hb _ [hwA [hA]] _ [hwt [ht]].
      destruct (lift_sort hb) as [[_ [hwB _]] [_ [hwb [hb']]]].
      split; [cbn; now rw hwb hwB hwt hwA|]. constructor. intros v γ hv hγ. cbn.
      refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
      apply ht; [exact hv|]. cbn. split; [exact hγ|split; [exact (hb' v γ hv hγ)|reflexivity]].
    - (* type_App *)
      intros Γ t na A B sA sB u hA _ [hwB [hB]] _ [hwt [ht]] _ [hwu [hu]].
      destruct (lift_sort hA) as [[_ [hwA _]] _].
      split; [cbn; now rw hwA hwB hwt hwu|]. constructor. intros v γ hv hγ. cbn.
      refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
      pose proof (ht v γ hv hγ) as htv. pose proof (hu v γ hv hγ) as huv. cbn in htv.
      destruct (Sort.is_propositional sB).
      + exact (propPi_app _ _ _ _ htv huv).
      + exact (app_in_pi _ _ _ _ _ htv huv).
    - (* type_Const *)
      intros Γ cst u decl _ hd hu. split; [cbn; exact (declared_name_In _ _ _ hd)|].
      constructor. intros v γ hv _. exact (hconst cst decl u v γ hd hu hv).
    - (* type_Ind *)
      intros Γ ind u args mdecl idecl _ hd hu hinst. exact (sound_tInd Γ ind u args mdecl idecl hd hu hinst).
    - (* type_Construct *)
      intros Γ ind i u args mdecl idecl cdecl _ hd hu hinst.
      exact (sound_tConstruct Γ ind i u args mdecl idecl cdecl hd hu hinst).
    - (* type_Case *)
      intros Γ ci p c brs indices ps mdecl idecl predctx ptm hd _ _ _ [hwc hc] hsc hbt _ hct.
      split.
      + have hwb := case_branches_wfm Γ ci mdecl idecl p ps brs hbt.
        destruct hsc as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
        destruct (ctx_inst_sem _ _ _ ind_inst) as [hwi _].
        cbn. rw (declared_name_In _ _ _ (proj1 hd)) hwc.
        rw forallb_app in hwi. apply andb_prop in hwi. destruct hwi as [-> _]. now rw hwb.
      + exact (case_mem Γ ci p c brs indices ps mdecl idecl hd hc hsc hbt hct).
    - (* type_Proj *)
      intros Γ p c u mdecl idecl cdecl pdecl args s hdp. exfalso. exact (no_projection _ _ _ _ _ hdp).
    - (* type_Fix *)
      intros. exfalso. match goal with h : is_true (wf_fixpoint _ _) |- _ => exact (hnofix _ h) end.
    - (* type_CoFix *)
      intros. exfalso. match goal with h : cofix_guard _ _ _ |- _ => exact (cofix_guard_false _ _ _ h) end.
    - (* type_Cumul *)
      intros Γ t A B s _ [hwt [ht]] _ _ _ [hAB]. split; [exact hwt|].
      constructor. intros v γ hv hγ.
      exact (transpS (fun X => _ ∈ X) (sndS (hAB v γ hv hγ)) (ht v γ hv hγ)).
    - (* cumul_Trans *)
      intros Γ pb t u w A _ _ [h1] _ [h2]. constructor. intros v γ hv hγ.
      destruct (h1 v γ hv hγ) as [m1 e1].
      split; [exact m1|exact (trans e1 (sndS (h2 v γ hv hγ)))].
    - (* cumul_Sym *)
      intros Γ pb t u A _ [h]. constructor. intros v γ hv hγ.
      destruct (h v γ hv hγ) as [m e].
      split; [exact (transpS (fun x => x ∈ _) e m)|exact (sym e)].
    - (* cumul_Refl *)
      intros Γ pb t A _ [_ [h]]. constructor. intros v γ hv hγ.
      split; [exact (h v γ hv hγ)|reflexivity].
    - (* cumul_Cumul *)
      intros Γ pb t u A B s _ [h] _ _ _ [hAB]. constructor. intros v γ hv hγ.
      destruct (h v γ hv hγ) as [m e].
      split; [exact (transpS (fun X => _ ∈ X) (sndS (hAB v γ hv hγ)) m)|exact e].
    - (* cumul_Ind *)
      intros Γ pb i u u' args args' mdecl idecl _ hd hu _ e hargs.
      destruct (cumul_ctx_inst_sem _ _ _ _ hargs) as [hl [hs [he]]].
      apply pcm_intro; [exact (ind_mem Γ i u args mdecl idecl hd hu hl hs)|].
      constructor. intros v γ hv hγ. cbn [interp].
      destruct hg as [_ [hi _]].
      refine (trans (hi i u u' v v _ (inst_agree_cmp v u u' hv e)) _).
      exact (fequal (g.(g_ind) i u' v) (he v γ hv hγ)).
    - (* cumul_Construct *)
      intros Γ pb i k u u' args args' mdecl idecl cdecl _ hd hu _ e hargs.
      destruct (cumul_ctx_inst_sem _ _ _ _ hargs) as [hl [hs [he]]].
      apply pcm_intro; [exact (ctor_mem Γ i k u args mdecl idecl cdecl hd hu hl hs)|].
      constructor. intros v γ hv hγ. cbn [interp].
      destruct hg as [_ [_ [hk _]]].
      refine (trans (hk i k u u' v v _ (inst_agree_cmp v u u' hv e)) _).
      exact (fequal (g.(g_ctor) i k u' v) (he v γ hv hγ)).
    - (* cumul_Sort *)
      intros Γ pb s s' _ _ _ e. apply pcm_rhs.
      + constructor. intros v γ _ _. cbn.
        unfold interp_sort. rw to_csort_super.
        destruct (Sort.to_csort v s'); [apply prop_in_univ|apply prop_in_univ|].
        apply ZFuniv_hierarchy.
      + constructor. intros v γ hv _. cbn.
        unfold interp_sort. now rw (to_csort_eq _ v s s' hv e).
    - (* cumul_Const *)
      intros Γ pb c decl u u' _ hd hu _ e. apply pcm_intro.
      + constructor. intros v γ hv _. exact (hconst c decl u v γ hd hu hv).
      + constructor. intros v γ hv _. cbn.
        apply hg. split; [reflexivity|]. exact (instance_val _ v u u' hv e).
    - (* cumul_App *)
      intros Γ pb na na' t t' u u' A A' B B' sA sA' sB sB' _ _ _ esB _ _ _ _ _ _ _ [ht] _ [hu].
      constructor. intros v γ hv hγ.
      destruct (ht v γ hv hγ) as [htm hte]. destruct (hu v γ hv hγ) as [hum hue].
      split.
      + cbn. refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
        cbn in htm. destruct (Sort.is_propositional sB).
        * exact (propPi_app _ _ _ _ htm hum).
        * exact (app_in_pi _ _ _ _ _ htm hum).
      + cbn. rw -(eq_sort_propositional _ _ _ esB).
        destruct Sort.is_propositional; [reflexivity|].
        exact (fequal2 app hte hue).
    - (* cumul_Lambda *)
      intros Γ pb na na' ty ty' codom codom' s s' s2 s2' t t' _ _ _ es2 _ hty _ [hty'] _ [hcod] _ [ht].
      constructor. intros v γ hv hγ.
      assert (hext : forall a, a ∈ interp g v γ ty -> sat_ctx g v (scons a γ) (Γ ,, vass na s ty)).
      { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      split.
      + cbn. destruct (Sort.is_propositional s2) eqn:hs2.
        * apply empty_in_propPi. intros a ha.
          pose proof (fstS (hcod v _ hv (hext a ha))) as hBa.
          pose proof (fstS (ht v _ hv (hext a ha))) as hta.
          rw interp_tSort (interp_sort_prop v s2 hs2) in hBa.
          exact (transpS (fun X => X ∈ _) (in_prop_empty _ _ hBa hta) hta).
        * apply lam_in_pi.
          -- intros a ha. apply lvl_product_cod; [exact hs2|]. exact (fstS (hcod v _ hv (hext a ha))).
          -- intros a ha. exact (fstS (ht v _ hv (hext a ha))).
      + cbn. rw -(eq_sort_propositional _ _ _ es2).
        destruct Sort.is_propositional; [reflexivity|].
        apply lam_ext; [exact (sndS (hty' v γ hv hγ))|].
        intros a ha. exact (sndS (ht v (scons a γ) hv (hext a ha))).
    - (* cumul_Prod *)
      intros Γ pb na na' a a' b b' s1 s1' s2 s2' _ es1 _ es2 _ ha _ [haa] _ [hbb].
      destruct (lift_sort ha) as [[_ [_ [ha']]] _].
      constructor. intros v γ hv hγ.
      assert (hext : forall x, x ∈ interp g v γ a -> sat_ctx g v (scons x γ) (Γ ,, vass na s1 a)).
      { intros x hx. cbn. split; [exact hγ|split; [exact hx|exact ttS]]. }
      split.
      + apply product_sorted.
        * exact (ha' v γ hv hγ).
        * intros x hx. exact (fstS (hbb v (scons x γ) hv (hext x hx))).
      + cbn. rw -(eq_sort_propositional _ _ _ es2) (lvl_product_eq _ v s1 s2 s1' s2' hv es1 es2).
        assert (hb : ∀ x ∈ interp g v γ a,
                   interp g v (scons x γ) b ≡ interp g v (scons x γ) b').
        { intros x hx. exact (sndS (hbb v (scons x γ) hv (hext x hx))). }
        destruct Sort.is_propositional.
        * apply propPi_ext; [exact (sndS (haa v γ hv hγ))|exact hb].
        * apply setPi_ext; [exact (sndS (haa v γ hv hγ))|exact hb].
    - (* cumul_LetIn *)
      intros Γ pb na na' t t' ty ty' codom codom' s s' s2 u u' _ _ _ ht _ [htt] _ _ _ _ _ [huu].
      destruct (lift_sort ht) as [_ [_ [_ [htv]]]].
      constructor. intros v γ hv hγ.
      assert (hsat : sat_ctx g v (scons (interp g v γ t) γ) (Γ ,, vdef na s t ty)).
      { cbn. split; [exact hγ|split; [exact (htv v γ hv hγ)|reflexivity]]. }
      destruct (huu v _ hv hsat) as [hum hue].
      split.
      + cbn. exact (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) hum).
      + cbn. refine (trans hue _).
        apply interp_ext. intros [|n]; [exact (sndS (htt v γ hv hγ))|reflexivity].
    - (* cumul_Case *)
      intros Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl predctx ptm
        predctx' ptm' hd eps _ _ hsc hbt _ hct _ _ hsc' _ hpred _ hc hbrs _ _.
      apply pcm_intro; [exact (case_mem Γ ci p c brs indices ps mdecl idecl hd (pcm_mem hc) hsc hbt hct)|].
      exact (case_cong Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
               hd eps hsc hbt hsc' hpred hc hbrs).
    - (* cumul_Proj *)
      intros Γ pb p c c' u u' mdecl idecl cdecl pdecl args args' s s' hdp.
      exfalso. exact (no_projection _ _ _ _ _ hdp).
    - (* cumul_Fix *)
      intros. exfalso. match goal with h : is_true (wf_fixpoint _ _) |- _ => exact (hnofix _ h) end.
    - (* cumul_CoFix *)
      intros. exfalso. match goal with h : cofix_guard _ _ _ |- _ => exact (cofix_guard_false _ _ _ h) end.
    - (* cumul_beta *)
      intros Γ pb na A t a B sA sB _ _ [_ [hB]] _ [_ [ht]] _ [_ [ha]].
      apply pcm_rhs.
      + constructor. intros v γ hv hγ.
        refine (transp2S (fun x X => x ∈ X) (sym (interp_subst0 _ _ _ _ _))
                  (sym (interp_subst0 _ _ _ _ _)) _).
        apply ht; [exact hv|]. cbn. split; [exact hγ|split; [exact (ha v γ hv hγ)|exact ttS]].
      + constructor. intros v γ hv hγ. cbn.
        refine (trans _ (sym (interp_subst0 _ _ _ _ _))).
        pose proof (ha v γ hv hγ) as hav.
        assert (hext : sat_ctx g v (scons (interp g v γ a) γ) (Γ ,, vass na sA A)).
        { cbn. split; [exact hγ|split; [exact hav|exact ttS]]. }
        destruct (Sort.is_propositional sB) eqn:hsB.
        * pose proof (hB v _ hv hext) as hBa. rw interp_tSort (interp_sort_prop v sB hsB) in hBa.
          exact (sym (in_prop_empty _ _ hBa (ht v _ hv hext))).
        * exact (app_lam _ _ _ hav).
    - (* cumul_zeta *)
      intros Γ pb na A t a B sA sB hab _ [_ [ht]] _ _.
      destruct (lift_sort hab) as [_ [_ [_ [ha]]]].
      apply pcm_rhs.
      + constructor. intros v γ hv hγ.
        refine (transp2S (fun x X => x ∈ X) (sym (interp_subst0 _ _ _ _ _))
                  (sym (interp_subst0 _ _ _ _ _)) _).
        apply ht; [exact hv|]. cbn. split; [exact hγ|split; [exact (ha v γ hv hγ)|reflexivity]].
      + constructor. intros v γ hv hγ. cbn. exact (sym (interp_subst0 _ _ _ _ _)).
    - (* cumul_rel *)
      intros Γ pb i body decl _ hn hb. apply pcm_intro.
      + constructor. intros v γ hv hγ.
        destruct (sat_ctx_nth g v Γ γ i decl hγ hn) as [h _]. cbn.
        exact (transpS (fun X => γ i ∈ X) (sym (interp_lift0 _ _ _ _ _)) h).
      + constructor. intros v γ hv hγ. cbn.
        destruct (sat_ctx_nth g v Γ γ i decl hγ hn) as [_ h]. rw hb in h.
        exact (trans h (sym (interp_lift0 _ _ _ _ _))).
    - (* cumul_iota_rel *)
      intros Γ pb ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm hd _ _ _ [_ hcm] _
        hk hinst heqty _ _ hsc hbt _ hct hbr hlen.
      apply pcm_intro.
      + exact (case_mem Γ ci p _ brs indices ps mdecl idecl hd hcm hsc hbt hct).
      + exact (sound_iota_rel Γ pb ci mdecl idecl cdecl c u args p ps brs br indices
                 hd hk hinst heqty hsc hbt hbr hlen).
    - (* cumul_iota_irrel *)
      intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm hd hirr hall _ hc _ _ _
        hsc hbt _ hct hk0 hbr0 cbty _ _ ci_br get_proj.
      apply pcm_intro.
      + exact (case_mem Γ ci p c brs indices ps mdecl idecl hd hc.2 hsc hbt hct).
      + exact (sound_iota_irrel Γ pb ci mdecl idecl cdecl indices c p ps brs br
                 hd hirr hall hc hsc hbt hk0 hbr0).
    - (* cumul_fix *)
      intros Γ pb mfix idx args narg fn arg Targ T _ [hw _]. exfalso.
      pose proof (wfm_mkApps _ _ _ _ hw) as h. discriminate h.
    - (* cumul_cofix_proj *)
      intros Γ pb p u pars sp mfix idx args narg fn T _ [hw _]. exfalso.
      cbn in hw. rtoProp. pose proof (wfm_mkApps _ _ _ _ H0) as h. discriminate h.
    - (* cumul_delta *)
      intros Γ pb c decl body hd u _ [_ hm] hb. apply pcm_intro; [exact hm|].
      constructor. intros v γ hv _. cbn.
      exact (hdelta c decl body u v γ hd hb).
    - (* cumul_proj *)
      intros Γ pb p u pars sp mdecl idecl cdecl pdecl args u' arg T _ _ _ _ _ hdp.
      exfalso. exact (no_projection _ _ _ _ _ hdp).
    - (* cumul_PI *)
      intros Γ pb t u A _ [_ [ht]] _ [_ [hu]] [s [[_ [_ [hA]]] hrel]].
      apply pcm_intro; [exact (box ht)|].
      constructor. intros v γ hv hγ.
      pose proof (hA v γ hv hγ) as hAv. cbn in hAv.
      rw (interp_sort_prop v s (irrelevant_propositional s hrel)) in hAv.
      apply ZFinpower in hAv.
      exact (oneS_unique _ _ _ hAv (ht v γ hv hγ) (hu v γ hv hγ)).
    - (* cumul_η_fun *)
      intros Γ pb na t u A B sA sB hA _ _ _ [_ [ht]] _ [_ [hu]] _ [happ].
      apply pcm_intro; [exact (box ht)|].
      constructor. intros v γ hv hγ.
      pose proof (ht v γ hv hγ) as htv. pose proof (hu v γ hv hγ) as huv. cbn in htv, huv.
      destruct (Sort.is_propositional sB) eqn:hsB.
      + exact (oneS_unique _ _ _ (propPi_sub _ _) htv huv).
      + apply (pi_funext _ _ _ _ _ htv huv). intros a ha.
        assert (hsat : sat_ctx g v (scons a γ) (Γ ,, vass na sA A)).
        { cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
        pose proof (sndS (happ v (scons a γ) hv hsat)) as e. cbn in e. rw hsB in e.
        refine (trans _ (trans e _)).
        * exact (fequal (fun X => app X a) (sym (interp_lift0 _ _ _ _ _))).
        * exact (fequal (fun X => app X a) (interp_lift0 _ _ _ _ _)).
    - (* cumul_η_record *)
      intros Γ pb t u ind mdecl idecl cdecl univ args hdc he _ [_ ht] _ [_ hu] _ _.
      apply pcm_intro; [exact ht|].
      exact (eta_record_eq Γ pb ind mdecl idecl cdecl univ args t u hdc he ht hu).
  Qed.

End Sound.

End ModelSound.
